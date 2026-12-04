import PauliFierzUV.Foundations.Fock.SecondQuant
import PauliFierzUV.Foundations.Operators.FunctionalCalculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Bogoliubov Transformations, Pair-Exponential States, and Quadratic Bosonic Diagonalization

This module develops the general theory of bosonic Bogoliubov transformations on `FockSpace ℌ`
over an arbitrary complex Hilbert space `ℌ` equipped with an antiunitary involution
`J : Conjugation ℌ`:

1. **Conjugations and functional calculus**: `Conjugation.Commutes`, the `ℝ`-linear
   `⋆`-automorphism `A ↦ J A J`, invariance of continuous functional calculus, resolvents,
   and positive square roots (`sqrtOp`).
2. **Coordinate-free Hilbert–Schmidt operators via `HilbertTensor ℌ ℌ`**: `hsOp J K`,
   left/right ideal properties, adjoint/symmetry characterization, and norm bounds valid on
   arbitrary (not necessarily separable) Hilbert spaces.
3. **Un-symmetrized pair creation and annihilation**: `pairCreate K` and `pairAnnihilate K`
   for arbitrary `K : HilbertTensor ℌ ℌ`, preserving exact leg order
   `pairCreate (a ⊗̂ b) = a*(a) a*(b)`, with sharp `N`-relative form bounds and coherent-state
   action.
4. **Fock Weyl irreducibility & Hilbert–Schmidt pair-exponential states**: elementary 1-mode
   Gaussian Weyl identity proving uniqueness of the Fock vacuum, 1D Segal–Bargmann evaluation,
   and construction of `pairExpState` for any self-adjoint `J`-real Hilbert–Schmidt contraction.
5. **General Hilbert–Schmidt Bogoliubov unitaries**: constructive Shale–Stinespring unitary
   `bogoliubovUnitary` (incorporating the polar unitary automatically), Weyl/creation/annihilation
   and Segal field transformation laws, vacuum number expectation `‖V₁‖_HS²`, and factorization on
   invariant orthogonal decompositions.
6. **Quadratic bosonic diagonalization**: finite-dimensional oscillator normal form
   `inf σ(dΓ(ω) + ½ q · C q) = ½ Tr((ω² + C)^{1/2} - ω)` (in `Bogoliubov.Oscillator`).
-/

noncomputable section

open scoped InnerProductSpace ComplexConjugate CStarAlgebra BigOperators TensorProduct ENNReal
open Filter Topology MeasureTheory UniformSpace

namespace PauliFierzUV.Foundations.Fock

open PauliFierzUV.Foundations.Operators

universe u v w

/-! ### Section 1: Conjugations, `⋆`-Algebra Conjugation, and Functional Calculus -/

section ConjugationCFC

variable {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]

namespace Conjugation

/-- A bounded operator `A : ℌ →L[ℂ] ℌ` commutes with a conjugation `J` (`J`-real operator). -/
def Commutes (J : Conjugation ℌ) (A : ℌ →L[ℂ] ℌ) : Prop :=
  ∀ x : ℌ, J.toEquiv (A x) = A (J.toEquiv x)

/-- Conjugation of a bounded operator `A` by an antiunitary involution `J`:
`(conjOp J A) x = J (A (J x))`. -/
def conjOp (J : Conjugation ℌ) (A : ℌ →L[ℂ] ℌ) : ℌ →L[ℂ] ℌ :=
  LinearMap.mkContinuous
    { toFun := fun x => J.toEquiv (A (J.toEquiv x))
      map_add' := fun x y => by simp only [map_add]
      map_smul' := fun c x => by
        simp only [map_smulₛₗ, RingHom.id_apply, starRingEnd_self_apply] }
    ‖A‖
    (fun x => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, J.norm_map]
      calc ‖A (J.toEquiv x)‖ ≤ ‖A‖ * ‖J.toEquiv x‖ := A.le_opNorm _
        _ = ‖A‖ * ‖x‖ := by rw [J.norm_map])

@[simp]
lemma conjOp_apply (J : Conjugation ℌ) (A : ℌ →L[ℂ] ℌ) (x : ℌ) :
    J.conjOp A x = J.toEquiv (A (J.toEquiv x)) := rfl

lemma commutes_iff_conjOp_eq (J : Conjugation ℌ) (A : ℌ →L[ℂ] ℌ) :
    J.Commutes A ↔ J.conjOp A = A := by
  constructor
  · intro h
    ext x
    rw [conjOp_apply, h, J.apply_apply]
  · intro h x
    have hx := congrArg (fun T : ℌ →L[ℂ] ℌ => T (J.toEquiv x)) h
    simpa only [conjOp_apply, J.apply_apply] using hx

@[simp]
lemma conjOp_conjOp (J : Conjugation ℌ) (A : ℌ →L[ℂ] ℌ) :
    J.conjOp (J.conjOp A) = A := by
  ext x
  simp only [conjOp_apply, J.apply_apply]

lemma norm_conjOp (J : Conjugation ℌ) (A : ℌ →L[ℂ] ℌ) :
    ‖J.conjOp A‖ = ‖A‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x => ?_
    rw [conjOp_apply, J.norm_map]
    calc ‖A (J.toEquiv x)‖ ≤ ‖A‖ * ‖J.toEquiv x‖ := A.le_opNorm _
      _ = ‖A‖ * ‖x‖ := by rw [J.norm_map]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    have h1 : ‖A x‖ = ‖J.conjOp A (J.toEquiv x)‖ := by
      rw [conjOp_apply, J.apply_apply, J.norm_map]
    rw [h1]
    calc ‖J.conjOp A (J.toEquiv x)‖ ≤ ‖J.conjOp A‖ * ‖J.toEquiv x‖ := (J.conjOp A).le_opNorm _
      _ = ‖J.conjOp A‖ * ‖x‖ := by rw [J.norm_map]

lemma conjOp_adjoint [CompleteSpace ℌ] (J : Conjugation ℌ) (A : ℌ →L[ℂ] ℌ) :
    J.conjOp A.adjoint = (J.conjOp A).adjoint := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right, conjOp_apply, conjOp_apply]
  calc ⟪x, J.toEquiv (A.adjoint (J.toEquiv y))⟫_ℂ
      = ⟪J.toEquiv (J.toEquiv x), J.toEquiv (A.adjoint (J.toEquiv y))⟫_ℂ := by rw [J.apply_apply]
    _ = ⟪A.adjoint (J.toEquiv y), J.toEquiv x⟫_ℂ := J.inner_map_map _ _
    _ = ⟪J.toEquiv y, A (J.toEquiv x)⟫_ℂ := ContinuousLinearMap.adjoint_inner_left A _ _
    _ = ⟪J.toEquiv (A (J.toEquiv x)), J.toEquiv (J.toEquiv y)⟫_ℂ := (J.inner_map_map _ _).symm
    _ = ⟪J.toEquiv (A (J.toEquiv x)), y⟫_ℂ := by rw [J.apply_apply]

lemma commutes_adjoint [CompleteSpace ℌ] (J : Conjugation ℌ) {A : ℌ →L[ℂ] ℌ}
    (hA : J.Commutes A) : J.Commutes A.adjoint := by
  rw [commutes_iff_conjOp_eq] at hA ⊢
  rw [conjOp_adjoint, hA]

/-- Conjugation by `J` as an isometric `ℝ`-linear `⋆`-automorphism of `ℌ →L[ℂ] ℌ`. -/
def conjStarAlgHom [CompleteSpace ℌ] (J : Conjugation ℌ) :
    (ℌ →L[ℂ] ℌ) →⋆ₐ[ℝ] (ℌ →L[ℂ] ℌ) where
  toFun := J.conjOp
  map_one' := by ext x; simp [conjOp_apply]
  map_mul' A B := by ext x; simp [conjOp_apply]
  map_zero' := by ext x; simp [conjOp_apply]
  map_add' A B := by ext x; simp [conjOp_apply]
  commutes' r := by
    ext x
    change J.toEquiv ((algebraMap ℝ (ℌ →L[ℂ] ℌ) r) (J.toEquiv x)) =
      (algebraMap ℝ (ℌ →L[ℂ] ℌ) r) x
    simp only [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
    rw [← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal, J.apply_apply, Complex.coe_smul]
  map_star' A := J.conjOp_adjoint A

lemma conjStarAlgHom_isometry [CompleteSpace ℌ] (J : Conjugation ℌ) :
    Isometry J.conjStarAlgHom :=
  AddMonoidHomClass.isometry_of_norm J.conjStarAlgHom J.norm_conjOp

lemma conjOp_cfc [CompleteSpace ℌ] (J : Conjugation ℌ) (f : ℝ → ℝ) (A : ℌ →L[ℂ] ℌ)
    (hA : IsSelfAdjoint A) (hf : ContinuousOn f (spectrum ℝ A)) :
    J.conjOp (cfc f A) = cfc f (J.conjOp A) := by
  have hcont : Continuous J.conjStarAlgHom := J.conjStarAlgHom_isometry.continuous
  have hA' : IsSelfAdjoint (J.conjStarAlgHom A) := hA.map J.conjStarAlgHom
  exact StarAlgHom.map_cfc J.conjStarAlgHom f A hf hcont hA hA'

lemma commutes_cfc [CompleteSpace ℌ] (J : Conjugation ℌ) (f : ℝ → ℝ) {A : ℌ →L[ℂ] ℌ}
    (hA : IsSelfAdjoint A) (hJ : J.Commutes A) (hf : ContinuousOn f (spectrum ℝ A)) :
    J.Commutes (cfc f A) := by
  rw [commutes_iff_conjOp_eq] at hJ ⊢
  rw [conjOp_cfc J f A hA hf, hJ]

/-- An unbounded linear operator `T : ℌ →ₗ.[ℂ] ℌ` commutes with a conjugation `J`. -/
structure CommutesPMap (J : Conjugation ℌ) (T : ℌ →ₗ.[ℂ] ℌ) : Prop where
  domain_mem : ∀ {x : ℌ}, x ∈ T.domain → J.toEquiv x ∈ T.domain
  map_apply : ∀ (x : T.domain), J.toEquiv (T x) = T ⟨J.toEquiv x.1, domain_mem x.2⟩

lemma commutes_resolvent_real [CompleteSpace ℌ] (J : Conjugation ℌ) {T : ℌ →ₗ.[ℂ] ℌ}
    (hJT : J.CommutesPMap T) {a : ℝ} (ha : (a : ℂ) ∈ operatorResolventSet T) :
    J.Commutes (resolvent T (a : ℂ)) := by
  intro y
  set R := resolvent T (a : ℂ)
  have hmem : R y ∈ T.domain := resolvent_mem_domain ha y
  have hmemJ : J.toEquiv (R y) ∈ T.domain := hJT.domain_mem hmem
  have hright : T ⟨R y, hmem⟩ - (a : ℂ) • R y = y := subScalar_resolvent_apply ha y
  have hrightJ : T ⟨J.toEquiv (R y), hmemJ⟩ - (a : ℂ) • J.toEquiv (R y) = J.toEquiv y := by
    have h1 := congrArg J.toEquiv hright
    rw [map_sub, map_smulₛₗ, Complex.conj_ofReal, hJT.map_apply ⟨R y, hmem⟩] at h1
    exact h1
  have hleft := resolvent_subScalar_apply ha ⟨J.toEquiv (R y), hmemJ⟩
  rw [hrightJ] at hleft
  exact hleft.symm

lemma commutes_cfcSqrt [CompleteSpace ℌ] (J : Conjugation ℌ) {A : ℌ →L[ℂ] ℌ}
    (hA : 0 ≤ A) (hJ : J.Commutes A) : J.Commutes (CFC.sqrt A) := by
  rw [commutes_iff_conjOp_eq] at hJ ⊢
  have hsq : J.conjOp (CFC.sqrt A) * J.conjOp (CFC.sqrt A) = A := by
    change J.conjStarAlgHom (CFC.sqrt A) * J.conjStarAlgHom (CFC.sqrt A) = A
    rw [← map_mul, CFC.sqrt_mul_sqrt_self A hA]
    exact hJ
  have hnn : 0 ≤ J.conjOp (CFC.sqrt A) := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    have hpos : (CFC.sqrt A).IsPositive :=
      ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg A)
    have hsym : IsSelfAdjoint (J.conjOp (CFC.sqrt A)) := by
      change (J.conjOp (CFC.sqrt A)).adjoint = J.conjOp (CFC.sqrt A)
      rw [← J.conjOp_adjoint]
      exact congrArg J.conjOp (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hpos.1)
    refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsym, fun x => ?_⟩
    change 0 ≤ (⟪J.conjOp (CFC.sqrt A) x, x⟫_ℂ).re
    rw [J.conjOp_apply]
    have h1 : ⟪J.toEquiv (CFC.sqrt A (J.toEquiv x)), x⟫_ℂ =
        ⟪J.toEquiv x, CFC.sqrt A (J.toEquiv x)⟫_ℂ := by
      calc ⟪J.toEquiv (CFC.sqrt A (J.toEquiv x)), x⟫_ℂ
          = ⟪J.toEquiv (CFC.sqrt A (J.toEquiv x)), J.toEquiv (J.toEquiv x)⟫_ℂ := by
              rw [J.apply_apply]
        _ = ⟪J.toEquiv x, CFC.sqrt A (J.toEquiv x)⟫_ℂ := J.inner_map_map _ _
    rw [h1]
    exact hpos.re_inner_nonneg_right (J.toEquiv x)
  exact (CFC.sqrt_unique (a := A) (b := J.conjOp (CFC.sqrt A)) hsq hnn).symm

lemma commutesPMap_sqrtOp [CompleteSpace ℌ] (J : Conjugation ℌ) {T : SelfAdjointOperator ℌ}
    (h0 : T.toPMap.IsSemiboundedBelow 0) (hJT : J.CommutesPMap T.toPMap) :
    J.CommutesPMap (sqrtOp T h0).toPMap := by
  have hres : ((-1 : ℝ) : ℂ) ∈ operatorResolventSet T.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint h0 (by norm_num : (-1 : ℝ) < 0)).1
  set R := resolvent T.toPMap ((-1 : ℝ) : ℂ)
  have hR_sa : IsSelfAdjoint R := resolvent_real_isSelfAdjoint T.isSelfAdjoint hres
  have hR_nn : 0 ≤ R := resolvent_real_nonneg T.isSelfAdjoint h0 (by norm_num)
  have hR_J : J.Commutes R := J.commutes_resolvent_real hJT hres
  have hS_J : J.Commutes (CFC.sqrt R) := J.commutes_cfcSqrt hR_nn hR_J
  have hB_J : J.Commutes (cfc (fun r : ℝ => Real.sqrt (1 - r)) R) :=
    J.commutes_cfc (fun r : ℝ => Real.sqrt (1 - r)) hR_sa hR_J
      (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousOn
  have hdom : ∀ {x : ℌ}, x ∈ (sqrtOp T h0).toPMap.domain →
      J.toEquiv x ∈ (sqrtOp T h0).toPMap.domain := by
    intro x hx
    rcases hx with ⟨u, hu⟩
    refine ⟨J.toEquiv u, ?_⟩
    change (CFC.sqrt R) (J.toEquiv u) = J.toEquiv x
    rw [← hS_J u]
    exact congrArg J.toEquiv hu
  refine ⟨hdom, ?_⟩
  intro x
  rcases x.2 with ⟨u, hu⟩
  have hu' : (CFC.sqrt R) u = x.1 := hu
  have hx1 : x = ⟨CFC.sqrt R u, ⟨u, rfl⟩⟩ := Subtype.ext hu'.symm
  have hx2 : (⟨J.toEquiv x.1, hdom x.2⟩ : (sqrtOp T h0).toPMap.domain) =
      ⟨CFC.sqrt R (J.toEquiv u), ⟨J.toEquiv u, rfl⟩⟩ := by
    apply Subtype.ext
    change J.toEquiv x.1 = (CFC.sqrt R) (J.toEquiv u)
    rw [← hu', hS_J u]
  calc J.toEquiv ((sqrtOp T h0).toPMap x)
      = J.toEquiv ((sqrtOp T h0).toPMap ⟨CFC.sqrt R u, ⟨u, rfl⟩⟩) :=
        congrArg (fun z => J.toEquiv ((sqrtOp T h0).toPMap z)) hx1
    _ = J.toEquiv (cfc (fun r : ℝ => Real.sqrt (1 - r)) R u) := by
        rw [sqrtOp_apply_sqrtResolvent T h0 u]
    _ = cfc (fun r : ℝ => Real.sqrt (1 - r)) R (J.toEquiv u) := hB_J u
    _ = (sqrtOp T h0).toPMap ⟨CFC.sqrt R (J.toEquiv u), ⟨J.toEquiv u, rfl⟩⟩ :=
        (sqrtOp_apply_sqrtResolvent T h0 (J.toEquiv u)).symm
    _ = (sqrtOp T h0).toPMap ⟨J.toEquiv x.1, hdom x.2⟩ :=
        congrArg (sqrtOp T h0).toPMap hx2.symm

/-- Real part `Re_J x = ½ (x + J x)` with respect to `J`. -/
def realPart (J : Conjugation ℌ) (x : ℌ) : ℌ :=
  ((2 : ℝ)⁻¹ : ℂ) • (x + J.toEquiv x)

/-- Imaginary part `Im_J x = (2i)⁻¹ (x - J x)` with respect to `J`. -/
def imagPart (J : Conjugation ℌ) (x : ℌ) : ℌ :=
  (-(Complex.I / 2)) • (x - J.toEquiv x)

lemma isReal_realPart (J : Conjugation ℌ) (x : ℌ) : J.IsReal (J.realPart x) := by
  simp only [IsReal, realPart, map_smulₛₗ, map_add, J.apply_apply, map_inv₀, Complex.conj_ofReal,
    add_comm]

lemma isReal_imagPart (J : Conjugation ℌ) (x : ℌ) : J.IsReal (J.imagPart x) := by
  simp only [IsReal, imagPart, map_smulₛₗ, map_sub, J.apply_apply, map_neg, map_div₀,
    Complex.conj_I, map_ofNat, neg_div, neg_neg]
  rw [← neg_sub x, smul_neg, neg_smul]

lemma realPart_add_I_imagPart (J : Conjugation ℌ) (x : ℌ) :
    J.realPart x + Complex.I • J.imagPart x = x := by
  simp only [realPart, imagPart, smul_smul, smul_add, smul_sub]
  have h1 : Complex.I * -(Complex.I / 2) = ((2 : ℝ)⁻¹ : ℂ) := by
    rw [mul_neg, mul_div_assoc', Complex.I_mul_I]
    push_cast; ring
  rw [h1]
  have h2 : (((2 : ℝ)⁻¹ : ℂ) • x + ((2 : ℝ)⁻¹ : ℂ) • J.toEquiv x) +
      (((2 : ℝ)⁻¹ : ℂ) • x - ((2 : ℝ)⁻¹ : ℂ) • J.toEquiv x) =
      (((2 : ℝ)⁻¹ : ℂ) + ((2 : ℝ)⁻¹ : ℂ)) • x := by
    rw [add_smul]; abel
  rw [h2]
  have h3 : (((2 : ℝ)⁻¹ : ℂ) + ((2 : ℝ)⁻¹ : ℂ)) = 1 := by push_cast; ring
  rw [h3, one_smul]

lemma norm_sq_realPart_add_imagPart (J : Conjugation ℌ) (x : ℌ) :
    ‖J.realPart x‖ ^ 2 + ‖J.imagPart x‖ ^ 2 = ‖x‖ ^ 2 := by
  have hdecomp := J.realPart_add_I_imagPart x
  have hortho : (⟪J.realPart x, Complex.I • J.imagPart x⟫_ℂ).re = 0 := by
    rw [inner_smul_right, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      J.inner_real_of_isReal (J.isReal_realPart x) (J.isReal_imagPart x)]
    ring
  have hnsq := norm_add_sq (𝕜 := ℂ) (J.realPart x) (Complex.I • J.imagPart x)
  rw [hdecomp, RCLike.re_to_complex, hortho, norm_smul, Complex.norm_I, one_mul] at hnsq
  linarith

end Conjugation

end ConjugationCFC

/-! ### Section 2: Hilbert–Schmidt Operators via `HilbertTensor ℌ ℌ` -/

section HilbertSchmidtTensor

variable {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]

omit [CompleteSpace ℌ] in
lemma dense_span_tmulHilbert_pair :
    (Submodule.span ℂ (Set.range fun p : ℌ × ℌ => tmulHilbert p.1 p.2)).topologicalClosure =
      (⊤ : Submodule ℂ (HilbertTensor ℌ ℌ)) := by
  set S : Submodule ℂ (HilbertTensor ℌ ℌ) :=
    Submodule.span ℂ (Set.range fun p : ℌ × ℌ => tmulHilbert p.1 p.2)
  have hmem : ∀ z : HilbertTensor ℌ ℌ, z ∈ S.topologicalClosure := fun z => by
    induction z using Completion.induction_on with
    | hp => exact Submodule.isClosed_topologicalClosure S
    | ih w =>
      induction w using TensorProduct.inductionOn with
      | tmul a b =>
        exact S.le_topologicalClosure (Submodule.subset_span ⟨(a, b), rfl⟩)
      | add x y hx hy =>
        rw [Completion.coe_add]
        exact S.topologicalClosure.add_mem hx hy
  rw [eq_top_iff]
  exact fun z _ => hmem z

/-- Swap unitary `a ⊗̂ b ↦ b ⊗̂ a` on `HilbertTensor ℌ ℌ`. -/
def swapTensor : HilbertTensor ℌ ℌ ≃ₗᵢ[ℂ] HilbertTensor ℌ ℌ :=
  unitaryOfInner
    (fun p : ℌ × ℌ => tmulHilbert p.1 p.2)
    (fun p : ℌ × ℌ => tmulHilbert p.2 p.1)
    dense_span_tmulHilbert_pair
    (by
      have hrange : Set.range (fun p : ℌ × ℌ => tmulHilbert p.2 p.1) =
          Set.range (fun p : ℌ × ℌ => tmulHilbert p.1 p.2) := by
        ext z; constructor
        · rintro ⟨⟨a, b⟩, rfl⟩; exact ⟨(b, a), rfl⟩
        · rintro ⟨⟨a, b⟩, rfl⟩; exact ⟨(b, a), rfl⟩
      rw [hrange]
      exact dense_span_tmulHilbert_pair)
    (fun p q => by
      simp only [inner_tmulHilbert, mul_comm])

omit [CompleteSpace ℌ] in
@[simp]
lemma swapTensor_tmulHilbert (a b : ℌ) :
    swapTensor (tmulHilbert a b) = tmulHilbert b a :=
  unitaryOfInner_apply _ _ _ _ _ (a, b)

omit [CompleteSpace ℌ] in
@[simp]
lemma swapTensor_symm : (swapTensor (ℌ := ℌ)).symm = swapTensor := by
  ext z
  induction z using Completion.induction_on with
  | hp => exact isClosed_eq swapTensor.symm.continuous swapTensor.continuous
  | ih w =>
    induction w using TensorProduct.inductionOn with
    | tmul a b =>
      change swapTensor.symm (tmulHilbert a b) = swapTensor (tmulHilbert a b)
      rw [LinearIsometryEquiv.symm_apply_eq, swapTensor_tmulHilbert, swapTensor_tmulHilbert]
    | add x y hx hy =>
      rw [Completion.coe_add, map_add, map_add, hx, hy]

omit [CompleteSpace ℌ] in
@[simp]
lemma swapTensor_apply_apply (K : HilbertTensor ℌ ℌ) :
    swapTensor (swapTensor K) = K := by
  have h : swapTensor.symm (swapTensor K) = K := swapTensor.symm_apply_apply K
  rwa [swapTensor_symm] at h

/-- Associativity unitary `HilbertTensor ℌ (HilbertTensor ℌ E) ≃ₗᵢ[ℂ] HilbertTensor (HilbertTensor ℌ ℌ) E`. -/
def assocHilbertTensor (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] :
    HilbertTensor ℌ (HilbertTensor ℌ E) ≃ₗᵢ[ℂ] HilbertTensor (HilbertTensor ℌ ℌ) E :=
  unitaryOfInner
    (fun p : ℌ × ℌ × E => tmulHilbert p.1 (tmulHilbert p.2.1 p.2.2))
    (fun p : ℌ × ℌ × E => tmulHilbert (tmulHilbert p.1 p.2.1) p.2.2)
    (by
      set S : Submodule ℂ (HilbertTensor ℌ (HilbertTensor ℌ E)) :=
        Submodule.span ℂ (Set.range fun p : ℌ × ℌ × E => tmulHilbert p.1 (tmulHilbert p.2.1 p.2.2))
      have hcl : ∀ a : ℌ, ∀ z : HilbertTensor ℌ E, tmulHilbert a z ∈ S.topologicalClosure := by
        intro a z
        induction z using Completion.induction_on with
        | hp =>
          have hcont : Continuous (fun w : HilbertTensor ℌ E => tmulHilbert a w) := by
            refine Metric.continuous_iff.mpr fun w ε hε => ?_
            refine ⟨ε / (‖a‖ + 1), div_pos hε (by positivity), fun w' hw' => ?_⟩
            rw [dist_eq_norm] at hw'
            rw [dist_eq_norm]
            have hsub : tmulHilbert a w' - tmulHilbert a w = tmulHilbert a (w' - w) := by
              unfold tmulHilbert
              rw [← Completion.coe_sub, TensorProduct.tmul_sub]
            rw [hsub, norm_tmulHilbert]
            calc ‖a‖ * ‖w' - w‖ ≤ (‖a‖ + 1) * ‖w' - w‖ :=
                  mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
              _ < (‖a‖ + 1) * (ε / (‖a‖ + 1)) :=
                  mul_lt_mul_of_pos_left hw' (by positivity)
              _ = ε := mul_div_cancel₀ ε (by positivity)
          exact (Submodule.isClosed_topologicalClosure S).preimage hcont
        | ih w =>
          induction w using TensorProduct.inductionOn with
          | tmul b v =>
            exact S.le_topologicalClosure (Submodule.subset_span ⟨(a, b, v), rfl⟩)
          | add x y hx hy =>
            change tmulHilbert a ((x + y : ℌ ⊗[ℂ] E) : HilbertTensor ℌ E) ∈ S.topologicalClosure
            rw [Completion.coe_add]
            have hadd : tmulHilbert a ((x : HilbertTensor ℌ E) + (y : HilbertTensor ℌ E)) =
                tmulHilbert a (x : HilbertTensor ℌ E) + tmulHilbert a (y : HilbertTensor ℌ E) := by
              change (((a ⊗ₜ[ℂ] ((x : HilbertTensor ℌ E) + (y : HilbertTensor ℌ E))) :
                ℌ ⊗[ℂ] HilbertTensor ℌ E) : HilbertTensor ℌ (HilbertTensor ℌ E)) = _
              rw [TensorProduct.tmul_add, Completion.coe_add]; rfl
            rw [hadd]
            exact S.topologicalClosure.add_mem hx hy
      have hmem : ∀ z : HilbertTensor ℌ (HilbertTensor ℌ E), z ∈ S.topologicalClosure := fun z => by
        induction z using Completion.induction_on with
        | hp => exact Submodule.isClosed_topologicalClosure S
        | ih w =>
          induction w using TensorProduct.inductionOn with
          | tmul a u => exact hcl a u
          | add x y hx hy =>
            rw [Completion.coe_add]
            exact S.topologicalClosure.add_mem hx hy
      rw [eq_top_iff]
      exact fun z _ => hmem z)
    (by
      set S : Submodule ℂ (HilbertTensor (HilbertTensor ℌ ℌ) E) :=
        Submodule.span ℂ (Set.range fun p : ℌ × ℌ × E => tmulHilbert (tmulHilbert p.1 p.2.1) p.2.2)
      have hcl : ∀ K : HilbertTensor ℌ ℌ, ∀ v : E, tmulHilbert K v ∈ S.topologicalClosure := by
        intro K v
        induction K using Completion.induction_on with
        | hp =>
          have hcont : Continuous (fun u : HilbertTensor ℌ ℌ => tmulHilbert u v) := by
            refine Metric.continuous_iff.mpr fun u ε hε => ?_
            refine ⟨ε / (‖v‖ + 1), div_pos hε (by positivity), fun u' hu' => ?_⟩
            rw [dist_eq_norm] at hu'
            rw [dist_eq_norm]
            have hsub : tmulHilbert u' v - tmulHilbert u v = tmulHilbert (u' - u) v := by
              unfold tmulHilbert
              rw [← Completion.coe_sub, TensorProduct.sub_tmul]
            rw [hsub, norm_tmulHilbert]
            calc ‖u' - u‖ * ‖v‖ ≤ ‖u' - u‖ * (‖v‖ + 1) :=
                  mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
              _ < (ε / (‖v‖ + 1)) * (‖v‖ + 1) :=
                  mul_lt_mul_of_pos_right hu' (by positivity)
              _ = ε := div_mul_cancel₀ ε (by positivity)
          exact (Submodule.isClosed_topologicalClosure S).preimage hcont
        | ih w =>
          induction w using TensorProduct.inductionOn with
          | tmul a b =>
            exact S.le_topologicalClosure (Submodule.subset_span ⟨(a, b, v), rfl⟩)
          | add x y hx hy =>
            change tmulHilbert ((x + y : ℌ ⊗[ℂ] ℌ) : HilbertTensor ℌ ℌ) v ∈ S.topologicalClosure
            rw [Completion.coe_add]
            have hadd : tmulHilbert ((x : HilbertTensor ℌ ℌ) + (y : HilbertTensor ℌ ℌ)) v =
                tmulHilbert (x : HilbertTensor ℌ ℌ) v + tmulHilbert (y : HilbertTensor ℌ ℌ) v := by
              unfold tmulHilbert
              rw [TensorProduct.add_tmul, Completion.coe_add]
            rw [hadd]
            exact S.topologicalClosure.add_mem hx hy
      have hmem : ∀ z : HilbertTensor (HilbertTensor ℌ ℌ) E, z ∈ S.topologicalClosure := fun z => by
        induction z using Completion.induction_on with
        | hp => exact Submodule.isClosed_topologicalClosure S
        | ih w =>
          induction w using TensorProduct.inductionOn with
          | tmul K v => exact hcl K v
          | add x y hx hy =>
            rw [Completion.coe_add]
            exact S.topologicalClosure.add_mem hx hy
      rw [eq_top_iff]
      exact fun z _ => hmem z)
    (fun p q => by
      simp only [inner_tmulHilbert, mul_assoc])

omit [CompleteSpace ℌ] in
@[simp]
lemma assocHilbertTensor_tmulHilbert {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (a b : ℌ) (v : E) :
    assocHilbertTensor E (tmulHilbert a (tmulHilbert b v)) =
      tmulHilbert (tmulHilbert a b) v :=
  unitaryOfInner_apply _ _ _ _ _ (a, b, v)

/-- Coordinate-free Hilbert–Schmidt operator associated with a kernel `K : HilbertTensor ℌ ℌ`
and conjugation `J`: uniquely characterized by
`⟪y, hsOp J K x⟫_ℂ = ⟪tmulHilbert y (J.toEquiv x), K⟫_ℂ`. -/
def hsOp (J : Conjugation ℌ) (K : HilbertTensor ℌ ℌ) : ℌ →L[ℂ] ℌ :=
  LinearMap.mkContinuous
    { toFun := fun x => contractLeft (J.toEquiv x) (swapTensor K)
      map_add' := fun x y => by
        rw [map_add, contractLeft_add]; rfl
      map_smul' := fun c x => by
        rw [map_smulₛₗ, contractLeft_smul, starRingEnd_self_apply]; rfl }
    ‖K‖
    (fun x => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      calc ‖contractLeft (J.toEquiv x) (swapTensor K)‖
          ≤ ‖contractLeft (E := ℌ) (J.toEquiv x)‖ * ‖swapTensor K‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖J.toEquiv x‖ * ‖K‖ := by
            rw [swapTensor.norm_map]
            exact mul_le_mul_of_nonneg_right (norm_contractLeft_le _) (norm_nonneg _)
        _ = ‖K‖ * ‖x‖ := by rw [J.norm_map, mul_comm])

lemma norm_hsOp_le (J : Conjugation ℌ) (K : HilbertTensor ℌ ℌ) :
    ‖hsOp J K‖ ≤ ‖K‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg K) _

@[simp]
lemma hsOp_tmulHilbert (J : Conjugation ℌ) (a b x : ℌ) :
    hsOp J (tmulHilbert a b) x = ⟪J.toEquiv b, x⟫_ℂ • a := by
  change contractLeft (J.toEquiv x) (swapTensor (tmulHilbert a b)) = _
  rw [swapTensor_tmulHilbert, contractLeft_tmulHilbert]
  have h : ⟪J.toEquiv x, b⟫_ℂ = ⟪J.toEquiv b, x⟫_ℂ := by
    calc ⟪J.toEquiv x, b⟫_ℂ = ⟪J.toEquiv x, J.toEquiv (J.toEquiv b)⟫_ℂ := by rw [J.apply_apply]
      _ = ⟪J.toEquiv b, x⟫_ℂ := J.inner_map_map _ _
  rw [h]

theorem inner_hsOp_right (J : Conjugation ℌ) (K : HilbertTensor ℌ ℌ) (y x : ℌ) :
    ⟪y, hsOp J K x⟫_ℂ = ⟪tmulHilbert y (J.toEquiv x), K⟫_ℂ := by
  induction K using Completion.induction_on with
  | hp =>
    have hcont1 : Continuous (fun z : HilbertTensor ℌ ℌ => ⟪y, hsOp J z x⟫_ℂ) :=
      continuous_const.inner ((contractLeft (J.toEquiv x)).continuous.comp swapTensor.continuous)
    have hcont2 : Continuous (fun z : HilbertTensor ℌ ℌ => ⟪tmulHilbert y (J.toEquiv x), z⟫_ℂ) :=
      continuous_const.inner continuous_id
    exact isClosed_eq hcont1 hcont2
  | ih w =>
    induction w using TensorProduct.inductionOn with
    | tmul a b =>
      change ⟪y, hsOp J (tmulHilbert a b) x⟫_ℂ = ⟪tmulHilbert y (J.toEquiv x), tmulHilbert a b⟫_ℂ
      rw [hsOp_tmulHilbert, inner_smul_right, inner_tmulHilbert]
      have h : ⟪J.toEquiv b, x⟫_ℂ = ⟪J.toEquiv x, b⟫_ℂ := by
        calc ⟪J.toEquiv b, x⟫_ℂ = ⟪J.toEquiv b, J.toEquiv (J.toEquiv x)⟫_ℂ := by rw [J.apply_apply]
          _ = ⟪J.toEquiv x, b⟫_ℂ := J.inner_map_map _ _
      rw [h, mul_comm]
    | add u v hu hv =>
      change ⟪y, contractLeft (J.toEquiv x) (swapTensor ((u + v : ℌ ⊗[ℂ] ℌ) : HilbertTensor ℌ ℌ))⟫_ℂ =
        ⟪tmulHilbert y (J.toEquiv x), ((u + v : ℌ ⊗[ℂ] ℌ) : HilbertTensor ℌ ℌ)⟫_ℂ
      rw [Completion.coe_add, map_add, map_add, inner_add_right, inner_add_right]
      exact congrArg₂ (· + ·) hu hv

lemma hsOp_zero (J : Conjugation ℌ) : hsOp J 0 = 0 := by
  ext x; apply ext_inner_left ℂ; intro y
  rw [inner_hsOp_right]; simp

lemma hsOp_add (J : Conjugation ℌ) (K₁ K₂ : HilbertTensor ℌ ℌ) :
    hsOp J (K₁ + K₂) = hsOp J K₁ + hsOp J K₂ := by
  ext x; apply ext_inner_left ℂ; intro y
  change ⟪y, hsOp J (K₁ + K₂) x⟫_ℂ = ⟪y, hsOp J K₁ x + hsOp J K₂ x⟫_ℂ
  rw [inner_add_right, inner_hsOp_right, inner_hsOp_right, inner_hsOp_right, inner_add_right]

lemma hsOp_smul (J : Conjugation ℌ) (c : ℂ) (K : HilbertTensor ℌ ℌ) :
    hsOp J (c • K) = c • hsOp J K := by
  ext x; apply ext_inner_left ℂ; intro y
  change ⟪y, hsOp J (c • K) x⟫_ℂ = ⟪y, c • hsOp J K x⟫_ℂ
  rw [inner_smul_right, inner_hsOp_right, inner_hsOp_right, inner_smul_right]

lemma hsOp_sub (J : Conjugation ℌ) (K₁ K₂ : HilbertTensor ℌ ℌ) :
    hsOp J (K₁ - K₂) = hsOp J K₁ - hsOp J K₂ := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ K₂, hsOp_add, hsOp_smul, neg_one_smul, ← sub_eq_add_neg]

/-- `K ↦ hsOp J K` as a continuous linear map `HilbertTensor ℌ ℌ →L[ℂ] (ℌ →L[ℂ] ℌ)`. -/
def hsOpCLM (J : Conjugation ℌ) : HilbertTensor ℌ ℌ →L[ℂ] (ℌ →L[ℂ] ℌ) :=
  LinearMap.mkContinuous
    { toFun := hsOp J
      map_add' := hsOp_add J
      map_smul' := fun c K => hsOp_smul J c K }
    1
    (fun K => by
      change ‖hsOp J K‖ ≤ 1 * ‖K‖
      rw [one_mul]
      exact norm_hsOp_le J K)

lemma hsOp_injective (J : Conjugation ℌ) : Function.Injective (hsOp J) := by
  intro K₁ K₂ h
  suffices h0 : K₁ - K₂ = 0 from sub_eq_zero.mp h0
  set Z := K₁ - K₂
  have hZ : ∀ a b : ℌ, ⟪tmulHilbert a b, Z⟫_ℂ = 0 := fun a b => by
    have h1 : ⟪tmulHilbert a (J.toEquiv (J.toEquiv b)), Z⟫_ℂ = ⟪a, hsOp J Z (J.toEquiv b)⟫_ℂ :=
      (inner_hsOp_right J Z a (J.toEquiv b)).symm
    rw [J.apply_apply, hsOp_sub, h, sub_self] at h1
    simpa using h1
  have hortho : ∀ w : HilbertTensor ℌ ℌ, ⟪w, Z⟫_ℂ = 0 := fun w => by
    induction w using Completion.induction_on with
    | hp => exact isClosed_eq (continuous_id.inner continuous_const) continuous_const
    | ih u =>
      induction u using TensorProduct.inductionOn with
      | tmul a b => exact hZ a b
      | add x y hx hy =>
        rw [Completion.coe_add, inner_add_left, hx, hy, add_zero]
  exact inner_self_eq_zero.mp (hortho Z)

lemma comp_hsOp (J : Conjugation ℌ) (A : ℌ →L[ℂ] ℌ) (K : HilbertTensor ℌ ℌ) :
    A ∘L hsOp J K = hsOp J (HilbertTensor.rTensor ℌ A K) := by
  ext x; apply ext_inner_left ℂ; intro y
  rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left A,
    inner_hsOp_right, inner_hsOp_right]
  induction K using Completion.induction_on with
  | hp =>
    exact isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner (HilbertTensor.rTensor ℌ A).continuous)
  | ih w =>
    induction w using TensorProduct.inductionOn with
    | tmul a b =>
      change ⟪tmulHilbert (A.adjoint y) (J.toEquiv x), tmulHilbert a b⟫_ℂ =
        ⟪tmulHilbert y (J.toEquiv x), HilbertTensor.rTensor ℌ A (tmulHilbert a b)⟫_ℂ
      rw [HilbertTensor.rTensor_tmulHilbert, inner_tmulHilbert, inner_tmulHilbert,
        ContinuousLinearMap.adjoint_inner_left]
    | add u v hu hv =>
      rw [Completion.coe_add, map_add, inner_add_right, inner_add_right, hu, hv]

lemma hsOp_comp (J : Conjugation ℌ) (K : HilbertTensor ℌ ℌ) (B : ℌ →L[ℂ] ℌ) :
    hsOp J K ∘L B = hsOp J (HilbertTensor.lTensor ℌ (J.conjOp B.adjoint) K) := by
  ext x; apply ext_inner_left ℂ; intro y
  rw [ContinuousLinearMap.comp_apply, inner_hsOp_right, inner_hsOp_right]
  have hJB : J.toEquiv (B x) = (J.conjOp B) (J.toEquiv x) := by
    rw [Conjugation.conjOp_apply, J.apply_apply]
  rw [hJB]
  induction K using Completion.induction_on with
  | hp =>
    exact isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner (HilbertTensor.lTensor ℌ (J.conjOp B.adjoint)).continuous)
  | ih w =>
    induction w using TensorProduct.inductionOn with
    | tmul a b =>
      change ⟪tmulHilbert y (J.conjOp B (J.toEquiv x)), tmulHilbert a b⟫_ℂ =
        ⟪tmulHilbert y (J.toEquiv x), HilbertTensor.lTensor ℌ (J.conjOp B.adjoint) (tmulHilbert a b)⟫_ℂ
      rw [HilbertTensor.lTensor_tmulHilbert, inner_tmulHilbert, inner_tmulHilbert,
        J.conjOp_adjoint, ContinuousLinearMap.adjoint_inner_right]
    | add u v hu hv =>
      change ⟪tmulHilbert y (J.conjOp B (J.toEquiv x)), ((u + v : ℌ ⊗[ℂ] ℌ) : _)⟫_ℂ =
        ⟪tmulHilbert y (J.toEquiv x), HilbertTensor.lTensor ℌ (J.conjOp B.adjoint) ((u + v : ℌ ⊗[ℂ] ℌ) : _)⟫_ℂ
      rw [Completion.coe_add, map_add, inner_add_right, inner_add_right, hu, hv]

private lemma antiLinearIsometryOfInner_norm_eq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {ι : Type*} (v : ι → E) (w : ι → F)
    (hinner : ∀ i j, ⟪w i, w j⟫_ℂ = ⟪v j, v i⟫_ℂ) (c : ι →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ w (c.mapRange (starRingEnd ℂ) (map_zero _))‖ =
      ‖Finsupp.linearCombination ℂ v c‖ := by
  suffices hsq : ‖Finsupp.linearCombination ℂ w (c.mapRange (starRingEnd ℂ) (map_zero _))‖ ^ 2 =
      ‖Finsupp.linearCombination ℂ v c‖ ^ 2 by
    nlinarith [norm_nonneg (Finsupp.linearCombination ℂ w (c.mapRange (starRingEnd ℂ) (map_zero _))),
      norm_nonneg (Finsupp.linearCombination ℂ v c)]
  have hmap : Finsupp.linearCombination ℂ w (c.mapRange (starRingEnd ℂ) (map_zero _)) =
      ∑ i ∈ c.support, (starRingEnd ℂ (c i)) • w i := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_subset Finsupp.support_mapRange fun i _ hi => ?_
    have hc0 : c i = 0 := Finsupp.notMem_support_iff.mp (by
      intro h; exact hi (by simpa [Finsupp.mem_support_iff] using h))
    simp [hc0]
  have h1 : ⟪Finsupp.linearCombination ℂ w (c.mapRange (starRingEnd ℂ) (map_zero _)),
      Finsupp.linearCombination ℂ w (c.mapRange (starRingEnd ℂ) (map_zero _))⟫_ℂ =
      (‖Finsupp.linearCombination ℂ w (c.mapRange (starRingEnd ℂ) (map_zero _))‖ : ℂ) ^ 2 :=
    inner_self_eq_norm_sq_to_K _
  have h2 : ⟪Finsupp.linearCombination ℂ v c, Finsupp.linearCombination ℂ v c⟫_ℂ =
      (‖Finsupp.linearCombination ℂ v c‖ : ℂ) ^ 2 :=
    inner_self_eq_norm_sq_to_K _
  rw [← Complex.ofReal_inj, Complex.ofReal_pow, Complex.ofReal_pow, ← h1, ← h2,
    hmap, Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right, starRingEnd_self_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hinner i j]; ring

private def antiLinearIsometryOfInnerOnSpan {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {ι : Type*} (v : ι → E) (w : ι → F)
    (hinner : ∀ i j, ⟪w i, w j⟫_ℂ = ⟪v j, v i⟫_ℂ) :
    Submodule.span ℂ (Set.range v) →ₗᵢ⋆[ℂ] F := by
  let lv := Finsupp.linearCombination ℂ v
  let lw : (ι →₀ ℂ) → F := fun c =>
    Finsupp.linearCombination ℂ w (c.mapRange (starRingEnd ℂ) (map_zero _))
  have hlw_add : ∀ c₁ c₂ : ι →₀ ℂ, lw (c₁ + c₂) = lw c₁ + lw c₂ := fun c₁ c₂ => by
    dsimp only [lw]
    rw [← map_add]
    congr 1
    ext i
    simp [map_add]
  have hlw_sub : ∀ c₁ c₂ : ι →₀ ℂ, lw (c₁ - c₂) = lw c₁ - lw c₂ := fun c₁ c₂ => by
    dsimp only [lw]
    rw [← map_sub]
    congr 1
    ext i
    simp [map_sub]
  have hlw_smul : ∀ (r : ℂ) (c : ι →₀ ℂ), lw (r • c) = (starRingEnd ℂ r) • lw c := fun r c => by
    dsimp only [lw]
    rw [← map_smul]
    congr 1
    ext i
    simp [map_mul]
  have hnorm : ∀ c : ι →₀ ℂ, ‖lw c‖ = ‖lv c‖ := antiLinearIsometryOfInner_norm_eq v w hinner
  have hker : ∀ c : ι →₀ ℂ, lv c = 0 → lw c = 0 := fun c hc => by
    rw [← norm_eq_zero, hnorm c, hc, norm_zero]
  have hmem : ∀ x : Submodule.span ℂ (Set.range v), ∃ c : ι →₀ ℂ, lv c = x := fun x =>
    (Finsupp.range_linearCombination ℂ).symm.le x.2
  let toFunS : Submodule.span ℂ (Set.range v) → F := fun x => lw (Classical.choose (hmem x))
  have htoFunS_eq : ∀ (c : ι →₀ ℂ) (x : Submodule.span ℂ (Set.range v)),
      lv c = x → toFunS x = lw c := fun c x hc => by
    have hch : lv (Classical.choose (hmem x)) = x := Classical.choose_spec (hmem x)
    have hdiff : lv (Classical.choose (hmem x) - c) = 0 := by
      rw [map_sub, hch, hc, sub_self]
    have := hker _ hdiff
    rw [hlw_sub, sub_eq_zero] at this
    exact this
  exact
    { toFun := toFunS
      map_add' := fun x y => by
        obtain ⟨cx, hcx⟩ := hmem x
        obtain ⟨cy, hcy⟩ := hmem y
        rw [htoFunS_eq (cx + cy) (x + y) (by simp [lv, hcx, hcy]),
          htoFunS_eq cx x hcx, htoFunS_eq cy y hcy, hlw_add]
      map_smul' := fun r x => by
        obtain ⟨cx, hcx⟩ := hmem x
        rw [htoFunS_eq (r • cx) (r • x) (by simp [lv, hcx]),
          htoFunS_eq cx x hcx, hlw_smul]
      norm_map' := fun x => by
        change ‖toFunS x‖ = ‖x‖
        obtain ⟨cx, hcx⟩ := hmem x
        rw [htoFunS_eq cx x hcx, hnorm cx, hcx]; rfl }

private lemma antiLinearIsometryOfInnerOnSpan_apply {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {ι : Type*} (v : ι → E) (w : ι → F)
    (hinner : ∀ i j, ⟪w i, w j⟫_ℂ = ⟪v j, v i⟫_ℂ) (i : ι) :
    antiLinearIsometryOfInnerOnSpan v w hinner ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ = w i := by
  classical
  have hnorm := antiLinearIsometryOfInner_norm_eq v w hinner
  change Finsupp.linearCombination ℂ w
      (Finsupp.mapRange (starRingEnd ℂ) (map_zero _) (Classical.choose _)) = w i
  have hex : ∃ c : ι →₀ ℂ, Finsupp.linearCombination ℂ v c = v i :=
    (Finsupp.range_linearCombination ℂ (v := v)).symm.le (Submodule.subset_span ⟨i, rfl⟩)
  set c := Classical.choose hex
  have hch : Finsupp.linearCombination ℂ v c = v i := Classical.choose_spec hex
  have hdiff : Finsupp.linearCombination ℂ v (c - Finsupp.single i (1 : ℂ)) = 0 := by
    rw [map_sub, hch, Finsupp.linearCombination_single, one_smul, sub_self]
  have hw0 : Finsupp.linearCombination ℂ w
      ((c - Finsupp.single i (1 : ℂ)).mapRange (starRingEnd ℂ) (map_zero _)) = 0 := by
    rw [← norm_eq_zero, hnorm, hdiff, norm_zero]
  have hmap_sub : (c - Finsupp.single i (1 : ℂ)).mapRange (starRingEnd ℂ) (map_zero _) =
      c.mapRange (starRingEnd ℂ) (map_zero _) - Finsupp.single i (1 : ℂ) := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  rw [hmap_sub, map_sub, Finsupp.linearCombination_single, one_smul, sub_eq_zero] at hw0
  exact hw0

/-- Construct a conjugate-linear isometry `E →ₗᵢ⋆[ℂ] F` from a total family `v : ι → E` and
targets `w : ι → F` satisfying `⟪w i, w j⟫_ℂ = ⟪v j, v i⟫_ℂ`. -/
def antiLinearIsometryOfInner {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {ι : Type*} (v : ι → E) (w : ι → F)
    (hv : (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤)
    (hinner : ∀ i j, ⟪w i, w j⟫_ℂ = ⟪v j, v i⟫_ℂ) :
    E →ₗᵢ⋆[ℂ] F := by
  let S : Submodule ℂ E := Submodule.span ℂ (Set.range v)
  let T0 : S →ₗᵢ⋆[ℂ] F := antiLinearIsometryOfInnerOnSpan v w hinner
  have hdense : DenseRange (S.subtypeL) := by
    change Dense (Set.range ((↑) : S → E))
    rw [Subtype.range_coe, dense_iff_closure_eq]
    have : (S.topologicalClosure : Set E) = Set.univ := by rw [hv]; rfl
    exact this
  have hind : IsUniformInducing (S.subtypeL) :=
    isUniformEmbedding_subtype_val.isUniformInducing
  let T : E →SL[starRingEnd ℂ] F := T0.toContinuousLinearMap.extend S.subtypeL
  refine
    { toLinearMap := T.toLinearMap
      norm_map' := fun x => ?_ }
  change ‖T x‖ = ‖x‖
  have hcl : IsClosed {y : E | ‖T y‖ = ‖y‖} :=
    isClosed_eq (continuous_norm.comp T.continuous) continuous_norm
  have hsub : (S : Set E) ⊆ {y : E | ‖T y‖ = ‖y‖} := by
    intro y hy
    change ‖T (S.subtypeL ⟨y, hy⟩)‖ = ‖y‖
    rw [ContinuousLinearMap.extend_eq _ hdense hind]
    exact T0.norm_map ⟨y, hy⟩
  have hmem : x ∈ closure (S : Set E) := by
    have : closure (S : Set E) = Set.univ := by
      have h1 : (S.topologicalClosure : Set E) = Set.univ := by rw [hv]; rfl
      exact h1
    rw [this]
    trivial
  exact hcl.closure_subset_iff.mpr hsub hmem

@[simp]
lemma antiLinearIsometryOfInner_apply {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {ι : Type*} (v : ι → E) (w : ι → F)
    (hv : (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤)
    (hinner : ∀ i j, ⟪w i, w j⟫_ℂ = ⟪v j, v i⟫_ℂ) (i : ι) :
    antiLinearIsometryOfInner v w hv hinner (v i) = w i := by
  let S : Submodule ℂ E := Submodule.span ℂ (Set.range v)
  have hdense : DenseRange (S.subtypeL) := by
    change Dense (Set.range ((↑) : S → E))
    rw [Subtype.range_coe, dense_iff_closure_eq]
    have : (S.topologicalClosure : Set E) = Set.univ := by rw [hv]; rfl
    exact this
  have hind : IsUniformInducing (S.subtypeL) :=
    isUniformEmbedding_subtype_val.isUniformInducing
  have hvi : v i ∈ S := Submodule.subset_span ⟨i, rfl⟩
  change ((antiLinearIsometryOfInnerOnSpan v w hinner).toContinuousLinearMap.extend S.subtypeL)
      (S.subtypeL ⟨v i, hvi⟩) = w i
  rw [ContinuousLinearMap.extend_eq _ hdense hind]
  exact antiLinearIsometryOfInnerOnSpan_apply v w hinner i

/-- Construct a conjugate-linear unitary equivalence `E ≃ₗᵢ⋆[ℂ] F` from total families `v, w`
satisfying `⟪w i, w j⟫_ℂ = ⟪v j, v i⟫_ℂ`. -/
def antiunitaryOfInner {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {ι : Type*} (v : ι → E) (w : ι → F)
    (hv : (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤)
    (hw : (Submodule.span ℂ (Set.range w)).topologicalClosure = ⊤)
    (hinner : ∀ i j, ⟪w i, w j⟫_ℂ = ⟪v j, v i⟫_ℂ) :
    E ≃ₗᵢ⋆[ℂ] F := by
  let fwd : E →ₗᵢ⋆[ℂ] F := antiLinearIsometryOfInner v w hv hinner
  let bwd : F →ₗᵢ⋆[ℂ] E := antiLinearIsometryOfInner w v hw (fun i j => (hinner j i).symm)
  have hleft : ∀ x : E, bwd (fwd x) = x := by
    intro x
    have hcl : IsClosed {y : E | bwd (fwd y) = y} :=
      isClosed_eq (bwd.continuous.comp fwd.continuous) continuous_id
    have hsub : (Submodule.span ℂ (Set.range v) : Set E) ⊆ {y : E | bwd (fwd y) = y} := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem u hu =>
        rcases hu with ⟨i, rfl⟩
        change bwd (fwd (v i)) = v i
        rw [antiLinearIsometryOfInner_apply, antiLinearIsometryOfInner_apply]
      | zero => simp
      | add a b _ _ ha hb =>
        change bwd (fwd (a + b)) = a + b
        rw [map_add, map_add, ha, hb]
      | smul c a _ ha =>
        change bwd (fwd (c • a)) = c • a
        rw [map_smulₛₗ, map_smulₛₗ, starRingEnd_self_apply, ha]
    have hmem : x ∈ closure (Submodule.span ℂ (Set.range v) : Set E) := by
      have : closure (Submodule.span ℂ (Set.range v) : Set E) = Set.univ := by
        have h1 : ((Submodule.span ℂ (Set.range v)).topologicalClosure : Set E) = Set.univ := by
          rw [hv]; rfl
        exact h1
      rw [this]; trivial
    exact hcl.closure_subset_iff.mpr hsub hmem
  have hright : ∀ y : F, fwd (bwd y) = y := by
    intro y
    have hcl : IsClosed {z : F | fwd (bwd z) = z} :=
      isClosed_eq (fwd.continuous.comp bwd.continuous) continuous_id
    have hsub : (Submodule.span ℂ (Set.range w) : Set F) ⊆ {z : F | fwd (bwd z) = z} := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem u hu =>
        rcases hu with ⟨i, rfl⟩
        change fwd (bwd (w i)) = w i
        rw [antiLinearIsometryOfInner_apply, antiLinearIsometryOfInner_apply]
      | zero => simp
      | add a b _ _ ha hb =>
        change fwd (bwd (a + b)) = a + b
        rw [map_add, map_add, ha, hb]
      | smul c a _ ha =>
        change fwd (bwd (c • a)) = c • a
        rw [map_smulₛₗ, map_smulₛₗ, starRingEnd_self_apply, ha]
    have hmem : y ∈ closure (Submodule.span ℂ (Set.range w) : Set F) := by
      have : closure (Submodule.span ℂ (Set.range w) : Set F) = Set.univ := by
        have h1 : ((Submodule.span ℂ (Set.range w)).topologicalClosure : Set F) = Set.univ := by
          rw [hw]; rfl
        exact h1
      rw [this]; trivial
    exact hcl.closure_subset_iff.mpr hsub hmem
  exact
    { toLinearMap := fwd.toLinearMap
      invFun := bwd
      left_inv := hleft
      right_inv := hright
      norm_map' := fwd.norm_map }

lemma antiunitaryOfInner_apply {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {ι : Type*} (v : ι → E) (w : ι → F)
    (hv : (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤)
    (hw : (Submodule.span ℂ (Set.range w)).topologicalClosure = ⊤)
    (hinner : ∀ i j, ⟪w i, w j⟫_ℂ = ⟪v j, v i⟫_ℂ) (i : ι) :
    antiunitaryOfInner v w hv hw hinner (v i) = w i :=
  antiLinearIsometryOfInner_apply v w hv hinner i

/-- Antiunitary conjugation `J ⊗̂ J` on `HilbertTensor ℌ ℌ`. -/
def conjTensor (J : Conjugation ℌ) : Conjugation (HilbertTensor ℌ ℌ) :=
  let e : HilbertTensor ℌ ℌ ≃ₗᵢ⋆[ℂ] HilbertTensor ℌ ℌ :=
    antiunitaryOfInner
      (fun p : ℌ × ℌ => tmulHilbert p.1 p.2)
      (fun p : ℌ × ℌ => tmulHilbert (J.toEquiv p.1) (J.toEquiv p.2))
      dense_span_tmulHilbert_pair
      (by
        have hrange : Set.range (fun p : ℌ × ℌ => tmulHilbert (J.toEquiv p.1) (J.toEquiv p.2)) =
            Set.range (fun p : ℌ × ℌ => tmulHilbert p.1 p.2) := by
          ext z; constructor
          · rintro ⟨⟨a, b⟩, rfl⟩; exact ⟨(J.toEquiv a, J.toEquiv b), rfl⟩
          · rintro ⟨⟨a, b⟩, rfl⟩; exact ⟨(J.toEquiv a, J.toEquiv b), by simp⟩
        rw [hrange]
        exact dense_span_tmulHilbert_pair)
      (fun p q => by
        simp only [inner_tmulHilbert, J.inner_map_map])
  { toEquiv := e
    involutive := fun K => by
      induction K using Completion.induction_on with
      | hp => exact isClosed_eq (e.continuous.comp e.continuous) continuous_id
      | ih w =>
        induction w using TensorProduct.inductionOn with
        | tmul a b =>
          have h1 : e (tmulHilbert a b) = tmulHilbert (J.toEquiv a) (J.toEquiv b) :=
            antiunitaryOfInner_apply _ _ _ _ _ (a, b)
          have h2 : e (tmulHilbert (J.toEquiv a) (J.toEquiv b)) =
              tmulHilbert (J.toEquiv (J.toEquiv a)) (J.toEquiv (J.toEquiv b)) :=
            antiunitaryOfInner_apply _ _ _ _ _ (J.toEquiv a, J.toEquiv b)
          change e (e (tmulHilbert a b)) = tmulHilbert a b
          rw [h1, h2, J.apply_apply, J.apply_apply]
        | add x y hx hy =>
          change e (e ((x + y : ℌ ⊗[ℂ] ℌ) : HilbertTensor ℌ ℌ)) =
            ((x + y : ℌ ⊗[ℂ] ℌ) : HilbertTensor ℌ ℌ)
          rw [Completion.coe_add, map_add, map_add, hx, hy] }

omit [CompleteSpace ℌ] in
@[simp]
lemma conjTensor_tmulHilbert (J : Conjugation ℌ) (a b : ℌ) :
    (conjTensor J).toEquiv (tmulHilbert a b) = tmulHilbert (J.toEquiv a) (J.toEquiv b) :=
  antiunitaryOfInner_apply _ _ _ _ _ (a, b)

lemma conjOp_hsOp (J : Conjugation ℌ) (K : HilbertTensor ℌ ℌ) :
    J.conjOp (hsOp J K) = hsOp J ((conjTensor J).toEquiv K) := by
  ext x; apply ext_inner_left ℂ; intro y
  rw [Conjugation.conjOp_apply, inner_hsOp_right]
  calc ⟪y, J.toEquiv (hsOp J K (J.toEquiv x))⟫_ℂ
      = ⟪J.toEquiv (J.toEquiv y), J.toEquiv (hsOp J K (J.toEquiv x))⟫_ℂ := by rw [J.apply_apply]
    _ = ⟪hsOp J K (J.toEquiv x), J.toEquiv y⟫_ℂ := J.inner_map_map _ _
    _ = starRingEnd ℂ (⟪J.toEquiv y, hsOp J K (J.toEquiv x)⟫_ℂ) := (inner_conj_symm _ _).symm
    _ = starRingEnd ℂ (⟪tmulHilbert (J.toEquiv y) (J.toEquiv (J.toEquiv x)), K⟫_ℂ) := by
        rw [inner_hsOp_right]
    _ = ⟪K, tmulHilbert (J.toEquiv y) x⟫_ℂ := by rw [J.apply_apply, inner_conj_symm]
    _ = ⟪(conjTensor J).toEquiv (tmulHilbert (J.toEquiv y) x), (conjTensor J).toEquiv K⟫_ℂ :=
        ((conjTensor J).inner_map_map _ _).symm
    _ = ⟪tmulHilbert y (J.toEquiv x), (conjTensor J).toEquiv K⟫_ℂ := by
        rw [conjTensor_tmulHilbert, J.apply_apply]

lemma hsOp_adjoint (J : Conjugation ℌ) (K : HilbertTensor ℌ ℌ) :
    (hsOp J K).adjoint = hsOp J (swapTensor ((conjTensor J).toEquiv K)) := by
  ext x; apply ext_inner_left ℂ; intro y
  rw [ContinuousLinearMap.adjoint_inner_right, inner_hsOp_right, ← inner_conj_symm,
    inner_hsOp_right, inner_conj_symm]
  have h1 : ⟪K, tmulHilbert x (J.toEquiv y)⟫_ℂ =
      ⟪(conjTensor J).toEquiv (tmulHilbert x (J.toEquiv y)), (conjTensor J).toEquiv K⟫_ℂ :=
    ((conjTensor J).inner_map_map _ _).symm
  rw [h1, conjTensor_tmulHilbert, J.apply_apply]
  calc ⟪tmulHilbert (J.toEquiv x) y, (conjTensor J).toEquiv K⟫_ℂ
      = ⟪swapTensor (tmulHilbert (J.toEquiv x) y), swapTensor ((conjTensor J).toEquiv K)⟫_ℂ :=
        (swapTensor.inner_map_map _ _).symm
    _ = ⟪tmulHilbert y (J.toEquiv x), swapTensor ((conjTensor J).toEquiv K)⟫_ℂ := by
        rw [swapTensor_tmulHilbert]

lemma hsOp_commutes_iff (J : Conjugation ℌ) (K : HilbertTensor ℌ ℌ) :
    J.Commutes (hsOp J K) ↔ (conjTensor J).IsReal K := by
  rw [Conjugation.commutes_iff_conjOp_eq, conjOp_hsOp]
  exact (hsOp_injective J).eq_iff

lemma hsOp_isSelfAdjoint_and_commutes_iff (J : Conjugation ℌ) (K : HilbertTensor ℌ ℌ) :
    (IsSelfAdjoint (hsOp J K) ∧ J.Commutes (hsOp J K)) ↔
      (swapTensor K = K ∧ (conjTensor J).IsReal K) := by
  constructor
  · rintro ⟨hsa, hJ⟩
    have hreal : (conjTensor J).IsReal K := (hsOp_commutes_iff J K).mp hJ
    refine ⟨?_, hreal⟩
    have hadj : (hsOp J K).adjoint = hsOp J K := hsa
    rw [hsOp_adjoint, hreal] at hadj
    exact hsOp_injective J hadj
  · rintro ⟨hswap, hreal⟩
    refine ⟨?_, (hsOp_commutes_iff J K).mpr hreal⟩
    change (hsOp J K).adjoint = hsOp J K
    rw [hsOp_adjoint, hreal, hswap]

lemma hsOp_rankOne (J : Conjugation ℌ) (a b : ℌ) :
    hsOp J (tmulHilbert a (J.toEquiv b)) = (innerSL ℂ b).smulRight a := by
  ext x
  rw [hsOp_tmulHilbert, J.apply_apply]
  simp

/-- Second-quantized antiunitary conjugation `Γ_J : FockSpace ℌ ≃ₗᵢ⋆[ℂ] FockSpace ℌ`
mapping `expVec f ↦ expVec (J f)`. -/
def secondQuantConj (J : Conjugation ℌ) : Conjugation (FockSpace ℌ) :=
  let e : FockSpace ℌ ≃ₗᵢ⋆[ℂ] FockSpace ℌ :=
    antiunitaryOfInner
      (fun f : ℌ => expVec f)
      (fun f : ℌ => expVec (J.toEquiv f))
      (dense_span_expVec ℌ)
      (by
        have hrange : Set.range (fun f : ℌ => expVec (J.toEquiv f)) = Set.range (expVec (ℌ := ℌ)) := by
          ext ψ; constructor
          · rintro ⟨f, rfl⟩; exact ⟨J.toEquiv f, rfl⟩
          · rintro ⟨f, rfl⟩; exact ⟨J.toEquiv f, by simp⟩
        rw [hrange]; exact dense_span_expVec ℌ)
      (fun f g => by rw [inner_expVec, inner_expVec, J.inner_map_map])
  { toEquiv := e
    involutive := fun ψ => by
      have hcl : IsClosed {φ : FockSpace ℌ | e (e φ) = φ} :=
        isClosed_eq (e.continuous.comp e.continuous) continuous_id
      have hsub : (Submodule.span ℂ (Set.range (expVec (ℌ := ℌ))) : Set (FockSpace ℌ)) ⊆
          {φ : FockSpace ℌ | e (e φ) = φ} := by
        intro φ hφ
        induction hφ using Submodule.span_induction with
        | mem u hu =>
          rcases hu with ⟨f, rfl⟩
          change e (e (expVec f)) = expVec f
          have h1 : e (expVec f) = expVec (J.toEquiv f) :=
            antiunitaryOfInner_apply _ _ _ _ _ f
          have h2 : e (expVec (J.toEquiv f)) = expVec (J.toEquiv (J.toEquiv f)) :=
            antiunitaryOfInner_apply _ _ _ _ _ (J.toEquiv f)
          rw [h1, h2, J.apply_apply]
        | zero => simp
        | add a b _ _ ha hb =>
          change e (e (a + b)) = a + b
          rw [map_add, map_add, ha, hb]
        | smul c a _ ha =>
          change e (e (c • a)) = c • a
          rw [map_smulₛₗ, map_smulₛₗ, starRingEnd_self_apply, ha]
      have hmem : ψ ∈ closure (Submodule.span ℂ (Set.range (expVec (ℌ := ℌ))) : Set (FockSpace ℌ)) := by
        have htop : ((Submodule.span ℂ (Set.range (expVec (ℌ := ℌ)))).topologicalClosure :
            Set (FockSpace ℌ)) = Set.univ := by rw [dense_span_expVec ℌ]; rfl
        have : closure (Submodule.span ℂ (Set.range (expVec (ℌ := ℌ))) : Set (FockSpace ℌ)) =
            Set.univ := htop
        rw [this]; trivial
      exact hcl.closure_subset_iff.mpr hsub hmem }

omit [CompleteSpace ℌ] in
@[simp]
lemma secondQuantConj_expVec (J : Conjugation ℌ) (f : ℌ) :
    (secondQuantConj J).toEquiv (expVec f) = expVec (J.toEquiv f) :=
  antiunitaryOfInner_apply _ _ _ _ _ f

end HilbertSchmidtTensor

/-! ### Section 3: Un-Symmetrized Pair Creation and Annihilation (`pairCreate`, `pairAnnihilate`) -/

section PairOperators

variable {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]

/-- Two-particle head-splitting linear isometry
`SymHilbert (n + 2) ℌ →ₗᵢ[ℂ] HilbertTensor (HilbertTensor ℌ ℌ) (SymHilbert n ℌ)`. -/
def splitHead2 (n : ℕ) (ℌ : Type u) [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] :
    SymHilbert (n + 2) ℌ →ₗᵢ[ℂ] HilbertTensor (HilbertTensor ℌ ℌ) (SymHilbert n ℌ) :=
  (assocHilbertTensor (SymHilbert n ℌ)).toLinearIsometry.comp
    ((HilbertTensor.mapIsometry LinearIsometry.id (SymHilbert.splitHead n ℌ)).comp
      (SymHilbert.splitHead (n + 1) ℌ))

@[simp]
lemma splitHead2_symPow (n : ℕ) (g : ℌ) :
    splitHead2 n ℌ (SymHilbert.symPow (n + 2) g) =
      tmulHilbert (tmulHilbert g g) (SymHilbert.symPow n g) := by
  change assocHilbertTensor (SymHilbert n ℌ)
      (HilbertTensor.mapIsometry LinearIsometry.id (SymHilbert.splitHead n ℌ)
        (SymHilbert.splitHead (n + 1) ℌ (SymHilbert.symPow (n + 2) g))) = _
  rw [SymHilbert.splitHead_symPow, HilbertTensor.mapIsometry_tmulHilbert,
    LinearIsometry.id_apply, SymHilbert.splitHead_symPow, assocHilbertTensor_tmulHilbert]

/-- Sector pair-annihilation operator `pairAnnihilateSector n K : SymHilbert (n + 2) ℌ →L[ℂ] SymHilbert n ℌ`
for an arbitrary (un-symmetrized) Hilbert–Schmidt kernel `K : HilbertTensor ℌ ℌ`.
On elementary tensors `K = a ⊗̂ b`, `pairAnnihilateSector n (a ⊗̂ b) = a_n(b) ∘ a_{n+1}(a)`. -/
def pairAnnihilateSector (n : ℕ) (K : HilbertTensor ℌ ℌ) :
    SymHilbert (n + 2) ℌ →L[ℂ] SymHilbert n ℌ :=
  (Real.sqrt ((n + 1 : ℝ) * (n + 2 : ℝ)) : ℂ) •
    ((contractLeft (E := SymHilbert n ℌ) K).comp (splitHead2 n ℌ).toContinuousLinearMap)

/-- Sector pair-creation operator `pairCreateSector n K : SymHilbert n ℌ →L[ℂ] SymHilbert (n + 2) ℌ`,
defined as the adjoint of `pairAnnihilateSector n K` (hence `ℂ`-linear in `K` and un-symmetrized).
On elementary tensors `K = a ⊗̂ b`, `pairCreateSector n (a ⊗̂ b) = a*_{n+1}(a) ∘ a*_n(b)`. -/
def pairCreateSector (n : ℕ) (K : HilbertTensor ℌ ℌ) :
    SymHilbert n ℌ →L[ℂ] SymHilbert (n + 2) ℌ :=
  (pairAnnihilateSector n K).adjoint

lemma norm_pairAnnihilateSector_le (n : ℕ) (K : HilbertTensor ℌ ℌ) :
    ‖pairAnnihilateSector n K‖ ≤ Real.sqrt ((n + 1 : ℝ) * (n + 2 : ℝ)) * ‖K‖ := by
  unfold pairAnnihilateSector
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  calc ‖(contractLeft (E := SymHilbert n ℌ) K).comp (splitHead2 n ℌ).toContinuousLinearMap‖
      ≤ ‖contractLeft (E := SymHilbert n ℌ) K‖ * ‖(splitHead2 n ℌ).toContinuousLinearMap‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖K‖ * 1 := by
        gcongr
        · exact norm_contractLeft_le K
        · exact (splitHead2 n ℌ).norm_toContinuousLinearMap_le
    _ = ‖K‖ := mul_one _

lemma norm_pairCreateSector_le (n : ℕ) (K : HilbertTensor ℌ ℌ) :
    ‖pairCreateSector n K‖ ≤ Real.sqrt ((n + 1 : ℝ) * (n + 2 : ℝ)) * ‖K‖ := by
  rw [pairCreateSector, LinearIsometryEquiv.norm_map]
  exact norm_pairAnnihilateSector_le n K

lemma inner_pairCreateSector_right (n : ℕ) (K : HilbertTensor ℌ ℌ)
    (v : SymHilbert (n + 2) ℌ) (u : SymHilbert n ℌ) :
    ⟪v, pairCreateSector n K u⟫_ℂ = ⟪pairAnnihilateSector n K v, u⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right (pairAnnihilateSector n K) v u

lemma inner_pairCreateSector_left (n : ℕ) (K : HilbertTensor ℌ ℌ)
    (u : SymHilbert n ℌ) (v : SymHilbert (n + 2) ℌ) :
    ⟪pairCreateSector n K u, v⟫_ℂ = ⟪u, pairAnnihilateSector n K v⟫_ℂ := by
  rw [← inner_conj_symm, inner_pairCreateSector_right, inner_conj_symm]

@[simp]
lemma pairAnnihilateSector_symPow (n : ℕ) (K : HilbertTensor ℌ ℌ) (g : ℌ) :
    pairAnnihilateSector n K (SymHilbert.symPow (n + 2) g) =
      ((Real.sqrt ((n + 1 : ℝ) * (n + 2 : ℝ)) : ℂ) * ⟪K, tmulHilbert g g⟫_ℂ) •
        SymHilbert.symPow n g := by
  change (Real.sqrt ((n + 1 : ℝ) * (n + 2 : ℝ)) : ℂ) •
      contractLeft (E := SymHilbert n ℌ) K (splitHead2 n ℌ (SymHilbert.symPow (n + 2) g)) = _
  rw [splitHead2_symPow, contractLeft_tmulHilbert, smul_smul]

lemma pairAnnihilateSector_tmulHilbert (n : ℕ) (a b : ℌ) :
    pairAnnihilateSector n (tmulHilbert a b) =
      (annihilateSector n b).comp (annihilateSector (n + 1) a) := by
  refine ext_symPow fun g => ?_
  rw [pairAnnihilateSector_symPow, ContinuousLinearMap.comp_apply, annihilateSector_symPow,
    map_smul, annihilateSector_symPow, inner_tmulHilbert, smul_smul]
  congr 1
  have h1 : (Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2)) : ℂ) =
      (Real.sqrt ((n : ℝ) + 1) : ℂ) * (Real.sqrt (((n + 1 : ℕ) : ℝ) + 1) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
    congr 2; push_cast; ring
  rw [h1]
  ring

lemma pairCreateSector_tmulHilbert (n : ℕ) (a b : ℌ) :
    pairCreateSector n (tmulHilbert a b) =
      (createSector (n + 1) a).comp (createSector n b) := by
  rw [pairCreateSector, pairAnnihilateSector_tmulHilbert, ContinuousLinearMap.adjoint_comp,
    annihilateSector_adjoint, annihilateSector_adjoint]

lemma pairAnnihilateSector_swapTensor (n : ℕ) (K : HilbertTensor ℌ ℌ) :
    pairAnnihilateSector n (swapTensor K) = pairAnnihilateSector n K := by
  refine ext_symPow fun g => ?_
  rw [pairAnnihilateSector_symPow, pairAnnihilateSector_symPow]
  have h : ⟪swapTensor K, tmulHilbert g g⟫_ℂ = ⟪K, tmulHilbert g g⟫_ℂ := by
    calc ⟪swapTensor K, tmulHilbert g g⟫_ℂ
        = ⟪swapTensor K, swapTensor (tmulHilbert g g)⟫_ℂ := by rw [swapTensor_tmulHilbert]
      _ = ⟪K, tmulHilbert g g⟫_ℂ := swapTensor.inner_map_map _ _
  rw [h]

lemma pairCreateSector_swapTensor (n : ℕ) (K : HilbertTensor ℌ ℌ) :
    pairCreateSector n (swapTensor K) = pairCreateSector n K := by
  rw [pairCreateSector, pairCreateSector, pairAnnihilateSector_swapTensor]

lemma pairAnnihilateSector_zero (n : ℕ) :
    pairAnnihilateSector n (0 : HilbertTensor ℌ ℌ) = 0 := by
  refine ext_symPow fun g => by simp

lemma pairAnnihilateSector_add (n : ℕ) (K₁ K₂ : HilbertTensor ℌ ℌ) :
    pairAnnihilateSector n (K₁ + K₂) = pairAnnihilateSector n K₁ + pairAnnihilateSector n K₂ := by
  refine ext_symPow fun g => by
    change pairAnnihilateSector n (K₁ + K₂) (SymHilbert.symPow (n + 2) g) =
      pairAnnihilateSector n K₁ (SymHilbert.symPow (n + 2) g) +
        pairAnnihilateSector n K₂ (SymHilbert.symPow (n + 2) g)
    simp only [pairAnnihilateSector_symPow, inner_add_left, mul_add, add_smul]

lemma pairAnnihilateSector_smul (n : ℕ) (c : ℂ) (K : HilbertTensor ℌ ℌ) :
    pairAnnihilateSector n (c • K) = (starRingEnd ℂ c) • pairAnnihilateSector n K := by
  refine ext_symPow fun g => by
    change pairAnnihilateSector n (c • K) (SymHilbert.symPow (n + 2) g) =
      (starRingEnd ℂ c) • pairAnnihilateSector n K (SymHilbert.symPow (n + 2) g)
    simp only [pairAnnihilateSector_symPow, inner_smul_left, smul_smul]
    congr 1; ring

lemma pairCreateSector_zero (n : ℕ) :
    pairCreateSector n (0 : HilbertTensor ℌ ℌ) = 0 := by
  rw [pairCreateSector, pairAnnihilateSector_zero, map_zero]

lemma pairCreateSector_add (n : ℕ) (K₁ K₂ : HilbertTensor ℌ ℌ) :
    pairCreateSector n (K₁ + K₂) = pairCreateSector n K₁ + pairCreateSector n K₂ := by
  rw [pairCreateSector, pairAnnihilateSector_add, map_add]; rfl

lemma pairCreateSector_smul (n : ℕ) (c : ℂ) (K : HilbertTensor ℌ ℌ) :
    pairCreateSector n (c • K) = c • pairCreateSector n K := by
  rw [pairCreateSector, pairAnnihilateSector_smul, map_smulₛₗ, starRingEnd_self_apply]; rfl

/-- Raw sector sequence of `pairCreate K ψ`. -/
def pairCreateSeq (K : HilbertTensor ℌ ℌ) (ψ : FockSpace ℌ) : (n : ℕ) → SymHilbert n ℌ
  | 0 => 0
  | 1 => 0
  | k + 2 => pairCreateSector k K (ψ k)

private lemma pairCreateSeq_mem_l2 (K : HilbertTensor ℌ ℌ) {ψ : FockSpace ℌ}
    (hψ : ψ ∈ (numberOp ℌ).toPMap.domain) :
    Memℓp (pairCreateSeq K ψ) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [numberOp_mem_domain_iff] at hψ
  have hψ0 : Summable fun n : ℕ => ‖ψ n‖ ^ 2 := by
    have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp ψ.2
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h
  rw [← summable_nat_add_iff (f := fun n : ℕ => ‖pairCreateSeq K ψ n‖ ^ 2) 2]
  have hdom : Summable fun k : ℕ => 6 * ‖K‖ ^ 2 * ((k : ℝ) ^ 2 * ‖ψ k‖ ^ 2 + ‖ψ k‖ ^ 2) :=
    (hψ.add hψ0).mul_left (6 * ‖K‖ ^ 2)
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_) hdom
  change ‖pairCreateSector k K (ψ k)‖ ^ 2 ≤ _
  have hle : ‖pairCreateSector k K (ψ k)‖ ≤
      Real.sqrt (((k : ℝ) + 1) * ((k : ℝ) + 2)) * ‖K‖ * ‖ψ k‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_pairCreateSector_le k K) (norm_nonneg _))
  calc ‖pairCreateSector k K (ψ k)‖ ^ 2
      ≤ (Real.sqrt (((k : ℝ) + 1) * ((k : ℝ) + 2)) * ‖K‖ * ‖ψ k‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = (((k : ℝ) + 1) * ((k : ℝ) + 2)) * ‖K‖ ^ 2 * ‖ψ k‖ ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    _ ≤ (6 * ((k : ℝ) ^ 2 + 1)) * ‖K‖ ^ 2 * ‖ψ k‖ ^ 2 := by
        have hk : ((k : ℝ) + 1) * ((k : ℝ) + 2) ≤ 6 * ((k : ℝ) ^ 2 + 1) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) k, sq_nonneg ((k : ℝ) - 1)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hk (sq_nonneg ‖K‖)) (sq_nonneg _)
    _ = 6 * ‖K‖ ^ 2 * ((k : ℝ) ^ 2 * ‖ψ k‖ ^ 2 + ‖ψ k‖ ^ 2) := by ring

private lemma pairAnnihilateSeq_mem_l2 (K : HilbertTensor ℌ ℌ) {ψ : FockSpace ℌ}
    (hψ : ψ ∈ (numberOp ℌ).toPMap.domain) :
    Memℓp (fun n : ℕ => pairAnnihilateSector n K (ψ (n + 2))) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [numberOp_mem_domain_iff] at hψ
  have hshift : Summable fun n : ℕ => (((n + 2 : ℕ) : ℝ) ^ 2) * ‖ψ (n + 2)‖ ^ 2 :=
    (summable_nat_add_iff (f := fun m : ℕ => ((m : ℝ) ^ 2) * ‖ψ m‖ ^ 2) 2).mpr hψ
  have hdom : Summable fun n : ℕ => ‖K‖ ^ 2 * ((((n + 2 : ℕ) : ℝ) ^ 2) * ‖ψ (n + 2)‖ ^ 2) :=
    hshift.mul_left (‖K‖ ^ 2)
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) hdom
  have hle : ‖pairAnnihilateSector n K (ψ (n + 2))‖ ≤
      Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2)) * ‖K‖ * ‖ψ (n + 2)‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_pairAnnihilateSector_le n K) (norm_nonneg _))
  calc ‖pairAnnihilateSector n K (ψ (n + 2))‖ ^ 2
      ≤ (Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2)) * ‖K‖ * ‖ψ (n + 2)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = (((n : ℝ) + 1) * ((n : ℝ) + 2)) * ‖K‖ ^ 2 * ‖ψ (n + 2)‖ ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    _ ≤ (((n + 2 : ℕ) : ℝ) ^ 2) * ‖K‖ ^ 2 * ‖ψ (n + 2)‖ ^ 2 := by
        gcongr
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
    _ = ‖K‖ ^ 2 * ((((n + 2 : ℕ) : ℝ) ^ 2) * ‖ψ (n + 2)‖ ^ 2) := by ring

/-- Un-symmetrized pair creation operator `a*⊗a*(K)` on `D(N) ⊂ FockSpace ℌ`
for an arbitrary Hilbert–Schmidt kernel `K : HilbertTensor ℌ ℌ`. -/
def pairCreate (K : HilbertTensor ℌ ℌ) : FockSpace ℌ →ₗ.[ℂ] FockSpace ℌ where
  domain := (numberOp ℌ).toPMap.domain
  toFun :=
    { toFun := fun ψ => ⟨pairCreateSeq K ψ.1, pairCreateSeq_mem_l2 K ψ.2⟩
      map_add' := fun ψ₁ ψ₂ => by
        refine lp.ext (funext fun n => ?_)
        cases n with
        | zero => change (0 : SymHilbert 0 ℌ) = 0 + 0; rw [add_zero]
        | succ m =>
          cases m with
          | zero => change (0 : SymHilbert 1 ℌ) = 0 + 0; rw [add_zero]
          | succ k =>
            change pairCreateSector k K (ψ₁.1 k + ψ₂.1 k) =
              pairCreateSector k K (ψ₁.1 k) + pairCreateSector k K (ψ₂.1 k)
            exact map_add _ _ _
      map_smul' := fun c ψ => by
        refine lp.ext (funext fun n => ?_)
        cases n with
        | zero => change (0 : SymHilbert 0 ℌ) = c • 0; rw [smul_zero]
        | succ m =>
          cases m with
          | zero => change (0 : SymHilbert 1 ℌ) = c • 0; rw [smul_zero]
          | succ k =>
            change pairCreateSector k K (c • ψ.1 k) = c • pairCreateSector k K (ψ.1 k)
            exact map_smul _ _ _ }

/-- Un-symmetrized pair annihilation operator `a⊗a(K)` on `D(N) ⊂ FockSpace ℌ`
for an arbitrary Hilbert–Schmidt kernel `K : HilbertTensor ℌ ℌ`. -/
def pairAnnihilate (K : HilbertTensor ℌ ℌ) : FockSpace ℌ →ₗ.[ℂ] FockSpace ℌ where
  domain := (numberOp ℌ).toPMap.domain
  toFun :=
    { toFun := fun ψ => ⟨_, pairAnnihilateSeq_mem_l2 K ψ.2⟩
      map_add' := fun ψ₁ ψ₂ => by
        refine lp.ext (funext fun n => ?_)
        change pairAnnihilateSector n K (ψ₁.1 (n + 2) + ψ₂.1 (n + 2)) =
          pairAnnihilateSector n K (ψ₁.1 (n + 2)) + pairAnnihilateSector n K (ψ₂.1 (n + 2))
        exact map_add _ _ _
      map_smul' := fun c ψ => by
        refine lp.ext (funext fun n => ?_)
        change pairAnnihilateSector n K (c • ψ.1 (n + 2)) =
          c • pairAnnihilateSector n K (ψ.1 (n + 2))
        exact map_smul _ _ _ }

lemma pairCreate_apply_zero (K : HilbertTensor ℌ ℌ) (ψ : (numberOp ℌ).toPMap.domain) :
    (pairCreate K ψ) 0 = 0 := rfl

lemma pairCreate_apply_one (K : HilbertTensor ℌ ℌ) (ψ : (numberOp ℌ).toPMap.domain) :
    (pairCreate K ψ) 1 = 0 := rfl

lemma pairCreate_apply_add_two (K : HilbertTensor ℌ ℌ) (ψ : (numberOp ℌ).toPMap.domain) (n : ℕ) :
    (pairCreate K ψ) (n + 2) = pairCreateSector n K (ψ.1 n) := rfl

lemma pairAnnihilate_apply (K : HilbertTensor ℌ ℌ) (ψ : (numberOp ℌ).toPMap.domain) (n : ℕ) :
    (pairAnnihilate K ψ) n = pairAnnihilateSector n K (ψ.1 (n + 2)) := rfl

lemma expVec_mem_numberOp_domain (g : ℌ) : expVec g ∈ (numberOp ℌ).toPMap.domain := by
  rw [numberOp_mem_domain_iff]
  have h : Summable fun n : ℕ => ((n : ℝ) ^ 2) * (‖g‖ ^ (2 * n) / (Nat.factorial n : ℝ)) := by
    have hexp := Real.summable_pow_div_factorial (‖g‖ ^ 2)
    rw [← summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 2) * (‖g‖ ^ (2 * n) / (Nat.factorial n : ℝ))) 2]
    have hdom2 : Summable fun k : ℕ => (2 * ‖g‖ ^ 4) * ((‖g‖ ^ 2) ^ k / (Nat.factorial k : ℝ)) :=
      hexp.mul_left (2 * ‖g‖ ^ 4)
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hdom2
    have hfac : ((Nat.factorial (k + 2) : ℝ)) = ((k : ℝ) + 2) * ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
      simp [Nat.factorial_succ]; ring
    have hpow : ‖g‖ ^ (2 * (k + 2)) = ‖g‖ ^ 4 * (‖g‖ ^ 2) ^ k := by
      rw [mul_add, pow_add, pow_mul]; ring
    have hrat : (((k + 2 : ℕ) : ℝ) ^ 2) / (((k : ℝ) + 2) * ((k : ℝ) + 1)) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    rw [hfac, hpow]
    calc (((k + 2 : ℕ) : ℝ) ^ 2) * (‖g‖ ^ 4 * (‖g‖ ^ 2) ^ k / (((k : ℝ) + 2) * ((k : ℝ) + 1) * (Nat.factorial k : ℝ)))
        = ((((k + 2 : ℕ) : ℝ) ^ 2) / (((k : ℝ) + 2) * ((k : ℝ) + 1))) *
            (‖g‖ ^ 4 * ((‖g‖ ^ 2) ^ k / (Nat.factorial k : ℝ))) := by
            have hne1 : ((k : ℝ) + 2) * ((k : ℝ) + 1) ≠ 0 := by positivity
            have hne2 : (Nat.factorial k : ℝ) ≠ 0 := by positivity
            field_simp [hne1, hne2]
      _ ≤ 2 * (‖g‖ ^ 4 * ((‖g‖ ^ 2) ^ k / (Nat.factorial k : ℝ))) :=
          mul_le_mul_of_nonneg_right hrat (by positivity)
      _ = 2 * ‖g‖ ^ 4 * ((‖g‖ ^ 2) ^ k / (Nat.factorial k : ℝ)) := by ring
  refine h.congr fun n => ?_
  rw [expVec_apply, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    SymHilbert.norm_symPow, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul,
    mul_comm n 2, inv_mul_eq_div]

theorem pairAnnihilate_expVec (K : HilbertTensor ℌ ℌ) (g : ℌ) :
    pairAnnihilate K ⟨expVec g, expVec_mem_numberOp_domain g⟩ =
      ⟪K, tmulHilbert g g⟫_ℂ • expVec g := by
  refine lp.ext (funext fun n => ?_)
  change pairAnnihilateSector n K (expVec g (n + 2)) = ⟪K, tmulHilbert g g⟫_ℂ • expVec g n
  rw [expVec_apply, expVec_apply, map_smul, pairAnnihilateSector_symPow, smul_smul, smul_smul]
  congr 1
  have hfac : ((Nat.factorial (n + 2) : ℝ)) = ((n : ℝ) + 1) * ((n : ℝ) + 2) * (Nat.factorial n : ℝ) := by
    simp [Nat.factorial_succ]; ring
  have hsq : (Real.sqrt (Nat.factorial (n + 2) : ℝ) : ℂ) =
      (Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2)) : ℂ) * (Real.sqrt (Nat.factorial n : ℝ) : ℂ) := by
    rw [hfac, Real.sqrt_mul (by positivity), Complex.ofReal_mul]
  have hne : (Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [hsq, mul_inv]
  field_simp [hne]

theorem inner_pairCreate_eq_inner_pairAnnihilate (K : HilbertTensor ℌ ℌ)
    (φ ψ : (numberOp ℌ).toPMap.domain) :
    ⟪(φ : FockSpace ℌ), pairCreate K ψ⟫_ℂ = ⟪pairAnnihilate K φ, (ψ : FockSpace ℌ)⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hs := lp.summable_inner (𝕜 := ℂ) φ.1 (pairCreate K ψ)
  rw [← hs.sum_add_tsum_nat_add 2]
  have h01 : ∑ i ∈ Finset.range 2, ⟪φ.1 i, (pairCreate K ψ) i⟫_ℂ = 0 := by
    simp [Finset.sum_range_succ, pairCreate_apply_zero, pairCreate_apply_one]
  rw [h01, zero_add]
  refine tsum_congr fun n => ?_
  rw [pairCreate_apply_add_two, pairAnnihilate_apply, inner_pairCreateSector_right]

/-- Sharp `N`-relative quadratic form bound for `pairCreate K` on `D(N)`:
`‖⟪φ, a*⊗a*(K) ψ⟫‖ ≤ ‖K‖ · √(∑ (n+1) ‖ψ n‖²) · √(∑ n ‖φ n‖²)`. -/
theorem norm_inner_pairCreate_le_numForm (K : HilbertTensor ℌ ℌ)
    (φ ψ : (numberOp ℌ).toPMap.domain) :
    ‖⟪(φ : FockSpace ℌ), pairCreate K ψ⟫_ℂ‖ ≤
      ‖K‖ * Real.sqrt (∑' n : ℕ, ((n : ℝ) + 1) * ‖ψ.1 n‖ ^ 2) *
        Real.sqrt (∑' n : ℕ, (n : ℝ) * ‖φ.1 n‖ ^ 2) := by
  have hψ_num : Summable fun n : ℕ => ((n : ℝ) + 1) * ‖ψ.1 n‖ ^ 2 := by
    have h2 := (numberOp_mem_domain_iff ψ.1).mp ψ.2
    have h0 : Summable fun n : ℕ => ‖ψ.1 n‖ ^ 2 := by
      have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp ψ.1.2
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (h2.add (h0.mul_left 2))
    have hle : (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 + 2 := by nlinarith [sq_nonneg ((n : ℝ) - 1)]
    have := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖ψ.1 n‖)
    linarith
  have hφ_num : Summable fun n : ℕ => (n : ℝ) * ‖φ.1 n‖ ^ 2 := by
    have h2 := (numberOp_mem_domain_iff φ.1).mp φ.2
    have h0 : Summable fun n : ℕ => ‖φ.1 n‖ ^ 2 := by
      have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp φ.1.2
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (h2.add h0)
    have hle : (n : ℝ) ≤ (n : ℝ) ^ 2 + 1 := by nlinarith [sq_nonneg ((n : ℝ) - 1)]
    have := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖φ.1 n‖)
    linarith
  have hs := lp.summable_inner (𝕜 := ℂ) φ.1 (pairCreate K ψ)
  rw [lp.inner_eq_tsum, ← hs.sum_add_tsum_nat_add 2]
  have h01 : ∑ i ∈ Finset.range 2, ⟪φ.1 i, (pairCreate K ψ) i⟫_ℂ = 0 := by
    simp [Finset.sum_range_succ, pairCreate_apply_zero, pairCreate_apply_one]
  rw [h01, zero_add]
  have hφ_shift : Summable fun n : ℕ => ((n : ℝ) + 2) * ‖φ.1 (n + 2)‖ ^ 2 := by
    have h := (summable_nat_add_iff (f := fun m : ℕ => (m : ℝ) * ‖φ.1 m‖ ^ 2) 2).mpr hφ_num
    simpa [Nat.cast_add] using h
  have hprod_sum : Summable fun n : ℕ =>
      Real.sqrt (((n : ℝ) + 1) * ‖ψ.1 n‖ ^ 2) * Real.sqrt (((n : ℝ) + 2) * ‖φ.1 (n + 2)‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (hψ_num.add hφ_shift)
    have ha := Real.sqrt_nonneg (((n : ℝ) + 1) * ‖ψ.1 n‖ ^ 2)
    have hb := Real.sqrt_nonneg (((n : ℝ) + 2) * ‖φ.1 (n + 2)‖ ^ 2)
    nlinarith [sq_nonneg (Real.sqrt (((n : ℝ) + 1) * ‖ψ.1 n‖ ^ 2) -
        Real.sqrt (((n : ℝ) + 2) * ‖φ.1 (n + 2)‖ ^ 2)),
      Real.sq_sqrt (show 0 ≤ ((n : ℝ) + 1) * ‖ψ.1 n‖ ^ 2 by positivity),
      Real.sq_sqrt (show 0 ≤ ((n : ℝ) + 2) * ‖φ.1 (n + 2)‖ ^ 2 by positivity)]
  have hnorm_sum : Summable fun n : ℕ => ‖⟪φ.1 (n + 2), (pairCreate K ψ) (n + 2)⟫_ℂ‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (hprod_sum.mul_left ‖K‖)
    rw [pairCreate_apply_add_two]
    calc ‖⟪φ.1 (n + 2), pairCreateSector n K (ψ.1 n)⟫_ℂ‖
        ≤ ‖φ.1 (n + 2)‖ * ‖pairCreateSector n K (ψ.1 n)‖ := norm_inner_le_norm _ _
      _ ≤ ‖φ.1 (n + 2)‖ * (Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2)) * ‖K‖ * ‖ψ.1 n‖) := by
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (norm_pairCreateSector_le n K) (norm_nonneg _))
      _ = ‖K‖ * (Real.sqrt (((n : ℝ) + 1) * ‖ψ.1 n‖ ^ 2) *
            Real.sqrt (((n : ℝ) + 2) * ‖φ.1 (n + 2)‖ ^ 2)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
            Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _),
            Real.sqrt_sq (norm_nonneg _)]
          ring
  have hle1 : ‖∑' n : ℕ, ⟪φ.1 (n + 2), (pairCreate K ψ) (n + 2)⟫_ℂ‖ ≤
      ‖K‖ * ∑' n : ℕ, Real.sqrt (((n : ℝ) + 1) * ‖ψ.1 n‖ ^ 2) *
        Real.sqrt (((n : ℝ) + 2) * ‖φ.1 (n + 2)‖ ^ 2) := by
    calc ‖∑' n : ℕ, ⟪φ.1 (n + 2), (pairCreate K ψ) (n + 2)⟫_ℂ‖
        ≤ ∑' n : ℕ, ‖⟪φ.1 (n + 2), (pairCreate K ψ) (n + 2)⟫_ℂ‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' n : ℕ, ‖K‖ * (Real.sqrt (((n : ℝ) + 1) * ‖ψ.1 n‖ ^ 2) *
            Real.sqrt (((n : ℝ) + 2) * ‖φ.1 (n + 2)‖ ^ 2)) := by
          refine Summable.tsum_le_tsum (fun n => ?_) hnorm_sum (hprod_sum.mul_left ‖K‖)
          rw [pairCreate_apply_add_two]
          calc ‖⟪φ.1 (n + 2), pairCreateSector n K (ψ.1 n)⟫_ℂ‖
              ≤ ‖φ.1 (n + 2)‖ * ‖pairCreateSector n K (ψ.1 n)‖ := norm_inner_le_norm _ _
            _ ≤ ‖φ.1 (n + 2)‖ * (Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2)) * ‖K‖ * ‖ψ.1 n‖) := by
                gcongr
                exact (ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul_of_nonneg_right (norm_pairCreateSector_le n K) (norm_nonneg _))
            _ = ‖K‖ * (Real.sqrt (((n : ℝ) + 1) * ‖ψ.1 n‖ ^ 2) *
                  Real.sqrt (((n : ℝ) + 2) * ‖φ.1 (n + 2)‖ ^ 2)) := by
                rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
                  Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _),
                  Real.sqrt_sq (norm_nonneg _)]
                ring
      _ = ‖K‖ * ∑' n : ℕ, Real.sqrt (((n : ℝ) + 1) * ‖ψ.1 n‖ ^ 2) *
            Real.sqrt (((n : ℝ) + 2) * ‖φ.1 (n + 2)‖ ^ 2) := tsum_mul_left
  -- Cauchy-Schwarz on the series via `2 a b ≤ t a² + t⁻¹ b²`.
  have hcs : ∑' n : ℕ, Real.sqrt (((n : ℝ) + 1) * ‖ψ.1 n‖ ^ 2) *
        Real.sqrt (((n : ℝ) + 2) * ‖φ.1 (n + 2)‖ ^ 2) ≤
      Real.sqrt (∑' n : ℕ, ((n : ℝ) + 1) * ‖ψ.1 n‖ ^ 2) *
        Real.sqrt (∑' n : ℕ, ((n : ℝ) + 2) * ‖φ.1 (n + 2)‖ ^ 2) := by
    set A := ∑' n : ℕ, ((n : ℝ) + 1) * ‖ψ.1 n‖ ^ 2
    set B := ∑' n : ℕ, ((n : ℝ) + 2) * ‖φ.1 (n + 2)‖ ^ 2
    set S := ∑' n : ℕ, Real.sqrt (((n : ℝ) + 1) * ‖ψ.1 n‖ ^ 2) *
      Real.sqrt (((n : ℝ) + 2) * ‖φ.1 (n + 2)‖ ^ 2)
    have hA : 0 ≤ A := tsum_nonneg fun _ => by positivity
    have hB : 0 ≤ B := tsum_nonneg fun _ => by positivity
    have hS : 0 ≤ S := tsum_nonneg fun _ => by positivity
    have hquad : ∀ t : ℝ, 0 < t → 2 * S ≤ t * A + t⁻¹ * B := fun t ht => by
      rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
        ← Summable.tsum_add (hψ_num.mul_left t) (hφ_shift.mul_left t⁻¹)]
      refine Summable.tsum_le_tsum (fun n => ?_) (hprod_sum.mul_left 2)
        ((hψ_num.mul_left t).add (hφ_shift.mul_left t⁻¹))
      set x := Real.sqrt (((n : ℝ) + 1) * ‖ψ.1 n‖ ^ 2)
      set y := Real.sqrt (((n : ℝ) + 2) * ‖φ.1 (n + 2)‖ ^ 2)
      have hx2 : x ^ 2 = ((n : ℝ) + 1) * ‖ψ.1 n‖ ^ 2 := Real.sq_sqrt (by positivity)
      have hy2 : y ^ 2 = ((n : ℝ) + 2) * ‖φ.1 (n + 2)‖ ^ 2 := Real.sq_sqrt (by positivity)
      have hsq0 : 0 ≤ (Real.sqrt t * x - (Real.sqrt t)⁻¹ * y) ^ 2 := sq_nonneg _
      have hst : Real.sqrt t * (Real.sqrt t)⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.sqrt_pos.mpr ht).ne'
      have hsqt : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht.le
      have hsqit : ((Real.sqrt t)⁻¹) ^ 2 = t⁻¹ := by rw [inv_pow, hsqt]
      have hexp : (Real.sqrt t * x - (Real.sqrt t)⁻¹ * y) ^ 2 =
          t * x ^ 2 - 2 * (x * y) + t⁻¹ * y ^ 2 := by
        rw [sub_sq, mul_pow, mul_pow, hsqt, hsqit]
        have hmid : 2 * (Real.sqrt t * x) * ((Real.sqrt t)⁻¹ * y) =
            2 * ((Real.sqrt t * (Real.sqrt t)⁻¹) * (x * y)) := by ring
        rw [hmid, hst, one_mul]
      rw [hx2, hy2] at hexp
      linarith
    have hSsq : S ^ 2 ≤ A * B := by
      by_cases hA0 : A = 0
      · have hS0 : S = 0 := by
          apply le_antisymm _ hS
          by_contra hlt; push Not at hlt
          have h1 := hquad ((B + 1) / S) (by positivity)
          rw [hA0, mul_zero, zero_add] at h1
          have h2 : ((B + 1) / S)⁻¹ * B = S * (B / (B + 1)) := by field_simp [hlt.ne']
          rw [h2] at h1
          have hBfrac : B / (B + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
          nlinarith
        rw [hS0, hA0]; norm_num
      · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
        by_cases hB0 : B = 0
        · have hS0 : S = 0 := by
            apply le_antisymm _ hS
            by_contra hlt; push Not at hlt
            have h1 := hquad (S / (A + 1)) (by positivity)
            rw [hB0, mul_zero, add_zero] at h1
            have hAfrac : A / (A + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
            have : S / (A + 1) * A = S * (A / (A + 1)) := by ring
            nlinarith
          rw [hS0, hB0]; norm_num
        · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
          have h1 := hquad (Real.sqrt (B / A)) (Real.sqrt_pos.mpr (div_pos hBpos hApos))
          have hAB : Real.sqrt (B / A) * A + (Real.sqrt (B / A))⁻¹ * B = 2 * Real.sqrt (A * B) := by
            rw [Real.sqrt_div hB, inv_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
              Real.sqrt_mul hA]
            have hsqA : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA
            have hsqB : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB
            have hneA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hApos).ne'
            have hneB : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hBpos).ne'
            field_simp [hneA, hneB]
            nlinarith [hsqA, hsqB]
          rw [hAB] at h1
          nlinarith [Real.sq_sqrt (mul_nonneg hA hB), Real.sqrt_nonneg (A * B)]
    rw [← Real.sqrt_mul hA]
    exact Real.le_sqrt_of_sq_le hSsq
  have hshift_le : ∑' n : ℕ, ((n : ℝ) + 2) * ‖φ.1 (n + 2)‖ ^ 2 ≤
      ∑' n : ℕ, (n : ℝ) * ‖φ.1 n‖ ^ 2 := by
    rw [← hφ_num.sum_add_tsum_nat_add 2]
    have htail : (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ‖φ.1 (n + 2)‖ ^ 2) =
        ∑' n : ℕ, ((n : ℝ) + 2) * ‖φ.1 (n + 2)‖ ^ 2 :=
      tsum_congr fun n => by push_cast; rfl
    rw [htail]
    have hhead : 0 ≤ ∑ i ∈ Finset.range 2, (i : ℝ) * ‖φ.1 i‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => by positivity
    linarith
  calc ‖∑' n : ℕ, ⟪φ.1 (n + 2), (pairCreate K ψ) (n + 2)⟫_ℂ‖
      ≤ ‖K‖ * (Real.sqrt (∑' n : ℕ, ((n : ℝ) + 1) * ‖ψ.1 n‖ ^ 2) *
          Real.sqrt (∑' n : ℕ, ((n : ℝ) + 2) * ‖φ.1 (n + 2)‖ ^ 2)) :=
        hle1.trans (mul_le_mul_of_nonneg_left hcs (norm_nonneg _))
    _ ≤ ‖K‖ * (Real.sqrt (∑' n : ℕ, ((n : ℝ) + 1) * ‖ψ.1 n‖ ^ 2) *
          Real.sqrt (∑' n : ℕ, (n : ℝ) * ‖φ.1 n‖ ^ 2)) := by
        gcongr
    _ = ‖K‖ * Real.sqrt (∑' n : ℕ, ((n : ℝ) + 1) * ‖ψ.1 n‖ ^ 2) *
          Real.sqrt (∑' n : ℕ, (n : ℝ) * ‖φ.1 n‖ ^ 2) := by ring

end PairOperators

/-! ### Section 4: Fock Weyl Irreducibility (1-Mode Gaussian Integral) -/

section WeylIrreducibility

variable {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]

/-- Orthogonal projection `P_⊥ = 1 - |f⟩⟨f|` onto `(ℂ · f)ᗮ` for a unit vector `f`. -/
def projOrthoUnit (f : ℌ) : ℌ →L[ℂ] ℌ :=
  ContinuousLinearMap.id ℂ ℌ - (innerSL ℂ f).smulRight f

lemma projOrthoUnit_apply (f x : ℌ) :
    projOrthoUnit f x = x - ⟪f, x⟫_ℂ • f := rfl

lemma norm_projOrthoUnit_le {f : ℌ} (hf : ‖f‖ = 1) :
    ‖projOrthoUnit f‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul, projOrthoUnit_apply]
  suffices hsq : ‖x - ⟪f, x⟫_ℂ • f‖ ^ 2 ≤ ‖x‖ ^ 2 by
    nlinarith [norm_nonneg (x - ⟪f, x⟫_ℂ • f), norm_nonneg x]
  have h1 := norm_sub_sq (𝕜 := ℂ) x (⟪f, x⟫_ℂ • f)
  rw [inner_smul_right, norm_smul, hf, mul_one, ← inner_conj_symm x f] at h1
  have hre : (⟪f, x⟫_ℂ * (starRingEnd ℂ) ⟪f, x⟫_ℂ).re = ‖⟪f, x⟫_ℂ‖ ^ 2 := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [RCLike.re_to_complex, hre] at h1
  nlinarith [sq_nonneg ‖⟪f, x⟫_ℂ‖]

lemma projOrthoUnit_idempotent {f : ℌ} (hf : ‖f‖ = 1) :
    (projOrthoUnit f).comp (projOrthoUnit f) = projOrthoUnit f := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, projOrthoUnit_apply, inner_sub_right,
    inner_smul_right]
  have hff : ⟪f, f⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hf]; simp
  rw [hff, mul_one, sub_self, zero_smul, sub_zero]

lemma projOrthoUnit_selfAdjoint [CompleteSpace ℌ] (f : ℌ) :
    (projOrthoUnit f).adjoint = projOrthoUnit f := by
  apply ContinuousLinearMap.ext; intro y
  apply ext_inner_left ℂ; intro x
  rw [ContinuousLinearMap.adjoint_inner_right, projOrthoUnit_apply, projOrthoUnit_apply,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    ← inner_conj_symm f x, starRingEnd_self_apply]
  ring

lemma inner_projOrthoUnit {f : ℌ} (hf : ‖f‖ = 1) (g₁ g₂ : ℌ) :
    ⟪projOrthoUnit f g₁, projOrthoUnit f g₂⟫_ℂ = ⟪g₁, g₂⟫_ℂ - ⟪g₁, f⟫_ℂ * ⟪f, g₂⟫_ℂ := by
  rw [projOrthoUnit_apply, projOrthoUnit_apply, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
  have hff : ⟪f, f⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hf]; simp
  rw [hff, ← inner_conj_symm f g₁, starRingEnd_self_apply]
  ring

lemma projOrthoUnit_apply_smul {f : ℌ} (hf : ‖f‖ = 1) (c : ℂ) :
    projOrthoUnit f (c • f) = 0 := by
  rw [projOrthoUnit_apply, inner_smul_right]
  have hff : ⟪f, f⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hf]; simp
  rw [hff, mul_one, sub_self]

/-- The 1-mode Gaussian Weyl average
`π⁻¹ ∫_ℝ ∫_ℝ exp(-(x² + y²)/2) ⟪u, W((x + i y) f) v⟫ dy dx`. -/
def gaussianWeylAvg (f : ℌ) (u v : FockSpace ℌ) : ℂ :=
  (Real.pi : ℂ)⁻¹ *
    ∫ x : ℝ, ∫ y : ℝ,
      Complex.exp (-((x ^ 2 + y ^ 2 : ℝ) / 2 : ℂ)) *
        ⟪u, weylOp (((x : ℂ) + (y : ℂ) * Complex.I) • f) v⟫_ℂ

private lemma norm_cexp_neg_half_sq (r : ℝ) :
    ‖Complex.exp (-((r : ℂ) / 2))‖ = Real.exp (-(r / 2)) := by
  rw [Complex.norm_exp]
  simp only [Complex.neg_re, Complex.div_ofNat_re, Complex.ofReal_re]

private lemma integrable_gaussianWeyl_inner (f : ℌ) (u v : FockSpace ℌ) (x : ℝ) :
    Integrable (fun y : ℝ =>
      Complex.exp (-((x ^ 2 + y ^ 2 : ℝ) / 2 : ℂ)) *
        ⟪u, weylOp (((x : ℂ) + (y : ℂ) * Complex.I) • f) v⟫_ℂ) := by
  have hcont : Continuous (fun y : ℝ =>
      Complex.exp (-((x ^ 2 + y ^ 2 : ℝ) / 2 : ℂ)) *
        ⟪u, weylOp (((x : ℂ) + (y : ℂ) * Complex.I) • f) v⟫_ℂ) := by
    have h1 : Continuous (fun y : ℝ => Complex.exp (-((x ^ 2 + y ^ 2 : ℝ) / 2 : ℂ))) := by
      fun_prop
    have h2 : Continuous (fun y : ℝ => ((x : ℂ) + (y : ℂ) * Complex.I) • f) := by
      fun_prop
    exact h1.mul (continuous_const.inner ((continuous_weylOp_apply v).comp h2))
  have hdom : Integrable (fun y : ℝ =>
      (Real.exp (-(x ^ 2 / 2)) * (‖u‖ * ‖v‖)) * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [norm_mul, norm_cexp_neg_half_sq]
  have hsplit : Real.exp (-((x ^ 2 + y ^ 2) / 2)) =
      Real.exp (-(x ^ 2 / 2)) * Real.exp (-(1 / 2 : ℝ) * y ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit]
  have hw : ‖⟪u, weylOp (((x : ℂ) + (y : ℂ) * Complex.I) • f) v⟫_ℂ‖ ≤ ‖u‖ * ‖v‖ := by
    calc ‖⟪u, weylOp (((x : ℂ) + (y : ℂ) * Complex.I) • f) v⟫_ℂ‖
        ≤ ‖u‖ * ‖weylOp (((x : ℂ) + (y : ℂ) * Complex.I) • f) v‖ := norm_inner_le_norm _ _
      _ = ‖u‖ * ‖v‖ := by rw [(weylOp _).norm_map]
  have hle := mul_le_mul_of_nonneg_left hw
    (mul_nonneg (Real.exp_pos (-(x ^ 2 / 2))).le (Real.exp_pos (-(1 / 2 : ℝ) * y ^ 2)).le)
  linarith [hle]

private lemma integrable_gaussianWeyl_outer (f : ℌ) (u v : FockSpace ℌ) :
    Integrable (fun x : ℝ =>
      ∫ y : ℝ, Complex.exp (-((x ^ 2 + y ^ 2 : ℝ) / 2 : ℂ)) *
        ⟪u, weylOp (((x : ℂ) + (y : ℂ) * Complex.I) • f) v⟫_ℂ) := by
  have hcont : Continuous (fun x : ℝ =>
      ∫ y : ℝ, Complex.exp (-((x ^ 2 + y ^ 2 : ℝ) / 2 : ℂ)) *
        ⟪u, weylOp (((x : ℂ) + (y : ℂ) * Complex.I) • f) v⟫_ℂ) := by
    refine continuous_of_dominated (bound := fun y : ℝ =>
        (‖u‖ * ‖v‖) * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) ?_ ?_
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _) ?_
    · intro x
      exact (integrable_gaussianWeyl_inner f u v x).aestronglyMeasurable
    · intro x
      refine Eventually.of_forall fun y => ?_
      rw [norm_mul, norm_cexp_neg_half_sq]
      have hsplit : Real.exp (-((x ^ 2 + y ^ 2) / 2)) ≤ Real.exp (-(1 / 2 : ℝ) * y ^ 2) := by
        apply Real.exp_le_exp.mpr
        nlinarith [sq_nonneg x]
      have hw : ‖⟪u, weylOp (((x : ℂ) + (y : ℂ) * Complex.I) • f) v⟫_ℂ‖ ≤ ‖u‖ * ‖v‖ :=
        (norm_inner_le_norm _ _).trans (by rw [(weylOp _).norm_map])
      calc Real.exp (-((x ^ 2 + y ^ 2) / 2)) *
            ‖⟪u, weylOp (((x : ℂ) + (y : ℂ) * Complex.I) • f) v⟫_ℂ‖
          ≤ Real.exp (-(1 / 2 : ℝ) * y ^ 2) * (‖u‖ * ‖v‖) :=
            mul_le_mul hsplit hw (norm_nonneg _) (Real.exp_pos _).le
        _ = (‖u‖ * ‖v‖) * Real.exp (-(1 / 2 : ℝ) * y ^ 2) := mul_comm _ _
    · refine Eventually.of_forall fun y => ?_
      have h1 : Continuous (fun x : ℝ => Complex.exp (-((x ^ 2 + y ^ 2 : ℝ) / 2 : ℂ))) := by
        fun_prop
      have h2 : Continuous (fun x : ℝ => ((x : ℂ) + (y : ℂ) * Complex.I) • f) := by
        fun_prop
      exact h1.mul (continuous_const.inner ((continuous_weylOp_apply v).comp h2))
  have hdom : Integrable (fun x : ℝ =>
      ((‖u‖ * ‖v‖) * Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  calc ‖∫ y : ℝ, Complex.exp (-((x ^ 2 + y ^ 2 : ℝ) / 2 : ℂ)) *
          ⟪u, weylOp (((x : ℂ) + (y : ℂ) * Complex.I) • f) v⟫_ℂ‖
      ≤ ∫ y : ℝ, ‖Complex.exp (-((x ^ 2 + y ^ 2 : ℝ) / 2 : ℂ)) *
          ⟪u, weylOp (((x : ℂ) + (y : ℂ) * Complex.I) • f) v⟫_ℂ‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y : ℝ, (Real.exp (-(1 / 2 : ℝ) * x ^ 2) * (‖u‖ * ‖v‖)) *
          Real.exp (-(1 / 2 : ℝ) * y ^ 2) := by
        refine integral_mono (integrable_gaussianWeyl_inner f u v x).norm
          ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _) fun y => ?_
        rw [norm_mul, norm_cexp_neg_half_sq]
        have hsplit : Real.exp (-((x ^ 2 + y ^ 2) / 2)) =
            Real.exp (-(1 / 2 : ℝ) * x ^ 2) * Real.exp (-(1 / 2 : ℝ) * y ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hsplit]
        have hw : ‖⟪u, weylOp (((x : ℂ) + (y : ℂ) * Complex.I) • f) v⟫_ℂ‖ ≤ ‖u‖ * ‖v‖ :=
          (norm_inner_le_norm _ _).trans (by rw [(weylOp _).norm_map])
        have := mul_le_mul_of_nonneg_left hw
          (mul_nonneg (Real.exp_pos (-(1 / 2 : ℝ) * x ^ 2)).le (Real.exp_pos (-(1 / 2 : ℝ) * y ^ 2)).le)
        linarith
    _ = ((‖u‖ * ‖v‖) * Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
        rw [integral_const_mul, integral_gaussian]
        have h2 : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
        rw [h2]; ring

private lemma norm_gaussianWeylAvg_le (f : ℌ) (u v : FockSpace ℌ) :
    ‖gaussianWeylAvg f u v‖ ≤ 2 * ‖u‖ * ‖v‖ := by
  unfold gaussianWeylAvg
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hout : ‖∫ x : ℝ, ∫ y : ℝ,
      Complex.exp (-((x ^ 2 + y ^ 2 : ℝ) / 2 : ℂ)) *
        ⟪u, weylOp (((x : ℂ) + (y : ℂ) * Complex.I) • f) v⟫_ℂ‖ ≤
      (2 * Real.pi) * (‖u‖ * ‖v‖) := by
    calc ‖∫ x : ℝ, ∫ y : ℝ,
            Complex.exp (-((x ^ 2 + y ^ 2 : ℝ) / 2 : ℂ)) *
              ⟪u, weylOp (((x : ℂ) + (y : ℂ) * Complex.I) • f) v⟫_ℂ‖
        ≤ ∫ x : ℝ, ‖∫ y : ℝ,
            Complex.exp (-((x ^ 2 + y ^ 2 : ℝ) / 2 : ℂ)) *
              ⟪u, weylOp (((x : ℂ) + (y : ℂ) * Complex.I) • f) v⟫_ℂ‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x : ℝ, ((‖u‖ * ‖v‖) * Real.sqrt (2 * Real.pi)) *
            Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
          refine integral_mono (integrable_gaussianWeyl_outer f u v).norm
            ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _) fun x => ?_
          calc ‖∫ y : ℝ, Complex.exp (-((x ^ 2 + y ^ 2 : ℝ) / 2 : ℂ)) *
                  ⟪u, weylOp (((x : ℂ) + (y : ℂ) * Complex.I) • f) v⟫_ℂ‖
              ≤ ∫ y : ℝ, ‖Complex.exp (-((x ^ 2 + y ^ 2 : ℝ) / 2 : ℂ)) *
                  ⟪u, weylOp (((x : ℂ) + (y : ℂ) * Complex.I) • f) v⟫_ℂ‖ :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ y : ℝ, (Real.exp (-(1 / 2 : ℝ) * x ^ 2) * (‖u‖ * ‖v‖)) *
                  Real.exp (-(1 / 2 : ℝ) * y ^ 2) := by
                refine integral_mono (integrable_gaussianWeyl_inner f u v x).norm
                  ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _) fun y => ?_
                rw [norm_mul, norm_cexp_neg_half_sq]
                have hsplit : Real.exp (-((x ^ 2 + y ^ 2) / 2)) =
                    Real.exp (-(1 / 2 : ℝ) * x ^ 2) * Real.exp (-(1 / 2 : ℝ) * y ^ 2) := by
                  rw [← Real.exp_add]; congr 1; ring
                rw [hsplit]
                have hw : ‖⟪u, weylOp (((x : ℂ) + (y : ℂ) * Complex.I) • f) v⟫_ℂ‖ ≤ ‖u‖ * ‖v‖ :=
                  (norm_inner_le_norm _ _).trans (by rw [(weylOp _).norm_map])
                have := mul_le_mul_of_nonneg_left hw
                  (mul_nonneg (Real.exp_pos (-(1 / 2 : ℝ) * x ^ 2)).le
                    (Real.exp_pos (-(1 / 2 : ℝ) * y ^ 2)).le)
                linarith
            _ = ((‖u‖ * ‖v‖) * Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
                rw [integral_const_mul, integral_gaussian]
                have h2 : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
                rw [h2]; ring
      _ = (2 * Real.pi) * (‖u‖ * ‖v‖) := by
          rw [integral_const_mul, integral_gaussian]
          have h2 : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
          rw [h2]
          have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
            Real.mul_self_sqrt (by positivity)
          rw [mul_assoc (‖u‖ * ‖v‖), hsq]; ring
  calc Real.pi⁻¹ * ‖∫ x : ℝ, ∫ y : ℝ,
          Complex.exp (-((x ^ 2 + y ^ 2 : ℝ) / 2 : ℂ)) *
            ⟪u, weylOp (((x : ℂ) + (y : ℂ) * Complex.I) • f) v⟫_ℂ‖
      ≤ Real.pi⁻¹ * ((2 * Real.pi) * (‖u‖ * ‖v‖)) :=
        mul_le_mul_of_nonneg_left hout (inv_nonneg.mpr Real.pi_pos.le)
    _ = 2 * ‖u‖ * ‖v‖ := by field_simp [Real.pi_ne_zero]

private lemma gaussianWeylAvg_add_right (f : ℌ) (u v₁ v₂ : FockSpace ℌ) :
    gaussianWeylAvg f u (v₁ + v₂) = gaussianWeylAvg f u v₁ + gaussianWeylAvg f u v₂ := by
  unfold gaussianWeylAvg
  rw [← mul_add]
  congr 1
  have hpt : ∀ x : ℝ,
      (∫ y : ℝ, Complex.exp (-((x ^ 2 + y ^ 2 : ℝ) / 2 : ℂ)) *
          ⟪u, weylOp (((x : ℂ) + (y : ℂ) * Complex.I) • f) (v₁ + v₂)⟫_ℂ) =
      (∫ y : ℝ, Complex.exp (-((x ^ 2 + y ^ 2 : ℝ) / 2 : ℂ)) *
          ⟪u, weylOp (((x : ℂ) + (y : ℂ) * Complex.I) • f) v₁⟫_ℂ) +
      (∫ y : ℝ, Complex.exp (-((x ^ 2 + y ^ 2 : ℝ) / 2 : ℂ)) *
          ⟪u, weylOp (((x : ℂ) + (y : ℂ) * Complex.I) • f) v₂⟫_ℂ) := fun x => by
    rw [← integral_add (integrable_gaussianWeyl_inner f u v₁ x)
      (integrable_gaussianWeyl_inner f u v₂ x)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [map_add, inner_add_right, mul_add]
  simp_rw [hpt]
  exact integral_add (integrable_gaussianWeyl_outer f u v₁) (integrable_gaussianWeyl_outer f u v₂)

private lemma gaussianWeylAvg_smul_right (f : ℌ) (u : FockSpace ℌ) (c : ℂ) (v : FockSpace ℌ) :
    gaussianWeylAvg f u (c • v) = c * gaussianWeylAvg f u v := by
  unfold gaussianWeylAvg
  have hpt : ∀ x : ℝ,
      (∫ y : ℝ, Complex.exp (-((x ^ 2 + y ^ 2 : ℝ) / 2 : ℂ)) *
          ⟪u, weylOp (((x : ℂ) + (y : ℂ) * Complex.I) • f) (c • v)⟫_ℂ) =
      c * (∫ y : ℝ, Complex.exp (-((x ^ 2 + y ^ 2 : ℝ) / 2 : ℂ)) *
          ⟪u, weylOp (((x : ℂ) + (y : ℂ) * Complex.I) • f) v⟫_ℂ) := fun x => by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [map_smul, inner_smul_right]; ring
  simp_rw [hpt]
  rw [integral_const_mul]; ring

private lemma gaussianWeylAvg_add_left (f : ℌ) (u₁ u₂ v : FockSpace ℌ) :
    gaussianWeylAvg f (u₁ + u₂) v = gaussianWeylAvg f u₁ v + gaussianWeylAvg f u₂ v := by
  unfold gaussianWeylAvg
  rw [← mul_add]
  congr 1
  have hpt : ∀ x : ℝ,
      (∫ y : ℝ, Complex.exp (-((x ^ 2 + y ^ 2 : ℝ) / 2 : ℂ)) *
          ⟪u₁ + u₂, weylOp (((x : ℂ) + (y : ℂ) * Complex.I) • f) v⟫_ℂ) =
      (∫ y : ℝ, Complex.exp (-((x ^ 2 + y ^ 2 : ℝ) / 2 : ℂ)) *
          ⟪u₁, weylOp (((x : ℂ) + (y : ℂ) * Complex.I) • f) v⟫_ℂ) +
      (∫ y : ℝ, Complex.exp (-((x ^ 2 + y ^ 2 : ℝ) / 2 : ℂ)) *
          ⟪u₂, weylOp (((x : ℂ) + (y : ℂ) * Complex.I) • f) v⟫_ℂ) := fun x => by
    rw [← integral_add (integrable_gaussianWeyl_inner f u₁ v x)
      (integrable_gaussianWeyl_inner f u₂ v x)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [inner_add_left, mul_add]
  simp_rw [hpt]
  exact integral_add (integrable_gaussianWeyl_outer f u₁ v) (integrable_gaussianWeyl_outer f u₂ v)

private lemma gaussianWeylAvg_smul_left (f : ℌ) (c : ℂ) (u v : FockSpace ℌ) :
    gaussianWeylAvg f (c • u) v = (starRingEnd ℂ c) * gaussianWeylAvg f u v := by
  unfold gaussianWeylAvg
  have hpt : ∀ x : ℝ,
      (∫ y : ℝ, Complex.exp (-((x ^ 2 + y ^ 2 : ℝ) / 2 : ℂ)) *
          ⟪c • u, weylOp (((x : ℂ) + (y : ℂ) * Complex.I) • f) v⟫_ℂ) =
      (starRingEnd ℂ c) * (∫ y : ℝ, Complex.exp (-((x ^ 2 + y ^ 2 : ℝ) / 2 : ℂ)) *
          ⟪u, weylOp (((x : ℂ) + (y : ℂ) * Complex.I) • f) v⟫_ℂ) := fun x => by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [inner_smul_left]; ring
  simp_rw [hpt]
  rw [integral_const_mul]; ring

private lemma gaussianWeylAvg_continuous_right (f : ℌ) (u : FockSpace ℌ) :
    Continuous (fun v : FockSpace ℌ => gaussianWeylAvg f u v) := by
  refine Metric.continuous_iff.mpr fun v ε hε => ?_
  refine ⟨ε / (2 * ‖u‖ + 1), div_pos hε (by positivity), fun v' hv' => ?_⟩
  rw [dist_eq_norm] at hv'
  rw [dist_eq_norm]
  have hsub : gaussianWeylAvg f u v' - gaussianWeylAvg f u v = gaussianWeylAvg f u (v' - v) := by
    have h1 := gaussianWeylAvg_add_right f u (v' - v) v
    rw [sub_add_cancel] at h1
    exact (eq_sub_of_add_eq h1.symm).symm
  rw [hsub]
  calc ‖gaussianWeylAvg f u (v' - v)‖ ≤ 2 * ‖u‖ * ‖v' - v‖ := norm_gaussianWeylAvg_le f u (v' - v)
    _ ≤ (2 * ‖u‖ + 1) * ‖v' - v‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (2 * ‖u‖ + 1) * (ε / (2 * ‖u‖ + 1)) := mul_lt_mul_of_pos_left hv' (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma gaussianWeylAvg_continuous_left (f : ℌ) (v : FockSpace ℌ) :
    Continuous (fun u : FockSpace ℌ => gaussianWeylAvg f u v) := by
  refine Metric.continuous_iff.mpr fun u ε hε => ?_
  refine ⟨ε / (2 * ‖v‖ + 1), div_pos hε (by positivity), fun u' hu' => ?_⟩
  rw [dist_eq_norm] at hu'
  rw [dist_eq_norm]
  have hsub : gaussianWeylAvg f u' v - gaussianWeylAvg f u v = gaussianWeylAvg f (u' - u) v := by
    have h1 := gaussianWeylAvg_add_left f (u' - u) u v
    rw [sub_add_cancel] at h1
    exact (eq_sub_of_add_eq h1.symm).symm
  rw [hsub]
  calc ‖gaussianWeylAvg f (u' - u) v‖ ≤ 2 * ‖u' - u‖ * ‖v‖ := norm_gaussianWeylAvg_le f (u' - u) v
    _ = (2 * ‖v‖) * ‖u' - u‖ := by ring
    _ ≤ (2 * ‖v‖ + 1) * ‖u' - u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (2 * ‖v‖ + 1) * (ε / (2 * ‖v‖ + 1)) := mul_lt_mul_of_pos_left hu' (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma gaussianWeylAvg_expVec {f : ℌ} (hf : ‖f‖ = 1) (g₁ g₂ : ℌ) :
    gaussianWeylAvg f (expVec g₁) (expVec g₂) =
      ⟪secondQuantContraction (projOrthoUnit f) (norm_projOrthoUnit_le hf) (expVec g₁),
        secondQuantContraction (projOrthoUnit f) (norm_projOrthoUnit_le hf) (expVec g₂)⟫_ℂ := by
  rw [expVec_apply_secondQuantContraction, expVec_apply_secondQuantContraction, inner_expVec,
    inner_projOrthoUnit hf]
  unfold gaussianWeylAvg
  set α₁ : ℂ := ⟪g₁, f⟫_ℂ
  set α₂ : ℂ := ⟪f, g₂⟫_ℂ
  have hintegrand : ∀ x y : ℝ,
      Complex.exp (-((x ^ 2 + y ^ 2 : ℝ) / 2 : ℂ)) *
        ⟪expVec g₁, weylOp (((x : ℂ) + (y : ℂ) * Complex.I) • f) (expVec g₂)⟫_ℂ =
      Complex.exp (-(1 : ℂ) * (x : ℂ) ^ 2 + (α₁ - α₂) * (x : ℂ) + 0) *
        (Complex.exp (-(1 : ℂ) * (y : ℂ) ^ 2 + (Complex.I * (α₁ + α₂)) * (y : ℂ) + 0) *
          Complex.exp ⟪g₁, g₂⟫_ℂ) := fun x y => by
    rw [weylOp_apply_expVec, inner_smul_right, inner_expVec, inner_add_right, inner_smul_right,
      inner_smul_left, norm_smul, hf, mul_one]
    have hnsq : (‖(x : ℂ) + (y : ℂ) * Complex.I‖ : ℝ) ^ 2 = x ^ 2 + y ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
    have hnsqC : (‖(x : ℂ) + (y : ℂ) * Complex.I‖ : ℂ) ^ 2 = (x : ℂ) ^ 2 + (y : ℂ) ^ 2 := by
      exact_mod_cast hnsq
    have hconj : starRingEnd ℂ ((x : ℂ) + (y : ℂ) * Complex.I) = (x : ℂ) - (y : ℂ) * Complex.I := by
      simp [sub_eq_add_neg]
    rw [hnsqC, hconj, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    dsimp only [α₁, α₂]
    push_cast
    ring
  simp_rw [hintegrand]
  have hy : ∀ x : ℝ,
      (∫ y : ℝ,
        Complex.exp (-(1 : ℂ) * (x : ℂ) ^ 2 + (α₁ - α₂) * (x : ℂ) + 0) *
          (Complex.exp (-(1 : ℂ) * (y : ℂ) ^ 2 + (Complex.I * (α₁ + α₂)) * (y : ℂ) + 0) *
            Complex.exp ⟪g₁, g₂⟫_ℂ)) =
      Complex.exp (-(1 : ℂ) * (x : ℂ) ^ 2 + (α₁ - α₂) * (x : ℂ) + 0) *
        (((Real.pi : ℂ) / -(-(1 : ℂ))) ^ (1 / 2 : ℂ) *
          Complex.exp (0 - (Complex.I * (α₁ + α₂)) ^ 2 / (4 * -(1 : ℂ))) *
          Complex.exp ⟪g₁, g₂⟫_ℂ) := fun x => by
    rw [integral_const_mul, integral_mul_const,
      integral_cexp_quadratic (show (-(1 : ℂ)).re < 0 by norm_num)]
  simp_rw [hy]
  rw [integral_mul_const, integral_cexp_quadratic (show (-(1 : ℂ)).re < 0 by norm_num)]
  have hpi_sq : ((Real.pi : ℂ) / -(-(1 : ℂ))) ^ (1 / 2 : ℂ) *
      ((Real.pi : ℂ) / -(-(1 : ℂ))) ^ (1 / 2 : ℂ) = (Real.pi : ℂ) := by
    rw [neg_neg, div_one, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
    norm_num
  calc (Real.pi : ℂ)⁻¹ *
        (((Real.pi : ℂ) / -(-(1 : ℂ))) ^ (1 / 2 : ℂ) *
          Complex.exp (0 - (α₁ - α₂) ^ 2 / (4 * -(1 : ℂ))) *
          (((Real.pi : ℂ) / -(-(1 : ℂ))) ^ (1 / 2 : ℂ) *
            Complex.exp (0 - (Complex.I * (α₁ + α₂)) ^ 2 / (4 * -(1 : ℂ))) *
            Complex.exp ⟪g₁, g₂⟫_ℂ))
      = ((Real.pi : ℂ)⁻¹ *
          (((Real.pi : ℂ) / -(-(1 : ℂ))) ^ (1 / 2 : ℂ) *
            ((Real.pi : ℂ) / -(-(1 : ℂ))) ^ (1 / 2 : ℂ))) *
          (Complex.exp (0 - (α₁ - α₂) ^ 2 / (4 * -(1 : ℂ))) *
            Complex.exp (0 - (Complex.I * (α₁ + α₂)) ^ 2 / (4 * -(1 : ℂ))) *
            Complex.exp ⟪g₁, g₂⟫_ℂ) := by ring
    _ = 1 * Complex.exp ((0 - (α₁ - α₂) ^ 2 / (4 * -(1 : ℂ))) +
          (0 - (Complex.I * (α₁ + α₂)) ^ 2 / (4 * -(1 : ℂ))) + ⟪g₁, g₂⟫_ℂ) := by
        rw [hpi_sq, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
          ← Complex.exp_add, ← Complex.exp_add]
    _ = Complex.exp (⟪g₁, g₂⟫_ℂ - α₁ * α₂) := by
        rw [one_mul]; congr 1
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        rw [mul_pow, hI2]
        ring

/-- **1-Mode Gaussian Weyl Projection Identity**: for every unit vector `f ∈ ℌ` and all
`u, v ∈ FockSpace ℌ`,
`π⁻¹ ∬_{ℝ²} exp(-(x² + y²)/2) ⟪u, W((x + i y) f) v⟫ dy dx = ⟪Γ(P_⊥) u, Γ(P_⊥) v⟫`. -/
theorem gaussianWeylAvg_eq_inner_projOrtho {f : ℌ} (hf : ‖f‖ = 1) (u v : FockSpace ℌ) :
    gaussianWeylAvg f u v =
      ⟪secondQuantContraction (projOrthoUnit f) (norm_projOrthoUnit_le hf) u,
        secondQuantContraction (projOrthoUnit f) (norm_projOrthoUnit_le hf) v⟫_ℂ := by
  let P := secondQuantContraction (projOrthoUnit f) (norm_projOrthoUnit_le hf)
  have hdense_mem : ∀ w : FockSpace ℌ,
      w ∈ closure (Submodule.span ℂ (Set.range (expVec (ℌ := ℌ))) : Set (FockSpace ℌ)) := by
    intro w
    have htop : ((Submodule.span ℂ (Set.range (expVec (ℌ := ℌ)))).topologicalClosure :
        Set (FockSpace ℌ)) = Set.univ := by rw [dense_span_expVec ℌ]; rfl
    have : closure (Submodule.span ℂ (Set.range (expVec (ℌ := ℌ))) : Set (FockSpace ℌ)) =
        Set.univ := htop
    rw [this]; trivial
  have hstep1 : ∀ g₁ : ℌ, ∀ w : FockSpace ℌ,
      gaussianWeylAvg f (expVec g₁) w = ⟪P (expVec g₁), P w⟫_ℂ := by
    intro g₁ w
    have hcl : IsClosed {z : FockSpace ℌ | gaussianWeylAvg f (expVec g₁) z = ⟪P (expVec g₁), P z⟫_ℂ} :=
      isClosed_eq (gaussianWeylAvg_continuous_right f (expVec g₁))
        (continuous_const.inner P.continuous)
    have hsub : (Submodule.span ℂ (Set.range (expVec (ℌ := ℌ))) : Set (FockSpace ℌ)) ⊆
        {z : FockSpace ℌ | gaussianWeylAvg f (expVec g₁) z = ⟪P (expVec g₁), P z⟫_ℂ} := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨g₂, rfl⟩
        exact gaussianWeylAvg_expVec hf g₁ g₂
      | zero =>
        change gaussianWeylAvg f (expVec g₁) 0 = ⟪P (expVec g₁), P 0⟫_ℂ
        have h0 := gaussianWeylAvg_smul_right f (expVec g₁) 0 0
        simp only [zero_smul, zero_mul] at h0
        simp [h0]
      | add a b _ _ ha hb =>
        change gaussianWeylAvg f (expVec g₁) (a + b) = ⟪P (expVec g₁), P (a + b)⟫_ℂ
        rw [gaussianWeylAvg_add_right, map_add, inner_add_right, ha, hb]
      | smul c a _ ha =>
        change gaussianWeylAvg f (expVec g₁) (c • a) = ⟪P (expVec g₁), P (c • a)⟫_ℂ
        rw [gaussianWeylAvg_smul_right, map_smul, inner_smul_right, ha]
    exact hcl.closure_subset_iff.mpr hsub (hdense_mem w)
  have hcl2 : IsClosed {z : FockSpace ℌ | gaussianWeylAvg f z v = ⟪P z, P v⟫_ℂ} :=
    isClosed_eq (gaussianWeylAvg_continuous_left f v) (P.continuous.inner continuous_const)
  have hsub2 : (Submodule.span ℂ (Set.range (expVec (ℌ := ℌ))) : Set (FockSpace ℌ)) ⊆
      {z : FockSpace ℌ | gaussianWeylAvg f z v = ⟪P z, P v⟫_ℂ} := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨g₁, rfl⟩
      exact hstep1 g₁ v
    | zero =>
      change gaussianWeylAvg f 0 v = ⟪P 0, P v⟫_ℂ
      have h0 := gaussianWeylAvg_smul_left f 0 0 v
      simp only [zero_smul, map_zero, zero_mul] at h0
      simp [h0]
    | add a b _ _ ha hb =>
      change gaussianWeylAvg f (a + b) v = ⟪P (a + b), P v⟫_ℂ
      rw [gaussianWeylAvg_add_left, map_add, inner_add_left, ha, hb]
    | smul c a _ ha =>
      change gaussianWeylAvg f (c • a) v = ⟪P (c • a), P v⟫_ℂ
      rw [gaussianWeylAvg_smul_left, map_smul, inner_smul_left, ha]
  exact hcl2.closure_subset_iff.mpr hsub2 (hdense_mem u)

/-- **Fock Weyl Irreducibility (Vacuum Uniqueness)** on an arbitrary complex Hilbert space `ℌ`:
if `‖u‖ = 1` and `⟪u, W(h) u⟫ = exp(-‖h‖²/2)` for all `h ∈ ℌ`, then `u = c • Ω` for a unique
unit complex phase `c`. -/
theorem eq_smul_vacuum_of_inner_weylOp [CompleteSpace ℌ] {u : FockSpace ℌ} (hu : ‖u‖ = 1)
    (hweyl : ∀ h : ℌ, ⟪u, weylOp h u⟫_ℂ = Complex.exp (-(‖h‖ ^ 2 / 2 : ℂ))) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ u = c • vacuum ℌ := by
  -- For every unit vector `f`, `Γ(P_⊥) u = u`.
  have hfix : ∀ (f : ℌ) (hf : ‖f‖ = 1),
      secondQuantContraction (projOrthoUnit f) (norm_projOrthoUnit_le hf) u = u := by
    intro f hf
    let P := secondQuantContraction (projOrthoUnit f) (norm_projOrthoUnit_le hf)
    have hnormP : ‖P u‖ ^ 2 = 1 := by
      have havg := gaussianWeylAvg_eq_inner_projOrtho hf u u
      have hlhs : gaussianWeylAvg f u u = 1 := by
        unfold gaussianWeylAvg
        have hint : ∀ x y : ℝ,
            Complex.exp (-((x ^ 2 + y ^ 2 : ℝ) / 2 : ℂ)) *
              ⟪u, weylOp (((x : ℂ) + (y : ℂ) * Complex.I) • f) u⟫_ℂ =
            Complex.exp (-(1 : ℂ) * (x : ℂ) ^ 2 + 0 * (x : ℂ) + 0) *
              Complex.exp (-(1 : ℂ) * (y : ℂ) ^ 2 + 0 * (y : ℂ) + 0) := fun x y => by
          rw [hweyl, norm_smul, hf, mul_one]
          have hnsq : (‖(x : ℂ) + (y : ℂ) * Complex.I‖ : ℝ) ^ 2 = x ^ 2 + y ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
          have hnsqC : (‖(x : ℂ) + (y : ℂ) * Complex.I‖ : ℂ) ^ 2 = (x : ℂ) ^ 2 + (y : ℂ) ^ 2 := by
            exact_mod_cast hnsq
          rw [hnsqC, ← Complex.exp_add, ← Complex.exp_add]
          congr 1; push_cast; ring
        simp_rw [hint, integral_const_mul, integral_mul_const,
          integral_cexp_quadratic (show (-(1 : ℂ)).re < 0 by norm_num)]
        have hpi_sq : ((Real.pi : ℂ) / -(-(1 : ℂ))) ^ (1 / 2 : ℂ) *
            ((Real.pi : ℂ) / -(-(1 : ℂ))) ^ (1 / 2 : ℂ) = (Real.pi : ℂ) := by
          rw [neg_neg, div_one, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
          norm_num
        simp only [zero_pow two_ne_zero, zero_div, sub_zero, Complex.exp_zero, mul_one]
        rw [hpi_sq, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
      rw [hlhs] at havg
      have hre := congrArg Complex.re havg.symm
      rw [Complex.one_re, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at hre
      simpa [← Complex.ofReal_pow] using hre
    -- Since `P` is an orthogonal projection (`P* = P`, `P² = P`), `‖u - P u‖² = ‖u‖² - ‖P u‖² = 0`.
    have hP_sa : P.adjoint = P := by
      dsimp only [P]
      rw [secondQuantContraction_adjoint]
      congr 1
      exact projOrthoUnit_selfAdjoint f
    have hP_sq : P.comp P = P := by
      dsimp only [P]
      rw [← secondQuantContraction_comp]
      congr 1
      exact projOrthoUnit_idempotent hf
    have hdiff_sq : ‖u - P u‖ ^ 2 = 0 := by
      have h1 := norm_sub_sq (𝕜 := ℂ) u (P u)
      have hcross : ⟪u, P u⟫_ℂ = (‖P u‖ : ℂ) ^ 2 := by
        have hPP : P (P u) = P u := congrArg (fun T : FockSpace ℌ →L[ℂ] FockSpace ℌ => T u) hP_sq
        calc ⟪u, P u⟫_ℂ = ⟪u, P (P u)⟫_ℂ := by rw [hPP]
          _ = ⟪P.adjoint u, P u⟫_ℂ := (ContinuousLinearMap.adjoint_inner_left P (P u) u).symm
          _ = ⟪P u, P u⟫_ℂ := by rw [hP_sa]
          _ = (‖P u‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (P u)
      rw [RCLike.re_to_complex, hcross, ← Complex.ofReal_pow, Complex.ofReal_re, hu, hnormP] at h1
      linarith
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))).symm
  -- Every positive sector `u (n + 1)` vanishes because `⟪symPow (n + 1) g, u (n + 1)⟫ = 0` for all `g`.
  have hzero : ∀ n : ℕ, u (n + 1) = 0 := by
    intro n
    refine eq_of_inner_symPow_right fun g => ?_
    apply (starRingEnd ℂ).injective
    simp only [inner_conj_symm, inner_zero_right]
    by_cases hg : g = 0
    · subst hg
      have h0 : SymHilbert.symPow (n + 1) (0 : ℌ) = 0 := by
        have := SymHilbert.symPow_smul (n + 1) (0 : ℂ) (0 : ℌ)
        simpa [zero_pow (Nat.succ_ne_zero n)] using this
      rw [h0, inner_zero_left]
    · set f : ℌ := ((‖g‖ : ℂ)⁻¹) • g
      have hf : ‖f‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg g),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)]
      have hsec : SymHilbert.map (n + 1) (projOrthoUnit f) (u (n + 1)) = u (n + 1) := by
        have h1 := congrArg (fun ψ : FockSpace ℌ => ψ (n + 1)) (hfix f hf)
        rwa [secondQuantContraction_apply] at h1
      have hPg : projOrthoUnit f g = 0 := by
        have hg_eq : g = (‖g‖ : ℂ) • f := by
          dsimp only [f]
          rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hg)),
            one_smul]
        rw [hg_eq, projOrthoUnit_apply_smul hf]
      calc ⟪SymHilbert.symPow (n + 1) g, u (n + 1)⟫_ℂ
          = ⟪SymHilbert.symPow (n + 1) g, SymHilbert.map (n + 1) (projOrthoUnit f) (u (n + 1))⟫_ℂ := by
            rw [hsec]
        _ = ⟪(SymHilbert.map (n + 1) (projOrthoUnit f)).adjoint (SymHilbert.symPow (n + 1) g),
              u (n + 1)⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
        _ = ⟪SymHilbert.map (n + 1) (projOrthoUnit f) (SymHilbert.symPow (n + 1) g), u (n + 1)⟫_ℂ := by
            rw [SymHilbert.map_adjoint, projOrthoUnit_selfAdjoint f]
        _ = ⟪SymHilbert.symPow (n + 1) (projOrthoUnit f g), u (n + 1)⟫_ℂ := by
            rw [SymHilbert.map_symPow]
        _ = 0 := by
            rw [hPg]
            have h0 : SymHilbert.symPow (n + 1) (0 : ℌ) = 0 := by
              have := SymHilbert.symPow_smul (n + 1) (0 : ℂ) (0 : ℌ)
              simpa [zero_pow (Nat.succ_ne_zero n)] using this
            rw [h0, inner_zero_left]
  set c : ℂ := SymHilbert.equivZero ℌ (u 0)
  have hu_eq : u = c • vacuum ℌ := by
    refine lp.ext (funext fun n => ?_)
    cases n with
    | zero =>
      change u 0 = c • SymHilbert.vacuumZero ℌ
      apply (SymHilbert.equivZero ℌ).injective
      rw [map_smul, SymHilbert.equivZero_vacuumZero, smul_eq_mul, mul_one]
    | succ k =>
      change u (k + 1) = c • vacuum ℌ (k + 1)
      rw [hzero k, vacuum_apply_succ, smul_zero]
  refine ⟨c, ?_, hu_eq⟩
  have h1 : ‖u‖ = ‖c‖ := by rw [hu_eq, norm_smul, norm_vacuum, mul_one]
  linarith

end WeylIrreducibility

/-! ### Section 5: 1D Segal–Bargmann Identity and Pair-Exponential States (`pairExpState`) -/

section PairExponentialStates

/-! #### 1D Segal–Bargmann resolution of identity and single-mode squeezed vacuum -/

/-- Exact 1D Segal–Bargmann identity on exponential vectors in `FockSpace ℂ`:
`π⁻¹ ∬_{ℝ²} ⟪expVec a, coherentState (x + i y)⟫ ⟪coherentState (x + i y), expVec b⟫ dy dx = ⟪expVec a, expVec b⟫`. -/
private lemma segalBargmann1D_expVec (a b : ℂ) :
    (Real.pi : ℂ)⁻¹ *
      ∫ x : ℝ, ∫ y : ℝ,
        ⟪expVec a, coherentState ((x : ℂ) + (y : ℂ) * Complex.I)⟫_ℂ *
          ⟪coherentState ((x : ℂ) + (y : ℂ) * Complex.I), expVec b⟫_ℂ =
      ⟪expVec a, expVec b⟫_ℂ := by
  have hint : ∀ x y : ℝ,
      ⟪expVec a, coherentState ((x : ℂ) + (y : ℂ) * Complex.I)⟫_ℂ *
        ⟪coherentState ((x : ℂ) + (y : ℂ) * Complex.I), expVec b⟫_ℂ =
      Complex.exp (-(1 : ℂ) * (x : ℂ) ^ 2 + (starRingEnd ℂ a + b) * (x : ℂ) + 0) *
        Complex.exp (-(1 : ℂ) * (y : ℂ) ^ 2 + (Complex.I * (starRingEnd ℂ a - b)) * (y : ℂ) + 0) :=
    fun x y => by
      rw [coherentState_eq, inner_smul_right, inner_smul_left, inner_expVec, inner_expVec]
      have hnsq : (‖(x : ℂ) + (y : ℂ) * Complex.I‖ : ℝ) ^ 2 = x ^ 2 + y ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
      have hnsqC : (‖(x : ℂ) + (y : ℂ) * Complex.I‖ : ℂ) ^ 2 = (x : ℂ) ^ 2 + (y : ℂ) ^ 2 := by
        exact_mod_cast hnsq
      have hconj : starRingEnd ℂ (Complex.exp (-((‖(x : ℂ) + (y : ℂ) * Complex.I‖ : ℂ) ^ 2 / 2))) =
          Complex.exp (-(((x : ℂ) ^ 2 + (y : ℂ) ^ 2) / 2)) := by
        rw [hnsqC, ← Complex.exp_conj]
        congr 1
        simp [map_neg, map_div₀, map_add, map_pow, Complex.conj_ofReal, map_ofNat]
      have h1 : ⟪a, (x : ℂ) + (y : ℂ) * Complex.I⟫_ℂ =
          starRingEnd ℂ a * ((x : ℂ) + (y : ℂ) * Complex.I) := by
        simp [RCLike.inner_apply, mul_comm]
      have h2 : ⟪(x : ℂ) + (y : ℂ) * Complex.I, b⟫_ℂ =
          ((x : ℂ) - (y : ℂ) * Complex.I) * b := by
        simp [RCLike.inner_apply, mul_comm, sub_eq_add_neg]
      rw [hconj, hnsqC, h1, h2]
      calc Complex.exp (-(((x : ℂ) ^ 2 + (y : ℂ) ^ 2) / 2)) *
              Complex.exp (starRingEnd ℂ a * ((x : ℂ) + (y : ℂ) * Complex.I)) *
            (Complex.exp (-(((x : ℂ) ^ 2 + (y : ℂ) ^ 2) / 2)) *
              Complex.exp (((x : ℂ) - (y : ℂ) * Complex.I) * b))
          = Complex.exp ((-(((x : ℂ) ^ 2 + (y : ℂ) ^ 2) / 2) +
                starRingEnd ℂ a * ((x : ℂ) + (y : ℂ) * Complex.I)) +
              (-(((x : ℂ) ^ 2 + (y : ℂ) ^ 2) / 2) +
                ((x : ℂ) - (y : ℂ) * Complex.I) * b)) := by
              rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        _ = Complex.exp ((-(1 : ℂ) * (x : ℂ) ^ 2 + (starRingEnd ℂ a + b) * (x : ℂ) + 0) +
              (-(1 : ℂ) * (y : ℂ) ^ 2 + Complex.I * (starRingEnd ℂ a - b) * (y : ℂ) + 0)) := by
              congr 1; ring
        _ = _ := Complex.exp_add _ _
  simp_rw [hint, integral_const_mul, integral_mul_const,
    integral_cexp_quadratic (show (-(1 : ℂ)).re < 0 by norm_num)]
  have hpi_sq : ((Real.pi : ℂ) / -(-(1 : ℂ))) ^ (1 / 2 : ℂ) *
      ((Real.pi : ℂ) / -(-(1 : ℂ))) ^ (1 / 2 : ℂ) = (Real.pi : ℂ) := by
    rw [neg_neg, div_one, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
    norm_num
  rw [inner_expVec]
  have hab : ⟪a, b⟫_ℂ = starRingEnd ℂ a * b := by simp [RCLike.inner_apply, mul_comm]
  rw [hab]
  calc (Real.pi : ℂ)⁻¹ *
        (((Real.pi : ℂ) / -(-(1 : ℂ))) ^ (1 / 2 : ℂ) *
          Complex.exp (0 - (starRingEnd ℂ a + b) ^ 2 / (4 * -(1 : ℂ))) *
          (((Real.pi : ℂ) / -(-(1 : ℂ))) ^ (1 / 2 : ℂ) *
            Complex.exp (0 - (Complex.I * (starRingEnd ℂ a - b)) ^ 2 / (4 * -(1 : ℂ)))))
      = ((Real.pi : ℂ)⁻¹ *
          (((Real.pi : ℂ) / -(-(1 : ℂ))) ^ (1 / 2 : ℂ) *
            ((Real.pi : ℂ) / -(-(1 : ℂ))) ^ (1 / 2 : ℂ))) *
          Complex.exp ((0 - (starRingEnd ℂ a + b) ^ 2 / (4 * -(1 : ℂ))) +
            (0 - (Complex.I * (starRingEnd ℂ a - b)) ^ 2 / (4 * -(1 : ℂ)))) := by
          rw [Complex.exp_add]; ring
    _ = 1 * Complex.exp (starRingEnd ℂ a * b) := by
        rw [hpi_sq, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
        congr 2
        rw [mul_pow, Complex.I_sq]; ring
    _ = Complex.exp (starRingEnd ℂ a * b) := one_mul _

/-- Segal–Bargmann linear isometry `FockSpace ℂ →ₗᵢ[ℂ] L²(ℝ × ℝ; ℂ)` sending
`ψ ↦ (p ↦ π^{-1/2} ⟪coherentState (p.1 + i p.2), ψ⟫_ℂ)`. -/
private def segalBargmannExpLp (a : ℂ) : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
  MemLp.toLp (fun p : ℝ × ℝ =>
      ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ *
        ⟪coherentState ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I), expVec a⟫_ℂ)
    (by
      have hcont : Continuous (fun p : ℝ × ℝ =>
          ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ *
            ⟪coherentState ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I), expVec a⟫_ℂ) := by
        have hc1 : Continuous (fun p : ℝ × ℝ => coherentState ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) :=
          (continuous_weylOp_apply (vacuum ℂ)).comp (by fun_prop)
        exact continuous_const.mul (hc1.inner continuous_const)
      rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
      have hnorm : ∀ p : ℝ × ℝ,
          ‖((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ *
            ⟪coherentState ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I), expVec a⟫_ℂ‖ ^ 2 =
          Real.pi⁻¹ * Real.exp (-(p.1 - a.re) ^ 2 + a.re ^ 2) *
            Real.exp (-(p.2 - a.im) ^ 2 + a.im ^ 2) := fun p => by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, inv_pow, Real.sq_sqrt Real.pi_pos.le, coherentState_eq, inner_smul_left,
          inner_expVec, norm_mul, Complex.norm_conj, Complex.norm_exp, Complex.norm_exp]
        have hnsq : (‖(p.1 : ℂ) + (p.2 : ℂ) * Complex.I‖ : ℝ) ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
        have hre1 : (-((‖(p.1 : ℂ) + (p.2 : ℂ) * Complex.I‖ : ℂ) ^ 2 / 2)).re =
            -(p.1 ^ 2 + p.2 ^ 2) / 2 := by
          have hnsqC : (‖(p.1 : ℂ) + (p.2 : ℂ) * Complex.I‖ : ℂ) ^ 2 = (p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2 := by
            exact_mod_cast hnsq
          rw [hnsqC]
          simp [Complex.neg_re, Complex.div_ofNat_re, Complex.add_re, sq]
          ring
        have hre2 : (⟪(p.1 : ℂ) + (p.2 : ℂ) * Complex.I, a⟫_ℂ).re = p.1 * a.re + p.2 * a.im := by
          simp [RCLike.inner_apply, Complex.mul_re]
          ring
        rw [hre1, hre2, ← Real.exp_add, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
        congr 2
        push_cast
        ring
      simp_rw [hnorm]
      have hx : Integrable (fun x : ℝ => Real.exp (-(x - a.re) ^ 2 + a.re ^ 2)) := by
        have h1 := (integrable_exp_neg_mul_sq one_pos).comp_sub_right a.re
        have h2 := h1.mul_const (Real.exp (a.re ^ 2))
        refine h2.congr (Eventually.of_forall fun x => ?_)
        dsimp only [Function.comp_def]
        rw [← Real.exp_add]; congr 1; ring
      have hy : Integrable (fun y : ℝ => Real.exp (-(y - a.im) ^ 2 + a.im ^ 2)) := by
        have h1 := (integrable_exp_neg_mul_sq one_pos).comp_sub_right a.im
        have h2 := h1.mul_const (Real.exp (a.im ^ 2))
        refine h2.congr (Eventually.of_forall fun y => ?_)
        dsimp only [Function.comp_def]
        rw [← Real.exp_add]; congr 1; ring
      have hprod := hx.mul_prod hy
      refine (hprod.const_mul Real.pi⁻¹).congr (Eventually.of_forall fun p => ?_)
      ring)

private lemma inner_segalBargmannExpLp (a b : ℂ) :
    ⟪segalBargmannExpLp a, segalBargmannExpLp b⟫_ℂ = ⟪expVec a, expVec b⟫_ℂ := by
  rw [L2.inner_def]
  have hae : (fun p : ℝ × ℝ => ⟪segalBargmannExpLp a p, segalBargmannExpLp b p⟫_ℂ) =ᵐ[volume]
      fun p : ℝ × ℝ =>
        (Real.pi : ℂ)⁻¹ *
          (⟪expVec a, coherentState ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)⟫_ℂ *
            ⟪coherentState ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I), expVec b⟫_ℂ) := by
    filter_upwards [MemLp.coeFn_toLp (f := fun p : ℝ × ℝ =>
        ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ *
          ⟪coherentState ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I), expVec a⟫_ℂ) _,
      MemLp.coeFn_toLp (f := fun p : ℝ × ℝ =>
        ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ *
          ⟪coherentState ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I), expVec b⟫_ℂ) _] with p hp1 hp2
    dsimp only [segalBargmannExpLp]
    rw [hp1, hp2, RCLike.inner_apply]
    simp only [map_mul, map_inv₀, Complex.conj_ofReal, inner_conj_symm]
    have hsq : ((Real.sqrt Real.pi : ℝ) : ℂ) * ((Real.sqrt Real.pi : ℝ) : ℂ) = (Real.pi : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
    have hinv : ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ * ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ =
        (Real.pi : ℂ)⁻¹ := by
      rw [← mul_inv, hsq]
    calc ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ *
            ⟪coherentState ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I), expVec b⟫_ℂ *
          (((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ *
            ⟪expVec a, coherentState ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)⟫_ℂ)
        = (((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ * ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹) *
            (⟪expVec a, coherentState ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)⟫_ℂ *
              ⟪coherentState ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I), expVec b⟫_ℂ) := by ring
      _ = _ := by rw [hinv]
  have hint_prod : Integrable (fun p : ℝ × ℝ =>
      (Real.pi : ℂ)⁻¹ *
        (⟪expVec a, coherentState ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)⟫_ℂ *
          ⟪coherentState ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I), expVec b⟫_ℂ)) volume :=
    (L2.integrable_inner (𝕜 := ℂ) (segalBargmannExpLp a) (segalBargmannExpLp b)).congr hae
  rw [integral_congr_ae hae, Measure.volume_eq_prod, integral_prod _ hint_prod]
  simp_rw [integral_const_mul]
  exact segalBargmann1D_expVec a b

/-- The 1D Segal–Bargmann linear isometry `FockSpace ℂ →ₗᵢ[ℂ] L²(ℝ × ℝ; ℂ)`. -/
private def segalBargmann1D : FockSpace ℂ →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
  linearIsometryOfInner expVec segalBargmannExpLp (dense_span_expVec ℂ) inner_segalBargmannExpLp

private lemma segalBargmann1D_coeFn_ae (ψ : FockSpace ℂ) :
    (segalBargmann1D ψ : ℝ × ℝ → ℂ) =ᵐ[volume]
      fun p : ℝ × ℝ =>
        ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ *
          ⟪coherentState ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I), ψ⟫_ℂ := by
  have hspan : ∀ φ ∈ Submodule.span ℂ (Set.range (expVec (ℌ := ℂ))),
      (segalBargmann1D φ : ℝ × ℝ → ℂ) =ᵐ[volume]
        fun p : ℝ × ℝ =>
          ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ *
            ⟪coherentState ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I), φ⟫_ℂ := by
    intro φ hφ
    induction hφ using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨a, rfl⟩
      have h1 : segalBargmann1D (expVec a) = segalBargmannExpLp a :=
        linearIsometryOfInner_apply expVec segalBargmannExpLp (dense_span_expVec ℂ)
          inner_segalBargmannExpLp a
      rw [h1]
      exact MemLp.coeFn_toLp _
    | zero =>
      rw [map_zero]
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (ℝ × ℝ))] with p _
      simp
    | add u v _ _ hu hv =>
      rw [map_add]
      filter_upwards [Lp.coeFn_add (segalBargmann1D u) (segalBargmann1D v), hu, hv] with p hp1 hp2 hp3
      simp only [Pi.add_apply] at hp1
      rw [hp1, hp2, hp3, inner_add_right, mul_add]
    | smul c u _ hu =>
      rw [map_smul]
      filter_upwards [Lp.coeFn_smul c (segalBargmann1D u), hu] with p hp1 hp2
      simp only [Pi.smul_apply, smul_eq_mul] at hp1
      rw [hp1, hp2, inner_smul_right]; ring
  have hmem : ψ ∈ closure (Submodule.span ℂ (Set.range (expVec (ℌ := ℂ))) : Set (FockSpace ℂ)) := by
    have htop : ((Submodule.span ℂ (Set.range (expVec (ℌ := ℂ)))).topologicalClosure :
        Set (FockSpace ℂ)) = Set.univ := by rw [dense_span_expVec ℂ]; rfl
    have : closure (Submodule.span ℂ (Set.range (expVec (ℌ := ℂ))) : Set (FockSpace ℂ)) =
        Set.univ := htop
    rw [this]; trivial
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp hmem
  have hL2 : Tendsto (fun k => segalBargmann1D (u k)) atTop (𝓝 (segalBargmann1D ψ)) :=
    (segalBargmann1D.continuous.tendsto ψ).comp hu_tend
  have hmeas : TendstoInMeasure volume (fun k => (segalBargmann1D (u k) : ℝ × ℝ → ℂ)) atTop
      (segalBargmann1D ψ : ℝ × ℝ → ℂ) :=
    tendstoInMeasure_of_tendsto_Lp hL2
  obtain ⟨ns, hns_mono, hns_ae⟩ := hmeas.exists_seq_tendsto_ae
  have hall : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)),
      ∀ k : ℕ, (segalBargmann1D (u (ns k)) : ℝ × ℝ → ℂ) p =
        ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ *
          ⟪coherentState ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I), u (ns k)⟫_ℂ :=
    ae_all_iff.mpr fun k => hspan (u (ns k)) (hu_mem (ns k))
  filter_upwards [hns_ae, hall] with p hp_lim hp_eq
  have hpt : Tendsto (fun k =>
      ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ *
        ⟪coherentState ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I), u (ns k)⟫_ℂ) atTop
      (𝓝 (((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ *
        ⟪coherentState ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I), ψ⟫_ℂ)) :=
    (continuous_const.mul (continuous_const.inner continuous_id)).continuousAt.tendsto.comp
      (hu_tend.comp hns_mono.tendsto_atTop)
  have hp_lim' : Tendsto (fun k =>
      ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ *
        ⟪coherentState ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I), u (ns k)⟫_ℂ) atTop
      (𝓝 ((segalBargmann1D ψ : ℝ × ℝ → ℂ) p)) :=
    hp_lim.congr fun k => hp_eq k
  exact tendsto_nhds_unique hp_lim' hpt

/-- **1D Segal–Bargmann Resolution of Identity** for ALL `u, v ∈ FockSpace ℂ`:
`⟪u, v⟫ = π⁻¹ ∫_ℝ ∫_ℝ ⟪u, coherentState (x + i y)⟫ ⟪coherentState (x + i y), v⟫ dy dx`. -/
theorem inner_eq_segalBargmann1D (u v : FockSpace ℂ) :
    ⟪u, v⟫_ℂ =
      (Real.pi : ℂ)⁻¹ *
        ∫ x : ℝ, ∫ y : ℝ,
          ⟪u, coherentState ((x : ℂ) + (y : ℂ) * Complex.I)⟫_ℂ *
            ⟪coherentState ((x : ℂ) + (y : ℂ) * Complex.I), v⟫_ℂ := by
  rw [← segalBargmann1D.inner_map_map u v, L2.inner_def]
  have hae : (fun p : ℝ × ℝ => ⟪segalBargmann1D u p, segalBargmann1D v p⟫_ℂ) =ᵐ[volume]
      fun p : ℝ × ℝ =>
        (Real.pi : ℂ)⁻¹ *
          (⟪u, coherentState ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)⟫_ℂ *
            ⟪coherentState ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I), v⟫_ℂ) := by
    filter_upwards [segalBargmann1D_coeFn_ae u, segalBargmann1D_coeFn_ae v] with p hp1 hp2
    rw [hp1, hp2, RCLike.inner_apply]
    simp only [map_mul, map_inv₀, Complex.conj_ofReal, inner_conj_symm]
    have hsq : ((Real.sqrt Real.pi : ℝ) : ℂ) * ((Real.sqrt Real.pi : ℝ) : ℂ) = (Real.pi : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
    have hinv : ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ * ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ =
        (Real.pi : ℂ)⁻¹ := by
      rw [← mul_inv, hsq]
    calc ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ *
            ⟪coherentState ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I), v⟫_ℂ *
          (((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ *
            ⟪u, coherentState ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)⟫_ℂ)
        = (((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ * ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹) *
            (⟪u, coherentState ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)⟫_ℂ *
              ⟪coherentState ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I), v⟫_ℂ) := by ring
      _ = _ := by rw [hinv]
  have hint_prod : Integrable (fun p : ℝ × ℝ =>
      (Real.pi : ℂ)⁻¹ *
        (⟪u, coherentState ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)⟫_ℂ *
          ⟪coherentState ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I), v⟫_ℂ)) volume :=
    (L2.integrable_inner (𝕜 := ℂ) (segalBargmann1D u) (segalBargmann1D v)).congr hae
  rw [integral_congr_ae hae, Measure.volume_eq_prod, integral_prod _ hint_prod]
  simp_rw [integral_const_mul]

/-- Raw sector sequence of the pair-exponential vector `exp(+½ a*⊗a*(K)) Ω`
defined by two-step recursion (zero in all odd sectors, `(2^m m!)⁻¹ (a*⊗a*(K))^m Ω₀` in sector `2m`). -/
def pairExpSeq {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (K : HilbertTensor ℌ ℌ) : (n : ℕ) → SymHilbert n ℌ
  | 0 => SymHilbert.vacuumZero ℌ
  | 1 => 0
  | k + 2 =>
      ((2 * ((k / 2 + 1 : ℕ) : ℝ) : ℂ)⁻¹) • pairCreateSector k K (pairExpSeq K k)

lemma pairExpSeq_zero {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (K : HilbertTensor ℌ ℌ) : pairExpSeq K 0 = SymHilbert.vacuumZero ℌ := rfl

lemma pairExpSeq_odd {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (K : HilbertTensor ℌ ℌ) (m : ℕ) : pairExpSeq K (2 * m + 1) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change ((2 * (((2 * m + 1) / 2 + 1 : ℕ) : ℝ) : ℂ)⁻¹) •
      pairCreateSector (2 * m + 1) K (pairExpSeq K (2 * m + 1)) = 0
    rw [ih, map_zero, smul_zero]

lemma pairExpSeq_even_succ {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (K : HilbertTensor ℌ ℌ) (m : ℕ) :
    pairExpSeq K (2 * (m + 1)) =
      ((2 * ((m + 1 : ℕ) : ℝ) : ℂ)⁻¹) • pairCreateSector (2 * m) K (pairExpSeq K (2 * m)) := by
  have hdiv : (2 * m) / 2 = m := Nat.mul_div_right m two_pos
  change ((2 * (((2 * m) / 2 + 1 : ℕ) : ℝ) : ℂ)⁻¹) •
    pairCreateSector (2 * m) K (pairExpSeq K (2 * m)) = _
  rw [hdiv]

lemma pairExpSeq_smul_even {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (c : ℂ) (K : HilbertTensor ℌ ℌ) (m : ℕ) :
    pairExpSeq (c • K) (2 * m) = c ^ m • pairExpSeq K (2 * m) := by
  induction m with
  | zero => simp [pairExpSeq_zero]
  | succ m ih =>
    rw [pairExpSeq_even_succ, pairExpSeq_even_succ, pairCreateSector_smul, ih]
    simp only [smul_apply, map_smul, smul_smul, pow_succ]
    congr 1; ring

private lemma continuous_const_smul_hilbert {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (c : ℂ) {f : X → E} (hf : Continuous f) :
    Continuous (fun x => c • f x) :=
  (c • ContinuousLinearMap.id ℂ E).continuous.comp hf

private lemma continuous_pairCreateSector_apply {ℌ : Type u} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ] (n : ℕ)
    {f : HilbertTensor ℌ ℌ → SymHilbert n ℌ} (hf : Continuous f) :
    Continuous (fun K : HilbertTensor ℌ ℌ => pairCreateSector n K (f K)) := by
  refine Metric.continuous_iff.mpr fun K₀ ε hε => ?_
  set C : ℝ := Real.sqrt (((n : ℕ) + 1 : ℝ) * ((n : ℕ) + 2 : ℝ))
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  set M : ℝ := C * (‖K₀‖ + ‖f K₀‖ + 1) + 1
  have hM : 0 < M := by positivity
  rcases Metric.continuous_iff.mp hf K₀ (ε / M) (div_pos hε hM) with ⟨δ₁, hδ₁, hδ₁_spec⟩
  refine ⟨min 1 (min δ₁ (ε / M)), lt_min one_pos (lt_min hδ₁ (div_pos hε hM)), fun K hK => ?_⟩
  have hK1 : ‖K - K₀‖ < 1 := by
    simpa [dist_eq_norm] using hK.trans_le (min_le_left _ _)
  have hKδ : dist K K₀ < δ₁ :=
    hK.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hd1 : ‖K - K₀‖ < ε / M := by
    simpa [dist_eq_norm] using hK.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hd2 : ‖f K - f K₀‖ < ε / M := by
    simpa [dist_eq_norm] using hδ₁_spec K hKδ
  have hK_le1 : ‖K‖ ≤ ‖K₀‖ + 1 := by
    have : ‖K‖ - ‖K₀‖ ≤ ‖K - K₀‖ := norm_sub_norm_le K K₀
    linarith
  have hsplit : pairCreateSector n K (f K) - pairCreateSector n K₀ (f K₀) =
      pairCreateSector n K (f K - f K₀) + pairCreateSector n (K - K₀) (f K₀) := by
    have hsubK : pairCreateSector n (K - K₀) =
        pairCreateSector n K - pairCreateSector n K₀ := by
      rw [sub_eq_add_neg, ← neg_one_smul ℂ K₀, pairCreateSector_add, pairCreateSector_smul,
        neg_one_smul, ← sub_eq_add_neg]
    rw [map_sub, hsubK]; simp only [sub_apply]; abel
  rw [dist_eq_norm, hsplit]
  have hb1 : ‖pairCreateSector n K (f K - f K₀)‖ ≤ C * ‖K‖ * ‖f K - f K₀‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_pairCreateSector_le n K) (norm_nonneg _))
  have hb2 : ‖pairCreateSector n (K - K₀) (f K₀)‖ ≤ C * ‖K - K₀‖ * ‖f K₀‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_pairCreateSector_le n (K - K₀)) (norm_nonneg _))
  calc ‖pairCreateSector n K (f K - f K₀) + pairCreateSector n (K - K₀) (f K₀)‖
      ≤ ‖pairCreateSector n K (f K - f K₀)‖ + ‖pairCreateSector n (K - K₀) (f K₀)‖ :=
        norm_add_le _ _
    _ ≤ C * ‖K‖ * ‖f K - f K₀‖ + C * ‖K - K₀‖ * ‖f K₀‖ := add_le_add hb1 hb2
    _ ≤ C * (‖K₀‖ + 1) * (ε / M) + C * (ε / M) * ‖f K₀‖ := by
        have h1 : C * ‖K‖ * ‖f K - f K₀‖ ≤ C * (‖K₀‖ + 1) * (ε / M) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hK_le1 hC) hd2.le
            (norm_nonneg _) (by positivity)
        have h2 : C * ‖K - K₀‖ * ‖f K₀‖ ≤ C * (ε / M) * ‖f K₀‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd1.le hC) (norm_nonneg _)
        exact add_le_add h1 h2
    _ = (C * (‖K₀‖ + ‖f K₀‖ + 1)) * (ε / M) := by ring
    _ < M * (ε / M) := by
        refine mul_lt_mul_of_pos_right ?_ (div_pos hε hM)
        dsimp only [M]; linarith
    _ = ε := mul_div_cancel₀ ε hM.ne'

lemma continuous_pairExpSeq {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (n : ℕ) :
    Continuous (fun K : HilbertTensor ℌ ℌ => pairExpSeq K n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact continuous_const
    | 1 => exact continuous_const
    | n + 2 =>
      have hrec : (fun K : HilbertTensor ℌ ℌ => pairExpSeq K (n + 2)) =
          fun K => ((2 * ((n / 2 + 1 : ℕ) : ℝ) : ℂ)⁻¹) • pairCreateSector n K (pairExpSeq K n) :=
        rfl
      rw [hrec]
      exact continuous_const_smul_hilbert (X := HilbertTensor ℌ ℌ) (E := SymHilbert (n + 2) ℌ) _
        (continuous_pairCreateSector_apply n (ih n (by omega)))

lemma inner_pairExpSeq_expVec_even {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (K : HilbertTensor ℌ ℌ) (g : ℌ) (m : ℕ) :
    ⟪pairExpSeq K (2 * m), expVec g (2 * m)⟫_ℂ =
      ((2 ^ m * (Nat.factorial m : ℝ) : ℂ)⁻¹) * (⟪K, tmulHilbert g g⟫_ℂ) ^ m := by
  induction m with
  | zero =>
    change ⟪SymHilbert.vacuumZero ℌ, expVec g 0⟫_ℂ =
      ((2 ^ 0 * (Nat.factorial 0 : ℝ) : ℂ)⁻¹) * (⟪K, tmulHilbert g g⟫_ℂ) ^ 0
    rw [expVec_apply]
    simp only [Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, inv_one,
      one_smul, SymHilbert.symPow_zero_eq_vacuumZero, pow_zero, mul_one]
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), SymHilbert.norm_vacuumZero]
    simp
  | succ m ih =>
    change ⟪pairExpSeq K (2 * m + 2), expVec g (2 * m + 2)⟫_ℂ = _
    have hstep : pairExpSeq K (2 * m + 2) =
        ((2 * ((m + 1 : ℕ) : ℝ) : ℂ)⁻¹) • pairCreateSector (2 * m) K (pairExpSeq K (2 * m)) :=
      pairExpSeq_even_succ K m
    rw [hstep, inner_smul_left, inner_pairCreateSector_left, expVec_apply,
      map_smul, pairAnnihilateSector_symPow, smul_smul, inner_smul_right]
    have hfac : ((Nat.factorial (2 * m + 2) : ℝ)) =
        (((2 * m : ℕ) + 1 : ℝ) * ((2 * m : ℕ) + 2 : ℝ)) * (Nat.factorial (2 * m) : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hsq : (Real.sqrt (Nat.factorial (2 * m + 2) : ℝ) : ℂ) =
        (Real.sqrt (((2 * m : ℕ) + 1 : ℝ) * ((2 * m : ℕ) + 2 : ℝ)) : ℂ) *
          (Real.sqrt (Nat.factorial (2 * m) : ℝ) : ℂ) := by
      rw [hfac, Real.sqrt_mul (by positivity), Complex.ofReal_mul]
    have hne : (Real.sqrt (((2 * m : ℕ) + 1 : ℝ) * ((2 * m : ℕ) + 2 : ℝ)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    have hcoeff : ((Real.sqrt (Nat.factorial (2 * m + 2) : ℝ) : ℂ)⁻¹) *
        ((Real.sqrt (((2 * m : ℕ) + 1 : ℝ) * ((2 * m : ℕ) + 2 : ℝ)) : ℂ) *
          ⟪K, tmulHilbert g g⟫_ℂ) =
        ⟪K, tmulHilbert g g⟫_ℂ * ((Real.sqrt (Nat.factorial (2 * m) : ℝ) : ℂ)⁻¹) := by
      rw [hsq, mul_inv]; field_simp [hne]
    rw [hcoeff, mul_assoc, ← inner_smul_right (y := SymHilbert.symPow (2 * m) g), ← expVec_apply, ih]
    have hconj : starRingEnd ℂ ((2 * ((m + 1 : ℕ) : ℝ) : ℂ)⁻¹) =
        ((2 * ((m + 1 : ℕ) : ℝ) : ℂ)⁻¹) := by
      simp [map_inv₀, map_mul, map_ofNat]
    rw [hconj, pow_succ, pow_succ, Nat.factorial_succ]
    push_cast
    have hne2 : (2 : ℂ) ≠ 0 := by norm_num
    have hne2m : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero m hne2
    have hnem : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
    have hnefac : (Nat.factorial m : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero m)
    field_simp [hne2, hne2m, hnem, hnefac]

/-- Helper: a sequence supported only on even indices is summable iff its even subsequence is,
with the same `tsum`. -/
private lemma hasSum_of_even_zero_odd {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] {a : ℕ → α} (hodd : ∀ m : ℕ, a (2 * m + 1) = 0)
    {s : α} (heven : HasSum (fun m : ℕ => a (2 * m)) s) : HasSum a s := by
  have h1 : HasSum (fun m : ℕ => a (2 * m + 1)) 0 := by
    simp only [hodd]; exact hasSum_zero
  have h := HasSum.even_add_odd heven h1
  rwa [add_zero] at h

/-- Inner product of any pair-exponential Fock vector `ψ` (having sectors `pairExpSeq K n`) with
every exponential vector `expVec g` equals `exp(½ ⟪K, g ⊗̂ g⟫)`. -/
theorem inner_pairExp_expVec {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (K : HilbertTensor ℌ ℌ) (hK : Memℓp (pairExpSeq K) 2) (g : ℌ) :
    ⟪(⟨pairExpSeq K, hK⟩ : FockSpace ℌ), expVec g⟫_ℂ =
      Complex.exp ((2 : ℂ)⁻¹ * ⟪K, tmulHilbert g g⟫_ℂ) := by
  rw [lp.inner_eq_tsum]
  let a : ℕ → ℂ := fun n => ⟪pairExpSeq K n, expVec g n⟫_ℂ
  change ∑' n : ℕ, a n = _
  have hodd : ∀ m : ℕ, a (2 * m + 1) = 0 := fun m => by
    dsimp only [a]; rw [pairExpSeq_odd, inner_zero_left]
  have heven_eq : (fun m : ℕ => a (2 * m)) =
      fun m : ℕ => ((2 : ℂ)⁻¹ * ⟪K, tmulHilbert g g⟫_ℂ) ^ m / (Nat.factorial m : ℂ) := by
    funext m
    dsimp only [a]
    rw [inner_pairExpSeq_expVec_even, mul_pow, inv_pow, mul_inv, div_eq_mul_inv]
    push_cast
    ring
  have hhas_even : HasSum (fun m : ℕ => a (2 * m)) (Complex.exp ((2 : ℂ)⁻¹ * ⟪K, tmulHilbert g g⟫_ℂ)) := by
    rw [heven_eq, Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp ((2 : ℂ)⁻¹ * ⟪K, tmulHilbert g g⟫_ℂ)
  exact (hasSum_of_even_zero_odd hodd hhas_even).tsum_eq

/-- Helper: `(2m)! / (4^m (m!)²) ≤ 1` for all `m : ℕ`. -/
private lemma central_binom_div_four_pow_le_one (m : ℕ) :
    (Nat.factorial (2 * m) : ℝ) / ((4 : ℝ) ^ m * (Nat.factorial m : ℝ) ^ 2) ≤ 1 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hfac2 : (Nat.factorial (2 * (m + 1)) : ℝ) =
        (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1) * (Nat.factorial (2 * m) : ℝ) := by
      have h : 2 * (m + 1) = (2 * m) + 2 := by ring
      rw [h, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hfac1 : (Nat.factorial (m + 1) : ℝ) = ((m : ℝ) + 1) * (Nat.factorial m : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hstep : (Nat.factorial (2 * (m + 1)) : ℝ) /
          ((4 : ℝ) ^ (m + 1) * (Nat.factorial (m + 1) : ℝ) ^ 2) =
        ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) *
          ((Nat.factorial (2 * m) : ℝ) / ((4 : ℝ) ^ m * (Nat.factorial m : ℝ) ^ 2)) := by
      rw [hfac2, hfac1, pow_succ]
      have hne1 : (4 : ℝ) ^ m ≠ 0 := by positivity
      have hne2 : (Nat.factorial m : ℝ) ≠ 0 := by positivity
      have hne3 : ((m : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hne1, hne2, hne3]
      ring
    rw [hstep]
    have hrat : (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) *
            ((Nat.factorial (2 * m) : ℝ) / ((4 : ℝ) ^ m * (Nat.factorial m : ℝ) ^ 2))
        ≤ 1 * 1 := mul_le_mul hrat ih (by positivity) zero_le_one
      _ = 1 := one_mul 1

/-- 1D pair-exponential sequence for `r : ℝ` (`|r| < 1`) in `FockSpace ℂ` is square-summable. -/
private lemma pairExpSeq1D_mem_l2 {r : ℝ} (hr : |r| < 1) :
    Memℓp (pairExpSeq ((r : ℂ) • tmulHilbert (1 : ℂ) (1 : ℂ))) 2 := by
  set K : HilbertTensor ℂ ℂ := (r : ℂ) • tmulHilbert (1 : ℂ) (1 : ℂ)
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  -- Explicit formula for `pairExpSeq K (2 * m)`.
  have heven : ∀ m : ℕ,
      pairExpSeq K (2 * m) =
        (((r : ℂ) / 2) ^ m * (Real.sqrt (Nat.factorial (2 * m) : ℝ) : ℂ) /
          (Nat.factorial m : ℂ)) • SymHilbert.symPow (2 * m) (1 : ℂ) := by
    intro m
    induction m with
    | zero =>
      rw [pairExpSeq_zero]
      simp [SymHilbert.symPow_zero_eq_vacuumZero]
    | succ m ih =>
      rw [pairExpSeq_even_succ, ih, pairCreateSector_smul, pairCreateSector_tmulHilbert]
      simp only [smul_apply, ContinuousLinearMap.comp_apply, map_smul, createSector_symPow,
        smul_smul]
      congr 1
      have hfac2 : (Nat.factorial (2 * (m + 1)) : ℝ) =
          (((2 * m : ℕ) : ℝ) + 1) * ((((2 * m + 1 : ℕ) : ℝ) + 1)) * (Nat.factorial (2 * m) : ℝ) := by
        have h : 2 * (m + 1) = (2 * m) + 2 := by ring
        rw [h, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      have hsq : (Real.sqrt (Nat.factorial (2 * (m + 1)) : ℝ) : ℂ) =
          (Real.sqrt (((2 * m + 1 : ℕ) : ℝ) + 1) : ℂ) * (Real.sqrt (((2 * m : ℕ) : ℝ) + 1) : ℂ) *
            (Real.sqrt (Nat.factorial (2 * m) : ℝ) : ℂ) := by
        rw [hfac2, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Complex.ofReal_mul, Complex.ofReal_mul]; ring
      rw [hsq, pow_succ, Nat.factorial_succ]
      push_cast
      have hne1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
      have hne2 : (Nat.factorial m : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero m)
      field_simp [hne1, hne2]
  have hnorm_even : ∀ m : ℕ, ‖pairExpSeq K (2 * m)‖ ^ 2 ≤ (r ^ 2) ^ m := fun m => by
    rw [heven m, norm_smul, SymHilbert.norm_symPow, norm_one, one_pow, mul_one,
      norm_div, norm_mul, norm_pow, norm_div, Complex.norm_real, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_natCast,
      div_pow, mul_pow, pow_right_comm, div_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      Real.norm_eq_abs, sq_abs, div_pow]
    have h4 : ((2 : ℝ) ^ 2) ^ m = (4 : ℝ) ^ m := by norm_num
    rw [h4]
    calc ((r ^ 2) ^ m / (4 : ℝ) ^ m) * (Nat.factorial (2 * m) : ℝ) / (Nat.factorial m : ℝ) ^ 2
        = (r ^ 2) ^ m * ((Nat.factorial (2 * m) : ℝ) / ((4 : ℝ) ^ m * (Nat.factorial m : ℝ) ^ 2)) := by
          ring
      _ ≤ (r ^ 2) ^ m * 1 := mul_le_mul_of_nonneg_left (central_binom_div_four_pow_le_one m) (by positivity)
      _ = (r ^ 2) ^ m := mul_one _
  have hr2 : r ^ 2 < 1 := by nlinarith [abs_lt.mp hr]
  have hgeom : Summable fun m : ℕ => (r ^ 2) ^ m := summable_geometric_of_lt_one (sq_nonneg r) hr2
  let b : ℕ → ℝ := fun n => ‖pairExpSeq K n‖ ^ 2
  change Summable b
  have heven_s : Summable fun m : ℕ => b (2 * m) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hnorm_even hgeom
  have hodd0 : ∀ m : ℕ, b (2 * m + 1) = 0 := fun m => by
    dsimp only [b]; rw [pairExpSeq_odd, norm_zero, zero_pow two_ne_zero]
  exact (hasSum_of_even_zero_odd hodd0 heven_s.hasSum).summable

/-- Unnormalized 1D pair-exponential state `ψ_pair(r) = exp(+½ r a*²) Ω ∈ FockSpace ℂ` for `|r| < 1`. -/
def pairExp1D (r : ℝ) (hr : |r| < 1) : FockSpace ℂ :=
  ⟨pairExpSeq ((r : ℂ) • tmulHilbert (1 : ℂ) (1 : ℂ)), pairExpSeq1D_mem_l2 hr⟩

lemma inner_pairExp1D_expVec {r : ℝ} (hr : |r| < 1) (w : ℂ) :
    ⟪pairExp1D r hr, expVec w⟫_ℂ = Complex.exp (((r : ℂ) / 2) * w ^ 2) := by
  rw [pairExp1D, inner_pairExp_expVec, inner_smul_left, inner_tmulHilbert]
  congr 1
  simp only [Complex.conj_ofReal, RCLike.inner_apply, map_one, mul_one]
  ring

/-- **Exact 1D Squeezed-Vacuum Weyl Expectation & Normalization** (proved in one shot from the
1D Segal–Bargmann resolution of identity and Mathlib's `integral_cexp_quadratic`):
`⟪ψ_pair(r), W(z) ψ_pair(r)⟫ = (1 - r²)^{-1/2} exp(-|z - r z̄|² / (2 (1 - r²)))`. -/
theorem inner_pairExp1D_weylOp {r : ℝ} (hr : |r| < 1) (z : ℂ) :
    ⟪pairExp1D r hr, weylOp z (pairExp1D r hr)⟫_ℂ =
      (((1 - r ^ 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (-((‖z - (r : ℂ) * starRingEnd ℂ z‖ ^ 2 / (2 * (1 - r ^ 2)) : ℝ) : ℂ)) := by
  rw [inner_eq_segalBargmann1D]
  have h1mr : (0 : ℝ) < 1 - r := by linarith [(abs_lt.mp hr).2]
  have h1pr : (0 : ℝ) < 1 + r := by linarith [(abs_lt.mp hr).1]
  have h1mr2 : (0 : ℝ) < 1 - r ^ 2 := by nlinarith
  set a : ℝ := z.re
  set b : ℝ := z.im
  have hz_eq : z = (a : ℂ) + (b : ℂ) * Complex.I := (Complex.re_add_im z).symm
  have hintegrand : ∀ x y : ℝ,
      ⟪pairExp1D r hr, coherentState ((x : ℂ) + (y : ℂ) * Complex.I)⟫_ℂ *
        ⟪coherentState ((x : ℂ) + (y : ℂ) * Complex.I), weylOp z (pairExp1D r hr)⟫_ℂ =
      Complex.exp (-((1 - r : ℝ) : ℂ) * (x : ℂ) ^ 2 +
          (((1 - r : ℝ) * a + Complex.I * ((1 + r : ℝ) * b)) : ℂ) * (x : ℂ) +
          (-((a ^ 2 + b ^ 2 : ℝ) / 2 : ℂ) + ((r : ℂ) / 2) * ((a : ℂ) - (b : ℂ) * Complex.I) ^ 2)) *
        Complex.exp (-((1 + r : ℝ) : ℂ) * (y : ℂ) ^ 2 +
          (((1 + r : ℝ) * b - Complex.I * ((1 - r : ℝ) * a)) : ℂ) * (y : ℂ) + 0) :=
    fun x y => by
      set w : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
      have hw_nsq : (‖w‖ : ℂ) ^ 2 = (x : ℂ) ^ 2 + (y : ℂ) ^ 2 := by
        have h : (‖w‖ : ℝ) ^ 2 = x ^ 2 + y ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp [w, sq]
        exact_mod_cast h
      have hz_nsq : (‖z‖ : ℂ) ^ 2 = (a : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
        have h : (‖z‖ : ℝ) ^ 2 = a ^ 2 + b ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp [a, b, sq]
        exact_mod_cast h
      have hterm1 : ⟪pairExp1D r hr, coherentState w⟫_ℂ =
          Complex.exp (-(((x : ℂ) ^ 2 + (y : ℂ) ^ 2) / 2) + ((r : ℂ) / 2) * w ^ 2) := by
        rw [coherentState_eq, inner_smul_right, inner_pairExp1D_expVec hr w, hw_nsq, ← Complex.exp_add]
      have hterm2 : ⟪coherentState w, weylOp z (pairExp1D r hr)⟫_ℂ =
          Complex.exp (-(((x : ℂ) ^ 2 + (y : ℂ) ^ 2) / 2) - (((a : ℂ) ^ 2 + (b : ℂ) ^ 2) / 2) +
            z * starRingEnd ℂ w + ((r : ℂ) / 2) * (starRingEnd ℂ w - starRingEnd ℂ z) ^ 2) := by
        have hmove : ⟪coherentState w, weylOp z (pairExp1D r hr)⟫_ℂ =
            ⟪weylOp (-z) (coherentState w), pairExp1D r hr⟫_ℂ := by
          rw [← (weylOp z).inner_map_map (weylOp (-z) (coherentState w)), ← weylOp_symm z,
            LinearIsometryEquiv.apply_symm_apply]
        rw [hmove, coherentState_eq, map_smul, weylOp_apply_expVec, smul_smul, inner_smul_left,
          ← inner_conj_symm (expVec (w + -z)) (pairExp1D r hr), inner_pairExp1D_expVec hr (w + -z)]
        have hinner_zw : ⟪-z, w⟫_ℂ = -(starRingEnd ℂ z * w) := by
          simp [RCLike.inner_apply, mul_comm]
        rw [norm_neg, hw_nsq, hz_nsq, hinner_zw, sub_neg_eq_add, ← Complex.exp_add,
          ← Complex.exp_conj, ← Complex.exp_conj, ← Complex.exp_add]
        congr 1
        simp only [map_add, map_neg, map_div₀, map_mul, map_pow, Complex.conj_ofReal, map_ofNat,
          starRingEnd_self_apply]
        ring
      rw [hterm1, hterm2, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hcw : starRingEnd ℂ w = (x : ℂ) - (y : ℂ) * Complex.I := by
        simp [w, sub_eq_add_neg]
      have hcz : starRingEnd ℂ z = (a : ℂ) - (b : ℂ) * Complex.I := by
        rw [hz_eq]; simp [sub_eq_add_neg]
      rw [hcw, hcz, hz_eq]
      dsimp only [w]
      push_cast
      ring_nf
      simp only [Complex.I_sq]
      ring
  simp_rw [hintegrand, integral_const_mul, integral_mul_const]
  rw [integral_cexp_quadratic (show (-((1 + r : ℝ) : ℂ)).re < 0 by simp; linarith),
    integral_cexp_quadratic (show (-((1 - r : ℝ) : ℂ)).re < 0 by simp; linarith)]
  -- Simplify prefactors `π⁻¹ * (π / (1 - r))^{1/2} * (π / (1 + r))^{1/2} = (1 - r²)^{-1/2}`.
  have hpre : (Real.pi : ℂ)⁻¹ *
      (((Real.pi : ℂ) / -(-((1 - r : ℝ) : ℂ))) ^ (1 / 2 : ℂ) *
        ((Real.pi : ℂ) / -(-((1 + r : ℝ) : ℂ))) ^ (1 / 2 : ℂ)) =
      (((1 - r ^ 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [neg_neg, neg_neg]
    have hcp1 : ((Real.pi : ℂ) / ((1 - r : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
        ((Real.sqrt (Real.pi / (1 - r)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div, Real.sqrt_eq_rpow,
        Complex.ofReal_cpow (div_pos Real.pi_pos h1mr).le]
      norm_num
    have hcp2 : ((Real.pi : ℂ) / ((1 + r : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
        ((Real.sqrt (Real.pi / (1 + r)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div, Real.sqrt_eq_rpow,
        Complex.ofReal_cpow (div_pos Real.pi_pos h1pr).le]
      norm_num
    rw [hcp1, hcp2, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_inj]
    rw [← Real.sqrt_mul (div_pos Real.pi_pos h1mr).le]
    have hprod : (Real.pi / (1 - r)) * (Real.pi / (1 + r)) = Real.pi ^ 2 / (1 - r ^ 2) := by
      field_simp [h1mr.ne', h1pr.ne']; ring
    rw [hprod, Real.sqrt_div (sq_nonneg Real.pi), Real.sqrt_sq Real.pi_pos.le,
      mul_div_assoc', inv_mul_cancel₀ Real.pi_ne_zero, one_div, Real.sqrt_eq_rpow,
      ← Real.rpow_neg h1mr2.le]
  -- Simplify the combined exponent to `-|z - r z̄|² / (2 (1 - r²))`.
  have hnorm_zr : ‖z - (r : ℂ) * starRingEnd ℂ z‖ ^ 2 =
      ((1 - r) * a) ^ 2 + ((1 + r) * b) ^ 2 := by
    have heq : z - (r : ℂ) * starRingEnd ℂ z =
        (((1 - r) * a : ℝ) : ℂ) + (((1 + r) * b : ℝ) : ℂ) * Complex.I := by
      rw [hz_eq]; simp [sub_eq_add_neg]; ring
    rw [heq, Complex.sq_norm, Complex.normSq_apply]
    simp [sq]
  have hexp :
      ((-((a ^ 2 + b ^ 2 : ℝ) / 2 : ℂ) + ((r : ℂ) / 2) * ((a : ℂ) - (b : ℂ) * Complex.I) ^ 2) -
        (((1 - r : ℝ) * a + Complex.I * ((1 + r : ℝ) * b)) : ℂ) ^ 2 /
          (4 * -((1 - r : ℝ) : ℂ))) +
      (0 - (((1 + r : ℝ) * b - Complex.I * ((1 - r : ℝ) * a)) : ℂ) ^ 2 /
        (4 * -((1 + r : ℝ) : ℂ))) =
      -((‖z - (r : ℂ) * starRingEnd ℂ z‖ ^ 2 / (2 * (1 - r ^ 2)) : ℝ) : ℂ) := by
    rw [hnorm_zr]
    have hne1 : (1 : ℂ) - (r : ℂ) ≠ 0 := by exact_mod_cast h1mr.ne'
    have hne2 : (1 : ℂ) + (r : ℂ) ≠ 0 := by exact_mod_cast h1pr.ne'
    have hne3 : (1 : ℂ) - (r : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h1mr2.ne'
    push_cast
    field_simp [hne1, hne2, hne3]
    ring_nf
    simp only [Complex.I_sq]
    ring
  calc (Real.pi : ℂ)⁻¹ *
        (((Real.pi : ℂ) / -(-((1 - r : ℝ) : ℂ))) ^ (1 / 2 : ℂ) *
          Complex.exp ((-((a ^ 2 + b ^ 2 : ℝ) / 2 : ℂ) +
              ((r : ℂ) / 2) * ((a : ℂ) - (b : ℂ) * Complex.I) ^ 2) -
            (((1 - r : ℝ) * a + Complex.I * ((1 + r : ℝ) * b)) : ℂ) ^ 2 /
              (4 * -((1 - r : ℝ) : ℂ))) *
          (((Real.pi : ℂ) / -(-((1 + r : ℝ) : ℂ))) ^ (1 / 2 : ℂ) *
            Complex.exp (0 - (((1 + r : ℝ) * b - Complex.I * ((1 - r : ℝ) * a)) : ℂ) ^ 2 /
              (4 * -((1 + r : ℝ) : ℂ)))))
      = ((Real.pi : ℂ)⁻¹ *
          (((Real.pi : ℂ) / -(-((1 - r : ℝ) : ℂ))) ^ (1 / 2 : ℂ) *
            ((Real.pi : ℂ) / -(-((1 + r : ℝ) : ℂ))) ^ (1 / 2 : ℂ))) *
          Complex.exp (((-((a ^ 2 + b ^ 2 : ℝ) / 2 : ℂ) +
              ((r : ℂ) / 2) * ((a : ℂ) - (b : ℂ) * Complex.I) ^ 2) -
            (((1 - r : ℝ) * a + Complex.I * ((1 + r : ℝ) * b)) : ℂ) ^ 2 /
              (4 * -((1 - r : ℝ) : ℂ))) +
            (0 - (((1 + r : ℝ) * b - Complex.I * ((1 - r : ℝ) * a)) : ℂ) ^ 2 /
              (4 * -((1 + r : ℝ) : ℂ)))) := by
          rw [Complex.exp_add]; ring
    _ = _ := by rw [hpre, hexp]

lemma norm_pairExp1D_sq {r : ℝ} (hr : |r| < 1) :
    ‖pairExp1D r hr‖ ^ 2 = (1 - r ^ 2) ^ (-(1 / 2 : ℝ)) := by
  have h := inner_pairExp1D_weylOp hr 0
  simp only [weylOp_zero, LinearIsometryEquiv.coe_refl, id_eq, map_zero, mul_zero, sub_zero,
    norm_zero, zero_pow two_ne_zero, zero_div, Complex.ofReal_zero, neg_zero, Complex.exp_zero,
    mul_one] at h
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at h
  have hre := congrArg Complex.re h
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
  exact hre

/-! ### Part B: General Hilbert–Schmidt pair-exponential states and Weyl expectation formula -/

private def oneSubSqUnit {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (A : ℌ →L[ℂ] ℌ) (hA : ‖A‖ < 1) : (ℌ →L[ℂ] ℌ)ˣ :=
  Units.oneSub (A * A) (by
    calc ‖A * A‖ ≤ ‖A‖ * ‖A‖ := norm_mul_le A A
      _ < 1 * 1 := mul_lt_mul'' hA hA (norm_nonneg A) (norm_nonneg A)
      _ = 1 := one_mul 1)

/-- Bounded inverse `(1 - A²)^{-1}` for a strict contraction `‖A‖ < 1`, constructed via the
Neumann series `∑' n, (A * A)^n`. -/
def invOneSubSq {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (A : ℌ →L[ℂ] ℌ) (hA : ‖A‖ < 1) : ℌ →L[ℂ] ℌ :=
  ↑(oneSubSqUnit A hA)⁻¹

lemma invOneSubSq_mul_one_sub_sq {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (A : ℌ →L[ℂ] ℌ) (hA : ‖A‖ < 1) :
    invOneSubSq A hA * (1 - A * A) = 1 :=
  Units.inv_mul (oneSubSqUnit A hA)

lemma one_sub_sq_mul_invOneSubSq {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (A : ℌ →L[ℂ] ℌ) (hA : ‖A‖ < 1) :
    (1 - A * A) * invOneSubSq A hA = 1 :=
  Units.mul_inv (oneSubSqUnit A hA)

lemma invOneSubSq_zero {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] :
    invOneSubSq (0 : ℌ →L[ℂ] ℌ) (by simp) = 1 := by
  have h := one_sub_sq_mul_invOneSubSq (0 : ℌ →L[ℂ] ℌ) (by simp)
  simpa using h

lemma norm_invOneSubSq_le {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (A : ℌ →L[ℂ] ℌ) (hA : ‖A‖ < 1) :
    ‖invOneSubSq A hA‖ ≤ (1 - ‖A‖ ^ 2)⁻¹ := by
  have hsq : ‖A‖ ^ 2 < 1 := by nlinarith [norm_nonneg A]
  have hterm : ∀ n : ℕ, ‖(A * A) ^ n‖ ≤ (‖A‖ ^ 2) ^ n := fun n => by
    induction n with
    | zero =>
      rw [pow_zero, pow_zero]
      exact ContinuousLinearMap.norm_id_le
    | succ n ih =>
      rw [pow_succ, pow_succ]
      calc ‖(A * A) ^ n * (A * A)‖ ≤ ‖(A * A) ^ n‖ * ‖A * A‖ := norm_mul_le _ _
        _ ≤ (‖A‖ ^ 2) ^ n * (‖A‖ ^ 2) :=
            mul_le_mul ih (by rw [sq]; exact norm_mul_le A A) (norm_nonneg _) (by positivity)
  have hgeom : Summable (fun n : ℕ => (‖A‖ ^ 2) ^ n) :=
    summable_geometric_of_lt_one (sq_nonneg ‖A‖) hsq
  have hsum_norm : Summable (fun n : ℕ => ‖(A * A) ^ n‖) :=
    hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  change ‖∑' n : ℕ, (A * A) ^ n‖ ≤ (1 - ‖A‖ ^ 2)⁻¹
  calc ‖∑' n : ℕ, (A * A) ^ n‖
      ≤ ∑' n : ℕ, ‖(A * A) ^ n‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, (‖A‖ ^ 2) ^ n := hsum_norm.tsum_le_tsum hterm hgeom
    _ = (1 - ‖A‖ ^ 2)⁻¹ := tsum_geometric_of_lt_one (sq_nonneg ‖A‖) hsq

lemma invOneSubSq_sub {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (A B : ℌ →L[ℂ] ℌ) (hA : ‖A‖ < 1) (hB : ‖B‖ < 1) :
    invOneSubSq A hA - invOneSubSq B hB =
      invOneSubSq A hA * (A * A - B * B) * invOneSubSq B hB := by
  have h1 : (1 - B * B) - (1 - A * A) = A * A - B * B := by abel
  calc invOneSubSq A hA - invOneSubSq B hB
      = invOneSubSq A hA * 1 - 1 * invOneSubSq B hB := by simp
    _ = invOneSubSq A hA * ((1 - B * B) * invOneSubSq B hB) -
          (invOneSubSq A hA * (1 - A * A)) * invOneSubSq B hB := by
        rw [one_sub_sq_mul_invOneSubSq B hB, invOneSubSq_mul_one_sub_sq A hA]
    _ = invOneSubSq A hA * ((1 - B * B) - (1 - A * A)) * invOneSubSq B hB := by
        simp only [mul_assoc, mul_sub, sub_mul]
    _ = invOneSubSq A hA * (A * A - B * B) * invOneSubSq B hB := by rw [h1]

lemma tendsto_invOneSubSq {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] {A_seq : ℕ → ℌ →L[ℂ] ℌ} {A : ℌ →L[ℂ] ℌ} {r : ℝ}
    (hr : r < 1) (hA_seq : ∀ N, ‖A_seq N‖ ≤ r) (hA : ‖A‖ ≤ r)
    (htend : Tendsto A_seq atTop (𝓝 A)) :
    Tendsto (fun N => invOneSubSq (A_seq N) ((hA_seq N).trans_lt hr)) atTop
      (𝓝 (invOneSubSq A (hA.trans_lt hr))) := by
  have hr_nonneg : 0 ≤ r := (norm_nonneg A).trans hA
  have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
  have hsq_tend : Tendsto (fun N => A_seq N * A_seq N - A * A) atTop (𝓝 0) := by
    simpa [sub_self] using (htend.mul htend).sub (tendsto_const_nhds (x := A * A))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hC : 0 < (1 - r ^ 2)⁻¹ * (1 - r ^ 2)⁻¹ := by positivity
  have hmul := (Metric.tendsto_nhds.mp hsq_tend) (ε / ((1 - r ^ 2)⁻¹ * (1 - r ^ 2)⁻¹))
    (div_pos hε hC)
  filter_upwards [hmul] with N hN
  rw [dist_eq_norm, invOneSubSq_sub]
  have hNA : ‖invOneSubSq (A_seq N) ((hA_seq N).trans_lt hr)‖ ≤ (1 - r ^ 2)⁻¹ := by
    refine (norm_invOneSubSq_le _ _).trans ?_
    refine inv_anti₀ h1mr2 ?_
    have : ‖A_seq N‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg (A_seq N), hA_seq N]
    linarith
  have hNB : ‖invOneSubSq A (hA.trans_lt hr)‖ ≤ (1 - r ^ 2)⁻¹ := by
    refine (norm_invOneSubSq_le _ _).trans ?_
    refine inv_anti₀ h1mr2 ?_
    have : ‖A‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg A, hA]
    linarith
  have hN' : ‖A_seq N * A_seq N - A * A‖ < ε / ((1 - r ^ 2)⁻¹ * (1 - r ^ 2)⁻¹) := by
    simpa [dist_eq_norm] using hN
  calc ‖invOneSubSq (A_seq N) ((hA_seq N).trans_lt hr) * (A_seq N * A_seq N - A * A) *
        invOneSubSq A (hA.trans_lt hr)‖
      ≤ ‖invOneSubSq (A_seq N) ((hA_seq N).trans_lt hr) * (A_seq N * A_seq N - A * A)‖ *
          ‖invOneSubSq A (hA.trans_lt hr)‖ := norm_mul_le _ _
    _ ≤ (‖invOneSubSq (A_seq N) ((hA_seq N).trans_lt hr)‖ * ‖A_seq N * A_seq N - A * A‖) *
          ‖invOneSubSq A (hA.trans_lt hr)‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = (‖invOneSubSq (A_seq N) ((hA_seq N).trans_lt hr)‖ * ‖invOneSubSq A (hA.trans_lt hr)‖) *
          ‖A_seq N * A_seq N - A * A‖ := by ring
    _ ≤ ((1 - r ^ 2)⁻¹ * (1 - r ^ 2)⁻¹) * ‖A_seq N * A_seq N - A * A‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul hNA hNB (norm_nonneg _) (by positivity))
          (norm_nonneg _)
    _ < ((1 - r ^ 2)⁻¹ * (1 - r ^ 2)⁻¹) * (ε / ((1 - r ^ 2)⁻¹ * (1 - r ^ 2)⁻¹)) :=
        mul_lt_mul_of_pos_left hN' hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

private lemma tmulHilbert_smul_left {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (c : ℂ) (x : E₁) (y : E₂) :
    tmulHilbert (c • x) y = c • tmulHilbert x y := by
  change (((c • x) ⊗ₜ[ℂ] y : E₁ ⊗[ℂ] E₂) : HilbertTensor E₁ E₂) = _
  rw [← TensorProduct.smul_tmul', Completion.coe_smul]; rfl

private lemma tmulHilbert_smul_right {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (c : ℂ) (x : E₁) (y : E₂) :
    tmulHilbert x (c • y) = c • tmulHilbert x y := by
  change ((x ⊗ₜ[ℂ] (c • y) : E₁ ⊗[ℂ] E₂) : HilbertTensor E₁ E₂) = _
  rw [TensorProduct.tmul_smul, Completion.coe_smul]; rfl

private lemma tmulHilbert_add_left {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (x₁ x₂ : E₁) (y : E₂) :
    tmulHilbert (x₁ + x₂) y = tmulHilbert x₁ y + tmulHilbert x₂ y := by
  change (((x₁ + x₂) ⊗ₜ[ℂ] y : E₁ ⊗[ℂ] E₂) : HilbertTensor E₁ E₂) = _
  rw [TensorProduct.add_tmul, Completion.coe_add]; rfl

private lemma tmulHilbert_add_right {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (x : E₁) (y₁ y₂ : E₂) :
    tmulHilbert x (y₁ + y₂) = tmulHilbert x y₁ + tmulHilbert x y₂ := by
  change ((x ⊗ₜ[ℂ] (y₁ + y₂) : E₁ ⊗[ℂ] E₂) : HilbertTensor E₁ E₂) = _
  rw [TensorProduct.tmul_add, Completion.coe_add]; rfl

private lemma tmulHilbert_zero_left {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (y : E₂) : tmulHilbert (0 : E₁) y = 0 := by
  change (((0 : E₁) ⊗ₜ[ℂ] y : E₁ ⊗[ℂ] E₂) : HilbertTensor E₁ E₂) = 0
  rw [TensorProduct.zero_tmul, Completion.coe_zero]

private lemma tmulHilbert_zero_right {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (x : E₁) : tmulHilbert x (0 : E₂) = 0 := by
  change ((x ⊗ₜ[ℂ] (0 : E₂) : E₁ ⊗[ℂ] E₂) : HilbertTensor E₁ E₂) = 0
  rw [TensorProduct.tmul_zero, Completion.coe_zero]

@[simp]
lemma secondQuantUnitary_expVec {ℌ₁ : Type u} {ℌ₂ : Type v}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (U : ℌ₁ ≃ₗᵢ[ℂ] ℌ₂) (g : ℌ₁) :
    secondQuantUnitary U (expVec g) = expVec (U g) := by
  refine lp.ext (funext fun n => ?_)
  rw [secondQuantUnitary_apply, expVec_apply, expVec_apply, map_smul, SymHilbert.mapUnitary_symPow]

lemma fockProdEquiv_weylOp {ℌ₁ : Type u} {ℌ₂ : Type v}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (g₁ : ℌ₁) (g₂ : ℌ₂) (ψ₁ : FockSpace ℌ₁) (ψ₂ : FockSpace ℌ₂) :
    fockProdEquiv (weylOp (WithLp.toLp 2 (g₁, g₂)) (fockProdEquiv.symm (tmulHilbert ψ₁ ψ₂))) =
      tmulHilbert (weylOp g₁ ψ₁) (weylOp g₂ ψ₂) := by
  have hexp : ∀ (f₁ : ℌ₁) (f₂ : ℌ₂),
      fockProdEquiv (weylOp (WithLp.toLp 2 (g₁, g₂))
        (fockProdEquiv.symm (tmulHilbert (expVec f₁) (expVec f₂)))) =
      tmulHilbert (weylOp g₁ (expVec f₁)) (weylOp g₂ (expVec f₂)) := fun f₁ f₂ => by
    rw [← fockProdEquiv_expVec f₁ f₂, LinearIsometryEquiv.symm_apply_apply, weylOp_apply_expVec]
    have hadd : WithLp.toLp 2 (f₁, f₂) + WithLp.toLp 2 (g₁, g₂) =
        WithLp.toLp 2 (f₁ + g₁, f₂ + g₂) := rfl
    rw [hadd, map_smul, fockProdEquiv_expVec, weylOp_apply_expVec, weylOp_apply_expVec,
      tmulHilbert_smul_left, tmulHilbert_smul_right, smul_smul, ← Complex.exp_add]
    congr 2
    have hnsq : (‖WithLp.toLp 2 (g₁, g₂)‖ : ℂ) ^ 2 = (‖g₁‖ : ℂ) ^ 2 + (‖g₂‖ : ℂ) ^ 2 := by
      have h1 : ⟪WithLp.toLp 2 (g₁, g₂), WithLp.toLp 2 (g₁, g₂)⟫_ℂ =
          ⟪g₁, g₁⟫_ℂ + ⟪g₂, g₂⟫_ℂ := WithLp.prod_inner_apply _ _
      simp only [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), RCLike.ofReal_eq_complex_ofReal] at h1
      exact h1
    rw [hnsq, WithLp.prod_inner_apply]
    ring
  have h1 : ∀ (ψ₁ : FockSpace ℌ₁) (f₂ : ℌ₂),
      fockProdEquiv (weylOp (WithLp.toLp 2 (g₁, g₂))
        (fockProdEquiv.symm (tmulHilbert ψ₁ (expVec f₂)))) =
      tmulHilbert (weylOp g₁ ψ₁) (weylOp g₂ (expVec f₂)) := fun ψ₁ f₂ => by
    let tR : FockSpace ℌ₁ →L[ℂ] HilbertTensor (FockSpace ℌ₁) (FockSpace ℌ₂) :=
      (Completion.toComplL (S := ℂ)).comp
        ((TensorProduct.mkL ℂ (FockSpace ℌ₁) (FockSpace ℌ₂)).flip (expVec f₂))
    let tR' : FockSpace ℌ₁ →L[ℂ] HilbertTensor (FockSpace ℌ₁) (FockSpace ℌ₂) :=
      (Completion.toComplL (S := ℂ)).comp
        ((TensorProduct.mkL ℂ (FockSpace ℌ₁) (FockSpace ℌ₂)).flip (weylOp g₂ (expVec f₂)))
    let T₁ : FockSpace ℌ₁ →L[ℂ] HilbertTensor (FockSpace ℌ₁) (FockSpace ℌ₂) :=
      fockProdEquiv.toLinearIsometry.toContinuousLinearMap.comp
        ((weylOp (WithLp.toLp 2 (g₁, g₂))).toLinearIsometry.toContinuousLinearMap.comp
          (fockProdEquiv.symm.toLinearIsometry.toContinuousLinearMap.comp tR))
    let T₂ : FockSpace ℌ₁ →L[ℂ] HilbertTensor (FockSpace ℌ₁) (FockSpace ℌ₂) :=
      tR'.comp (weylOp g₁).toLinearIsometry.toContinuousLinearMap
    have hEq : T₁ = T₂ := ext_expVec fun f₁ => hexp f₁ f₂
    exact congrArg (fun T => T ψ₁) hEq
  let tL : FockSpace ℌ₂ →L[ℂ] HilbertTensor (FockSpace ℌ₁) (FockSpace ℌ₂) :=
    (Completion.toComplL (S := ℂ)).comp
      (TensorProduct.mkL ℂ (FockSpace ℌ₁) (FockSpace ℌ₂) ψ₁)
  let tL' : FockSpace ℌ₂ →L[ℂ] HilbertTensor (FockSpace ℌ₁) (FockSpace ℌ₂) :=
    (Completion.toComplL (S := ℂ)).comp
      (TensorProduct.mkL ℂ (FockSpace ℌ₁) (FockSpace ℌ₂) (weylOp g₁ ψ₁))
  let S₁ : FockSpace ℌ₂ →L[ℂ] HilbertTensor (FockSpace ℌ₁) (FockSpace ℌ₂) :=
    fockProdEquiv.toLinearIsometry.toContinuousLinearMap.comp
      ((weylOp (WithLp.toLp 2 (g₁, g₂))).toLinearIsometry.toContinuousLinearMap.comp
        (fockProdEquiv.symm.toLinearIsometry.toContinuousLinearMap.comp tL))
  let S₂ : FockSpace ℌ₂ →L[ℂ] HilbertTensor (FockSpace ℌ₁) (FockSpace ℌ₂) :=
    tL'.comp (weylOp g₂).toLinearIsometry.toContinuousLinearMap
  have hEq : S₁ = S₂ := ext_expVec fun f₂ => h1 ψ₁ f₂
  exact congrArg (fun T => T ψ₂) hEq

lemma inner_fockProdEquiv_symm_weylOp {ℌ₁ : Type u} {ℌ₂ : Type v}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (g₁ : ℌ₁) (g₂ : ℌ₂) (φ₁ ψ₁ : FockSpace ℌ₁) (φ₂ ψ₂ : FockSpace ℌ₂) :
    ⟪fockProdEquiv.symm (tmulHilbert φ₁ φ₂),
        weylOp (WithLp.toLp 2 (g₁, g₂)) (fockProdEquiv.symm (tmulHilbert ψ₁ ψ₂))⟫_ℂ =
      ⟪φ₁, weylOp g₁ ψ₁⟫_ℂ * ⟪φ₂, weylOp g₂ ψ₂⟫_ℂ := by
  rw [← fockProdEquiv.inner_map_map, LinearIsometryEquiv.apply_symm_apply, fockProdEquiv_weylOp,
    inner_tmulHilbert]

private lemma coeff_eq_zero_of_hasSum_pow_zero (c : ℕ → ℂ)
    (hcsum : ∀ t : ℝ, HasSum (fun k : ℕ => (t : ℂ) ^ k * c k) 0)
    (hnorm_summable : Summable (fun k : ℕ => ‖c k‖)) (k : ℕ) : c k = 0 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have hbound : ∀ t : ℝ, 0 < t → t ≤ 1 →
        ‖c k‖ ≤ t * (∑' j : ℕ, ‖c (j + (k + 1))‖) := fun t ht0 ht1 => by
      have htail := (hasSum_nat_add_iff' (k + 1)).mpr (hcsum t)
      have hfin : ∑ i ∈ Finset.range (k + 1), (t : ℂ) ^ i * c i = (t : ℂ) ^ k * c k := by
        rw [Finset.sum_range_succ]
        have h0 : ∑ i ∈ Finset.range k, (t : ℂ) ^ i * c i = 0 :=
          Finset.sum_eq_zero fun i hi => by rw [ih i (Finset.mem_range.mp hi), mul_zero]
        rw [h0, zero_add]
      rw [hfin, zero_sub] at htail
      have htsum : ∑' j : ℕ, (t : ℂ) ^ (j + (k + 1)) * c (j + (k + 1)) = -((t : ℂ) ^ k * c k) :=
        htail.tsum_eq
      have hfac : ∑' j : ℕ, (t : ℂ) ^ (j + (k + 1)) * c (j + (k + 1)) =
          (t : ℂ) ^ k * ((t : ℂ) * ∑' j : ℕ, (t : ℂ) ^ j * c (j + (k + 1))) := by
        rw [← tsum_mul_left, ← tsum_mul_left]
        congr 1; ext j; rw [pow_add, pow_succ]; ring
      rw [hfac] at htsum
      have htk_ne : (t : ℂ) ^ k ≠ 0 := pow_ne_zero k (Complex.ofReal_ne_zero.mpr ht0.ne')
      have hck_eq : c k = -((t : ℂ) * ∑' j : ℕ, (t : ℂ) ^ j * c (j + (k + 1))) := by
        have h1 : (t : ℂ) ^ k * (c k + (t : ℂ) * ∑' j : ℕ, (t : ℂ) ^ j * c (j + (k + 1))) = 0 := by
          linear_combination htsum
        have h2 := (mul_eq_zero.mp h1).resolve_left htk_ne
        exact eq_neg_of_add_eq_zero_left h2
      have hsum_tail : Summable (fun j : ℕ => ‖c (j + (k + 1))‖) :=
        (summable_nat_add_iff (k + 1)).mpr hnorm_summable
      have hsum_t : Summable (fun j : ℕ => ‖(t : ℂ) ^ j * c (j + (k + 1))‖) :=
        hsum_tail.of_nonneg_of_le (fun _ => norm_nonneg _) fun j => by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]
          exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht0.le ht1)
      calc ‖c k‖ = ‖(t : ℂ) * ∑' j : ℕ, (t : ℂ) ^ j * c (j + (k + 1))‖ := by
            rw [hck_eq, norm_neg]
        _ = t * ‖∑' j : ℕ, (t : ℂ) ^ j * c (j + (k + 1))‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
        _ ≤ t * ∑' j : ℕ, ‖(t : ℂ) ^ j * c (j + (k + 1))‖ :=
            mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum_t) ht0.le
        _ ≤ t * ∑' j : ℕ, ‖c (j + (k + 1))‖ := by
            refine mul_le_mul_of_nonneg_left (hsum_t.tsum_le_tsum (fun j => ?_) hsum_tail) ht0.le
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]
            exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht0.le ht1)
    by_contra hne
    have hpos : 0 < ‖c k‖ := norm_pos_iff.mpr hne
    set M : ℝ := ∑' j : ℕ, ‖c (j + (k + 1))‖
    have hM : 0 ≤ M := tsum_nonneg fun _ => norm_nonneg _
    set t : ℝ := min 1 (‖c k‖ / (2 * (M + 1)))
    have ht0 : 0 < t := lt_min one_pos (div_pos hpos (by linarith))
    have ht1 : t ≤ 1 := min_le_left _ _
    have ht2 : t ≤ ‖c k‖ / (2 * (M + 1)) := min_le_right _ _
    have hle := hbound t ht0 ht1
    have hlt : t * M < ‖c k‖ := by
      have h1 : t * M ≤ (‖c k‖ / (2 * (M + 1))) * M :=
        mul_le_mul_of_nonneg_right ht2 hM
      have h2 : (‖c k‖ / (2 * (M + 1))) * M < ‖c k‖ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (M + 1))]
        nlinarith
      exact h1.trans_lt h2
    linarith

/-- Uniqueness of the sector sequence from the coherent-state generating function:
if `⟪ψ, expVec g⟫ = exp(½ ⟪K, g ⊗̂ g⟫)` for all `g`, then `ψ n = pairExpSeq K n` for every `n`. -/
lemma sector_eq_pairExpSeq_of_inner_expVec {ℌ : Type u} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ] (ψ : FockSpace ℌ) (K : HilbertTensor ℌ ℌ)
    (h : ∀ g : ℌ, ⟪ψ, expVec g⟫_ℂ = Complex.exp ((1 / 2 : ℂ) * ⟪K, tmulHilbert g g⟫_ℂ))
    (n : ℕ) : ψ n = pairExpSeq K n := by
  refine eq_of_inner_symPow_right fun g => ?_
  suffices hc : ∀ k : ℕ, ⟪ψ k - pairExpSeq K k, expVec g k⟫_ℂ = 0 by
    have h1 := hc n
    rw [expVec_apply, inner_smul_right, mul_eq_zero] at h1
    have hne : ((Real.sqrt (Nat.factorial n : ℝ) : ℂ)⁻¹) ≠ 0 :=
      inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))).ne')
    have h2 : ⟪ψ n - pairExpSeq K n, SymHilbert.symPow n g⟫_ℂ = 0 := h1.resolve_left hne
    rw [inner_sub_left, sub_eq_zero] at h2
    exact h2
  let c : ℕ → ℂ := fun k => ⟪ψ k - pairExpSeq K k, expVec g k⟫_ℂ
  have hsum_psi : ∀ t : ℝ, HasSum (fun k : ℕ => (t : ℂ) ^ k * ⟪ψ k, expVec g k⟫_ℂ)
      ⟪ψ, expVec ((t : ℂ) • g)⟫_ℂ := fun t => by
    have h1 := lp.hasSum_inner (𝕜 := ℂ) ψ (expVec ((t : ℂ) • g))
    refine h1.congr_fun fun k => ?_
    rw [expVec_apply, expVec_apply, SymHilbert.symPow_smul, inner_smul_right, inner_smul_right,
      inner_smul_right]
    ring
  have hsum_K : ∀ t : ℝ, HasSum (fun k : ℕ => (t : ℂ) ^ k * ⟪pairExpSeq K k, expVec g k⟫_ℂ)
      (Complex.exp ((1 / 2 : ℂ) * ⟪K, tmulHilbert ((t : ℂ) • g) ((t : ℂ) • g)⟫_ℂ)) := fun t => by
    let a : ℕ → ℂ := fun k => (t : ℂ) ^ k * ⟪pairExpSeq K k, expVec g k⟫_ℂ
    have heven : HasSum (fun m : ℕ => a (2 * m))
        (Complex.exp ((1 / 2 : ℂ) * ⟪K, tmulHilbert ((t : ℂ) • g) ((t : ℂ) • g)⟫_ℂ)) := by
      have hexp := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ)
        ((1 / 2 : ℂ) * ⟪K, tmulHilbert ((t : ℂ) • g) ((t : ℂ) • g)⟫_ℂ)
      rw [← Complex.exp_eq_exp_ℂ] at hexp
      refine hexp.congr_fun fun m => ?_
      dsimp only [a]
      rw [inner_pairExpSeq_expVec_even, tmulHilbert_smul_left, tmulHilbert_smul_right,
        inner_smul_right, inner_smul_right]
      have h2m : (t : ℂ) ^ (2 * m) = ((t : ℂ) * (t : ℂ)) ^ m := by
        rw [pow_mul, sq]
      rw [h2m, mul_pow, mul_pow, mul_pow, mul_pow, div_eq_inv_mul, mul_inv]
      push_cast
      rw [← inv_pow, one_div]
      ring
    have hodd : HasSum (fun m : ℕ => a (2 * m + 1)) 0 := by
      have h0 : (fun m : ℕ => a (2 * m + 1)) = fun _ => (0 : ℂ) := funext fun m => by
        simp [a, pairExpSeq_odd]
      rw [h0]; exact hasSum_zero
    simpa [a, add_zero] using HasSum.even_add_odd heven hodd
  have hcsum : ∀ t : ℝ, HasSum (fun k : ℕ => (t : ℂ) ^ k * c k) 0 := fun t => by
    have hsub := (hsum_psi t).sub (hsum_K t)
    rw [h ((t : ℂ) • g), sub_self] at hsub
    refine hsub.congr_fun fun k => ?_
    dsimp only [c]
    rw [inner_sub_left, mul_sub]
  have hnorm_summable : Summable (fun k : ℕ => ‖c k‖) := by
    have h1 : Summable (fun k : ℕ => ‖⟪ψ k, expVec g k⟫_ℂ‖) := by
      have h2 : Summable (fun k : ℕ => ‖ψ k‖ * ‖expVec g k‖) := by
        have hp : Summable (fun k : ℕ => ‖ψ k‖ ^ 2) := by
          simpa using (lp.memℓp ψ).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        have hq : Summable (fun k : ℕ => ‖expVec g k‖ ^ 2) := by
          simpa using (lp.memℓp (expVec g)).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        refine ((hp.add hq).mul_left (1 / 2 : ℝ)).of_nonneg_of_le (fun _ => by positivity) fun k => ?_
        nlinarith [sq_nonneg (‖ψ k‖ - ‖expVec g k‖)]
      exact h2.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => norm_inner_le_norm _ _
    have h2 : Summable (fun k : ℕ => ‖⟪pairExpSeq K k, expVec g k⟫_ℂ‖) := by
      let b : ℕ → ℝ := fun k => ‖⟪pairExpSeq K k, expVec g k⟫_ℂ‖
      have heven : Summable (fun m : ℕ => b (2 * m)) := by
        have hs : Summable (fun m : ℕ => ((‖K‖ * ‖g‖ ^ 2 / 2) ^ m) / (Nat.factorial m : ℝ)) :=
          Real.summable_pow_div_factorial _
        refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_
        dsimp only [b]
        rw [inner_pairExpSeq_expVec_even, norm_mul, norm_inv, norm_pow]
        have hfac_pos : (0 : ℝ) < (2 ^ m * (Nat.factorial m : ℝ)) := by positivity
        have hden' : ‖(2 ^ m * (Nat.factorial m : ℝ) : ℂ)‖ = 2 ^ m * (Nat.factorial m : ℝ) := by
          simp
        rw [hden']
        have hin : ‖⟪K, tmulHilbert g g⟫_ℂ‖ ≤ ‖K‖ * ‖g‖ ^ 2 := by
          calc ‖⟪K, tmulHilbert g g⟫_ℂ‖ ≤ ‖K‖ * ‖tmulHilbert g g‖ := norm_inner_le_norm _ _
            _ = ‖K‖ * (‖g‖ * ‖g‖) := by rw [norm_tmulHilbert]
            _ = ‖K‖ * ‖g‖ ^ 2 := by rw [sq]
        have hpow : ‖⟪K, tmulHilbert g g⟫_ℂ‖ ^ m ≤ (‖K‖ * ‖g‖ ^ 2) ^ m :=
          pow_le_pow_left₀ (norm_nonneg _) hin m
        calc (2 ^ m * (Nat.factorial m : ℝ))⁻¹ * ‖⟪K, tmulHilbert g g⟫_ℂ‖ ^ m
            ≤ (2 ^ m * (Nat.factorial m : ℝ))⁻¹ * (‖K‖ * ‖g‖ ^ 2) ^ m :=
              mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hfac_pos.le)
          _ = (‖K‖ * ‖g‖ ^ 2 / 2) ^ m / (Nat.factorial m : ℝ) := by
              rw [div_pow, div_eq_inv_mul, div_eq_inv_mul, mul_inv]; ring
      have hodd : Summable (fun m : ℕ => b (2 * m + 1)) := by
        have h0 : (fun m : ℕ => b (2 * m + 1)) = fun _ => (0 : ℝ) := funext fun m => by
          simp [b, pairExpSeq_odd]
        rw [h0]; exact summable_zero
      exact (HasSum.even_add_odd heven.hasSum hodd.hasSum).summable
    refine (h1.add h2).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
    dsimp only [c]
    rw [inner_sub_left]
    exact norm_sub_le _ _
  exact coeff_eq_zero_of_hasSum_pow_zero c hcsum hnorm_summable

/-- Restriction of a conjugation `J` to a `J`-invariant submodule `V`. -/
def Conjugation.restrictSubmodule {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (J : Conjugation ℌ) (V : Submodule ℂ ℌ) (hV : ∀ x ∈ V, J.toEquiv x ∈ V) :
    Conjugation V where
  toEquiv :=
    { toFun := fun x => ⟨J.toEquiv x.1, hV x.1 x.2⟩
      invFun := fun x => ⟨J.toEquiv x.1, hV x.1 x.2⟩
      left_inv := fun x => Subtype.ext (J.apply_apply x.1)
      right_inv := fun x => Subtype.ext (J.apply_apply x.1)
      map_add' := fun x y => Subtype.ext (map_add J.toEquiv x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smulₛₗ J.toEquiv c x.1)
      norm_map' := fun x => J.norm_map x.1 }
  involutive := fun x => Subtype.ext (J.apply_apply x.1)

@[simp]
lemma Conjugation.restrictSubmodule_apply {ℌ : Type u} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] (J : Conjugation ℌ) (V : Submodule ℂ ℌ)
    (hV : ∀ x ∈ V, J.toEquiv x ∈ V) (x : V) :
    ((J.restrictSubmodule V hV).toEquiv x : ℌ) = J.toEquiv x.1 :=
  rfl

lemma Conjugation.inner_real_conj {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (J : Conjugation ℌ) {a b : ℌ} (ha : J.IsReal a) (hb : J.IsReal b) :
    starRingEnd ℂ ⟪a, b⟫_ℂ = ⟪a, b⟫_ℂ := by
  calc starRingEnd ℂ ⟪a, b⟫_ℂ = ⟪b, a⟫_ℂ := inner_conj_symm b a
    _ = ⟪J.toEquiv a, J.toEquiv b⟫_ℂ := (J.inner_map_map a b).symm
    _ = ⟪a, b⟫_ℂ := by rw [ha, hb]

lemma Conjugation.inner_real_eq_re {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (J : Conjugation ℌ) {a b : ℌ} (ha : J.IsReal a) (hb : J.IsReal b) :
    ⟪a, b⟫_ℂ = ((⟪a, b⟫_ℂ).re : ℂ) := by
  have h := Complex.conj_eq_iff_re.mp (J.inner_real_conj ha hb)
  exact h.symm

lemma hsOp_finSum_real {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (J : Conjugation ℌ) {m : ℕ} (u : Fin m → ℌ) (hu_real : ∀ i, J.IsReal (u i))
    (μ : Fin m → ℝ) (x : ℌ) :
    hsOp J (∑ i : Fin m, (μ i : ℂ) • tmulHilbert (u i) (u i)) x =
      ∑ i : Fin m, ((μ i : ℂ) * ⟪u i, x⟫_ℂ) • u i := by
  have hsum : hsOp J (∑ i : Fin m, (μ i : ℂ) • tmulHilbert (u i) (u i)) =
      ∑ i : Fin m, (μ i : ℂ) • hsOp J (tmulHilbert (u i) (u i)) := by
    change hsOpCLM J (∑ i : Fin m, (μ i : ℂ) • tmulHilbert (u i) (u i)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]; rfl
  rw [hsum, sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_apply, hsOp_tmulHilbert, hu_real i, smul_smul]

private lemma orthonormal_norm_sq_sum_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {u : ι → E} (hu : Orthonormal ℂ u) (c : ι → ℂ) :
    ‖∑ i : ι, c i • u i‖ ^ 2 = ∑ i : ι, ‖c i‖ ^ 2 := by
  have h1 : ⟪∑ i : ι, c i • u i, ∑ j : ι, c j • u j⟫_ℂ = ∑ i : ι, ((‖c i‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    have h2 : ∑ j : ι, ⟪c i • u i, c j • u j⟫_ℂ = starRingEnd ℂ (c i) * c i := by
      simp_rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp hu, mul_ite, mul_one, mul_zero]
      simp
    rw [h2, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    ← Complex.ofReal_sum] at h1
  exact Complex.ofReal_injective h1

lemma norm_hsOp_finSum_real_le {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (J : Conjugation ℌ) {m : ℕ} (u : Fin m → ℌ) (hu_real : ∀ i, J.IsReal (u i))
    (hu_orth : Orthonormal ℂ u) (μ : Fin m → ℝ) {r : ℝ} (hr : 0 ≤ r) (hμ : ∀ i, |μ i| ≤ r) :
    ‖hsOp J (∑ i : Fin m, (μ i : ℂ) • tmulHilbert (u i) (u i))‖ ≤ r := by
  refine ContinuousLinearMap.opNorm_le_bound _ hr fun x => ?_
  rw [hsOp_finSum_real J u hu_real μ x]
  have hsq : ‖∑ i : Fin m, ((μ i : ℂ) * ⟪u i, x⟫_ℂ) • u i‖ ^ 2 ≤ (r * ‖x‖) ^ 2 := by
    have hpyth : ‖∑ i : Fin m, ((μ i : ℂ) * ⟪u i, x⟫_ℂ) • u i‖ ^ 2 =
        ∑ i : Fin m, ‖(μ i : ℂ) * ⟪u i, x⟫_ℂ‖ ^ 2 :=
      orthonormal_norm_sq_sum_smul hu_orth _
    rw [hpyth]
    have hbessel : ∑ i : Fin m, ‖⟪u i, x⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 :=
      hu_orth.sum_inner_products_le (s := Finset.univ) x
    calc ∑ i : Fin m, ‖(μ i : ℂ) * ⟪u i, x⟫_ℂ‖ ^ 2
        = ∑ i : Fin m, (|μ i| ^ 2) * ‖⟪u i, x⟫_ℂ‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      _ ≤ ∑ i : Fin m, (r ^ 2) * ‖⟪u i, x⟫_ℂ‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact pow_le_pow_left₀ (abs_nonneg _) (hμ i) 2
      _ = r ^ 2 * ∑ i : Fin m, ‖⟪u i, x⟫_ℂ‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ r ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left hbessel (sq_nonneg r)
      _ = (r * ‖x‖) ^ 2 := by ring
  nlinarith [norm_nonneg (∑ i : Fin m, ((μ i : ℂ) * ⟪u i, x⟫_ℂ) • u i),
    mul_nonneg hr (norm_nonneg x)]

/-- Inductive construction of finite-rank diagonal pair-exponential states via 1-mode orthogonal
factorization `𝓕_s(ℂ ⊕ V) ≃ 𝓕_s(ℂ) ⊗̂ 𝓕_s(V)`. -/
theorem exists_pairExp_fin {m : ℕ} :
    ∀ {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
      (J : Conjugation ℌ) (u : Fin m → ℌ), (∀ i, J.IsReal (u i)) →
      Orthonormal ℂ u → ∀ (μ : Fin m → ℝ), (∀ i, |μ i| < 1) →
      let K : HilbertTensor ℌ ℌ := ∑ i : Fin m, (μ i : ℂ) • tmulHilbert (u i) (u i)
      let A : ℌ →L[ℂ] ℌ := hsOp J K
      ∃ (ψ : FockSpace ℌ) (hAnorm : ‖A‖ < 1),
        (∀ n : ℕ, ψ n = pairExpSeq K n) ∧
        ‖ψ‖ ^ 2 = ∏ i : Fin m, (1 - (μ i) ^ 2) ^ (-(1 / 2 : ℝ)) ∧
        ∀ g : ℌ, ⟪ψ, weylOp g ψ⟫_ℂ =
          ((‖ψ‖ ^ 2 : ℝ) : ℂ) *
            Complex.exp (-((⟪g - A (J.toEquiv g),
              invOneSubSq A hAnorm (g - A (J.toEquiv g))⟫_ℂ) / 2)) := by
  induction m with
  | zero =>
    intro ℌ _ _ _ J u _hu_real _hu_orth μ _hμ
    dsimp only
    have hK0 : (∑ i : Fin 0, (μ i : ℂ) • tmulHilbert (u i) (u i)) = 0 := by simp
    have hA0 : hsOp J (∑ i : Fin 0, (μ i : ℂ) • tmulHilbert (u i) (u i)) = 0 := by
      rw [hK0]; exact map_zero (hsOpCLM J)
    have hAnorm : ‖hsOp J (∑ i : Fin 0, (μ i : ℂ) • tmulHilbert (u i) (u i))‖ < 1 := by
      rw [hA0]; simp
    refine ⟨vacuum ℌ, hAnorm, ?_, ?_, ?_⟩
    · intro n
      rw [hK0]
      cases n with
      | zero => simp [pairExpSeq_zero]
      | succ n =>
        rcases Nat.even_or_odd' (n + 1) with ⟨k, hk | hk⟩
        · cases k with
          | zero => omega
          | succ k =>
            have h1 : n + 1 = 2 * (k + 1) := hk
            rw [h1, pairExpSeq_even_succ, pairCreateSector_zero, zero_apply, smul_zero]
            exact vacuum_apply_succ (2 * k + 1)
        · rw [hk, pairExpSeq_odd]
          exact vacuum_apply_succ (2 * k)
    · simp [norm_vacuum]
    · intro g
      have hinv : invOneSubSq (hsOp J (∑ i : Fin 0, (μ i : ℂ) • tmulHilbert (u i) (u i))) hAnorm = 1 := by
        have h1 := one_sub_sq_mul_invOneSubSq _ hAnorm
        have hmul : 1 - hsOp J (∑ i : Fin 0, (μ i : ℂ) • tmulHilbert (u i) (u i)) *
            hsOp J (∑ i : Fin 0, (μ i : ℂ) • tmulHilbert (u i) (u i)) = 1 := by
          rw [hA0]; simp
        rw [hmul, one_mul] at h1
        exact h1
      rw [hinv, hA0, norm_vacuum]
      simp only [zero_apply, sub_zero, one_apply_eq_self, one_pow, Complex.ofReal_one, one_mul,
        ← expVec_zero, weylOp_apply_expVec, inner_smul_right, inner_zero_right, zero_add,
        inner_expVec, inner_zero_left, Complex.exp_zero, mul_one,
        inner_self_eq_norm_sq_to_K (𝕜 := ℂ), RCLike.ofReal_eq_complex_ofReal]
  | succ m ih =>
    intro ℌ _ _ _ J u hu_real hu_orth μ hμ
    dsimp only
    set K : HilbertTensor ℌ ℌ := ∑ i : Fin (m + 1), (μ i : ℂ) • tmulHilbert (u i) (u i)
    set A : ℌ →L[ℂ] ℌ := hsOp J K
    set u₀ : ℌ := u 0
    set r₀ : ℝ := μ 0
    have hr₀ : |r₀| < 1 := hμ 0
    have hu₀_real : J.IsReal u₀ := hu_real 0
    have hu₀_norm : ‖u₀‖ = 1 := hu_orth.1 0
    -- Orthogonal complement `V = (span {u₀})ᗮ`.
    let V : Submodule ℂ ℌ := (Submodule.span ℂ {u₀})ᗮ
    have hV_mem : ∀ x : ℌ, x ∈ V ↔ ⟪u₀, x⟫_ℂ = 0 := fun x => by
      rw [Submodule.mem_orthogonal]
      constructor
      · intro hx
        exact hx u₀ (Submodule.subset_span (Set.mem_singleton u₀))
      · intro hx y hy
        rw [Submodule.mem_span_singleton] at hy
        rcases hy with ⟨c, rfl⟩
        rw [inner_smul_left, hx, mul_zero]
    have hJ_V : ∀ x ∈ V, J.toEquiv x ∈ V := fun x hx => by
      rw [hV_mem] at hx ⊢
      calc ⟪u₀, J.toEquiv x⟫_ℂ = ⟪J.toEquiv u₀, J.toEquiv x⟫_ℂ := by rw [hu₀_real]
        _ = ⟪x, u₀⟫_ℂ := J.inner_map_map u₀ x
        _ = starRingEnd ℂ ⟪u₀, x⟫_ℂ := (inner_conj_symm x u₀).symm
        _ = 0 := by rw [hx, map_zero]
    let J_V : Conjugation V := J.restrictSubmodule V hJ_V
    -- Remaining `m` modes live in `V`.
    have hu'_mem : ∀ i : Fin m, u i.succ ∈ V := fun i => by
      rw [hV_mem]
      exact hu_orth.2 (Fin.succ_ne_zero i).symm
    let u' : Fin m → V := fun i => ⟨u i.succ, hu'_mem i⟩
    have hu'_real : ∀ i : Fin m, J_V.IsReal (u' i) := fun i => Subtype.ext (hu_real i.succ)
    have hu'_orth : Orthonormal ℂ u' := by
      refine ⟨fun i => hu_orth.1 i.succ, fun i j hij => ?_⟩
      exact hu_orth.2 (fun h => hij (Fin.succ_injective _ h))
    let μ' : Fin m → ℝ := fun i => μ i.succ
    have hμ' : ∀ i : Fin m, |μ' i| < 1 := fun i => hμ i.succ
    -- Apply IH to `V`.
    rcases ih J_V u' hu'_real hu'_orth μ' hμ' with ⟨ψ', hA'norm, hψ'_sec, hψ'_norm, hψ'_weyl⟩
    set K' : HilbertTensor V V := ∑ i : Fin m, (μ' i : ℂ) • tmulHilbert (u' i) (u' i)
    set A' : V →L[ℂ] V := hsOp J_V K'
    -- Orthogonal splitting unitary `Φ : WithLp 2 (ℂ × V) ≃ₗᵢ[ℂ] ℌ`.
    have hproj_mem : ∀ x : ℌ, x - ⟪u₀, x⟫_ℂ • u₀ ∈ V := fun x => by
      rw [hV_mem, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
        hu₀_norm]
      simp
    let Φ : WithLp 2 (ℂ × V) ≃ₗᵢ[ℂ] ℌ :=
      { toFun := fun p => (WithLp.ofLp p).1 • u₀ + ((WithLp.ofLp p).2 : ℌ)
        invFun := fun x => WithLp.toLp 2 (⟪u₀, x⟫_ℂ, ⟨x - ⟪u₀, x⟫_ℂ • u₀, hproj_mem x⟩)
        left_inv := fun p => by
          rcases p with ⟨c, v⟩
          apply WithLp.ofLp_injective 2
          ext
          · change ⟪u₀, c • u₀ + (v : ℌ)⟫_ℂ = c
            rw [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
              hu₀_norm, (hV_mem v.1).mp v.2]
            simp
          · change c • u₀ + (v : ℌ) - ⟪u₀, c • u₀ + (v : ℌ)⟫_ℂ • u₀ = (v : ℌ)
            have hc : ⟪u₀, c • u₀ + (v : ℌ)⟫_ℂ = c := by
              rw [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
                hu₀_norm, (hV_mem v.1).mp v.2]
              simp
            rw [hc]; abel
        right_inv := fun x => by
          change ⟪u₀, x⟫_ℂ • u₀ + (x - ⟪u₀, x⟫_ℂ • u₀) = x
          abel
        map_add' := fun p q => by
          change ((WithLp.ofLp p).1 + (WithLp.ofLp q).1) • u₀ +
              ((WithLp.ofLp p).2.1 + (WithLp.ofLp q).2.1) =
            ((WithLp.ofLp p).1 • u₀ + (WithLp.ofLp p).2.1) +
              ((WithLp.ofLp q).1 • u₀ + (WithLp.ofLp q).2.1)
          rw [add_smul]; abel
        map_smul' := fun a p => by
          change (a * (WithLp.ofLp p).1) • u₀ + a • (WithLp.ofLp p).2.1 =
            a • ((WithLp.ofLp p).1 • u₀ + (WithLp.ofLp p).2.1)
          rw [smul_add, smul_smul]
        norm_map' := fun p => by
          rcases p with ⟨c, v⟩
          have horth : ⟪c • u₀, (v : ℌ)⟫_ℂ = 0 := by
            rw [inner_smul_left, (hV_mem v.1).mp v.2, mul_zero]
          have hsq1 : ‖c • u₀ + (v : ℌ)‖ ^ 2 = ‖c‖ ^ 2 + ‖v‖ ^ 2 := by
            have h1 := norm_add_sq (𝕜 := ℂ) (c • u₀) (v : ℌ)
            rw [horth, RCLike.re_to_complex, Complex.zero_re, norm_smul, hu₀_norm, mul_one] at h1
            change ‖c • u₀ + (v : ℌ)‖ ^ 2 = ‖c‖ ^ 2 + ‖(v : ℌ)‖ ^ 2
            linarith
          have hsq2 : ‖WithLp.toLp 2 (c, v)‖ ^ 2 = ‖c‖ ^ 2 + ‖v‖ ^ 2 := by
            have h1 : ⟪WithLp.toLp 2 (c, v), WithLp.toLp 2 (c, v)⟫_ℂ =
                ⟪c, c⟫_ℂ + ⟪v, v⟫_ℂ := WithLp.prod_inner_apply _ _
            simp only [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), RCLike.ofReal_eq_complex_ofReal] at h1
            have hre := congrArg Complex.re h1
            simp only [← Complex.ofReal_pow, Complex.add_re, Complex.ofReal_re] at hre
            exact hre
          change ‖c • u₀ + (v : ℌ)‖ = ‖WithLp.toLp 2 (c, v)‖
          nlinarith [norm_nonneg (c • u₀ + (v : ℌ)), norm_nonneg (WithLp.toLp 2 (c, v))] }
    -- Norm bound `‖A‖ < 1`.
    have hAnorm : ‖A‖ < 1 := by
      set r_max : ℝ := max |r₀| ‖A'‖
      have hr_lt : r_max < 1 := max_lt hr₀ hA'norm
      have hr_nonneg : 0 ≤ r_max := le_trans (abs_nonneg _) (le_max_left _ _)
      have hA_Phi : ∀ (c : ℂ) (v : V),
          A (Φ (WithLp.toLp 2 (c, v))) = Φ (WithLp.toLp 2 ((r₀ : ℂ) * c, A' v)) := fun c v => by
        dsimp only [A, K, A', K']
        rw [hsOp_finSum_real J u hu_real μ, Fin.sum_univ_succ]
        change ((r₀ : ℂ) * ⟪u₀, c • u₀ + (v : ℌ)⟫_ℂ) • u₀ +
            ∑ i : Fin m, ((μ' i : ℂ) * ⟪(u' i : ℌ), c • u₀ + (v : ℌ)⟫_ℂ) • (u' i : ℌ) =
          ((r₀ : ℂ) * c) • u₀ + (hsOp J_V K' v : ℌ)
        have hc0 : ⟪u₀, c • u₀ + (v : ℌ)⟫_ℂ = c := by
          rw [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hu₀_norm,
            (hV_mem v.1).mp v.2]; simp
        rw [hc0]
        congr 1
        rw [hsOp_finSum_real J_V u' hu'_real μ' v, Submodule.coe_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hiu : ⟪(u' i : ℌ), c • u₀ + (v : ℌ)⟫_ℂ = ⟪u' i, v⟫_ℂ := by
          rw [inner_add_right, inner_smul_right, (inner_eq_zero_symm).mpr ((hV_mem _).mp (hu'_mem i)),
            mul_zero, zero_add]; rfl
        rw [hiu]; rfl
      have hA_le : ‖A‖ ≤ r_max := by
        refine ContinuousLinearMap.opNorm_le_bound _ hr_nonneg fun x => ?_
        set p := Φ.symm x
        have hx : x = Φ p := (Φ.apply_symm_apply x).symm
        rcases p with ⟨c, v⟩
        have h1 : ‖A (Φ (WithLp.toLp 2 (c, v)))‖ ^ 2 ≤ (r_max * ‖Φ (WithLp.toLp 2 (c, v))‖) ^ 2 := by
          rw [hA_Phi c v, Φ.norm_map, Φ.norm_map]
          have hnorm_pair : ∀ (a : ℂ) (w : V), ‖WithLp.toLp 2 (a, w)‖ ^ 2 = ‖a‖ ^ 2 + ‖w‖ ^ 2 :=
            fun a w => by
              have h : ⟪WithLp.toLp 2 (a, w), WithLp.toLp 2 (a, w)⟫_ℂ = ⟪a, a⟫_ℂ + ⟪w, w⟫_ℂ :=
                WithLp.prod_inner_apply (WithLp.toLp 2 (a, w)) (WithLp.toLp 2 (a, w))
              simp only [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), RCLike.ofReal_eq_complex_ofReal] at h
              have hre := congrArg Complex.re h
              simp only [← Complex.ofReal_pow, Complex.add_re, Complex.ofReal_re] at hre
              exact hre
          rw [mul_pow, hnorm_pair, hnorm_pair, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            mul_pow]
          have h1a : |r₀| ^ 2 ≤ r_max ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
          have h1b : ‖A' v‖ ^ 2 ≤ r_max ^ 2 * ‖v‖ ^ 2 := by
            have hv1 : ‖A' v‖ ≤ ‖A'‖ * ‖v‖ := ContinuousLinearMap.le_opNorm A' v
            have hv2 : ‖A'‖ ≤ r_max := le_max_right _ _
            have hv3 : ‖A' v‖ ≤ r_max * ‖v‖ :=
              hv1.trans (mul_le_mul_of_nonneg_right hv2 (norm_nonneg v))
            nlinarith [norm_nonneg (A' v), mul_nonneg hr_nonneg (norm_nonneg v)]
          nlinarith [sq_nonneg ‖c‖]
        rw [hx]
        nlinarith [norm_nonneg (A (Φ (WithLp.toLp 2 (c, v)))),
          mul_nonneg hr_nonneg (norm_nonneg (Φ (WithLp.toLp 2 (c, v))))]
      exact hA_le.trans_lt hr_lt
    -- Construct `ψ := Γ(Φ) (fockProdEquiv.symm (pairExp1D r₀ ⊗̂ ψ'))`.
    set ψ : FockSpace ℌ :=
      secondQuantUnitary Φ (fockProdEquiv.symm (tmulHilbert (pairExp1D r₀ hr₀) ψ'))
    -- Compute `‖ψ‖^2`.
    have hψ_norm : ‖ψ‖ ^ 2 = ∏ i : Fin (m + 1), (1 - (μ i) ^ 2) ^ (-(1 / 2 : ℝ)) := by
      dsimp only [ψ]
      rw [(secondQuantUnitary Φ).norm_map, fockProdEquiv.symm.norm_map, norm_tmulHilbert,
        mul_pow, norm_pairExp1D_sq hr₀, hψ'_norm, Fin.prod_univ_succ]
    -- Compute `⟪ψ, expVec g⟫` to identify all sectors `ψ n = pairExpSeq K n`.
    have hψ_expVec : ∀ g : ℌ,
        ⟪ψ, expVec g⟫_ℂ = Complex.exp ((1 / 2 : ℂ) * ⟪K, tmulHilbert g g⟫_ℂ) := fun g => by
      set c : ℂ := ⟪u₀, g⟫_ℂ
      set v : V := ⟨g - ⟪u₀, g⟫_ℂ • u₀, hproj_mem g⟩
      have hg : g = Φ (WithLp.toLp 2 (c, v)) := by
        change g = c • u₀ + (g - c • u₀); abel
      have h1 : ⟪ψ, expVec g⟫_ℂ =
          ⟪pairExp1D r₀ hr₀, expVec c⟫_ℂ * ⟪ψ', expVec v⟫_ℂ := by
        dsimp only [ψ]
        rw [hg, ← secondQuantUnitary_expVec Φ, (secondQuantUnitary Φ).inner_map_map,
          ← fockProdEquiv.inner_map_map, LinearIsometryEquiv.apply_symm_apply,
          fockProdEquiv_expVec, inner_tmulHilbert]
      rw [h1, inner_pairExp1D_expVec hr₀ c]
      have h2 : ⟪ψ', expVec v⟫_ℂ = Complex.exp ((1 / 2 : ℂ) * ⟪K', tmulHilbert v v⟫_ℂ) := by
        have hmem_K' : Memℓp (pairExpSeq K') 2 := by
          have hEq : (ψ' : (n : ℕ) → SymHilbert n V) = pairExpSeq K' := funext hψ'_sec
          rw [← hEq]
          exact lp.memℓp ψ'
        have hψ'_eq : ψ' = ⟨pairExpSeq K', hmem_K'⟩ := lp.ext (funext hψ'_sec)
        rw [hψ'_eq]
        simpa [one_div] using inner_pairExp_expVec K' hmem_K' v
      rw [h2, ← Complex.exp_add]
      congr 1
      have hK_inner : ⟪K, tmulHilbert g g⟫_ℂ = (r₀ : ℂ) * c ^ 2 + ⟪K', tmulHilbert v v⟫_ℂ := by
        dsimp only [K, K']
        rw [Fin.sum_univ_succ, inner_add_left, inner_smul_left, inner_tmulHilbert,
          Complex.conj_ofReal, sq]
        congr 1
        rw [sum_inner, sum_inner]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_smul_left, inner_smul_left, inner_tmulHilbert, inner_tmulHilbert]
        have hiv : ⟪(u' i : ℌ), g⟫_ℂ = ⟪u' i, v⟫_ℂ := by
          change ⟪(u' i : ℌ), g⟫_ℂ = ⟪(u' i : ℌ), g - c • u₀⟫_ℂ
          rw [inner_sub_right, inner_smul_right,
            (inner_eq_zero_symm).mpr ((hV_mem _).mp (hu'_mem i)), mul_zero, sub_zero]
        rw [hiv]
      rw [hK_inner]; ring
    have hψ_sec : ∀ n : ℕ, ψ n = pairExpSeq K n :=
      sector_eq_pairExpSeq_of_inner_expVec ψ K hψ_expVec
    -- Compute `⟪ψ, weylOp g ψ⟫`.
    have hA_Phi : ∀ (c : ℂ) (v : V),
        A (Φ (WithLp.toLp 2 (c, v))) = Φ (WithLp.toLp 2 ((r₀ : ℂ) * c, A' v)) := fun c v => by
      dsimp only [A, K, A', K']
      rw [hsOp_finSum_real J u hu_real μ, Fin.sum_univ_succ]
      change ((r₀ : ℂ) * ⟪u₀, c • u₀ + (v : ℌ)⟫_ℂ) • u₀ +
          ∑ i : Fin m, ((μ' i : ℂ) * ⟪(u' i : ℌ), c • u₀ + (v : ℌ)⟫_ℂ) • (u' i : ℌ) =
        ((r₀ : ℂ) * c) • u₀ + (hsOp J_V K' v : ℌ)
      have hc0 : ⟪u₀, c • u₀ + (v : ℌ)⟫_ℂ = c := by
        rw [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hu₀_norm,
          (hV_mem v.1).mp v.2]; simp
      rw [hc0]; congr 1
      rw [hsOp_finSum_real J_V u' hu'_real μ' v, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hiu : ⟪(u' i : ℌ), c • u₀ + (v : ℌ)⟫_ℂ = ⟪u' i, v⟫_ℂ := by
        rw [inner_add_right, inner_smul_right, (inner_eq_zero_symm).mpr ((hV_mem _).mp (hu'_mem i)),
          mul_zero, zero_add]; rfl
      rw [hiu]; rfl
    have hJ_Phi : ∀ (c : ℂ) (v : V),
        J.toEquiv (Φ (WithLp.toLp 2 (c, v))) = Φ (WithLp.toLp 2 (starRingEnd ℂ c, J_V.toEquiv v)) :=
      fun c v => by
        change J.toEquiv (c • u₀ + (v : ℌ)) = starRingEnd ℂ c • u₀ + (J.toEquiv v.1)
        rw [map_add, map_smulₛₗ, hu₀_real]
    have hinv_Phi : ∀ (c : ℂ) (v : V),
        invOneSubSq A hAnorm (Φ (WithLp.toLp 2 (c, v))) =
          Φ (WithLp.toLp 2 ((((1 - r₀ ^ 2 : ℝ) : ℂ)⁻¹) * c, invOneSubSq A' hA'norm v)) := by
      intro c v
      have h1mr2_ne : ((1 - r₀ ^ 2 : ℝ) : ℂ) ≠ 0 := by
        have hpos : (0 : ℝ) < 1 - r₀ ^ 2 := by
          have := abs_lt.mp hr₀; nlinarith
        exact Complex.ofReal_ne_zero.mpr hpos.ne'
      have hmul : (1 - A * A) (Φ (WithLp.toLp 2
            ((((1 - r₀ ^ 2 : ℝ) : ℂ)⁻¹) * c, invOneSubSq A' hA'norm v))) =
          Φ (WithLp.toLp 2 (c, v)) := by
        rw [sub_apply, one_apply_eq_self, mul_apply_eq_comp,
          hA_Phi, hA_Phi, ← map_sub]
        congr 1
        refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
        · change (((1 - r₀ ^ 2 : ℝ) : ℂ)⁻¹) * c -
              (r₀ : ℂ) * ((r₀ : ℂ) * ((((1 - r₀ ^ 2 : ℝ) : ℂ)⁻¹) * c)) = c
          have hfac : (((1 - r₀ ^ 2 : ℝ) : ℂ)⁻¹) * c -
              (r₀ : ℂ) * ((r₀ : ℂ) * ((((1 - r₀ ^ 2 : ℝ) : ℂ)⁻¹) * c)) =
              ((1 - r₀ ^ 2 : ℝ) : ℂ) * ((((1 - r₀ ^ 2 : ℝ) : ℂ)⁻¹) * c) := by
            push_cast; ring
          rw [hfac, ← mul_assoc, mul_inv_cancel₀ h1mr2_ne, one_mul]
        · change invOneSubSq A' hA'norm v - A' (A' (invOneSubSq A' hA'norm v)) = v
          have hv := congrArg (fun T : V →L[ℂ] V => T v) (one_sub_sq_mul_invOneSubSq A' hA'norm)
          simpa [mul_apply_eq_comp, sub_apply, one_apply_eq_self] using hv
      calc invOneSubSq A hAnorm (Φ (WithLp.toLp 2 (c, v)))
          = invOneSubSq A hAnorm ((1 - A * A) (Φ (WithLp.toLp 2
              ((((1 - r₀ ^ 2 : ℝ) : ℂ)⁻¹) * c, invOneSubSq A' hA'norm v)))) := by rw [hmul]
        _ = (invOneSubSq A hAnorm * (1 - A * A)) (Φ (WithLp.toLp 2
              ((((1 - r₀ ^ 2 : ℝ) : ℂ)⁻¹) * c, invOneSubSq A' hA'norm v))) := rfl
        _ = Φ (WithLp.toLp 2 ((((1 - r₀ ^ 2 : ℝ) : ℂ)⁻¹) * c, invOneSubSq A' hA'norm v)) := by
            rw [invOneSubSq_mul_one_sub_sq A hAnorm, one_apply_eq_self]
    refine ⟨ψ, hAnorm, hψ_sec, hψ_norm, fun g => ?_⟩
    set c : ℂ := ⟪u₀, g⟫_ℂ
    set v : V := ⟨g - ⟪u₀, g⟫_ℂ • u₀, hproj_mem g⟩
    have hg : g = Φ (WithLp.toLp 2 (c, v)) := by
      change g = c • u₀ + (g - c • u₀); abel
    have hweyl1 : ⟪ψ, weylOp g ψ⟫_ℂ =
        ⟪pairExp1D r₀ hr₀, weylOp c (pairExp1D r₀ hr₀)⟫_ℂ * ⟪ψ', weylOp v ψ'⟫_ℂ := by
      dsimp only [ψ]
      rw [hg, ← secondQuantUnitary_weylOp Φ, (secondQuantUnitary Φ).inner_map_map,
        inner_fockProdEquiv_symm_weylOp]
    rw [hweyl1, inner_pairExp1D_weylOp hr₀ c, hψ'_weyl v]
    have hnorm_prod : (((1 - r₀ ^ 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((‖ψ'‖ ^ 2 : ℝ) : ℂ) =
        ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hψ_norm, hψ'_norm, Fin.prod_univ_succ]
    have hexp_eq :
        -((‖c - (r₀ : ℂ) * starRingEnd ℂ c‖ ^ 2 / (2 * (1 - r₀ ^ 2)) : ℝ) : ℂ) +
          -((⟪v - A' (J_V.toEquiv v), invOneSubSq A' hA'norm (v - A' (J_V.toEquiv v))⟫_ℂ) / 2) =
        -((⟪g - A (J.toEquiv g), invOneSubSq A hAnorm (g - A (J.toEquiv g))⟫_ℂ) / 2) := by
      have hdiff : g - A (J.toEquiv g) =
          Φ (WithLp.toLp 2 (c - (r₀ : ℂ) * starRingEnd ℂ c, v - A' (J_V.toEquiv v))) := by
        rw [hg, hJ_Phi, hA_Phi, ← map_sub]; rfl
      rw [hdiff, hinv_Phi, Φ.inner_map_map, WithLp.prod_inner_apply]
      have h1d : ⟪c - (r₀ : ℂ) * starRingEnd ℂ c,
            (((1 - r₀ ^ 2 : ℝ) : ℂ)⁻¹) * (c - (r₀ : ℂ) * starRingEnd ℂ c)⟫_ℂ =
          ((‖c - (r₀ : ℂ) * starRingEnd ℂ c‖ ^ 2 / (1 - r₀ ^ 2) : ℝ) : ℂ) := by
        rw [RCLike.inner_apply, mul_assoc, Complex.mul_conj']
        push_cast; ring
      rw [h1d]
      have h1mr2_ne : (1 - (r₀ : ℂ) ^ 2) ≠ 0 := by
        have hpos : (0 : ℝ) < 1 - r₀ ^ 2 := by have := abs_lt.mp hr₀; nlinarith
        exact_mod_cast hpos.ne'
      push_cast
      field_simp [h1mr2_ne]
      ring
    calc (((1 - r₀ ^ 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          Complex.exp (-((‖c - (r₀ : ℂ) * starRingEnd ℂ c‖ ^ 2 / (2 * (1 - r₀ ^ 2)) : ℝ) : ℂ)) *
          (((‖ψ'‖ ^ 2 : ℝ) : ℂ) *
            Complex.exp (-((⟪v - A' (J_V.toEquiv v),
              invOneSubSq A' hA'norm (v - A' (J_V.toEquiv v))⟫_ℂ) / 2)))
        = ((((1 - r₀ ^ 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((‖ψ'‖ ^ 2 : ℝ) : ℂ)) *
          (Complex.exp (-((‖c - (r₀ : ℂ) * starRingEnd ℂ c‖ ^ 2 / (2 * (1 - r₀ ^ 2)) : ℝ) : ℂ)) *
            Complex.exp (-((⟪v - A' (J_V.toEquiv v),
              invOneSubSq A' hA'norm (v - A' (J_V.toEquiv v))⟫_ℂ) / 2))) := by ring
      _ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) *
            Complex.exp (-((⟪g - A (J.toEquiv g),
              invOneSubSq A hAnorm (g - A (J.toEquiv g))⟫_ℂ) / 2)) := by
          rw [hnorm_prod, ← Complex.exp_add, hexp_eq]

/-- Finite Gram–Schmidt orthonormalization preserving `J`-reality. -/
lemma gramSchmidt_real {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (J : Conjugation ℌ) (L : List ℌ) (hL : ∀ x ∈ L, J.IsReal x) :
    ∃ (m : ℕ) (e : Fin m → ℌ),
      (∀ i, J.IsReal (e i)) ∧ Orthonormal ℂ e ∧
      ∀ x ∈ L, x = ∑ i : Fin m, ⟪e i, x⟫_ℂ • e i := by
  induction L with
  | nil =>
    exact ⟨0, Fin.elim0, fun i => Fin.elim0 i, by simp, fun _ hx => by simp at hx⟩
  | cons x xs ih =>
    have hx_real : J.IsReal x := hL x List.mem_cons_self
    rcases ih (fun y hy => hL y (List.mem_cons_of_mem x hy)) with ⟨m, e, he_real, he_orth, he_span⟩
    set w : ℌ := x - ∑ i : Fin m, ⟪e i, x⟫_ℂ • e i
    have hw_real : J.IsReal w := by
      change J.toEquiv (x - ∑ i : Fin m, ⟪e i, x⟫_ℂ • e i) = x - ∑ i : Fin m, ⟪e i, x⟫_ℂ • e i
      rw [map_sub, hx_real, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smulₛₗ, J.inner_real_conj (he_real i) hx_real, he_real i]
    have hw_orth : ∀ i : Fin m, ⟪e i, w⟫_ℂ = 0 := fun i => by
      dsimp only [w]
      rw [inner_sub_right, inner_sum]
      have hsum : ∑ j : Fin m, ⟪e i, ⟪e j, x⟫_ℂ • e j⟫_ℂ = ⟪e i, x⟫_ℂ := by
        simp_rw [inner_smul_right, orthonormal_iff_ite.mp he_orth, mul_ite, mul_one, mul_zero]
        simp
      rw [hsum, sub_self]
    by_cases hw : w = 0
    · refine ⟨m, e, he_real, he_orth, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact sub_eq_zero.mp hw
      · exact he_span y hy'
    · set u_new : ℌ := ((‖w‖ : ℂ)⁻¹) • w
      have hw_norm_pos : (0 : ℝ) < ‖w‖ := norm_pos_iff.mpr hw
      have hu_real : J.IsReal u_new := by
        change J.toEquiv (((‖w‖ : ℂ)⁻¹) • w) = ((‖w‖ : ℂ)⁻¹) • w
        rw [map_smulₛₗ, map_inv₀, Complex.conj_ofReal, hw_real]
      have hu_norm : ‖u_new‖ = 1 := by
        dsimp only [u_new]
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hw_norm_pos.le,
          inv_mul_cancel₀ hw_norm_pos.ne']
      have hu_orth_e : ∀ i : Fin m, ⟪e i, u_new⟫_ℂ = 0 := fun i => by
        dsimp only [u_new]; rw [inner_smul_right, hw_orth i, mul_zero]
      let e' : Fin (m + 1) → ℌ := Fin.snoc e u_new
      have he'_real : ∀ j : Fin (m + 1), J.IsReal (e' j) :=
        Fin.lastCases (by simpa [e'] using hu_real) (fun i => by simpa [e'] using he_real i)
      have he'_orth : Orthonormal ℂ e' := by
        rw [orthonormal_iff_ite]
        intro i j
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp [e', hu_norm]
          · have hne : Fin.last m ≠ j'.castSucc := (Fin.castSucc_ne_last j').symm
            simp only [e', Fin.snoc_last, Fin.snoc_castSucc, hne, ↓reduceIte]
            exact inner_eq_zero_symm.mpr (hu_orth_e j')
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · have hne : i'.castSucc ≠ Fin.last m := Fin.castSucc_ne_last i'
            simp only [e', Fin.snoc_castSucc, Fin.snoc_last, hne, ↓reduceIte]
            exact hu_orth_e i'
          · simp only [e', Fin.snoc_castSucc, Fin.castSucc_inj]
            exact (orthonormal_iff_ite.mp he_orth) i' j'
      refine ⟨m + 1, e', he'_real, he'_orth, fun y hy => ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [e', Fin.snoc_castSucc, Fin.snoc_last]
      rcases List.mem_cons.mp hy with hyx | hy'
      · subst hyx
        have hux : ⟪u_new, y⟫_ℂ = (‖w‖ : ℂ) := by
          have hx_decomp : y = w + ∑ i : Fin m, ⟪e i, y⟫_ℂ • e i := by dsimp only [w]; abel
          rw [hx_decomp, inner_add_right, inner_sum]
          have h0 : ∑ i : Fin m, ⟪u_new, ⟪e i, y⟫_ℂ • e i⟫_ℂ = 0 :=
            Finset.sum_eq_zero fun i _ => by
              rw [inner_smul_right, inner_eq_zero_symm.mpr (hu_orth_e i), mul_zero]
          rw [h0, add_zero]
          dsimp only [u_new]
          rw [inner_smul_left, map_inv₀, Complex.conj_ofReal,
            inner_self_eq_norm_sq_to_K (𝕜 := ℂ), RCLike.ofReal_eq_complex_ofReal]
          have hne : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_norm_pos.ne'
          field_simp [hne]
        rw [hux]
        dsimp only [u_new]
        rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hw_norm_pos.ne'), one_smul]
        dsimp only [w]; abel
      · have huy : ⟪u_new, y⟫_ℂ = 0 := by
          rw [he_span y hy', inner_sum]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [inner_smul_right, inner_eq_zero_symm.mpr (hu_orth_e i), mul_zero]
        rw [huy, zero_smul, add_zero]
        exact he_span y hy'

/-- Finite-rank `J`-real spectral approximation of any self-adjoint `J`-commuting
Hilbert–Schmidt kernel `K : HilbertTensor ℌ ℌ`. -/
theorem exists_finiteRank_real_diag_approx {ℌ : Type u} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ] (J : Conjugation ℌ) (K : HilbertTensor ℌ ℌ)
    (hsa : IsSelfAdjoint (hsOp J K)) (hcomm : J.Commutes (hsOp J K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (u : Fin m → ℌ) (μ : Fin m → ℝ),
      (∀ i, J.IsReal (u i)) ∧ Orthonormal ℂ u ∧ (∀ i, |μ i| ≤ ‖hsOp J K‖) ∧
      let K_W : HilbertTensor ℌ ℌ := ∑ i : Fin m, (μ i : ℂ) • tmulHilbert (u i) (u i)
      ‖K - K_W‖ < ε ∧ ‖K_W‖ ≤ ‖K‖ := by
  -- Step 1: Approximate `K` within `ε` by a finite sum of pure tensors `S = ∑ tmulHilbert a_r b_r`.
  have hK_cl : K ∈ closure (Submodule.span ℂ
      (Set.range fun p : ℌ × ℌ => tmulHilbert p.1 p.2) : Set (HilbertTensor ℌ ℌ)) := by
    have htop : ((Submodule.span ℂ
        (Set.range fun p : ℌ × ℌ => tmulHilbert p.1 p.2)).topologicalClosure :
        Set (HilbertTensor ℌ ℌ)) = Set.univ := by
      rw [dense_span_tmulHilbert_pair]; rfl
    rw [Submodule.topologicalClosure_coe] at htop
    rw [htop]; trivial
  have hspan_list : ∀ S ∈ Submodule.span ℂ (Set.range fun p : ℌ × ℌ => tmulHilbert p.1 p.2),
      ∃ L : List (ℌ × ℌ), S = (L.map fun p => tmulHilbert p.1 p.2).sum := fun S hS_mem => by
    induction hS_mem using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨⟨a, b⟩, rfl⟩
      exact ⟨[(a, b)], by simp⟩
    | zero =>
      exact ⟨[], by simp⟩
    | add x y _ _ hx hy =>
      rcases hx with ⟨L₁, rfl⟩
      rcases hy with ⟨L₂, rfl⟩
      exact ⟨L₁ ++ L₂, by simp⟩
    | smul c x hx0 hx =>
      clear hx0
      rcases hx with ⟨L, rfl⟩
      refine ⟨L.map fun p => (c • p.1, p.2), ?_⟩
      induction L with
      | nil => simp
      | cons p ps ihL =>
        simp only [List.map_cons, List.sum_cons, smul_add, tmulHilbert_smul_left, ihL]
  rcases Metric.mem_closure_iff.mp hK_cl ε hε with ⟨S, hS_mem, hKS_dist⟩
  rcases hspan_list S hS_mem with ⟨L, rfl⟩
  -- Step 2: Orthonormalize the `J`-real and `J`-imaginary parts of all legs in `L`.
  let R : List ℌ := L.flatMap fun p => [J.realPart p.1, J.imagPart p.1, J.realPart p.2, J.imagPart p.2]
  have hR_real : ∀ v ∈ R, J.IsReal v := fun v hv => by
    simp only [R, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with ⟨p, _, rfl | rfl | rfl | rfl⟩
    · exact J.isReal_realPart p.1
    · exact J.isReal_imagPart p.1
    · exact J.isReal_realPart p.2
    · exact J.isReal_imagPart p.2
  rcases gramSchmidt_real J R hR_real with ⟨m, e, he_real, he_orth, he_span⟩
  have hspan_leg : ∀ x : ℌ, J.realPart x ∈ R → J.imagPart x ∈ R →
      x = ∑ i : Fin m, ⟪e i, x⟫_ℂ • e i := fun x hxr hxi => by
    have h1 := he_span (J.realPart x) hxr
    have h2 := he_span (J.imagPart x) hxi
    calc x = J.realPart x + Complex.I • J.imagPart x := (J.realPart_add_I_imagPart x).symm
      _ = (∑ i : Fin m, ⟪e i, J.realPart x⟫_ℂ • e i) +
            Complex.I • (∑ i : Fin m, ⟪e i, J.imagPart x⟫_ℂ • e i) := by
          conv_lhs => rw [h1, h2]
      _ = ∑ i : Fin m, (⟪e i, J.realPart x⟫_ℂ + Complex.I * ⟪e i, J.imagPart x⟫_ℂ) • e i := by
          rw [Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by rw [add_smul, smul_smul]
      _ = ∑ i : Fin m, ⟪e i, x⟫_ℂ • e i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          rw [← inner_smul_right, ← inner_add_right, J.realPart_add_I_imagPart]
  -- Step 3: Diagonalize the `m × m` real symmetric matrix `M i j = Re ⟪e i, A (e j)⟫`.
  set A : ℌ →L[ℂ] ℌ := hsOp J K
  have hAe_real : ∀ j : Fin m, J.IsReal (A (e j)) := fun j => by
    calc J.toEquiv (A (e j)) = A (J.toEquiv (e j)) := hcomm (e j)
      _ = A (e j) := by rw [he_real j]
  have hAe_inner : ∀ i j : Fin m, ⟪e i, A (e j)⟫_ℂ = ((⟪e i, A (e j)⟫_ℂ).re : ℂ) := fun i j =>
    J.inner_real_eq_re (he_real i) (hAe_real j)
  let M : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => (⟪e i, A (e j)⟫_ℂ).re
  have hM : M.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, M, Matrix.of_apply]
    have hsa' : A.adjoint = A := hsa
    have h1 : ⟪e j, A (e i)⟫_ℂ = starRingEnd ℂ ⟪e i, A (e j)⟫_ℂ := by
      calc ⟪e j, A (e i)⟫_ℂ = ⟪A.adjoint (e j), e i⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_left A (e i) (e j)).symm
        _ = ⟪A (e j), e i⟫_ℂ := by rw [hsa']
        _ = starRingEnd ℂ ⟪e i, A (e j)⟫_ℂ := (inner_conj_symm _ _).symm
    have hre := congrArg Complex.re h1
    rw [Complex.conj_re] at hre
    exact hre
  let b := hM.eigenvectorBasis
  let μ : Fin m → ℝ := hM.eigenvalues
  let u : Fin m → ℌ := fun k => ∑ i : Fin m, (b k i : ℂ) • e i
  have hu_real : ∀ k : Fin m, J.IsReal (u k) := fun k => by
    change J.toEquiv (∑ i : Fin m, (b k i : ℂ) • e i) = ∑ i : Fin m, (b k i : ℂ) • e i
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smulₛₗ, Complex.conj_ofReal, he_real i]
  have hb_inner : ∀ k l : Fin m, ∑ i : Fin m, (b k i : ℝ) * (b l i : ℝ) = if k = l then 1 else 0 :=
    fun k l => by
      have h1 := (orthonormal_iff_ite.mp b.orthonormal) k l
      rw [PiLp.inner_apply] at h1
      simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using h1
  have hu_orth : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    intro k l
    dsimp only [u]
    rw [sum_inner]
    have h1 : ∑ i : Fin m, ⟪(b k i : ℂ) • e i, ∑ j : Fin m, (b l j : ℂ) • e j⟫_ℂ =
        ∑ i : Fin m, (((b k i : ℝ) * (b l i : ℝ) : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      have h2 : ∑ j : Fin m, ⟪(b k i : ℂ) • e i, (b l j : ℂ) • e j⟫_ℂ =
          (((b k i : ℝ) * (b l i : ℝ) : ℝ) : ℂ) := by
        simp_rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
          orthonormal_iff_ite.mp he_orth, mul_ite, mul_one, mul_zero]
        simp
      exact h2
    rw [h1, ← Complex.ofReal_sum, hb_inner k l]
    split_ifs <;> simp
  have hu_diag : ∀ k l : Fin m, ⟪u k, A (u l)⟫_ℂ = if k = l then (μ k : ℂ) else 0 := fun k l => by
    dsimp only [u]
    rw [map_sum, sum_inner]
    have h1 : ∑ i : Fin m, ⟪(b k i : ℂ) • e i, ∑ j : Fin m, A ((b l j : ℂ) • e j)⟫_ℂ =
        ((∑ i : Fin m, (b k i : ℝ) * (∑ j : Fin m, M i j * (b l j : ℝ)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, hAe_inner i j]
      simp only [M, Matrix.of_apply, Complex.ofReal_mul]
      ring
    rw [h1]
    have heig : ∀ i : Fin m, ∑ j : Fin m, M i j * (b l j : ℝ) = μ l * (b l i : ℝ) := fun i => by
      have hmul := congrFun (hM.mulVec_eigenvectorBasis l) i
      simpa [Matrix.mulVec, dotProduct, b, μ, Pi.smul_apply, smul_eq_mul] using hmul
    simp_rw [heig]
    have h2 : ∑ i : Fin m, (b k i : ℝ) * (μ l * (b l i : ℝ)) =
        μ l * ∑ i : Fin m, (b k i : ℝ) * (b l i : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h2, hb_inner k l]
    split_ifs with hkl
    · subst hkl; simp
    · simp
  have hμ_le : ∀ k : Fin m, |μ k| ≤ ‖A‖ := fun k => by
    have h1 : ‖⟪u k, A (u k)⟫_ℂ‖ = |μ k| := by
      rw [hu_diag k k, ite_eq_left_iff.mpr (fun h => absurd rfl h), Complex.norm_real,
        Real.norm_eq_abs]
    rw [← h1]
    calc ‖⟪u k, A (u k)⟫_ℂ‖ ≤ ‖u k‖ * ‖A (u k)‖ := norm_inner_le_norm _ _
      _ ≤ ‖u k‖ * (‖A‖ * ‖u k‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm A (u k)) (norm_nonneg _)
      _ = ‖A‖ := by rw [hu_orth.1 k]; ring
  -- Step 4: Show `e i ∈ span u` via `U * star U = 1`, hence `S ∈ span {u k ⊗̂ u l}`.
  have he_in_u : ∀ i : Fin m, e i = ∑ k : Fin m, (b k i : ℂ) • u k := fun i => by
    dsimp only [u]
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hrow : ∀ j : Fin m, ∑ k : Fin m, (b k i : ℝ) * (b k j : ℝ) = if i = j then 1 else 0 :=
      fun j => by
        have hU := congrFun (congrFun (Unitary.coe_mul_star_self hM.eigenvectorUnitary) i) j
        simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, b,
          hM.eigenvectorUnitary_apply] using hU
    have hsum : ∀ j : Fin m, (∑ k : Fin m, (b k i : ℂ) * (b k j : ℂ)) • e j =
        if j = i then e i else 0 := fun j => by
      have hcast : ∑ k : Fin m, (b k i : ℂ) * (b k j : ℂ) =
          ((∑ k : Fin m, (b k i : ℝ) * (b k j : ℝ) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]; simp [Complex.ofReal_mul]
      rw [hcast, hrow j]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji, Ne.symm hji]
    calc e i = ∑ j : Fin m, if j = i then e i else 0 := by simp
      _ = ∑ j : Fin m, (∑ k : Fin m, (b k i : ℂ) * (b k j : ℂ)) • e j :=
          Finset.sum_congr rfl fun j _ => (hsum j).symm
      _ = ∑ j : Fin m, ∑ k : Fin m, ((b k i : ℂ) * (b k j : ℂ)) • e j :=
          Finset.sum_congr rfl fun j _ => Finset.sum_smul
  -- Step 5: Orthogonality of `K - K_W` to `span {u k ⊗̂ u l}` and Pythagoras!
  set K_W : HilbertTensor ℌ ℌ := ∑ k : Fin m, (μ k : ℂ) • tmulHilbert (u k) (u k)
  let W_tens : Submodule ℂ (HilbertTensor ℌ ℌ) :=
    Submodule.span ℂ {z | ∃ k l : Fin m, z = tmulHilbert (u k) (u l)}
  have hKW_mem : K_W ∈ W_tens :=
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, k, rfl⟩)
  have hS_mem_W : (L.map fun p => tmulHilbert p.1 p.2).sum ∈ W_tens := by
    have hleg_mem : ∀ x : ℌ, J.realPart x ∈ R → J.imagPart x ∈ R →
        x ∈ Submodule.span ℂ (Set.range u) := fun x hxr hxi => by
      rw [hspan_leg x hxr hxi]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      rw [he_in_u i]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    have htmul_mem : ∀ {a b : ℌ}, a ∈ Submodule.span ℂ (Set.range u) →
        b ∈ Submodule.span ℂ (Set.range u) → tmulHilbert a b ∈ W_tens := fun {a b} ha hb => by
      induction ha using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨k, rfl⟩
        induction hb using Submodule.span_induction with
        | mem y hy =>
          rcases hy with ⟨l, rfl⟩
          exact Submodule.subset_span ⟨k, l, rfl⟩
        | zero => rw [tmulHilbert_zero_right]; exact Submodule.zero_mem _
        | add y₁ y₂ _ _ hy₁ hy₂ =>
          rw [tmulHilbert_add_right]; exact Submodule.add_mem _ hy₁ hy₂
        | smul c y _ hy =>
          rw [tmulHilbert_smul_right]; exact Submodule.smul_mem _ _ hy
      | zero => rw [tmulHilbert_zero_left]; exact Submodule.zero_mem _
      | add x₁ x₂ _ _ hx₁ hx₂ =>
        rw [tmulHilbert_add_left]; exact Submodule.add_mem _ hx₁ hx₂
      | smul c x _ hx =>
        rw [tmulHilbert_smul_left]; exact Submodule.smul_mem _ _ hx
    have hlist_mem : ∀ L' : List (ℌ × ℌ), (∀ p ∈ L', p ∈ L) →
        (L'.map fun p => tmulHilbert p.1 p.2).sum ∈ W_tens := fun L' hL' => by
      induction L' with
      | nil => simp
      | cons p ps ihL' =>
        simp only [List.map_cons, List.sum_cons]
        have hp : p ∈ L := hL' p List.mem_cons_self
        refine Submodule.add_mem _ (htmul_mem ?_ ?_) (ihL' fun q hq => hL' q (List.mem_cons_of_mem p hq))
        · refine hleg_mem p.1 ?_ ?_
          · exact List.mem_flatMap.mpr ⟨p, hp, by simp⟩
          · exact List.mem_flatMap.mpr ⟨p, hp, by simp⟩
        · refine hleg_mem p.2 ?_ ?_
          · exact List.mem_flatMap.mpr ⟨p, hp, by simp⟩
          · exact List.mem_flatMap.mpr ⟨p, hp, by simp⟩
    exact hlist_mem L fun _ h => h
  have horth_W : ∀ z ∈ W_tens, ⟪z, K - K_W⟫_ℂ = 0 := fun z hz => by
    induction hz using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨k, l, rfl⟩
      rw [inner_sub_right]
      have h1 : ⟪tmulHilbert (u k) (u l), K⟫_ℂ = if k = l then (μ k : ℂ) else 0 := by
        calc ⟪tmulHilbert (u k) (u l), K⟫_ℂ
            = ⟪tmulHilbert (u k) (J.toEquiv (u l)), K⟫_ℂ := by rw [hu_real l]
          _ = ⟪u k, A (u l)⟫_ℂ := (inner_hsOp_right J K (u k) (u l)).symm
          _ = if k = l then (μ k : ℂ) else 0 := hu_diag k l
      have h2 : ⟪tmulHilbert (u k) (u l), K_W⟫_ℂ = if k = l then (μ k : ℂ) else 0 := by
        dsimp only [K_W]
        rw [inner_sum]
        have hterm : ∀ j : Fin m, ⟪tmulHilbert (u k) (u l), (μ j : ℂ) • tmulHilbert (u j) (u j)⟫_ℂ =
            if j = k ∧ j = l then (μ j : ℂ) else 0 := fun j => by
          rw [inner_smul_right, inner_tmulHilbert, orthonormal_iff_ite.mp hu_orth k j,
            orthonormal_iff_ite.mp hu_orth l j]
          by_cases hjk : j = k <;> by_cases hjl : j = l
          · subst hjk; subst hjl; simp
          · subst hjk; simp [hjl, Ne.symm hjl]
          · subst hjl; simp [hjk, Ne.symm hjk]
          · simp [hjk, hjl, Ne.symm hjk, Ne.symm hjl]
        simp_rw [hterm]
        by_cases hkl : k = l
        · subst hkl; simp
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hkl)]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne : ¬(j = k ∧ j = l) := fun ⟨h1, h2⟩ => hkl (h1.symm.trans h2)
          exact ite_eq_right_iff.mpr (fun h => absurd h hne)
      rw [h1, h2, sub_self]
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
  have hdist_le : ‖K - K_W‖ ≤ ‖K - (L.map fun p => tmulHilbert p.1 p.2).sum‖ := by
    have horth1 : ⟪K_W - (L.map fun p => tmulHilbert p.1 p.2).sum, K - K_W⟫_ℂ = 0 :=
      horth_W _ (Submodule.sub_mem _ hKW_mem hS_mem_W)
    have hsplit : K - (L.map fun p => tmulHilbert p.1 p.2).sum =
        (K_W - (L.map fun p => tmulHilbert p.1 p.2).sum) + (K - K_W) := by abel
    have hpyth := norm_add_sq (𝕜 := ℂ) (K_W - (L.map fun p => tmulHilbert p.1 p.2).sum) (K - K_W)
    rw [← hsplit, horth1, RCLike.re_to_complex, Complex.zero_re] at hpyth
    nlinarith [sq_nonneg ‖K_W - (L.map fun p => tmulHilbert p.1 p.2).sum‖,
      norm_nonneg (K - K_W), norm_nonneg (K - (L.map fun p => tmulHilbert p.1 p.2).sum)]
  have hnorm_le : ‖K_W‖ ≤ ‖K‖ := by
    have horth2 : ⟪K_W, K - K_W⟫_ℂ = 0 := horth_W K_W hKW_mem
    have hsplit : K = K_W + (K - K_W) := by abel
    have hpyth := norm_add_sq (𝕜 := ℂ) K_W (K - K_W)
    rw [← hsplit, horth2, RCLike.re_to_complex, Complex.zero_re] at hpyth
    nlinarith [sq_nonneg ‖K - K_W‖, norm_nonneg K_W, norm_nonneg K]
  have hKS_norm : ‖K - (L.map fun p => tmulHilbert p.1 p.2).sum‖ < ε := by
    simpa [dist_eq_norm, norm_sub_rev] using hKS_dist
  exact ⟨m, u, μ, hu_real, hu_orth, hμ_le, hdist_le.trans_lt hKS_norm, hnorm_le⟩

/-- Elementary bound `(1 - x)^{-1/2} ≤ exp(x / (2 (1 - δ)))` for `0 ≤ x ≤ δ < 1`. -/
lemma rpow_neg_half_one_sub_le_exp {x δ : ℝ} (hx0 : 0 ≤ x) (hxδ : x ≤ δ) (hδ : δ < 1) :
    (1 - x) ^ (-(1 / 2 : ℝ)) ≤ Real.exp (x / (2 * (1 - δ))) := by
  have h1mx : 0 < 1 - x := by linarith
  have h1md : 0 < 1 - δ := by linarith
  have hinv : (1 - x)⁻¹ ≤ Real.exp (x / (1 - δ)) := by
    have h1 : (1 - x)⁻¹ = 1 + x / (1 - x) := by field_simp [h1mx.ne']; ring
    have h2 : x / (1 - x) ≤ x / (1 - δ) :=
      div_le_div_of_nonneg_left hx0 h1md (by linarith)
    calc (1 - x)⁻¹ = 1 + x / (1 - x) := h1
      _ ≤ 1 + x / (1 - δ) := by linarith
      _ ≤ Real.exp (x / (1 - δ)) := by linarith [Real.add_one_le_exp (x / (1 - δ))]
  have hpow : ((1 - x)⁻¹) ^ (1 / 2 : ℝ) ≤ (Real.exp (x / (1 - δ))) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (inv_nonneg.mpr h1mx.le) hinv (by norm_num)
  rw [Real.inv_rpow h1mx.le, ← Real.rpow_neg h1mx.le, ← Real.exp_mul] at hpow
  convert hpow using 2
  field_simp [h1md.ne']

/-- Uniform geometric sector bound for finite-rank diagonal pair-exponential kernels. -/
lemma pairExpSeq_fin_norm_sq_le {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (J : Conjugation ℌ) {m : ℕ} (u : Fin m → ℌ) (hu_real : ∀ i, J.IsReal (u i))
    (hu_orth : Orthonormal ℂ u) (μ : Fin m → ℝ) {r R C_HS : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (hR1 : R < 1) (hμ : ∀ i, |μ i| ≤ r)
    (hK_le : ‖∑ i : Fin m, (μ i : ℂ) • tmulHilbert (u i) (u i)‖ ≤ C_HS) (n : ℕ) :
    ‖pairExpSeq (∑ i : Fin m, (μ i : ℂ) • tmulHilbert (u i) (u i)) n‖ ^ 2 ≤
      Real.exp (C_HS ^ 2 / (2 * (R ^ 2 - r ^ 2))) * R ^ n := by
  have hR_pos : 0 < R := hr.trans_lt hrR
  have hR2_sub : 0 < R ^ 2 - r ^ 2 := by nlinarith
  set K_W : HilbertTensor ℌ ℌ := ∑ i : Fin m, (μ i : ℂ) • tmulHilbert (u i) (u i)
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · -- Even sector `2 * k`: scale by `R⁻¹` so eigenvalues have modulus `≤ r / R < 1`.
    let μ_sc : Fin m → ℝ := fun i => μ i / R
    have hμ_sc : ∀ i, |μ_sc i| < 1 := fun i => by
      dsimp only [μ_sc]
      rw [abs_div, abs_of_pos hR_pos, div_lt_one hR_pos]
      exact (hμ i).trans_lt hrR
    rcases exists_pairExp_fin J u hu_real hu_orth μ_sc hμ_sc with
      ⟨ψ_sc, _, hψ_sec, hψ_norm, _⟩
    have hK_sc : (∑ i : Fin m, (μ_sc i : ℂ) • tmulHilbert (u i) (u i)) =
        ((R : ℂ)⁻¹) • K_W := by
      dsimp only [K_W, μ_sc]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]; congr 1; push_cast; ring
    have hsec_eq : ψ_sc (2 * k) = ((R : ℂ)⁻¹) ^ k • pairExpSeq K_W (2 * k) := by
      rw [hψ_sec (2 * k), hK_sc, pairExpSeq_smul_even]
    have hsec_le_total : ‖ψ_sc (2 * k)‖ ^ 2 ≤ ‖ψ_sc‖ ^ 2 := by
      have h1 : ‖ψ_sc (2 * k)‖ ≤ ‖ψ_sc‖ := lp.norm_apply_le_norm (by norm_num) ψ_sc (2 * k)
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hsum_sq : ∑ i : Fin m, (μ i) ^ 2 = ‖K_W‖ ^ 2 := by
      -- `{tmulHilbert (u i) (u i)}` is orthonormal in `HilbertTensor ℌ ℌ`.
      have horth_t : Orthonormal ℂ (fun i : Fin m => tmulHilbert (u i) (u i)) := by
        rw [orthonormal_iff_ite]
        intro i j
        rw [inner_tmulHilbert, orthonormal_iff_ite.mp hu_orth i j]
        split_ifs <;> simp
      have h1 := orthonormal_norm_sq_sum_smul horth_t (fun i : Fin m => (μ i : ℂ))
      dsimp only [K_W]
      rw [h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hnorm_sc_le : ‖ψ_sc‖ ^ 2 ≤ Real.exp (C_HS ^ 2 / (2 * (R ^ 2 - r ^ 2))) := by
      rw [hψ_norm]
      set δ : ℝ := (r / R) ^ 2
      have hδ1 : δ < 1 := by
        have h1 : r / R < 1 := (div_lt_one hR_pos).mpr hrR
        have h0 : 0 ≤ r / R := div_nonneg hr hR_pos.le
        nlinarith
      have hprod_le : ∀ s : Finset (Fin m),
          ∏ i ∈ s, (1 - (μ_sc i) ^ 2) ^ (-(1 / 2 : ℝ)) ≤
            ∏ i ∈ s, Real.exp ((μ_sc i) ^ 2 / (2 * (1 - δ))) := fun s => by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ihs =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have h0_a : 0 ≤ (1 - (μ_sc a) ^ 2) ^ (-(1 / 2 : ℝ)) := by
            have hpos : 0 < 1 - (μ_sc a) ^ 2 := by have := abs_lt.mp (hμ_sc a); nlinarith
            exact Real.rpow_nonneg hpos.le _
          have h0_s : 0 ≤ ∏ i ∈ s, (1 - (μ_sc i) ^ 2) ^ (-(1 / 2 : ℝ)) :=
            Finset.prod_nonneg fun i _ => by
              have hpos : 0 < 1 - (μ_sc i) ^ 2 := by have := abs_lt.mp (hμ_sc i); nlinarith
              exact Real.rpow_nonneg hpos.le _
          have hle_a : (1 - (μ_sc a) ^ 2) ^ (-(1 / 2 : ℝ)) ≤
              Real.exp ((μ_sc a) ^ 2 / (2 * (1 - δ))) := by
            refine rpow_neg_half_one_sub_le_exp (sq_nonneg _) ?_ hδ1
            dsimp only [μ_sc, δ]
            have h1 : |μ a / R| ≤ r / R := by
              rw [abs_div, abs_of_pos hR_pos]
              exact div_le_div_of_nonneg_right (hμ a) hR_pos.le
            have h2 : (|μ a / R|) ^ 2 ≤ (r / R) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
            simpa [sq_abs] using h2
          exact mul_le_mul hle_a ihs h0_s (Real.exp_nonneg _)
      calc ∏ i : Fin m, (1 - (μ_sc i) ^ 2) ^ (-(1 / 2 : ℝ))
          ≤ ∏ i : Fin m, Real.exp ((μ_sc i) ^ 2 / (2 * (1 - δ))) := hprod_le Finset.univ
        _ = Real.exp (∑ i : Fin m, (μ_sc i) ^ 2 / (2 * (1 - δ))) := (Real.exp_sum _ _).symm
        _ = Real.exp ((∑ i : Fin m, (μ i) ^ 2) / (2 * (R ^ 2 - r ^ 2))) := by
            congr 1
            have hsimp : ∀ i : Fin m, (μ_sc i) ^ 2 / (2 * (1 - δ)) =
                (μ i) ^ 2 / (2 * (R ^ 2 - r ^ 2)) := fun i => by
              dsimp only [μ_sc, δ]
              have hR2 : R ^ 2 ≠ 0 := (pow_pos hR_pos 2).ne'
              have hsub : 1 - (r / R) ^ 2 = (R ^ 2 - r ^ 2) / R ^ 2 := by field_simp [hR2]
              rw [div_pow, hsub]
              field_simp [hR2, hR2_sub.ne']
            simp_rw [hsimp]
            rw [← Finset.sum_div]
        _ ≤ Real.exp (C_HS ^ 2 / (2 * (R ^ 2 - r ^ 2))) := by
            refine Real.exp_le_exp.mpr ?_
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            rw [hsum_sq]
            exact pow_le_pow_left₀ (norm_nonneg _) hK_le 2
    have hsec_norm : ‖ψ_sc (2 * k)‖ ^ 2 = (R ^ (2 * k))⁻¹ * ‖pairExpSeq K_W (2 * k)‖ ^ 2 := by
      rw [hsec_eq, norm_smul, norm_pow, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hR_pos.le, mul_pow, inv_pow, ← inv_pow, ← pow_mul, mul_comm k 2,
        inv_pow]
    have hstep : (R ^ (2 * k))⁻¹ * ‖pairExpSeq K_W (2 * k)‖ ^ 2 ≤
        Real.exp (C_HS ^ 2 / (2 * (R ^ 2 - r ^ 2))) := by
      rw [← hsec_norm]; exact hsec_le_total.trans hnorm_sc_le
    have hRk_pos : 0 < R ^ (2 * k) := pow_pos hR_pos (2 * k)
    calc ‖pairExpSeq K_W (2 * k)‖ ^ 2
        = ((R ^ (2 * k))⁻¹ * ‖pairExpSeq K_W (2 * k)‖ ^ 2) * R ^ (2 * k) := by
          field_simp [hRk_pos.ne']
      _ ≤ Real.exp (C_HS ^ 2 / (2 * (R ^ 2 - r ^ 2))) * R ^ (2 * k) :=
          mul_le_mul_of_nonneg_right hstep hRk_pos.le
  · -- Odd sector `2 * k + 1` vanishes identically.
    rw [pairExpSeq_odd, norm_zero, zero_pow two_ne_zero]
    positivity

/-- Geometric sector-norm decay for any self-adjoint `J`-commuting Hilbert–Schmidt contraction
`K`: there exist `C ≥ 0` and `R ∈ [0, 1)` such that `‖pairExpSeq K n‖² ≤ C * R^n` for all `n`. -/
lemma pairExpSeq_norm_sq_le_geom {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (J : Conjugation ℌ) (K : HilbertTensor ℌ ℌ)
    (hsa : IsSelfAdjoint (hsOp J K)) (hcomm : J.Commutes (hsOp J K))
    (hnorm : ‖hsOp J K‖ < 1) :
    ∃ (C R : ℝ), 0 ≤ C ∧ 0 ≤ R ∧ R < 1 ∧ ∀ n : ℕ, ‖pairExpSeq K n‖ ^ 2 ≤ C * R ^ n := by
  set r : ℝ := ‖hsOp J K‖
  set R : ℝ := (r + 1) / 2
  have hr0 : 0 ≤ r := norm_nonneg _
  have hrR : r < R := by dsimp only [R]; linarith
  have hR1 : R < 1 := by dsimp only [R]; linarith
  have hR0 : 0 ≤ R := hr0.trans hrR.le
  set C_K : ℝ := Real.exp (‖K‖ ^ 2 / (2 * (R ^ 2 - r ^ 2)))
  refine ⟨C_K, R, Real.exp_nonneg _, hR0, hR1, fun n => ?_⟩
  have hex : ∀ N : ℕ, ∃ K_N : HilbertTensor ℌ ℌ,
      ‖K - K_N‖ < ((N : ℝ) + 1)⁻¹ ∧ ‖pairExpSeq K_N n‖ ^ 2 ≤ C_K * R ^ n := fun N => by
    rcases exists_finiteRank_real_diag_approx J K hsa hcomm
        (inv_pos.mpr (by positivity : (0 : ℝ) < (N : ℝ) + 1)) with
      ⟨m, u, μ, hu_real, hu_orth, hμ, hdist, hKle⟩
    refine ⟨∑ i : Fin m, (μ i : ℂ) • tmulHilbert (u i) (u i), hdist, ?_⟩
    exact pairExpSeq_fin_norm_sq_le J u hu_real hu_orth μ hr0 hrR hR1 hμ hKle n
  choose K_seq hdist_seq hnorm_seq using hex
  have hK_tend : Tendsto K_seq atTop (𝓝 K) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rcases exists_nat_gt ε⁻¹ with ⟨N₀, hN₀⟩
    refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN => ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    calc ‖K - K_seq N‖ < ((N : ℝ) + 1)⁻¹ := hdist_seq N
      _ < ε := by
          have h1 : ε⁻¹ < (N : ℝ) + 1 := by
            have hN' : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
            linarith
          simpa [inv_inv] using (inv_lt_inv₀ (by positivity) (inv_pos.mpr hε)).mpr h1
  have hsec_tend : Tendsto (fun N => ‖pairExpSeq (K_seq N) n‖ ^ 2) atTop
      (𝓝 (‖pairExpSeq K n‖ ^ 2)) :=
    ((continuous_pairExpSeq n).norm.pow 2).continuousAt.tendsto.comp hK_tend
  exact le_of_tendsto hsec_tend (Eventually.of_forall hnorm_seq)

/-- Existence of a sequence of finite-rank diagonal pair-exponential states converging to
`pairExpSeq K` sectorwise with uniform geometric domination. -/
lemma pairExpSeq_mem_l2 {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (J : Conjugation ℌ) (K : HilbertTensor ℌ ℌ)
    (hsa : IsSelfAdjoint (hsOp J K)) (hcomm : J.Commutes (hsOp J K))
    (hnorm : ‖hsOp J K‖ < 1) :
    Memℓp (pairExpSeq K) 2 := by
  rcases pairExpSeq_norm_sq_le_geom J K hsa hcomm hnorm with ⟨C_K, R, _, hR0, hR1, hbound⟩
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have hgeom : Summable (fun n : ℕ => C_K * R ^ n) :=
    (summable_geometric_of_lt_one hR0 hR1).mul_left C_K
  refine hgeom.of_nonneg_of_le (fun _ => by positivity) fun n => ?_
  have hr2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  rw [hr2, Real.rpow_two]
  exact hbound n

/-- General unnormalized bosonic pair-exponential state `exp(+½ a*(K) a*) Ω ∈ FockSpace ℌ`
for any self-adjoint `J`-commuting Hilbert–Schmidt contraction `K : HilbertTensor ℌ ℌ`. -/
def pairExpState {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (J : Conjugation ℌ) (K : HilbertTensor ℌ ℌ)
    (hsa : IsSelfAdjoint (hsOp J K)) (hcomm : J.Commutes (hsOp J K))
    (hnorm : ‖hsOp J K‖ < 1) : FockSpace ℌ :=
  ⟨pairExpSeq K, pairExpSeq_mem_l2 J K hsa hcomm hnorm⟩

@[simp]
lemma pairExpState_apply {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (J : Conjugation ℌ) (K : HilbertTensor ℌ ℌ)
    (hsa : IsSelfAdjoint (hsOp J K)) (hcomm : J.Commutes (hsOp J K))
    (hnorm : ‖hsOp J K‖ < 1) (n : ℕ) :
    pairExpState J K hsa hcomm hnorm n = pairExpSeq K n :=
  rfl

lemma inner_pairExpState_expVec {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (J : Conjugation ℌ) (K : HilbertTensor ℌ ℌ)
    (hsa : IsSelfAdjoint (hsOp J K)) (hcomm : J.Commutes (hsOp J K))
    (hnorm : ‖hsOp J K‖ < 1) (g : ℌ) :
    ⟪pairExpState J K hsa hcomm hnorm, expVec g⟫_ℂ =
      Complex.exp ((1 / 2 : ℂ) * ⟪K, tmulHilbert g g⟫_ℂ) := by
  simpa [pairExpState, one_div] using inner_pairExp_expVec K (pairExpSeq_mem_l2 J K hsa hcomm hnorm) g

lemma one_le_norm_pairExpState {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (J : Conjugation ℌ) (K : HilbertTensor ℌ ℌ)
    (hsa : IsSelfAdjoint (hsOp J K)) (hcomm : J.Commutes (hsOp J K))
    (hnorm : ‖hsOp J K‖ < 1) :
    1 ≤ ‖pairExpState J K hsa hcomm hnorm‖ := by
  have h0 : ‖pairExpState J K hsa hcomm hnorm 0‖ ≤ ‖pairExpState J K hsa hcomm hnorm‖ :=
    lp.norm_apply_le_norm (by norm_num) _ 0
  simpa [pairExpState_apply, pairExpSeq_zero] using h0

lemma norm_pairExpState_pos {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (J : Conjugation ℌ) (K : HilbertTensor ℌ ℌ)
    (hsa : IsSelfAdjoint (hsOp J K)) (hcomm : J.Commutes (hsOp J K))
    (hnorm : ‖hsOp J K‖ < 1) :
    0 < ‖pairExpState J K hsa hcomm hnorm‖ :=
  lt_of_lt_of_le one_pos (one_le_norm_pairExpState J K hsa hcomm hnorm)

/-- **Exact General Pair-Exponential Weyl Expectation Formula**:
for any self-adjoint `J`-commuting Hilbert–Schmidt contraction `A = hsOp J K` with `‖A‖ < 1`,
`⟪ψ_K, W(g) ψ_K⟫ = ‖ψ_K‖² exp(-½ ⟪g - A J g, (1 - A²)⁻¹ (g - A J g)⟫)`. -/
theorem inner_pairExpState_weylOp {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (J : Conjugation ℌ) (K : HilbertTensor ℌ ℌ)
    (hsa : IsSelfAdjoint (hsOp J K)) (hcomm : J.Commutes (hsOp J K))
    (hnorm : ‖hsOp J K‖ < 1) (g : ℌ) :
    ⟪pairExpState J K hsa hcomm hnorm, weylOp g (pairExpState J K hsa hcomm hnorm)⟫_ℂ =
      ((‖pairExpState J K hsa hcomm hnorm‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-((⟪g - hsOp J K (J.toEquiv g),
          invOneSubSq (hsOp J K) hnorm (g - hsOp J K (J.toEquiv g))⟫_ℂ) / 2)) := by
  set ψ := pairExpState J K hsa hcomm hnorm
  set A := hsOp J K
  set r : ℝ := ‖A‖
  set R : ℝ := (r + 1) / 2
  have hr0 : 0 ≤ r := norm_nonneg _
  have hrR : r < R := by dsimp only [R]; linarith
  have hR1 : R < 1 := by dsimp only [R]; linarith
  have hR0 : 0 ≤ R := hr0.trans hrR.le
  set C_K : ℝ := Real.exp (‖K‖ ^ 2 / (2 * (R ^ 2 - r ^ 2)))
  -- Construct approximating finite-rank diagonal states `ψ_N` with `K_N → K`.
  have hex : ∀ N : ℕ, ∃ (K_N : HilbertTensor ℌ ℌ) (ψ_N : FockSpace ℌ) (hAN_le : ‖hsOp J K_N‖ ≤ r),
      ‖K - K_N‖ < ((N : ℝ) + 1)⁻¹ ∧
      (∀ n : ℕ, ψ_N n = pairExpSeq K_N n) ∧
      (∀ n : ℕ, ‖pairExpSeq K_N n‖ ^ 2 ≤ C_K * R ^ n) ∧
      ⟪ψ_N, weylOp g ψ_N⟫_ℂ = ((‖ψ_N‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-((⟪g - hsOp J K_N (J.toEquiv g),
          invOneSubSq (hsOp J K_N) (hAN_le.trans_lt hnorm) (g - hsOp J K_N (J.toEquiv g))⟫_ℂ) / 2)) :=
    fun N => by
      rcases exists_finiteRank_real_diag_approx J K hsa hcomm
          (inv_pos.mpr (by positivity : (0 : ℝ) < (N : ℝ) + 1)) with
        ⟨m, u, μ, hu_real, hu_orth, hμ, hdist, hKle⟩
      set K_N : HilbertTensor ℌ ℌ := ∑ i : Fin m, (μ i : ℂ) • tmulHilbert (u i) (u i)
      have hAN_le : ‖hsOp J K_N‖ ≤ r := norm_hsOp_finSum_real_le J u hu_real hu_orth μ hr0 hμ
      rcases exists_pairExp_fin J u hu_real hu_orth μ (fun i => (hμ i).trans_lt hnorm) with
        ⟨ψ_N, hAN_lt, hsec, _, hweyl⟩
      refine ⟨K_N, ψ_N, hAN_le, hdist, hsec,
        fun n => pairExpSeq_fin_norm_sq_le J u hu_real hu_orth μ hr0 hrR hR1 hμ hKle n,
        hweyl g⟩
  choose K_seq ψ_seq hAN_le hdist_seq hsec_seq hdom_seq hweyl_seq using hex
  have hK_tend : Tendsto K_seq atTop (𝓝 K) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rcases exists_nat_gt ε⁻¹ with ⟨N₀, hN₀⟩
    refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN => ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    calc ‖K - K_seq N‖ < ((N : ℝ) + 1)⁻¹ := hdist_seq N
      _ < ε := by
          have h1 : ε⁻¹ < (N : ℝ) + 1 := by
            have hN' : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
            linarith
          simpa [inv_inv] using (inv_lt_inv₀ (by positivity) (inv_pos.mpr hε)).mpr h1
  -- Operator-norm convergence `hsOp J (K_seq N) → hsOp J K`.
  have hA_tend : Tendsto (fun N => hsOp J (K_seq N)) atTop (𝓝 A) :=
    (hsOpCLM J).continuous.continuousAt.tendsto.comp hK_tend
  -- Sectorwise uniform domination gives strong Fock-space convergence `ψ_seq N → ψ`.
  have hdom_K : ∀ n : ℕ, ‖pairExpSeq K n‖ ^ 2 ≤ C_K * R ^ n := fun n =>
    le_of_tendsto (((continuous_pairExpSeq n).norm.pow 2).continuousAt.tendsto.comp hK_tend)
      (Eventually.of_forall fun N => hdom_seq N n)
  have hψ_tend : Tendsto ψ_seq atTop (𝓝 ψ) := by
    have hsq_tend : Tendsto (fun N => ‖ψ_seq N - ψ‖ ^ 2) atTop (𝓝 0) := by
      have htsum_eq : ∀ N : ℕ, ‖ψ_seq N - ψ‖ ^ 2 = ∑' n : ℕ, ‖ψ_seq N n - ψ n‖ ^ 2 := fun N => by
        have h1 := lp.hasSum_inner (𝕜 := ℂ) (ψ_seq N - ψ) (ψ_seq N - ψ)
        have hre := Complex.continuous_re.continuousAt.tendsto.comp h1
        have h2 : ∑' n : ℕ, (⟪(ψ_seq N - ψ) n, (ψ_seq N - ψ) n⟫_ℂ).re =
            (⟪ψ_seq N - ψ, ψ_seq N - ψ⟫_ℂ).re := by
          have h3 : HasSum (fun n : ℕ => (⟪(ψ_seq N - ψ) n, (ψ_seq N - ψ) n⟫_ℂ).re)
              (⟪ψ_seq N - ψ, ψ_seq N - ψ⟫_ℂ).re :=
            Complex.reCLM.hasSum h1
          exact h3.tsum_eq
        simp only [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), RCLike.ofReal_eq_complex_ofReal,
          ← Complex.ofReal_pow, Complex.ofReal_re, lp.coeFn_sub, Pi.sub_apply] at h2
        exact h2.symm
      simp_rw [htsum_eq]
      have hsum_bound : Summable (fun n : ℕ => 4 * C_K * R ^ n) :=
        (summable_geometric_of_lt_one hR0 hR1).mul_left (4 * C_K)
      have hpt : ∀ n : ℕ, Tendsto (fun N => ‖ψ_seq N n - ψ n‖ ^ 2) atTop (𝓝 (0 : ℝ)) := fun n => by
        have h1 : Tendsto (fun N => pairExpSeq (K_seq N) n - pairExpSeq K n) atTop (𝓝 0) := by
          simpa [sub_self] using
            ((continuous_pairExpSeq n).continuousAt.tendsto.comp hK_tend).sub
              (tendsto_const_nhds (x := pairExpSeq K n))
        have h2 := ((continuous_norm (E := SymHilbert n ℌ)).pow 2).continuousAt.tendsto.comp h1
        simpa [Function.comp_def, hsec_seq, ψ, pairExpState_apply] using h2
      have hbound_all : ∀ N n : ℕ, ‖‖ψ_seq N n - ψ n‖ ^ 2‖ ≤ 4 * C_K * R ^ n := fun N n => by
        rw [Real.norm_of_nonneg (sq_nonneg _), hsec_seq N n]
        change ‖pairExpSeq (K_seq N) n - pairExpSeq K n‖ ^ 2 ≤ 4 * C_K * R ^ n
        have h1 : ‖pairExpSeq (K_seq N) n - pairExpSeq K n‖ ^ 2 ≤
            2 * ‖pairExpSeq (K_seq N) n‖ ^ 2 + 2 * ‖pairExpSeq K n‖ ^ 2 := by
          have htri := norm_sub_le (pairExpSeq (K_seq N) n) (pairExpSeq K n)
          nlinarith [sq_nonneg (‖pairExpSeq (K_seq N) n‖ - ‖pairExpSeq K n‖),
            norm_nonneg (pairExpSeq (K_seq N) n - pairExpSeq K n)]
        linarith [hdom_seq N n, hdom_K n]
      simpa [tsum_zero] using
        tendsto_tsum_of_dominated_convergence hsum_bound hpt (Eventually.of_forall hbound_all)
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 := (Metric.tendsto_nhds.mp hsq_tend) (ε ^ 2) (sq_pos_of_pos hε)
    filter_upwards [h1] with N hN
    rw [dist_eq_norm] at hN ⊢
    rw [sub_zero, Real.norm_of_nonneg (sq_nonneg _)] at hN
    nlinarith [norm_nonneg (ψ_seq N - ψ)]
  -- Pass `hweyl_seq` to the limit `N → ∞`.
  have hLHS : Tendsto (fun N => ⟪ψ_seq N, weylOp g (ψ_seq N)⟫_ℂ) atTop (𝓝 ⟪ψ, weylOp g ψ⟫_ℂ) :=
    hψ_tend.inner ((weylOp g).continuous.continuousAt.tendsto.comp hψ_tend)
  have hinv_tend : Tendsto (fun N => invOneSubSq (hsOp J (K_seq N)) ((hAN_le N).trans_lt hnorm))
      atTop (𝓝 (invOneSubSq A hnorm)) :=
    tendsto_invOneSubSq hnorm hAN_le le_rfl hA_tend
  have hvec_tend : Tendsto (fun N => g - hsOp J (K_seq N) (J.toEquiv g)) atTop
      (𝓝 (g - A (J.toEquiv g))) :=
    tendsto_const_nhds.sub
      ((ContinuousLinearMap.apply ℂ ℌ (J.toEquiv g)).continuous.continuousAt.tendsto.comp hA_tend)
  have happly_tend : Tendsto (fun N =>
      invOneSubSq (hsOp J (K_seq N)) ((hAN_le N).trans_lt hnorm) (g - hsOp J (K_seq N) (J.toEquiv g)))
      atTop (𝓝 (invOneSubSq A hnorm (g - A (J.toEquiv g)))) :=
    isBoundedBilinearMap_apply.continuous.continuousAt.tendsto.comp (hinv_tend.prodMk_nhds hvec_tend)
  have hnorm_tend : Tendsto (fun N => ((‖ψ_seq N‖ ^ 2 : ℝ) : ℂ)) atTop (𝓝 ((‖ψ‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((continuous_norm.pow 2).continuousAt.tendsto.comp hψ_tend)
  have hRHS : Tendsto (fun N => ((‖ψ_seq N‖ ^ 2 : ℝ) : ℂ) *
      Complex.exp (-((⟪g - hsOp J (K_seq N) (J.toEquiv g),
        invOneSubSq (hsOp J (K_seq N)) ((hAN_le N).trans_lt hnorm)
          (g - hsOp J (K_seq N) (J.toEquiv g))⟫_ℂ) / 2)))
      atTop (𝓝 (((‖ψ‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-((⟪g - A (J.toEquiv g), invOneSubSq A hnorm (g - A (J.toEquiv g))⟫_ℂ) / 2)))) :=
    hnorm_tend.mul
      (Complex.continuous_exp.continuousAt.tendsto.comp
        (((hvec_tend.inner happly_tend).div_const (2 : ℂ)).neg))
  exact tendsto_nhds_unique (hLHS.congr hweyl_seq) hRHS

/-- Normalized pair-exponential state `φ_K = ‖ψ_K‖⁻¹ • ψ_K ∈ FockSpace ℌ`. -/
def normPairExpState {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (J : Conjugation ℌ) (K : HilbertTensor ℌ ℌ)
    (hsa : IsSelfAdjoint (hsOp J K)) (hcomm : J.Commutes (hsOp J K))
    (hnorm : ‖hsOp J K‖ < 1) : FockSpace ℌ :=
  ((‖pairExpState J K hsa hcomm hnorm‖ : ℂ)⁻¹) • pairExpState J K hsa hcomm hnorm

@[simp]
lemma norm_normPairExpState {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (J : Conjugation ℌ) (K : HilbertTensor ℌ ℌ)
    (hsa : IsSelfAdjoint (hsOp J K)) (hcomm : J.Commutes (hsOp J K))
    (hnorm : ‖hsOp J K‖ < 1) :
    ‖normPairExpState J K hsa hcomm hnorm‖ = 1 := by
  have hpos := norm_pairExpState_pos J K hsa hcomm hnorm
  dsimp only [normPairExpState]
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    inv_mul_cancel₀ hpos.ne']

/-- **Normalized Squeezed-Vacuum Weyl Expectation**:
`⟪φ_K, W(g) φ_K⟫ = exp(-½ ⟪g - A J g, (1 - A²)⁻¹ (g - A J g)⟫)`. -/
theorem inner_normPairExpState_weylOp {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (J : Conjugation ℌ) (K : HilbertTensor ℌ ℌ)
    (hsa : IsSelfAdjoint (hsOp J K)) (hcomm : J.Commutes (hsOp J K))
    (hnorm : ‖hsOp J K‖ < 1) (g : ℌ) :
    ⟪normPairExpState J K hsa hcomm hnorm, weylOp g (normPairExpState J K hsa hcomm hnorm)⟫_ℂ =
      Complex.exp (-((⟪g - hsOp J K (J.toEquiv g),
        invOneSubSq (hsOp J K) hnorm (g - hsOp J K (J.toEquiv g))⟫_ℂ) / 2)) := by
  set ψ := pairExpState J K hsa hcomm hnorm
  have hpos := norm_pairExpState_pos J K hsa hcomm hnorm
  have hne : (‖ψ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  dsimp only [normPairExpState]
  rw [map_smul, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal,
    inner_pairExpState_weylOp J K hsa hcomm hnorm g]
  have hcancel : (‖ψ‖ : ℂ)⁻¹ * ((‖ψ‖ : ℂ)⁻¹ * ((‖ψ‖ ^ 2 : ℝ) : ℂ)) = 1 := by
    push_cast; field_simp [hne]
  calc (‖ψ‖ : ℂ)⁻¹ * ((‖ψ‖ : ℂ)⁻¹ * (((‖ψ‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (-((⟪g - hsOp J K (J.toEquiv g),
            invOneSubSq (hsOp J K) hnorm (g - hsOp J K (J.toEquiv g))⟫_ℂ) / 2))))
      = ((‖ψ‖ : ℂ)⁻¹ * ((‖ψ‖ : ℂ)⁻¹ * ((‖ψ‖ ^ 2 : ℝ) : ℂ))) *
          Complex.exp (-((⟪g - hsOp J K (J.toEquiv g),
            invOneSubSq (hsOp J K) hnorm (g - hsOp J K (J.toEquiv g))⟫_ℂ) / 2)) := by ring
    _ = Complex.exp (-((⟪g - hsOp J K (J.toEquiv g),
          invOneSubSq (hsOp J K) hnorm (g - hsOp J K (J.toEquiv g))⟫_ℂ) / 2)) := by
        rw [hcancel, one_mul]

end PairExponentialStates

/-! ## Section 6: General Hilbert–Schmidt Bogoliubov Unitaries -/

section BogoliubovUnitary

/-- Data defining a real (i.e. `J`-commuting) Hilbert–Schmidt bosonic Bogoliubov transformation
`(U₁, V₁)` on `ℌ` with explicit Hilbert–Schmidt kernel `K_V` (`V₁ = hsOp J K_V`), satisfying the
canonical bosonic symplectic relations:
`U₁* U₁ - V₁* V₁ = 1`, `U₁ U₁* - V₁ V₁* = 1`, `U₁* V₁ = V₁* U₁`, `U₁ V₁* = V₁ U₁*`. -/
structure BogoliubovData {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (J : Conjugation ℌ) where
  U₁ : ℌ →L[ℂ] ℌ
  V₁ : ℌ →L[ℂ] ℌ
  K_V : HilbertTensor ℌ ℌ
  V₁_eq : V₁ = hsOp J K_V
  comm_U₁ : J.Commutes U₁
  comm_V₁ : J.Commutes V₁
  adj_mul_sub : U₁.adjoint * U₁ - V₁.adjoint * V₁ = 1
  mul_adj_sub : U₁ * U₁.adjoint - V₁ * V₁.adjoint = 1
  adj_sym : U₁.adjoint * V₁ = V₁.adjoint * U₁
  sym_adj : U₁ * V₁.adjoint = V₁ * U₁.adjoint

namespace BogoliubovData

variable {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
variable {J : Conjugation ℌ}

/-- The inverse Bogoliubov data `(U₁*, -V₁*)` with kernel `-swapTensor (conjTensor J K_V)`. -/
def symm (B : BogoliubovData J) : BogoliubovData J where
  U₁ := B.U₁.adjoint
  V₁ := -B.V₁.adjoint
  K_V := -(swapTensor ((conjTensor J).toEquiv B.K_V))
  V₁_eq := by
    rw [B.V₁_eq, hsOp_adjoint]
    change -(hsOpCLM J (swapTensor ((conjTensor J).toEquiv B.K_V))) =
      hsOpCLM J (-(swapTensor ((conjTensor J).toEquiv B.K_V)))
    rw [map_neg]
  comm_U₁ := J.commutes_adjoint B.comm_U₁
  comm_V₁ := fun x => by
    have hV : J.Commutes B.V₁.adjoint := J.commutes_adjoint B.comm_V₁
    simp only [neg_apply, map_neg, hV x]
  adj_mul_sub := by
    rw [ContinuousLinearMap.adjoint_adjoint, map_neg, ContinuousLinearMap.adjoint_adjoint,
      neg_mul_neg]
    exact B.mul_adj_sub
  mul_adj_sub := by
    rw [ContinuousLinearMap.adjoint_adjoint, map_neg, ContinuousLinearMap.adjoint_adjoint,
      neg_mul_neg]
    exact B.adj_mul_sub
  adj_sym := by
    rw [ContinuousLinearMap.adjoint_adjoint, map_neg, ContinuousLinearMap.adjoint_adjoint,
      mul_neg, neg_mul, B.sym_adj]
  sym_adj := by
    rw [map_neg, ContinuousLinearMap.adjoint_adjoint, mul_neg, neg_mul, B.adj_sym,
      ContinuousLinearMap.adjoint_adjoint]

lemma norm_U₁_sq (B : BogoliubovData J) (x : ℌ) :
    ‖B.U₁ x‖ ^ 2 = ‖x‖ ^ 2 + ‖B.V₁ x‖ ^ 2 := by
  have h1 : ⟪x, (B.U₁.adjoint * B.U₁ - B.V₁.adjoint * B.V₁) x⟫_ℂ = ⟪x, x⟫_ℂ := by
    rw [B.adj_mul_sub, one_apply_eq_self]
  rw [sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, inner_sub_right,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K (𝕜 := ℂ), inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
    inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at h1
  have hre := congrArg Complex.re h1
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.sub_re,
    Complex.ofReal_re] at hre
  linarith

lemma norm_le_norm_U₁ (B : BogoliubovData J) (x : ℌ) : ‖x‖ ≤ ‖B.U₁ x‖ := by
  have h := B.norm_U₁_sq x
  nlinarith [norm_nonneg x, norm_nonneg (B.U₁ x), sq_nonneg ‖B.V₁ x‖]

lemma norm_le_norm_U₁_adjoint (B : BogoliubovData J) (x : ℌ) : ‖x‖ ≤ ‖B.U₁.adjoint x‖ :=
  B.symm.norm_le_norm_U₁ x

lemma U₁_injective (B : BogoliubovData J) : Function.Injective B.U₁ := by
  intro x y hxy
  have h0 : ‖x - y‖ ≤ ‖B.U₁ (x - y)‖ := B.norm_le_norm_U₁ (x - y)
  rw [map_sub, hxy, sub_self, norm_zero] at h0
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)))

lemma U₁_surjective (B : BogoliubovData J) : Function.Surjective B.U₁ := by
  let R : Submodule ℂ ℌ := LinearMap.range B.U₁.toLinearMap
  have hR_closed : IsClosed (R : Set ℌ) := by
    refine IsSeqClosed.isClosed fun u y hu hlim => ?_
    have hpre : ∀ n, ∃ x : ℌ, B.U₁ x = u n := fun n => hu n
    choose x hx using hpre
    have hcauchy : CauchySeq x := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      rcases Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε with ⟨N, hN⟩
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [dist_eq_norm]
      calc ‖x m - x n‖ ≤ ‖B.U₁ (x m - x n)‖ := B.norm_le_norm_U₁ _
        _ = ‖u m - u n‖ := by rw [map_sub, hx m, hx n]
        _ < ε := by simpa [dist_eq_norm] using hN m hm n hn
    rcases cauchySeq_tendsto_of_complete hcauchy with ⟨x₀, hx₀⟩
    have hy : B.U₁ x₀ = y :=
      tendsto_nhds_unique ((B.U₁.continuous.continuousAt.tendsto.comp hx₀).congr hx) hlim
    exact ⟨x₀, hy⟩
  have hR_orth : Rᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    rw [Submodule.mem_bot]
    rw [Submodule.mem_orthogonal] at hz
    have h0 : B.U₁.adjoint z = 0 := by
      apply ext_inner_right ℂ
      intro w
      rw [inner_zero_left, ContinuousLinearMap.adjoint_inner_left]
      exact inner_eq_zero_symm.mpr (hz (B.U₁ w) ⟨w, rfl⟩)
    have hle := B.norm_le_norm_U₁_adjoint z
    rw [h0, norm_zero] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  have hR_top : R = ⊤ := by
    have hcl : R.topologicalClosure = R := hR_closed.submodule_topologicalClosure_eq
    rw [← hcl, ← Submodule.orthogonal_orthogonal_eq_closure, hR_orth, Submodule.bot_orthogonal_eq_top]
  intro y
  have hy : y ∈ R := by rw [hR_top]; trivial
  exact hy

/-- Bounded inverse `U₁⁻¹ : ℌ →L[ℂ] ℌ`, with `‖U₁⁻¹‖ ≤ 1`. -/
def U₁Equiv (B : BogoliubovData J) : ℌ ≃L[ℂ] ℌ :=
  let e : ℌ ≃ₗ[ℂ] ℌ := LinearEquiv.ofBijective B.U₁.toLinearMap ⟨B.U₁_injective, B.U₁_surjective⟩
  let invCLM : ℌ →L[ℂ] ℌ := LinearMap.mkContinuous e.symm.toLinearMap 1 fun y => by
    rw [one_mul]
    have h1 : B.U₁ (e.symm y) = y := e.apply_symm_apply y
    calc ‖e.symm y‖ ≤ ‖B.U₁ (e.symm y)‖ := B.norm_le_norm_U₁ _
      _ = ‖y‖ := by rw [h1]
  { e with
    continuous_toFun := B.U₁.continuous
    continuous_invFun := invCLM.continuous }

def U₁Inv (B : BogoliubovData J) : ℌ →L[ℂ] ℌ :=
  B.U₁Equiv.symm.toContinuousLinearMap

@[simp]
lemma U₁Inv_mul_U₁ (B : BogoliubovData J) : B.U₁Inv * B.U₁ = 1 := by
  ext x; exact B.U₁Equiv.symm_apply_apply x

@[simp]
lemma U₁_mul_U₁Inv (B : BogoliubovData J) : B.U₁ * B.U₁Inv = 1 := by
  ext x; exact B.U₁Equiv.apply_symm_apply x

@[simp]
lemma U₁Adj_mul_U₁InvAdj (B : BogoliubovData J) : B.U₁.adjoint * B.U₁Inv.adjoint = 1 := by
  change B.U₁.adjoint ∘L B.U₁Inv.adjoint = 1
  rw [← ContinuousLinearMap.adjoint_comp, show B.U₁Inv ∘L B.U₁ = B.U₁Inv * B.U₁ from rfl,
    B.U₁Inv_mul_U₁, ContinuousLinearMap.adjoint_one]

@[simp]
lemma U₁InvAdj_mul_U₁Adj (B : BogoliubovData J) : B.U₁Inv.adjoint * B.U₁.adjoint = 1 := by
  change B.U₁Inv.adjoint ∘L B.U₁.adjoint = 1
  rw [← ContinuousLinearMap.adjoint_comp, show B.U₁ ∘L B.U₁Inv = B.U₁ * B.U₁Inv from rfl,
    B.U₁_mul_U₁Inv, ContinuousLinearMap.adjoint_one]

lemma comm_U₁Inv (B : BogoliubovData J) : J.Commutes B.U₁Inv := fun x => by
  apply B.U₁_injective
  have h1 : B.U₁ (J.toEquiv (B.U₁Inv x)) = J.toEquiv (B.U₁ (B.U₁Inv x)) := (B.comm_U₁ _).symm
  have h2 : B.U₁ (B.U₁Inv x) = x := congrArg (fun T : ℌ →L[ℂ] ℌ => T x) B.U₁_mul_U₁Inv
  have h3 : B.U₁ (B.U₁Inv (J.toEquiv x)) = J.toEquiv x :=
    congrArg (fun T : ℌ →L[ℂ] ℌ => T (J.toEquiv x)) B.U₁_mul_U₁Inv
  rw [h1, h2, h3]

/-- Pair-exponential Hilbert–Schmidt kernel `K₀` for `A₀ = U₁⁻¹ V₁`. -/
def K₀ (B : BogoliubovData J) : HilbertTensor ℌ ℌ :=
  HilbertTensor.rTensor ℌ B.U₁Inv B.K_V

lemma hsOp_K₀ (B : BogoliubovData J) : hsOp J B.K₀ = B.U₁Inv * B.V₁ := by
  rw [K₀, ← comp_hsOp J B.U₁Inv B.K_V, ← B.V₁_eq]; rfl

lemma hsOp_K₀_eq_adj (B : BogoliubovData J) : hsOp J B.K₀ = B.V₁.adjoint * B.U₁Inv.adjoint := by
  rw [B.hsOp_K₀]
  calc B.U₁Inv * B.V₁ = B.U₁Inv * (B.V₁ * (B.U₁.adjoint * B.U₁Inv.adjoint)) := by
        rw [B.U₁Adj_mul_U₁InvAdj, mul_one]
    _ = B.U₁Inv * ((B.V₁ * B.U₁.adjoint) * B.U₁Inv.adjoint) := by rw [mul_assoc]
    _ = B.U₁Inv * ((B.U₁ * B.V₁.adjoint) * B.U₁Inv.adjoint) := by rw [B.sym_adj]
    _ = (B.U₁Inv * B.U₁) * (B.V₁.adjoint * B.U₁Inv.adjoint) := by simp only [mul_assoc]
    _ = B.V₁.adjoint * B.U₁Inv.adjoint := by rw [B.U₁Inv_mul_U₁, one_mul]

lemma isSelfAdjoint_hsOp_K₀ (B : BogoliubovData J) : IsSelfAdjoint (hsOp J B.K₀) := by
  change (hsOp J B.K₀).adjoint = hsOp J B.K₀
  rw [B.hsOp_K₀, show B.U₁Inv * B.V₁ = B.U₁Inv ∘L B.V₁ from rfl, ContinuousLinearMap.adjoint_comp]
  change B.V₁.adjoint * B.U₁Inv.adjoint = B.U₁Inv * B.V₁
  rw [← B.hsOp_K₀_eq_adj, B.hsOp_K₀]

lemma commutes_hsOp_K₀ (B : BogoliubovData J) : J.Commutes (hsOp J B.K₀) := fun x => by
  rw [B.hsOp_K₀, mul_apply_eq_comp, mul_apply_eq_comp, B.comm_U₁Inv, B.comm_V₁]

lemma one_sub_hsOp_K₀_sq (B : BogoliubovData J) :
    1 - hsOp J B.K₀ * hsOp J B.K₀ = B.U₁Inv * B.U₁Inv.adjoint := by
  have h1 : hsOp J B.K₀ * hsOp J B.K₀ = 1 - B.U₁Inv * B.U₁Inv.adjoint := by
    calc hsOp J B.K₀ * hsOp J B.K₀
        = (B.U₁Inv * B.V₁) * hsOp J B.K₀ := by rw [B.hsOp_K₀]
      _ = (B.U₁Inv * B.V₁) * (B.V₁.adjoint * B.U₁Inv.adjoint) := by rw [B.hsOp_K₀_eq_adj]
      _ = B.U₁Inv * (B.V₁ * B.V₁.adjoint) * B.U₁Inv.adjoint := by simp only [mul_assoc]
      _ = B.U₁Inv * (B.U₁ * B.U₁.adjoint - 1) * B.U₁Inv.adjoint := by
          have hVV : B.V₁ * B.V₁.adjoint = B.U₁ * B.U₁.adjoint - 1 := by
            rw [← B.mul_adj_sub]; abel
          rw [hVV]
      _ = (B.U₁Inv * B.U₁) * (B.U₁.adjoint * B.U₁Inv.adjoint) - B.U₁Inv * B.U₁Inv.adjoint := by
          simp only [mul_sub, sub_mul, mul_one, mul_assoc]
      _ = 1 - B.U₁Inv * B.U₁Inv.adjoint := by
          rw [B.U₁Inv_mul_U₁, B.U₁Adj_mul_U₁InvAdj, one_mul]
  rw [h1, sub_sub_cancel]

lemma norm_hsOp_K₀_lt_one (B : BogoliubovData J) : ‖hsOp J B.K₀‖ < 1 := by
  set c : ℝ := 1 - (‖B.U₁.adjoint‖ ^ 2 + 1)⁻¹
  have hden_pos : (0 : ℝ) < ‖B.U₁.adjoint‖ ^ 2 + 1 := by positivity
  have hc_lt1 : c < 1 := by
    dsimp only [c]; linarith [inv_pos.mpr hden_pos]
  have hc_nonneg : 0 ≤ c := by
    dsimp only [c]
    have h1 : (‖B.U₁.adjoint‖ ^ 2 + 1)⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]; right; linarith [sq_nonneg ‖B.U₁.adjoint‖]
    linarith
  have hle : ‖hsOp J B.K₀‖ ≤ Real.sqrt c := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg c) fun x => ?_
    have hsq : ‖hsOp J B.K₀ x‖ ^ 2 = ‖x‖ ^ 2 - ‖B.U₁Inv.adjoint x‖ ^ 2 := by
      have h1 : ⟪x, (1 - hsOp J B.K₀ * hsOp J B.K₀) x⟫_ℂ = ⟪x, (B.U₁Inv * B.U₁Inv.adjoint) x⟫_ℂ := by
        rw [B.one_sub_hsOp_K₀_sq]
      have hsa : (hsOp J B.K₀).adjoint = hsOp J B.K₀ := B.isSelfAdjoint_hsOp_K₀
      rw [sub_apply, one_apply_eq_self, mul_apply_eq_comp, mul_apply_eq_comp, inner_sub_right] at h1
      have hL : ⟪x, hsOp J B.K₀ (hsOp J B.K₀ x)⟫_ℂ = ((‖hsOp J B.K₀ x‖ ^ 2 : ℝ) : ℂ) := by
        calc ⟪x, hsOp J B.K₀ (hsOp J B.K₀ x)⟫_ℂ
            = ⟪(hsOp J B.K₀).adjoint x, hsOp J B.K₀ x⟫_ℂ :=
              (ContinuousLinearMap.adjoint_inner_left (hsOp J B.K₀) (hsOp J B.K₀ x) x).symm
          _ = ⟪hsOp J B.K₀ x, hsOp J B.K₀ x⟫_ℂ := by rw [hsa]
          _ = ((‖hsOp J B.K₀ x‖ ^ 2 : ℝ) : ℂ) := by
              rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), RCLike.ofReal_eq_complex_ofReal,
                ← Complex.ofReal_pow]
      have hR : ⟪x, B.U₁Inv (B.U₁Inv.adjoint x)⟫_ℂ = ((‖B.U₁Inv.adjoint x‖ ^ 2 : ℝ) : ℂ) := by
        rw [← ContinuousLinearMap.adjoint_inner_left B.U₁Inv (B.U₁Inv.adjoint x) x,
          inner_self_eq_norm_sq_to_K (𝕜 := ℂ), RCLike.ofReal_eq_complex_ofReal,
          ← Complex.ofReal_pow]
      rw [hL, hR, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow] at h1
      have hre := congrArg Complex.re h1
      simp only [Complex.sub_re, Complex.ofReal_re] at hre
      linarith
    have hlow : (‖B.U₁.adjoint‖ ^ 2 + 1)⁻¹ * ‖x‖ ^ 2 ≤ ‖B.U₁Inv.adjoint x‖ ^ 2 := by
      have hx : ‖x‖ ≤ ‖B.U₁.adjoint‖ * ‖B.U₁Inv.adjoint x‖ := by
        have h1 : B.U₁.adjoint (B.U₁Inv.adjoint x) = x :=
          congrArg (fun T : ℌ →L[ℂ] ℌ => T x) B.U₁Adj_mul_U₁InvAdj
        calc ‖x‖ = ‖B.U₁.adjoint (B.U₁Inv.adjoint x)‖ := by rw [h1]
          _ ≤ ‖B.U₁.adjoint‖ * ‖B.U₁Inv.adjoint x‖ := ContinuousLinearMap.le_opNorm _ _
      have hx2 : ‖x‖ ^ 2 ≤ (‖B.U₁.adjoint‖ ^ 2 + 1) * ‖B.U₁Inv.adjoint x‖ ^ 2 := by
        have h1 : ‖x‖ ^ 2 ≤ (‖B.U₁.adjoint‖ * ‖B.U₁Inv.adjoint x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg x) hx 2
        nlinarith [sq_nonneg ‖B.U₁Inv.adjoint x‖]
      calc (‖B.U₁.adjoint‖ ^ 2 + 1)⁻¹ * ‖x‖ ^ 2
          ≤ (‖B.U₁.adjoint‖ ^ 2 + 1)⁻¹ * ((‖B.U₁.adjoint‖ ^ 2 + 1) * ‖B.U₁Inv.adjoint x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hx2 (inv_nonneg.mpr hden_pos.le)
        _ = ‖B.U₁Inv.adjoint x‖ ^ 2 := by field_simp [hden_pos.ne']
    have hsq_le : ‖hsOp J B.K₀ x‖ ^ 2 ≤ (Real.sqrt c * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc_nonneg]
      dsimp only [c]
      nlinarith
    nlinarith [norm_nonneg (hsOp J B.K₀ x), mul_nonneg (Real.sqrt_nonneg c) (norm_nonneg x)]
  have hsqrt_lt : Real.sqrt c < 1 := by
    rw [Real.sqrt_lt' one_pos]; simpa using hc_lt1
  exact hle.trans_lt hsqrt_lt

lemma invOneSubSq_hsOp_K₀ (B : BogoliubovData J) :
    invOneSubSq (hsOp J B.K₀) B.norm_hsOp_K₀_lt_one = B.U₁.adjoint * B.U₁ := by
  have hmul : (1 - hsOp J B.K₀ * hsOp J B.K₀) * (B.U₁.adjoint * B.U₁) = 1 := by
    rw [B.one_sub_hsOp_K₀_sq]
    calc B.U₁Inv * B.U₁Inv.adjoint * (B.U₁.adjoint * B.U₁)
        = B.U₁Inv * ((B.U₁Inv.adjoint * B.U₁.adjoint) * B.U₁) := by simp only [mul_assoc]
      _ = B.U₁Inv * B.U₁ := by rw [B.U₁InvAdj_mul_U₁Adj, one_mul]
      _ = 1 := B.U₁Inv_mul_U₁
  calc invOneSubSq (hsOp J B.K₀) B.norm_hsOp_K₀_lt_one
      = invOneSubSq (hsOp J B.K₀) B.norm_hsOp_K₀_lt_one * 1 := (mul_one _).symm
    _ = invOneSubSq (hsOp J B.K₀) B.norm_hsOp_K₀_lt_one *
          ((1 - hsOp J B.K₀ * hsOp J B.K₀) * (B.U₁.adjoint * B.U₁)) := by rw [hmul]
    _ = (invOneSubSq (hsOp J B.K₀) B.norm_hsOp_K₀_lt_one * (1 - hsOp J B.K₀ * hsOp J B.K₀)) *
          (B.U₁.adjoint * B.U₁) := by rw [mul_assoc]
    _ = B.U₁.adjoint * B.U₁ := by rw [invOneSubSq_mul_one_sub_sq, one_mul]

/-- The inverse symplectic map `T_W f = U₁* f + J (V₁* f)` on `ℌ`. -/
def sympInv (B : BogoliubovData J) (f : ℌ) : ℌ :=
  B.U₁.adjoint f + J.toEquiv (B.V₁.adjoint f)

/-- The forward symplectic map `T_W⁻¹ g = U₁ g - J (V₁ g)` on `ℌ` (equals `B.symm.sympInv`). -/
def sympFwd (B : BogoliubovData J) (g : ℌ) : ℌ :=
  B.U₁ g - J.toEquiv (B.V₁ g)

lemma symm_sympInv (B : BogoliubovData J) (g : ℌ) : B.symm.sympInv g = B.sympFwd g := by
  dsimp only [sympInv, sympFwd, symm]
  rw [ContinuousLinearMap.adjoint_adjoint, map_neg, ContinuousLinearMap.adjoint_adjoint,
    neg_apply, map_neg, sub_eq_add_neg]

lemma symm_sympFwd (B : BogoliubovData J) (f : ℌ) : B.symm.sympFwd f = B.sympInv f := by
  dsimp only [sympInv, sympFwd, symm]
  rw [neg_apply, map_neg, sub_neg_eq_add]

lemma sympInv_add (B : BogoliubovData J) (f₁ f₂ : ℌ) :
    B.sympInv (f₁ + f₂) = B.sympInv f₁ + B.sympInv f₂ := by
  dsimp only [sympInv]; rw [map_add, map_add, map_add]; abel

lemma sympInv_sub (B : BogoliubovData J) (f₁ f₂ : ℌ) :
    B.sympInv (f₁ - f₂) = B.sympInv f₁ - B.sympInv f₂ := by
  dsimp only [sympInv]; rw [map_sub, map_sub, map_sub]; abel

lemma sympInv_neg (B : BogoliubovData J) (f : ℌ) : B.sympInv (-f) = -B.sympInv f := by
  dsimp only [sympInv]; rw [map_neg, map_neg, map_neg]; abel

lemma sympInv_zero (B : BogoliubovData J) : B.sympInv 0 = 0 := by
  simp [sympInv]

lemma sympFwd_sympInv (B : BogoliubovData J) (f : ℌ) : B.sympFwd (B.sympInv f) = f := by
  dsimp only [sympFwd, sympInv]
  rw [map_add, map_add, map_add, ← B.comm_U₁, ← B.comm_V₁, J.apply_apply]
  have h1 : B.U₁ (B.U₁.adjoint f) - B.V₁ (B.V₁.adjoint f) = f := by
    have := congrArg (fun T : ℌ →L[ℂ] ℌ => T f) B.mul_adj_sub
    simpa [sub_apply, mul_apply_eq_comp, one_apply_eq_self] using this
  have h2 : B.U₁ (B.V₁.adjoint f) - B.V₁ (B.U₁.adjoint f) = 0 := by
    have := congrArg (fun T : ℌ →L[ℂ] ℌ => T f) B.sym_adj
    simpa [mul_apply_eq_comp] using sub_eq_zero.mpr this
  have hJ2 : J.toEquiv (B.U₁ (B.V₁.adjoint f)) - J.toEquiv (B.V₁ (B.U₁.adjoint f)) = 0 := by
    rw [← map_sub, h2, map_zero]
  have h3 : B.U₁ (B.U₁.adjoint f) + J.toEquiv (B.U₁ (B.V₁.adjoint f)) -
      (J.toEquiv (B.V₁ (B.U₁.adjoint f)) + B.V₁ (B.V₁.adjoint f)) =
      (B.U₁ (B.U₁.adjoint f) - B.V₁ (B.V₁.adjoint f)) +
        (J.toEquiv (B.U₁ (B.V₁.adjoint f)) - J.toEquiv (B.V₁ (B.U₁.adjoint f))) := by abel
  rw [h3, h1, hJ2, add_zero]

lemma sympInv_sympFwd (B : BogoliubovData J) (g : ℌ) : B.sympInv (B.sympFwd g) = g := by
  rw [← B.symm_sympInv, ← B.symm_sympFwd]
  exact B.symm.sympFwd_sympInv g

lemma sympInv_inner_im (B : BogoliubovData J) (f₁ f₂ : ℌ) :
    (⟪B.sympInv f₁, B.sympInv f₂⟫_ℂ).im = (⟪f₁, f₂⟫_ℂ).im := by
  dsimp only [sympInv]
  rw [inner_add_left, inner_add_right, inner_add_right]
  have h1 : ⟪B.U₁.adjoint f₁, B.U₁.adjoint f₂⟫_ℂ = ⟪f₁, (B.U₁ * B.U₁.adjoint) f₂⟫_ℂ := by
    rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left B.U₁]
  have h4 : ⟪J.toEquiv (B.V₁.adjoint f₁), J.toEquiv (B.V₁.adjoint f₂)⟫_ℂ =
      starRingEnd ℂ ⟪f₁, (B.V₁ * B.V₁.adjoint) f₂⟫_ℂ := by
    rw [J.inner_map_map, ← inner_conj_symm, mul_apply_eq_comp,
      ← ContinuousLinearMap.adjoint_inner_left B.V₁]
  have h2 : ⟪B.U₁.adjoint f₁, J.toEquiv (B.V₁.adjoint f₂)⟫_ℂ =
      ⟪f₁, (B.U₁ * B.V₁.adjoint) (J.toEquiv f₂)⟫_ℂ := by
    have hJV : J.Commutes B.V₁.adjoint := J.commutes_adjoint B.comm_V₁
    rw [hJV f₂, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left B.U₁]
  have h3 : ⟪J.toEquiv (B.V₁.adjoint f₁), B.U₁.adjoint f₂⟫_ℂ =
      starRingEnd ℂ ⟪f₁, (B.U₁ * B.V₁.adjoint) (J.toEquiv f₂)⟫_ℂ := by
    have hJU : J.Commutes B.U₁.adjoint := J.commutes_adjoint B.comm_U₁
    calc ⟪J.toEquiv (B.V₁.adjoint f₁), B.U₁.adjoint f₂⟫_ℂ
        = ⟪J.toEquiv (B.V₁.adjoint f₁), J.toEquiv (J.toEquiv (B.U₁.adjoint f₂))⟫_ℂ := by
          rw [J.apply_apply]
      _ = ⟪J.toEquiv (B.U₁.adjoint f₂), B.V₁.adjoint f₁⟫_ℂ := J.inner_map_map _ _
      _ = ⟪B.U₁.adjoint (J.toEquiv f₂), B.V₁.adjoint f₁⟫_ℂ := by rw [hJU f₂]
      _ = ⟪(B.V₁ * B.U₁.adjoint) (J.toEquiv f₂), f₁⟫_ℂ := by
          rw [mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪(B.U₁ * B.V₁.adjoint) (J.toEquiv f₂), f₁⟫_ℂ := by rw [B.sym_adj]
      _ = starRingEnd ℂ ⟪f₁, (B.U₁ * B.V₁.adjoint) (J.toEquiv f₂)⟫_ℂ :=
          (inner_conj_symm _ _).symm
  have hUU : (B.U₁ * B.U₁.adjoint) f₂ = f₂ + (B.V₁ * B.V₁.adjoint) f₂ := by
    have hsub := congrArg (fun T : ℌ →L[ℂ] ℌ => T f₂) B.mul_adj_sub
    simp only [sub_apply, one_apply_eq_self] at hsub
    exact eq_add_of_sub_eq hsub
  rw [h1, h2, h3, h4, hUU, inner_add_right]
  simp only [Complex.add_im, Complex.conj_im]
  ring

lemma U₁_apply_sympInv_sub_K₀ (B : BogoliubovData J) (f : ℌ) :
    B.U₁ (B.sympInv f - hsOp J B.K₀ (J.toEquiv (B.sympInv f))) = f := by
  rw [map_sub, B.hsOp_K₀, mul_apply_eq_comp]
  have hcancel : B.U₁ (B.U₁Inv (B.V₁ (J.toEquiv (B.sympInv f)))) =
      B.V₁ (J.toEquiv (B.sympInv f)) :=
    congrArg (fun T : ℌ →L[ℂ] ℌ => T _) B.U₁_mul_U₁Inv
  rw [hcancel, ← B.comm_V₁ (B.sympInv f)]
  exact B.sympFwd_sympInv f

/-- Normalized squeezed vacuum state `φ₀ = normPairExpState J B.K₀ ...`. -/
def vacState (B : BogoliubovData J) : FockSpace ℌ :=
  normPairExpState J B.K₀ B.isSelfAdjoint_hsOp_K₀ B.commutes_hsOp_K₀ B.norm_hsOp_K₀_lt_one

@[simp]
lemma norm_vacState (B : BogoliubovData J) : ‖B.vacState‖ = 1 :=
  norm_normPairExpState J B.K₀ B.isSelfAdjoint_hsOp_K₀ B.commutes_hsOp_K₀ B.norm_hsOp_K₀_lt_one

lemma inner_vacState_weylOp_sympInv (B : BogoliubovData J) (f : ℌ) :
    ⟪B.vacState, weylOp (B.sympInv f) B.vacState⟫_ℂ =
      Complex.exp (-(((‖f‖ : ℂ) ^ 2) / 2)) := by
  dsimp only [vacState]
  rw [inner_normPairExpState_weylOp, B.invOneSubSq_hsOp_K₀, mul_apply_eq_comp,
    ContinuousLinearMap.adjoint_inner_right B.U₁, B.U₁_apply_sympInv_sub_K₀,
    inner_self_eq_norm_sq_to_K (𝕜 := ℂ), RCLike.ofReal_eq_complex_ofReal]

omit [CompleteSpace ℌ] in
lemma dense_span_coherentState :
    (Submodule.span ℂ (Set.range (coherentState (ℌ := ℌ)))).topologicalClosure = ⊤ := by
  have hle : Submodule.span ℂ (Set.range (expVec (ℌ := ℌ))) ≤
      Submodule.span ℂ (Set.range (coherentState (ℌ := ℌ))) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨f, rfl⟩
    have hexp : expVec f = Complex.exp ((‖f‖ : ℂ) ^ 2 / 2) • coherentState f := by
      rw [coherentState_eq, smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]
    rw [hexp]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, rfl⟩)
  exact eq_top_iff.mpr ((dense_span_expVec ℌ).symm.le.trans (Submodule.topologicalClosure_mono hle))

/-- Linear isometry `V_inv : W(f) Ω ↦ W(T_W f) φ₀` implementing the inverse Bogoliubov map. -/
def bogoliubovIso (B : BogoliubovData J) : FockSpace ℌ →ₗᵢ[ℂ] FockSpace ℌ :=
  linearIsometryOfInner coherentState (fun f => weylOp (B.sympInv f) B.vacState)
    dense_span_coherentState (fun f₁ f₂ => by
      have hL : ⟪weylOp (B.sympInv f₁) B.vacState, weylOp (B.sympInv f₂) B.vacState⟫_ℂ =
          Complex.exp (-Complex.I * ((⟪-B.sympInv f₁, B.sympInv f₂⟫_ℂ).im : ℂ)) *
            ⟪B.vacState, weylOp (B.sympInv (f₂ - f₁)) B.vacState⟫_ℂ := by
        rw [← (weylOp (B.sympInv f₁)).symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply,
          weylOp_symm, weylOp_mul, inner_smul_right]
        have hsub : -B.sympInv f₁ + B.sympInv f₂ = B.sympInv (f₂ - f₁) := by
          rw [B.sympInv_sub]; abel
        rw [hsub]
      have hR : ⟪coherentState f₁, coherentState f₂⟫_ℂ =
          Complex.exp (-Complex.I * ((⟪-f₁, f₂⟫_ℂ).im : ℂ)) *
            Complex.exp (-(((‖f₂ - f₁‖ : ℂ) ^ 2) / 2)) := by
        rw [coherentState, coherentState, ← (weylOp f₁).symm.inner_map_map,
          LinearIsometryEquiv.symm_apply_apply, weylOp_symm, weylOp_mul, inner_smul_right]
        congr 1
        have hadd : -f₁ + f₂ = f₂ - f₁ := by abel
        rw [hadd, ← expVec_zero, weylOp_apply_expVec, inner_smul_right, inner_zero_right,
          sub_zero, zero_add, inner_expVec, inner_zero_left, Complex.exp_zero, mul_one]
      have him : (⟪-B.sympInv f₁, B.sympInv f₂⟫_ℂ).im = (⟪-f₁, f₂⟫_ℂ).im := by
        rw [← B.sympInv_neg, B.sympInv_inner_im]
      rw [hL, hR, B.inner_vacState_weylOp_sympInv, him])

@[simp]
lemma bogoliubovIso_coherentState (B : BogoliubovData J) (f : ℌ) :
    B.bogoliubovIso (coherentState f) = weylOp (B.sympInv f) B.vacState :=
  linearIsometryOfInner_apply _ _ _ _ f

@[simp]
lemma bogoliubovIso_vacuum (B : BogoliubovData J) :
    B.bogoliubovIso (vacuum ℌ) = B.vacState := by
  have h0 : vacuum ℌ = coherentState (0 : ℌ) := by simp [coherentState]
  rw [h0, B.bogoliubovIso_coherentState, B.sympInv_zero, weylOp_zero]
  rfl

lemma bogoliubovIso_weylOp (B : BogoliubovData J) (h : ℌ) (ψ : FockSpace ℌ) :
    B.bogoliubovIso (weylOp h ψ) = weylOp (B.sympInv h) (B.bogoliubovIso ψ) := by
  have hclm :
      B.bogoliubovIso.toContinuousLinearMap.comp
        (weylOp h).toLinearIsometry.toContinuousLinearMap =
      (weylOp (B.sympInv h)).toLinearIsometry.toContinuousLinearMap.comp
        B.bogoliubovIso.toContinuousLinearMap := by
    refine ext_expVec fun f => ?_
    have hexp : expVec f = Complex.exp ((‖f‖ : ℂ) ^ 2 / 2) • coherentState f := by
      rw [coherentState_eq, smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]
    rw [hexp]
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, map_smul]
    congr 1
    conv_lhs => rw [coherentState]
    rw [weylOp_mul, map_smul, ← coherentState, B.bogoliubovIso_coherentState,
      B.bogoliubovIso_coherentState, weylOp_mul, B.sympInv_add, B.sympInv_inner_im]
  exact congrArg (fun T => T ψ) hclm

lemma bogoliubovIso_surjective (B : BogoliubovData J) : Function.Surjective B.bogoliubovIso := by
  let S : FockSpace ℌ →ₗᵢ[ℂ] FockSpace ℌ := B.bogoliubovIso.comp B.symm.bogoliubovIso
  have hS_weyl : ∀ (g : ℌ) (ψ : FockSpace ℌ), S (weylOp g ψ) = weylOp g (S ψ) := fun g ψ => by
    change B.bogoliubovIso (B.symm.bogoliubovIso (weylOp g ψ)) =
      weylOp g (B.bogoliubovIso (B.symm.bogoliubovIso ψ))
    rw [B.symm.bogoliubovIso_weylOp, B.bogoliubovIso_weylOp, B.symm_sympInv, B.sympInv_sympFwd]
  have hS_vac_inner : ∀ g : ℌ, ⟪S (vacuum ℌ), weylOp g (S (vacuum ℌ))⟫_ℂ =
      Complex.exp (-(((‖g‖ : ℂ) ^ 2) / 2)) := fun g => by
    rw [← hS_weyl g (vacuum ℌ), S.inner_map_map, ← expVec_zero, weylOp_apply_expVec,
      inner_smul_right, inner_zero_right, sub_zero, zero_add, inner_expVec, inner_zero_left,
      Complex.exp_zero, mul_one]
  rcases eq_smul_vacuum_of_inner_weylOp (by rw [S.norm_map, norm_vacuum]) hS_vac_inner with
    ⟨c, hc_norm, hS_vac⟩
  have hS_eq : ∀ ψ : FockSpace ℌ, S ψ = c • ψ := fun ψ => by
    have hclm : S.toContinuousLinearMap = c • ContinuousLinearMap.id ℂ (FockSpace ℌ) := by
      refine ext_expVec fun f => ?_
      have hexp : expVec f = Complex.exp ((‖f‖ : ℂ) ^ 2 / 2) • coherentState f := by
        rw [coherentState_eq, smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]
      rw [hexp]
      simp only [LinearIsometry.coe_toContinuousLinearMap, smul_apply, ContinuousLinearMap.id_apply,
        map_smul]
      congr 1
      change S (weylOp f (vacuum ℌ)) = c • weylOp f (vacuum ℌ)
      rw [hS_weyl, hS_vac, map_smul]
    exact congrArg (fun T => T ψ) hclm
  have hc_ne : c ≠ 0 := by intro h0; rw [h0, norm_zero] at hc_norm; norm_num at hc_norm
  intro ψ
  refine ⟨B.symm.bogoliubovIso (c⁻¹ • ψ), ?_⟩
  change S (c⁻¹ • ψ) = ψ
  rw [hS_eq, smul_smul, mul_inv_cancel₀ hc_ne, one_smul]

/-- Inverse Bogoliubov unitary equivalence `𝒰* : FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ` sending
`Ω ↦ normPairExpState J B.K₀ ...` and `W(f) Ω ↦ W(T_W f) φ₀`. -/
def bogoliubovInvEquiv (B : BogoliubovData J) : FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ :=
  LinearIsometryEquiv.ofSurjective B.bogoliubovIso B.bogoliubovIso_surjective

end BogoliubovData

/-- **General Hilbert–Schmidt Bogoliubov Unitary** `𝒰 : FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ`
associated with `B : BogoliubovData J`. It automatically incorporates the polar unitary factor
and satisfies:
- `𝒰.symm Ω = normPairExpState J B.K₀ ...` (exact squeezed-vacuum ground state with zero phase error),
- `𝒰 (W(g) (𝒰.symm ψ)) = W(U₁ g - J V₁ g) ψ`,
- `𝒰 (expField t f (𝒰.symm ψ)) = expField t ((U₁ + V₁) f) ψ` for `J`-real `f`. -/
def bogoliubovUnitary {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] {J : Conjugation ℌ} (B : BogoliubovData J) :
    FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ :=
  B.bogoliubovInvEquiv.symm

theorem bogoliubovUnitary_symm_vacuum {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] {J : Conjugation ℌ} (B : BogoliubovData J) :
    (bogoliubovUnitary B).symm (vacuum ℌ) = B.vacState :=
  B.bogoliubovIso_vacuum

theorem bogoliubovUnitary_symm_coherentState {ℌ : Type u} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ] {J : Conjugation ℌ} (B : BogoliubovData J) (f : ℌ) :
    (bogoliubovUnitary B).symm (coherentState f) = weylOp (B.sympInv f) B.vacState :=
  B.bogoliubovIso_coherentState f

theorem bogoliubovUnitary_weylOp {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] {J : Conjugation ℌ} (B : BogoliubovData J) (g : ℌ) (ψ : FockSpace ℌ) :
    bogoliubovUnitary B (weylOp g ((bogoliubovUnitary B).symm ψ)) =
      weylOp (B.U₁ g - J.toEquiv (B.V₁ g)) ψ := by
  apply (bogoliubovUnitary B).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  change weylOp g (B.bogoliubovIso ψ) = B.bogoliubovIso (weylOp (B.sympFwd g) ψ)
  rw [B.bogoliubovIso_weylOp, B.sympInv_sympFwd]

theorem bogoliubovUnitary_symm_weylOp {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] {J : Conjugation ℌ} (B : BogoliubovData J) (f : ℌ) (ψ : FockSpace ℌ) :
    (bogoliubovUnitary B).symm (weylOp f ψ) =
      weylOp (B.U₁.adjoint f + J.toEquiv (B.V₁.adjoint f)) ((bogoliubovUnitary B).symm ψ) :=
  B.bogoliubovIso_weylOp f ψ

theorem bogoliubovUnitary_expField_isReal {ℌ : Type u} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ] {J : Conjugation ℌ} (B : BogoliubovData J)
    (t : ℝ) {f : ℌ} (hf : J.IsReal f) (ψ : FockSpace ℌ) :
    bogoliubovUnitary B (expField t f ((bogoliubovUnitary B).symm ψ)) =
      expField t ((B.U₁ + B.V₁) f) ψ := by
  rw [expField, expField, bogoliubovUnitary_weylOp]
  have hg : B.U₁ ((Complex.I * (t : ℂ)) • f) - J.toEquiv (B.V₁ ((Complex.I * (t : ℂ)) • f)) =
      (Complex.I * (t : ℂ)) • (B.U₁ + B.V₁) f := by
    rw [map_smul, map_smul, map_smulₛₗ, map_mul, Complex.conj_I, Complex.conj_ofReal,
      B.comm_V₁ f, hf, add_apply, smul_add]
    have h1 : -((-(Complex.I * (t : ℂ))) • B.V₁ f) = (Complex.I * (t : ℂ)) • B.V₁ f := by
      rw [neg_smul, neg_neg]
    rw [sub_eq_add_neg, neg_mul, h1]
  rw [hg]

/-! ### Creation, annihilation, field, and number transformation laws -/

private lemma vacuum_mem_numFormDomain (ℌ : Type u) [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] :
    vacuum ℌ ∈ numFormDomain ℌ := by
  rw [← expVec_zero]
  exact expVec_mem_numFormDomain (0 : ℌ)

lemma mem_annDom {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (h : ℌ) {ψ : FockSpace ℌ} (hψ : ψ ∈ numFormDomain ℌ) : ψ ∈ (annihilate h).domain :=
  numFormDomain_le_createDomain h hψ

lemma mem_creDom {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (h : ℌ) {ψ : FockSpace ℌ} (hψ : ψ ∈ numFormDomain ℌ) : ψ ∈ (create h).domain :=
  numFormDomain_le_createDomain h hψ

lemma mem_totDom {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    {ψ : FockSpace ℌ} (hψ : ψ ∈ numFormDomain ℌ) : ψ ∈ totalAnnihilate.domain :=
  hψ

lemma contractLeft_totAnn {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (g : ℌ) (ψ : numFormDomain ℌ) :
    contractLeft g (totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩) =
      annihilate g ⟨ψ.1, mem_annDom g ψ.2⟩ :=
  contractLeft_totalAnnihilate g ψ

lemma norm_create_sq_num {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (f : ℌ) (ψ : numFormDomain ℌ) :
    ‖create f ⟨ψ.1, numFormDomain_le_createDomain f ψ.2⟩‖ ^ 2 =
      ‖annihilate f ⟨ψ.1, numFormDomain_le_createDomain f ψ.2⟩‖ ^ 2 + ‖f‖ ^ 2 * ‖ψ.1‖ ^ 2 :=
  norm_create_sq_eq f ⟨ψ.1, numFormDomain_le_createDomain f ψ.2⟩

lemma inner_create_num {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (f : ℌ) (φ ψ : numFormDomain ℌ) :
    ⟪create f ⟨φ.1, numFormDomain_le_createDomain f φ.2⟩, ψ.1⟫_ℂ =
      ⟪φ.1, annihilate f ⟨ψ.1, numFormDomain_le_createDomain f ψ.2⟩⟫_ℂ :=
  inner_create_eq_inner_annihilate f
    ⟨φ.1, numFormDomain_le_createDomain f φ.2⟩ ⟨ψ.1, numFormDomain_le_createDomain f ψ.2⟩

lemma fieldOp_num_apply {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (f : ℌ) (ψ : numFormDomain ℌ) :
    fieldOp f ⟨ψ.1, numFormDomain_le_createDomain f ψ.2⟩ =
      create f ⟨ψ.1, numFormDomain_le_createDomain f ψ.2⟩ +
        annihilate f ⟨ψ.1, numFormDomain_le_createDomain f ψ.2⟩ :=
  rfl

lemma segalField_num_apply {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (f : ℌ) (ψ : numFormDomain ℌ) :
    segalField f ⟨ψ.1, numFormDomain_le_createDomain f ψ.2⟩ =
      ((Real.sqrt 2 : ℂ)⁻¹) • fieldOp f ⟨ψ.1, numFormDomain_le_createDomain f ψ.2⟩ :=
  rfl

lemma create_add_arg {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (f₁ f₂ : ℌ) (ψ : numFormDomain ℌ) :
    create (f₁ + f₂) ⟨ψ.1, numFormDomain_le_createDomain (f₁ + f₂) ψ.2⟩ =
      create f₁ ⟨ψ.1, numFormDomain_le_createDomain f₁ ψ.2⟩ +
        create f₂ ⟨ψ.1, numFormDomain_le_createDomain f₂ ψ.2⟩ := by
  refine lp.ext (funext fun n => ?_)
  cases n with
  | zero =>
    change (0 : SymHilbert 0 ℌ) = (0 : SymHilbert 0 ℌ) + 0
    rw [add_zero]
  | succ n =>
    simp only [lp.coeFn_add, Pi.add_apply, create_apply_succ, createSector_add, add_apply]

lemma create_smul_arg {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (c : ℂ) (f : ℌ) (ψ : numFormDomain ℌ) :
    create (c • f) ⟨ψ.1, numFormDomain_le_createDomain (c • f) ψ.2⟩ =
      c • create f ⟨ψ.1, numFormDomain_le_createDomain f ψ.2⟩ := by
  refine lp.ext (funext fun n => ?_)
  cases n with
  | zero =>
    change (0 : SymHilbert 0 ℌ) = c • (0 : SymHilbert 0 ℌ)
    rw [smul_zero]
  | succ n =>
    simp only [lp.coeFn_smul, Pi.smul_apply, create_apply_succ, createSector_smul, smul_apply]

lemma annihilate_add_arg {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (f₁ f₂ : ℌ) (ψ : numFormDomain ℌ) :
    annihilate (f₁ + f₂) ⟨ψ.1, numFormDomain_le_createDomain (f₁ + f₂) ψ.2⟩ =
      annihilate f₁ ⟨ψ.1, numFormDomain_le_createDomain f₁ ψ.2⟩ +
        annihilate f₂ ⟨ψ.1, numFormDomain_le_createDomain f₂ ψ.2⟩ := by
  refine lp.ext (funext fun n => ?_)
  simp only [lp.coeFn_add, Pi.add_apply, annihilate_apply, annihilateSector_add, add_apply]

lemma annihilate_smul_arg {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (c : ℂ) (f : ℌ) (ψ : numFormDomain ℌ) :
    annihilate (c • f) ⟨ψ.1, numFormDomain_le_createDomain (c • f) ψ.2⟩ =
      starRingEnd ℂ c • annihilate f ⟨ψ.1, numFormDomain_le_createDomain f ψ.2⟩ := by
  refine lp.ext (funext fun n => ?_)
  simp only [lp.coeFn_smul, Pi.smul_apply, annihilate_apply, annihilateSector_smul, smul_apply]

lemma complex_polarization {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) :
    (4 : ℂ) * ⟪x, y⟫_ℂ =
      ((‖x + y‖ ^ 2 : ℝ) : ℂ) - ((‖x - y‖ ^ 2 : ℝ) : ℂ) -
        Complex.I * ((‖x + Complex.I • y‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((‖x - Complex.I • y‖ ^ 2 : ℝ) : ℂ) := by
  have hsq : ∀ z : E, ((‖z‖ ^ 2 : ℝ) : ℂ) = ⟪z, z⟫_ℂ := fun z => by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
  rw [hsq, hsq, hsq, hsq]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Polarized CCR on `numFormDomain ℌ`:
`⟪a*(a₁) ψ, a*(a₂) ψ⟫ = ⟪a(a₂) ψ, a(a₁) ψ⟫ + ⟪a₁, a₂⟫ ‖ψ‖²`. -/
lemma inner_create_create {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (a₁ a₂ : ℌ) (ψ : numFormDomain ℌ) :
    ⟪create a₁ ⟨ψ.1, numFormDomain_le_createDomain a₁ ψ.2⟩,
        create a₂ ⟨ψ.1, numFormDomain_le_createDomain a₂ ψ.2⟩⟫_ℂ =
      ⟪annihilate a₂ ⟨ψ.1, numFormDomain_le_createDomain a₂ ψ.2⟩,
          annihilate a₁ ⟨ψ.1, numFormDomain_le_createDomain a₁ ψ.2⟩⟫_ℂ +
        ⟪a₁, a₂⟫_ℂ * ((‖ψ.1‖ ^ 2 : ℝ) : ℂ) := by
  have hmul4 : (4 : ℂ) * ⟪create a₁ ⟨ψ.1, numFormDomain_le_createDomain a₁ ψ.2⟩,
        create a₂ ⟨ψ.1, numFormDomain_le_createDomain a₂ ψ.2⟩⟫_ℂ =
      (4 : ℂ) * (⟪annihilate a₂ ⟨ψ.1, numFormDomain_le_createDomain a₂ ψ.2⟩,
          annihilate a₁ ⟨ψ.1, numFormDomain_le_createDomain a₁ ψ.2⟩⟫_ℂ +
        ⟪a₁, a₂⟫_ℂ * ((‖ψ.1‖ ^ 2 : ℝ) : ℂ)) := by
    have hpol_c := complex_polarization (create a₁ ⟨ψ.1, numFormDomain_le_createDomain a₁ ψ.2⟩)
      (create a₂ ⟨ψ.1, numFormDomain_le_createDomain a₂ ψ.2⟩)
    have hpol_a := complex_polarization (annihilate a₂ ⟨ψ.1, numFormDomain_le_createDomain a₂ ψ.2⟩)
      (annihilate a₁ ⟨ψ.1, numFormDomain_le_createDomain a₁ ψ.2⟩)
    have hpol_v := complex_polarization a₁ a₂
    have h1 : create a₁ ⟨ψ.1, numFormDomain_le_createDomain a₁ ψ.2⟩ +
          create a₂ ⟨ψ.1, numFormDomain_le_createDomain a₂ ψ.2⟩ =
        create (a₁ + a₂) ⟨ψ.1, numFormDomain_le_createDomain (a₁ + a₂) ψ.2⟩ :=
      (create_add_arg a₁ a₂ ψ).symm
    have h2 : create a₁ ⟨ψ.1, numFormDomain_le_createDomain a₁ ψ.2⟩ -
          create a₂ ⟨ψ.1, numFormDomain_le_createDomain a₂ ψ.2⟩ =
        create (a₁ - a₂) ⟨ψ.1, numFormDomain_le_createDomain (a₁ - a₂) ψ.2⟩ := by
      rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℂ a₂, create_add_arg, create_smul_arg,
        neg_one_smul]
    have h3 : create a₁ ⟨ψ.1, numFormDomain_le_createDomain a₁ ψ.2⟩ +
          Complex.I • create a₂ ⟨ψ.1, numFormDomain_le_createDomain a₂ ψ.2⟩ =
        create (a₁ + Complex.I • a₂) ⟨ψ.1, numFormDomain_le_createDomain _ ψ.2⟩ := by
      rw [create_add_arg, create_smul_arg]
    have h4 : create a₁ ⟨ψ.1, numFormDomain_le_createDomain a₁ ψ.2⟩ -
          Complex.I • create a₂ ⟨ψ.1, numFormDomain_le_createDomain a₂ ψ.2⟩ =
        create (a₁ - Complex.I • a₂) ⟨ψ.1, numFormDomain_le_createDomain _ ψ.2⟩ := by
      have harg : a₁ - Complex.I • a₂ = a₁ + (-Complex.I) • a₂ := by rw [neg_smul, sub_eq_add_neg]
      rw [harg, create_add_arg, create_smul_arg, neg_smul, sub_eq_add_neg]
    have ha1 : annihilate (a₁ + a₂) ⟨ψ.1, numFormDomain_le_createDomain _ ψ.2⟩ =
        annihilate a₂ ⟨ψ.1, numFormDomain_le_createDomain a₂ ψ.2⟩ +
          annihilate a₁ ⟨ψ.1, numFormDomain_le_createDomain a₁ ψ.2⟩ := by
      rw [annihilate_add_arg]; abel
    have ha2 : ‖annihilate (a₁ - a₂) ⟨ψ.1, numFormDomain_le_createDomain _ ψ.2⟩‖ ^ 2 =
        ‖annihilate a₂ ⟨ψ.1, numFormDomain_le_createDomain a₂ ψ.2⟩ -
          annihilate a₁ ⟨ψ.1, numFormDomain_le_createDomain a₁ ψ.2⟩‖ ^ 2 := by
      have heq : annihilate (a₁ - a₂) ⟨ψ.1, numFormDomain_le_createDomain _ ψ.2⟩ =
          -(annihilate a₂ ⟨ψ.1, numFormDomain_le_createDomain a₂ ψ.2⟩ -
            annihilate a₁ ⟨ψ.1, numFormDomain_le_createDomain a₁ ψ.2⟩) := by
        rw [sub_eq_add_neg, ← neg_one_smul ℂ a₂, annihilate_add_arg, annihilate_smul_arg,
          map_neg, map_one, neg_one_smul]; abel
      rw [heq, norm_neg]
    have ha3 : ‖annihilate (a₁ + Complex.I • a₂) ⟨ψ.1, numFormDomain_le_createDomain _ ψ.2⟩‖ ^ 2 =
        ‖annihilate a₂ ⟨ψ.1, numFormDomain_le_createDomain a₂ ψ.2⟩ +
          Complex.I • annihilate a₁ ⟨ψ.1, numFormDomain_le_createDomain a₁ ψ.2⟩‖ ^ 2 := by
      have heq : annihilate (a₁ + Complex.I • a₂) ⟨ψ.1, numFormDomain_le_createDomain _ ψ.2⟩ =
          (-Complex.I) • (annihilate a₂ ⟨ψ.1, numFormDomain_le_createDomain a₂ ψ.2⟩ +
            Complex.I • annihilate a₁ ⟨ψ.1, numFormDomain_le_createDomain a₁ ψ.2⟩) := by
        rw [annihilate_add_arg, annihilate_smul_arg, Complex.conj_I, smul_add, smul_smul,
          neg_mul, Complex.I_mul_I, neg_neg, one_smul]; abel
      rw [heq, norm_smul, norm_neg, Complex.norm_I, one_mul]
    have ha4 : ‖annihilate (a₁ - Complex.I • a₂) ⟨ψ.1, numFormDomain_le_createDomain _ ψ.2⟩‖ ^ 2 =
        ‖annihilate a₂ ⟨ψ.1, numFormDomain_le_createDomain a₂ ψ.2⟩ -
          Complex.I • annihilate a₁ ⟨ψ.1, numFormDomain_le_createDomain a₁ ψ.2⟩‖ ^ 2 := by
      have heq : annihilate (a₁ - Complex.I • a₂) ⟨ψ.1, numFormDomain_le_createDomain _ ψ.2⟩ =
          Complex.I • (annihilate a₂ ⟨ψ.1, numFormDomain_le_createDomain a₂ ψ.2⟩ -
            Complex.I • annihilate a₁ ⟨ψ.1, numFormDomain_le_createDomain a₁ ψ.2⟩) := by
        have harg : a₁ - Complex.I • a₂ = a₁ + (-Complex.I) • a₂ := by rw [neg_smul, sub_eq_add_neg]
        rw [harg, annihilate_add_arg, annihilate_smul_arg, map_neg,
          Complex.conj_I, neg_neg, smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul,
          sub_neg_eq_add]; abel
      rw [heq, norm_smul, Complex.norm_I, one_mul]
    rw [hpol_c, h1, h2, h3, h4,
      norm_create_sq_num (a₁ + a₂) ψ, norm_create_sq_num (a₁ - a₂) ψ,
      norm_create_sq_num (a₁ + Complex.I • a₂) ψ, norm_create_sq_num (a₁ - Complex.I • a₂) ψ,
      ha1, ha2, ha3, ha4]
    push_cast at hpol_a hpol_v ⊢
    linear_combination -hpol_a - ((‖ψ.1‖ : ℂ) ^ 2) * hpol_v
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) hmul4

/-- Differentiability of `t ↦ expVec (f + t • h)` at `t = 0` with derivative `a*(h) expVec f`. -/
theorem hasDerivAt_expVec_add {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (f h : ℌ) :
    HasDerivAt (fun t : ℝ => expVec (f + (t : ℂ) • h))
      (create h ⟨expVec f, expVec_mem_createDomain h f⟩) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  set w : FockSpace ℌ := create h ⟨expVec f, expVec_mem_createDomain h f⟩
  set r : ℝ := ‖f‖ ^ 2
  set s : ℝ := ‖h‖ ^ 2
  set α : ℝ := (⟪f, h⟫_ℂ).re
  set β : ℝ := (⟪f, h⟫_ℂ).im
  have hαβ : α ^ 2 + β ^ 2 = ‖⟪h, f⟫_ℂ‖ ^ 2 := by
    have h1 : ‖⟪f, h⟫_ℂ‖ ^ 2 = α ^ 2 + β ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [α, β, sq]
    rw [← h1, ← inner_conj_symm h f, Complex.norm_conj]
  have hexp_norm : ∀ g : ℌ, ‖expVec g‖ ^ 2 = Real.exp (‖g‖ ^ 2) := fun g => by
    have h1 : ⟪expVec g, expVec g⟫_ℂ = Complex.exp ((‖g‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_expVec, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), RCLike.ofReal_eq_complex_ofReal,
        Complex.ofReal_pow]
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, ← Complex.ofReal_exp] at h1
    exact Complex.ofReal_injective h1
  have hw_norm_sq : ‖w‖ ^ 2 = (s + α ^ 2 + β ^ 2) * Real.exp r := by
    have h1 : ‖w‖ ^ 2 =
        ‖annihilate h ⟨expVec f, expVec_mem_createDomain h f⟩‖ ^ 2 + ‖h‖ ^ 2 * ‖expVec f‖ ^ 2 :=
      norm_create_sq_eq h ⟨expVec f, expVec_mem_createDomain h f⟩
    rw [h1, annihilate_expVec, norm_smul, mul_pow, hexp_norm f]
    dsimp only [r, s]
    rw [← hαβ]; ring
  have hw_inner_expVec : ∀ g : ℌ, ⟪w, expVec g⟫_ℂ = ⟪h, g⟫_ℂ * Complex.exp ⟪f, g⟫_ℂ := fun g => by
    have h1 : ⟪w, expVec g⟫_ℂ = ⟪expVec f, annihilate h ⟨expVec g, expVec_mem_createDomain h g⟩⟫_ℂ :=
      inner_create_eq_inner_annihilate h ⟨expVec f, expVec_mem_createDomain h f⟩
        ⟨expVec g, expVec_mem_createDomain h g⟩
    rw [h1, annihilate_expVec, inner_smul_right, inner_expVec]
  -- Step 1: Limit of `⟪w, slope(t)⟫`.
  have hcross_tend : Tendsto (fun t : ℝ => (⟪w, t⁻¹ • (expVec (f + (t : ℂ) • h) - expVec f)⟫_ℂ).re)
      (𝓝[≠] 0) (𝓝 ((s + α ^ 2 + β ^ 2) * Real.exp r)) := by
    let φ : ℝ → ℂ := fun t => ⟪h, f + (t : ℂ) • h⟫_ℂ * Complex.exp ⟪f, f + (t : ℂ) • h⟫_ℂ
    have hφ_deriv : HasDerivAt φ
        ((((s : ℝ) : ℂ) + ⟪h, f⟫_ℂ * ⟪f, h⟫_ℂ) * Complex.exp (r : ℂ)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => ⟪h, f + (t : ℂ) • h⟫_ℂ) ((s : ℝ) : ℂ) 0 := by
        have heq : (fun t : ℝ => ⟪h, f + (t : ℂ) • h⟫_ℂ) =
            fun t : ℝ => ⟪h, f⟫_ℂ + ((t : ℂ) * ((s : ℝ) : ℂ)) := funext fun t => by
          rw [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
            RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
        rw [heq]
        have hd := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const ((s : ℝ) : ℂ)).const_add ⟪h, f⟫_ℂ
        simpa using hd
      have h2 : HasDerivAt (fun t : ℝ => Complex.exp ⟪f, f + (t : ℂ) • h⟫_ℂ)
          (Complex.exp (r : ℂ) * ⟪f, h⟫_ℂ) 0 := by
        have heq : (fun t : ℝ => ⟪f, f + (t : ℂ) • h⟫_ℂ) =
            fun t : ℝ => (r : ℂ) + ((t : ℂ) * ⟪f, h⟫_ℂ) := funext fun t => by
          rw [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
            RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
        have h2a : HasDerivAt (fun t : ℝ => ⟪f, f + (t : ℂ) • h⟫_ℂ) ⟪f, h⟫_ℂ 0 := by
          rw [heq]
          have hd := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const ⟪f, h⟫_ℂ).const_add (r : ℂ)
          simpa using hd
        have hval0 : ⟪f, f + ((0 : ℝ) : ℂ) • h⟫_ℂ = (r : ℂ) := by
          simp only [Complex.ofReal_zero, zero_smul, add_zero,
            inner_self_eq_norm_sq_to_K (𝕜 := ℂ), RCLike.ofReal_eq_complex_ofReal,
            Complex.ofReal_pow, r]
        have h2b := (Complex.hasDerivAt_exp ⟪f, f + ((0 : ℝ) : ℂ) • h⟫_ℂ).comp (0 : ℝ) h2a
        rw [hval0] at h2b
        exact h2b
      have hprod := h1.mul h2
      have hval1 : ⟪h, f + ((0 : ℝ) : ℂ) • h⟫_ℂ = ⟪h, f⟫_ℂ := by simp
      have hval2 : Complex.exp ⟪f, f + ((0 : ℝ) : ℂ) • h⟫_ℂ = Complex.exp (r : ℂ) := by
        simp [Complex.ofReal_pow, r]
      rw [hval1, hval2] at hprod
      convert hprod using 1
      ring
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hφ_deriv
    have hre_tend := Complex.continuous_re.continuousAt.tendsto.comp hslope
    have hlim_re : ((((s : ℝ) : ℂ) + ⟪h, f⟫_ℂ * ⟪f, h⟫_ℂ) * Complex.exp (r : ℂ)).re =
        (s + α ^ 2 + β ^ 2) * Real.exp r := by
      have hhf : ⟪h, f⟫_ℂ * ⟪f, h⟫_ℂ = ((‖⟪h, f⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [← inner_conj_symm f h, Complex.mul_conj', Complex.ofReal_pow]
      rw [hhf, ← hαβ, ← Complex.ofReal_exp]
      norm_cast
      ring
    rw [hlim_re] at hre_tend
    refine hre_tend.congr' (Eventually.of_forall fun t => ?_)
    dsimp only [Function.comp_def, φ]
    rw [zero_add, RCLike.real_smul_eq_coe_smul (K := ℂ) (E := FockSpace ℌ), inner_smul_right,
      inner_sub_right, hw_inner_expVec, hw_inner_expVec]
    simp only [Complex.real_smul, Complex.ofReal_zero, zero_smul, add_zero]
    rfl
  -- Step 2: Limit of `‖slope(t)‖²`.
  have hnorm_tend : Tendsto (fun t : ℝ => ‖t⁻¹ • (expVec (f + (t : ℂ) • h) - expVec f)‖ ^ 2)
      (𝓝[≠] 0) (𝓝 ((s + α ^ 2 + β ^ 2) * Real.exp r)) := by
    have hterm1 : Tendsto (fun t : ℝ => Real.exp (2 * α * t) * ((Real.exp (s * t ^ 2) - 1) / t ^ 2))
        (𝓝[≠] 0) (𝓝 s) := by
      have he1 : Tendsto (fun t : ℝ => Real.exp (2 * α * t)) (𝓝[≠] 0) (𝓝 1) := by
        have hc : Continuous (fun t : ℝ => Real.exp (2 * α * t)) :=
          Real.continuous_exp.comp (continuous_const.mul continuous_id)
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have he2 : Tendsto (fun t : ℝ => (Real.exp (s * t ^ 2) - 1) / t ^ 2) (𝓝[≠] 0) (𝓝 s) := by
        have hd : HasDerivAt (fun u : ℝ => Real.exp (s * u)) s 0 := by
          have hlin : HasDerivAt (fun u : ℝ => s * u) s 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).const_mul s
          have hcomp := (Real.hasDerivAt_exp (s * 0)).comp (0 : ℝ) hlin
          simpa [Function.comp_def] using hcomp
        have hs := hasDerivAt_iff_tendsto_slope_zero.mp hd
        have hsq_tend : Tendsto (fun t : ℝ => t ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
          rw [tendsto_nhdsWithin_iff]
          have hsq1 : Tendsto (fun t : ℝ => t ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
            simpa using ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left
              nhdsWithin_le_nhds
          exact ⟨hsq1, eventually_nhdsWithin_of_forall fun t ht => pow_ne_zero 2 ht⟩
        have hcomp := hs.comp hsq_tend
        refine hcomp.congr fun t => ?_
        simp [div_eq_inv_mul]
      simpa [one_mul] using he1.mul he2
    have hterm2 : Tendsto (fun t : ℝ => ((Real.exp (α * t) - 1) / t) ^ 2)
        (𝓝[≠] 0) (𝓝 (α ^ 2)) := by
      have hd : HasDerivAt (fun t : ℝ => Real.exp (α * t)) α 0 := by
        have hlin : HasDerivAt (fun t : ℝ => α * t) α 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul α
        have hcomp := (Real.hasDerivAt_exp (α * 0)).comp (0 : ℝ) hlin
        simpa [Function.comp_def] using hcomp
      have hs := hasDerivAt_iff_tendsto_slope_zero.mp hd
      have h2 := hs.pow 2
      refine h2.congr fun t => ?_
      simp [div_eq_inv_mul]
    have hterm3 : Tendsto (fun t : ℝ => 2 * Real.exp (α * t) * ((1 - Real.cos (β * t)) / t ^ 2))
        (𝓝[≠] 0) (𝓝 (β ^ 2)) := by
      have he1 : Tendsto (fun t : ℝ => 4 * Real.exp (α * t)) (𝓝[≠] 0) (𝓝 4) := by
        have hc : Continuous (fun t : ℝ => 4 * Real.exp (α * t)) :=
          continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have hsin : Tendsto (fun t : ℝ => (Real.sin (β * t / 2) / t) ^ 2)
          (𝓝[≠] 0) (𝓝 ((β / 2) ^ 2)) := by
        have hd : HasDerivAt (fun t : ℝ => Real.sin (β * t / 2)) (β / 2) 0 := by
          have hlin : HasDerivAt (fun t : ℝ => β * t / 2) (β / 2) 0 := by
            have := ((hasDerivAt_id (0 : ℝ)).const_mul β).div_const 2
            simpa using this
          have := (Real.hasDerivAt_sin (β * 0 / 2)).comp (0 : ℝ) hlin
          simpa [Function.comp_def] using this
        have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hd).pow 2
        refine hs.congr fun t => ?_
        simp [div_eq_inv_mul]
      have hprod := he1.mul hsin
      have hlim : (4 : ℝ) * (β / 2) ^ 2 = β ^ 2 := by ring
      rw [hlim] at hprod
      refine hprod.congr fun t => ?_
      have hcos : 1 - Real.cos (β * t) = 2 * Real.sin (β * t / 2) ^ 2 := by
        have h2 : β * t = 2 * (β * t / 2) := by ring
        conv_lhs => rw [h2]
        rw [Real.cos_two_mul]
        linarith [Real.sin_sq_add_cos_sq (β * t / 2)]
      rw [hcos, div_pow]; ring
    have hsum := ((hterm1.add hterm2).add hterm3).mul_const (Real.exp r)
    refine hsum.congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
    symm
    dsimp only
    have hne : t ≠ 0 := ht
    rw [norm_smul, Real.norm_eq_abs, abs_inv, mul_pow, inv_pow, sq_abs]
    have hsub_sq := norm_sub_sq (𝕜 := ℂ) (expVec (f + (t : ℂ) • h)) (expVec f)
    rw [hexp_norm (f + (t : ℂ) • h), hexp_norm f, inner_expVec, RCLike.re_to_complex] at hsub_sq
    have hnsq : ‖f + (t : ℂ) • h‖ ^ 2 = r + 2 * α * t + s * t ^ 2 := by
      have h1 := norm_add_sq (𝕜 := ℂ) f ((t : ℂ) • h)
      rw [inner_smul_right, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
        RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at h1
      dsimp only [r, s, α]; linarith
    have hin_eq : ⟪f + (t : ℂ) • h, f⟫_ℂ = ((r + α * t : ℝ) : ℂ) - ((β * t : ℝ) : ℂ) * Complex.I := by
      have hre : (⟪h, f⟫_ℂ).re = α := by rw [← inner_conj_symm h f, Complex.conj_re]
      have him : (⟪h, f⟫_ℂ).im = -β := by rw [← inner_conj_symm h f, Complex.conj_im]
      rw [inner_add_left, inner_smul_left, Complex.conj_ofReal,
        inner_self_eq_norm_sq_to_K (𝕜 := ℂ), RCLike.ofReal_eq_complex_ofReal]
      apply Complex.ext
      · simp [hre, r]; ring
      · simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, ← Complex.ofReal_pow, him]; ring
    have hre_exp : (Complex.exp ⟪f + (t : ℂ) • h, f⟫_ℂ).re = Real.exp (r + α * t) * Real.cos (β * t) := by
      rw [hin_eq, Complex.exp_re]
      simp [Real.cos_neg]
    rw [hnsq, hre_exp] at hsub_sq
    rw [hsub_sq]
    have hfact : Real.exp (r + 2 * α * t + s * t ^ 2) - 2 * (Real.exp (r + α * t) * Real.cos (β * t)) +
          Real.exp r =
        (Real.exp (2 * α * t) * (Real.exp (s * t ^ 2) - 1) + (Real.exp (α * t) - 1) ^ 2 +
          2 * Real.exp (α * t) * (1 - Real.cos (β * t))) * Real.exp r := by
      have e1 : Real.exp (r + 2 * α * t + s * t ^ 2) =
          Real.exp (2 * α * t) * Real.exp (s * t ^ 2) * Real.exp r := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have e2 : Real.exp (r + α * t) = Real.exp (α * t) * Real.exp r := by
        rw [← Real.exp_add]; congr 1; ring
      have e3 : Real.exp (α * t) ^ 2 = Real.exp (2 * α * t) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [e1, e2, ← e3]; ring
    rw [hfact]
    field_simp [hne]
  -- Combine `‖v(t) - w‖² = ‖v(t)‖² - 2 Re ⟪w, v(t)⟫ + ‖w‖² → 0`.
  have hdiff_sq : Tendsto (fun t : ℝ => ‖t⁻¹ • (expVec (f + (t : ℂ) • h) - expVec f) - w‖ ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
    have h1 := ((hnorm_tend.sub (hcross_tend.const_mul 2)).add
      (tendsto_const_nhds (x := (s + α ^ 2 + β ^ 2) * Real.exp r)))
    have h0 : (s + α ^ 2 + β ^ 2) * Real.exp r - 2 * ((s + α ^ 2 + β ^ 2) * Real.exp r) +
        (s + α ^ 2 + β ^ 2) * Real.exp r = 0 := by ring
    rw [h0] at h1
    refine h1.congr fun t => ?_
    have hsub := norm_sub_sq (𝕜 := ℂ) (t⁻¹ • (expVec (f + (t : ℂ) • h) - expVec f)) w
    rw [RCLike.re_to_complex, ← inner_conj_symm _ w, Complex.conj_re, hw_norm_sq] at hsub
    exact hsub.symm
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 := (Metric.tendsto_nhds.mp hdiff_sq) (ε ^ 2) (sq_pos_of_pos hε)
  filter_upwards [h1] with t ht
  rw [dist_eq_norm, sub_zero, Real.norm_of_nonneg (sq_nonneg _)] at ht
  rw [dist_eq_norm]
  have h0 : expVec (f + ((0 : ℝ) : ℂ) • h) = expVec f := by simp
  rw [zero_add, h0]
  nlinarith [norm_nonneg (t⁻¹ • (expVec (f + (t : ℂ) • h) - expVec f) - w)]

lemma pairExpState_mem_numFormDomain {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (J : Conjugation ℌ) (K : HilbertTensor ℌ ℌ)
    (hsa : IsSelfAdjoint (hsOp J K)) (hcomm : J.Commutes (hsOp J K))
    (hnorm : ‖hsOp J K‖ < 1) :
    pairExpState J K hsa hcomm hnorm ∈ numFormDomain ℌ := by
  rcases pairExpSeq_norm_sq_le_geom J K hsa hcomm hnorm with ⟨C, R, hC, hR0, hR1, hbound⟩
  rw [mem_numFormDomain_iff]
  have hR_norm : ‖R‖ < 1 := by rw [Real.norm_of_nonneg hR0]; exact hR1
  have hsum : Summable (fun n : ℕ => C * ((n : ℝ) * R ^ n)) := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hR_norm
    simpa [pow_one] using h1.mul_left C
  refine hsum.of_nonneg_of_le (fun _ => by positivity) fun n => ?_
  calc (n : ℝ) * ‖pairExpState J K hsa hcomm hnorm n‖ ^ 2
      ≤ (n : ℝ) * (C * R ^ n) := mul_le_mul_of_nonneg_left (hbound n) (Nat.cast_nonneg n)
    _ = C * ((n : ℝ) * R ^ n) := by ring

lemma normPairExpState_mem_numFormDomain {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (J : Conjugation ℌ) (K : HilbertTensor ℌ ℌ)
    (hsa : IsSelfAdjoint (hsOp J K)) (hcomm : J.Commutes (hsOp J K))
    (hnorm : ‖hsOp J K‖ < 1) :
    normPairExpState J K hsa hcomm hnorm ∈ numFormDomain ℌ :=
  (numFormDomain ℌ).smul_mem _ (pairExpState_mem_numFormDomain J K hsa hcomm hnorm)

/-- Exact squeezed-vacuum annihilation identity: `a(h) ψ_K = a*(A J h) ψ_K`. -/
theorem annihilate_pairExpState {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (J : Conjugation ℌ) (K : HilbertTensor ℌ ℌ)
    (hsa : IsSelfAdjoint (hsOp J K)) (hcomm : J.Commutes (hsOp J K))
    (hnorm : ‖hsOp J K‖ < 1) (h : ℌ) :
    annihilate h ⟨pairExpState J K hsa hcomm hnorm,
        numFormDomain_le_createDomain h (pairExpState_mem_numFormDomain J K hsa hcomm hnorm)⟩ =
      create (hsOp J K (J.toEquiv h)) ⟨pairExpState J K hsa hcomm hnorm,
        numFormDomain_le_createDomain _ (pairExpState_mem_numFormDomain J K hsa hcomm hnorm)⟩ := by
  set ψ := pairExpState J K hsa hcomm hnorm
  have hψ_num : ψ ∈ numFormDomain ℌ := pairExpState_mem_numFormDomain J K hsa hcomm hnorm
  have hswap : swapTensor K = K := ((hsOp_isSelfAdjoint_and_commutes_iff J K).mp ⟨hsa, hcomm⟩).1
  have hclm :
      innerSL ℂ (annihilate h ⟨ψ, numFormDomain_le_createDomain h hψ_num⟩) =
      innerSL ℂ (create (hsOp J K (J.toEquiv h)) ⟨ψ, numFormDomain_le_createDomain _ hψ_num⟩) := by
    refine ext_expVec fun f => ?_
    simp only [innerSL_apply_apply]
    have hL : ⟪annihilate h ⟨ψ, numFormDomain_le_createDomain h hψ_num⟩, expVec f⟫_ℂ =
        ⟪ψ, create h ⟨expVec f, expVec_mem_createDomain h f⟩⟫_ℂ := by
      have h1 := inner_create_eq_inner_annihilate h
        ⟨expVec f, expVec_mem_createDomain h f⟩ ⟨ψ, numFormDomain_le_createDomain h hψ_num⟩
      have h2 := congrArg (starRingEnd ℂ) h1
      simpa [inner_conj_symm] using h2.symm
    have hR : ⟪create (hsOp J K (J.toEquiv h)) ⟨ψ, numFormDomain_le_createDomain _ hψ_num⟩, expVec f⟫_ℂ =
        ⟪hsOp J K (J.toEquiv h), f⟫_ℂ * ⟪ψ, expVec f⟫_ℂ := by
      have h1 : ⟪create (hsOp J K (J.toEquiv h)) ⟨ψ, numFormDomain_le_createDomain _ hψ_num⟩, expVec f⟫_ℂ =
          ⟪ψ, annihilate (hsOp J K (J.toEquiv h)) ⟨expVec f, expVec_mem_createDomain _ f⟩⟫_ℂ :=
        inner_create_eq_inner_annihilate (hsOp J K (J.toEquiv h))
          ⟨ψ, numFormDomain_le_createDomain _ hψ_num⟩ ⟨expVec f, expVec_mem_createDomain _ f⟩
      rw [h1, annihilate_expVec, inner_smul_right]
    rw [hL, hR]
    -- Differentiate `t ↦ ⟪ψ, expVec (f + t • h)⟫` at `t = 0` in two ways.
    have hd1 : HasDerivAt (fun t : ℝ => ⟪ψ, expVec (f + (t : ℂ) • h)⟫_ℂ)
        ⟪ψ, create h ⟨expVec f, expVec_mem_createDomain h f⟩⟫_ℂ 0 := by
      simpa [Function.comp_def] using
        (((innerSL ℂ ψ).restrictScalars ℝ).hasFDerivAt (x := expVec (f + ((0 : ℝ) : ℂ) • h))).comp_hasDerivAt 0
          (hasDerivAt_expVec_add f h)
    have hfun_eq : (fun t : ℝ => ⟪ψ, expVec (f + (t : ℂ) • h)⟫_ℂ) =
        fun t : ℝ => Complex.exp ((1 / 2 : ℂ) *
          (⟪K, tmulHilbert f f⟫_ℂ + (2 : ℂ) * (t : ℂ) * ⟪K, tmulHilbert h f⟫_ℂ +
            (t : ℂ) ^ 2 * ⟪K, tmulHilbert h h⟫_ℂ)) := funext fun t => by
      rw [inner_pairExpState_expVec]
      congr 2
      rw [tmulHilbert_add_left, tmulHilbert_add_right, tmulHilbert_add_right,
        tmulHilbert_smul_left, tmulHilbert_smul_right, tmulHilbert_smul_left,
        tmulHilbert_smul_right, inner_add_right, inner_add_right, inner_add_right,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right]
      have hsym : ⟪K, tmulHilbert f h⟫_ℂ = ⟪K, tmulHilbert h f⟫_ℂ := by
        calc ⟪K, tmulHilbert f h⟫_ℂ = ⟪swapTensor K, swapTensor (tmulHilbert f h)⟫_ℂ :=
              (swapTensor.inner_map_map _ _).symm
          _ = ⟪K, tmulHilbert h f⟫_ℂ := by rw [hswap, swapTensor_tmulHilbert]
      rw [hsym]; ring
    have hd2 : HasDerivAt (fun t : ℝ => ⟪ψ, expVec (f + (t : ℂ) • h)⟫_ℂ)
        (⟪K, tmulHilbert h f⟫_ℂ * ⟪ψ, expVec f⟫_ℂ) 0 := by
      rw [hfun_eq]
      have hpoly : HasDerivAt (fun t : ℝ => (1 / 2 : ℂ) *
            (⟪K, tmulHilbert f f⟫_ℂ + (2 : ℂ) * (t : ℂ) * ⟪K, tmulHilbert h f⟫_ℂ +
              (t : ℂ) ^ 2 * ⟪K, tmulHilbert h h⟫_ℂ))
          ⟪K, tmulHilbert h f⟫_ℂ 0 := by
        have hlin : HasDerivAt (fun t : ℝ => (2 : ℂ) * (t : ℂ) * ⟪K, tmulHilbert h f⟫_ℂ)
            ((2 : ℂ) * ⟪K, tmulHilbert h f⟫_ℂ) 0 := by
          have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul (2 : ℂ)).mul_const
            ⟪K, tmulHilbert h f⟫_ℂ
          simpa using this
        have hsq : HasDerivAt (fun t : ℝ => (t : ℂ) ^ 2 * ⟪K, tmulHilbert h h⟫_ℂ) 0 0 := by
          have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).pow 2).mul_const
            ⟪K, tmulHilbert h h⟫_ℂ
          simpa using this
        have hsum := ((hlin.const_add ⟪K, tmulHilbert f f⟫_ℂ).add hsq).const_mul (1 / 2 : ℂ)
        convert hsum using 1
        ring
      have hexp := (Complex.hasDerivAt_exp ((1 / 2 : ℂ) *
          (⟪K, tmulHilbert f f⟫_ℂ + (2 : ℂ) * ((0 : ℝ) : ℂ) * ⟪K, tmulHilbert h f⟫_ℂ +
            ((0 : ℝ) : ℂ) ^ 2 * ⟪K, tmulHilbert h h⟫_ℂ))).comp (0 : ℝ) hpoly
      have hval0 : (1 / 2 : ℂ) *
          (⟪K, tmulHilbert f f⟫_ℂ + (2 : ℂ) * ((0 : ℝ) : ℂ) * ⟪K, tmulHilbert h f⟫_ℂ +
            ((0 : ℝ) : ℂ) ^ 2 * ⟪K, tmulHilbert h h⟫_ℂ) = (1 / 2 : ℂ) * ⟪K, tmulHilbert f f⟫_ℂ := by
        simp
      rw [hval0, ← inner_pairExpState_expVec J K hsa hcomm hnorm f, mul_comm] at hexp
      exact hexp
    have hK_eq : ⟪K, tmulHilbert h f⟫_ℂ = ⟪hsOp J K (J.toEquiv h), f⟫_ℂ := by
      have hsa' : (hsOp J K).adjoint = hsOp J K := hsa
      calc ⟪K, tmulHilbert h f⟫_ℂ
          = starRingEnd ℂ ⟪tmulHilbert h f, K⟫_ℂ := (inner_conj_symm _ _).symm
        _ = starRingEnd ℂ ⟪tmulHilbert h (J.toEquiv (J.toEquiv f)), K⟫_ℂ := by rw [J.apply_apply]
        _ = starRingEnd ℂ ⟪h, hsOp J K (J.toEquiv f)⟫_ℂ := by rw [inner_hsOp_right]
        _ = ⟪hsOp J K (J.toEquiv f), h⟫_ℂ := inner_conj_symm _ _
        _ = ⟪J.toEquiv f, (hsOp J K).adjoint h⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_right (hsOp J K) (J.toEquiv f) h).symm
        _ = ⟪J.toEquiv f, hsOp J K h⟫_ℂ := by rw [hsa']
        _ = ⟪J.toEquiv (hsOp J K h), f⟫_ℂ := by
            calc ⟪J.toEquiv f, hsOp J K h⟫_ℂ
                = ⟪J.toEquiv f, J.toEquiv (J.toEquiv (hsOp J K h))⟫_ℂ := by rw [J.apply_apply]
              _ = ⟪J.toEquiv (hsOp J K h), f⟫_ℂ := J.inner_map_map _ _
        _ = ⟪hsOp J K (J.toEquiv h), f⟫_ℂ := by rw [hcomm h]
    rw [← hK_eq]
    exact hd1.unique hd2
  have hdiff := congrArg (fun k => k (annihilate h ⟨ψ, numFormDomain_le_createDomain h hψ_num⟩ -
      create (hsOp J K (J.toEquiv h)) ⟨ψ, numFormDomain_le_createDomain _ hψ_num⟩)) hclm
  simp only [innerSL_apply_apply] at hdiff
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℂ)).mp (by rw [inner_sub_left, hdiff, sub_self]))

lemma annihilate_normPairExpState {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (J : Conjugation ℌ) (K : HilbertTensor ℌ ℌ)
    (hsa : IsSelfAdjoint (hsOp J K)) (hcomm : J.Commutes (hsOp J K))
    (hnorm : ‖hsOp J K‖ < 1) (h : ℌ) :
    annihilate h ⟨normPairExpState J K hsa hcomm hnorm,
        numFormDomain_le_createDomain h (normPairExpState_mem_numFormDomain J K hsa hcomm hnorm)⟩ =
      create (hsOp J K (J.toEquiv h)) ⟨normPairExpState J K hsa hcomm hnorm,
        numFormDomain_le_createDomain _ (normPairExpState_mem_numFormDomain J K hsa hcomm hnorm)⟩ := by
  have h1 : (⟨normPairExpState J K hsa hcomm hnorm,
      numFormDomain_le_createDomain h (normPairExpState_mem_numFormDomain J K hsa hcomm hnorm)⟩ :
        (annihilate h).domain) =
      ((‖pairExpState J K hsa hcomm hnorm‖ : ℂ)⁻¹) •
        ⟨pairExpState J K hsa hcomm hnorm,
          numFormDomain_le_createDomain h (pairExpState_mem_numFormDomain J K hsa hcomm hnorm)⟩ :=
    Subtype.ext rfl
  have h2 : (⟨normPairExpState J K hsa hcomm hnorm,
      numFormDomain_le_createDomain _ (normPairExpState_mem_numFormDomain J K hsa hcomm hnorm)⟩ :
        (create (hsOp J K (J.toEquiv h))).domain) =
      ((‖pairExpState J K hsa hcomm hnorm‖ : ℂ)⁻¹) •
        ⟨pairExpState J K hsa hcomm hnorm,
          numFormDomain_le_createDomain _ (pairExpState_mem_numFormDomain J K hsa hcomm hnorm)⟩ :=
    Subtype.ext rfl
  rw [h1, h2, LinearPMap.map_smul, LinearPMap.map_smul, annihilate_pairExpState]

/-- Coordinate-free Hilbert–Schmidt creation operator `pairLeftCreate J K ψ ∈ ℌ ⊗̂ 𝓕_s(ℌ)`
characterized by `contractLeft h (pairLeftCreate J K ψ) = a*(hsOp J K (J h)) ψ` and
`‖pairLeftCreate J K ψ‖² = ‖((hsOp J K)* ⊗ 1) (𝔟 ψ)‖² + ‖K‖² ‖ψ‖²`. -/
private def pairLeftCreateAlg {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (ψ : numFormDomain ℌ) : (ℌ ⊗[ℂ] ℌ) →ₗ[ℂ] HilbertTensor ℌ (FockSpace ℌ) :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun b => tmulHilbert b (create a ⟨ψ.1, numFormDomain_le_createDomain a ψ.2⟩)
          map_add' := fun b₁ b₂ => tmulHilbert_add_left b₁ b₂ _
          map_smul' := fun c b => tmulHilbert_smul_left c b _ }
      map_add' := fun a₁ a₂ => by
        ext b; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [create_add_arg, tmulHilbert_add_right]
      map_smul' := fun c a => by
        ext b; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        rw [create_smul_arg, tmulHilbert_smul_right] }

private lemma rTensor_hsOp_adjoint_tmulHilbert {ℌ : Type u} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ] (J : Conjugation ℌ) (a b : ℌ)
    (Z : HilbertTensor ℌ (FockSpace ℌ)) :
    HilbertTensor.rTensor (FockSpace ℌ) (hsOp J (tmulHilbert a b)).adjoint Z =
      tmulHilbert (J.toEquiv b) (contractLeft a Z) := by
  induction Z using Completion.induction_on with
  | hp =>
    exact isClosed_eq (HilbertTensor.rTensor (FockSpace ℌ) _).continuous
      (((Completion.toComplL (S := ℂ)).comp
        (TensorProduct.mkL ℂ ℌ (FockSpace ℌ) (J.toEquiv b))).continuous.comp
        (contractLeft a).continuous)
  | ih w =>
    induction w using TensorProduct.inductionOn with
    | tmul x φ =>
      change HilbertTensor.rTensor (FockSpace ℌ) (hsOp J (tmulHilbert a b)).adjoint
          (tmulHilbert x φ) =
        tmulHilbert (J.toEquiv b) (contractLeft a (tmulHilbert x φ))
      rw [HilbertTensor.rTensor_tmulHilbert, contractLeft_tmulHilbert, hsOp_adjoint,
        conjTensor_tmulHilbert, swapTensor_tmulHilbert, hsOp_tmulHilbert, J.apply_apply,
        tmulHilbert_smul_left, tmulHilbert_smul_right]
    | add u v hu hv =>
      rw [Completion.coe_add, map_add, map_add, tmulHilbert_add_right, hu, hv]

private lemma inner_pairLeftCreateAlg {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (J : Conjugation ℌ) (ψ : numFormDomain ℌ) (w₁ w₂ : ℌ ⊗[ℂ] ℌ) :
    ⟪pairLeftCreateAlg ψ w₁, pairLeftCreateAlg ψ w₂⟫_ℂ =
      ⟪HilbertTensor.rTensor (FockSpace ℌ) (hsOp J (w₂ : HilbertTensor ℌ ℌ)).adjoint
          (totalAnnihilate ψ),
        HilbertTensor.rTensor (FockSpace ℌ) (hsOp J (w₁ : HilbertTensor ℌ ℌ)).adjoint
          (totalAnnihilate ψ)⟫_ℂ +
      ⟪(w₁ : HilbertTensor ℌ ℌ), (w₂ : HilbertTensor ℌ ℌ)⟫_ℂ * ((‖ψ.1‖ ^ 2 : ℝ) : ℂ) := by
  induction w₁ using TensorProduct.inductionOn with
  | tmul a₁ b₁ =>
    induction w₂ using TensorProduct.inductionOn with
    | tmul a₂ b₂ =>
      change ⟪tmulHilbert b₁ (create a₁ ⟨ψ.1, numFormDomain_le_createDomain a₁ ψ.2⟩),
          tmulHilbert b₂ (create a₂ ⟨ψ.1, numFormDomain_le_createDomain a₂ ψ.2⟩)⟫_ℂ =
        ⟪HilbertTensor.rTensor (FockSpace ℌ) (hsOp J (tmulHilbert a₂ b₂)).adjoint (totalAnnihilate ψ),
          HilbertTensor.rTensor (FockSpace ℌ) (hsOp J (tmulHilbert a₁ b₁)).adjoint (totalAnnihilate ψ)⟫_ℂ +
        ⟪tmulHilbert a₁ b₁, tmulHilbert a₂ b₂⟫_ℂ * ((‖ψ.1‖ ^ 2 : ℝ) : ℂ)
      rw [rTensor_hsOp_adjoint_tmulHilbert, rTensor_hsOp_adjoint_tmulHilbert,
        contractLeft_totalAnnihilate, contractLeft_totalAnnihilate,
        inner_tmulHilbert, inner_tmulHilbert, inner_tmulHilbert, J.inner_map_map,
        inner_create_create a₁ a₂ ψ]
      ring
    | add u v hu hv =>
      have hhs : hsOp J ((u + v : ℌ ⊗[ℂ] ℌ) : HilbertTensor ℌ ℌ) =
          hsOp J (u : HilbertTensor ℌ ℌ) + hsOp J (v : HilbertTensor ℌ ℌ) := by
        rw [Completion.coe_add]
        exact map_add (hsOpCLM J) _ _
      have hr : HilbertTensor.rTensor (FockSpace ℌ)
            (hsOp J ((u + v : ℌ ⊗[ℂ] ℌ) : HilbertTensor ℌ ℌ)).adjoint =
          HilbertTensor.rTensor (FockSpace ℌ) (hsOp J (u : HilbertTensor ℌ ℌ)).adjoint +
          HilbertTensor.rTensor (FockSpace ℌ) (hsOp J (v : HilbertTensor ℌ ℌ)).adjoint := by
        rw [hhs, map_add]
        ext z
        induction z using Completion.induction_on with
        | hp =>
          exact isClosed_eq (HilbertTensor.rTensor (FockSpace ℌ) _).continuous
            ((HilbertTensor.rTensor (FockSpace ℌ) _ +
              HilbertTensor.rTensor (FockSpace ℌ) _).continuous)
        | ih t =>
          induction t using TensorProduct.inductionOn with
          | tmul x φ =>
            change HilbertTensor.rTensor (FockSpace ℌ) _ (tmulHilbert x φ) =
              HilbertTensor.rTensor (FockSpace ℌ) _ (tmulHilbert x φ) +
                HilbertTensor.rTensor (FockSpace ℌ) _ (tmulHilbert x φ)
            simp only [HilbertTensor.rTensor_tmulHilbert, add_apply, tmulHilbert_add_left]
          | add x y hx hy =>
            rw [Completion.coe_add, map_add, map_add, hx, hy]
      rw [map_add, inner_add_right, hu, hv, hr, add_apply, inner_add_left, Completion.coe_add,
        inner_add_right]
      ring
  | add u v hu hv =>
    have hhs : hsOp J ((u + v : ℌ ⊗[ℂ] ℌ) : HilbertTensor ℌ ℌ) =
        hsOp J (u : HilbertTensor ℌ ℌ) + hsOp J (v : HilbertTensor ℌ ℌ) := by
      rw [Completion.coe_add]
      exact map_add (hsOpCLM J) _ _
    have hr : HilbertTensor.rTensor (FockSpace ℌ)
          (hsOp J ((u + v : ℌ ⊗[ℂ] ℌ) : HilbertTensor ℌ ℌ)).adjoint =
        HilbertTensor.rTensor (FockSpace ℌ) (hsOp J (u : HilbertTensor ℌ ℌ)).adjoint +
        HilbertTensor.rTensor (FockSpace ℌ) (hsOp J (v : HilbertTensor ℌ ℌ)).adjoint := by
      rw [hhs, map_add]
      ext z
      induction z using Completion.induction_on with
      | hp =>
        exact isClosed_eq (HilbertTensor.rTensor (FockSpace ℌ) _).continuous
          ((HilbertTensor.rTensor (FockSpace ℌ) _ +
            HilbertTensor.rTensor (FockSpace ℌ) _).continuous)
      | ih t =>
        induction t using TensorProduct.inductionOn with
        | tmul x φ =>
          change HilbertTensor.rTensor (FockSpace ℌ) _ (tmulHilbert x φ) =
            HilbertTensor.rTensor (FockSpace ℌ) _ (tmulHilbert x φ) +
              HilbertTensor.rTensor (FockSpace ℌ) _ (tmulHilbert x φ)
          simp only [HilbertTensor.rTensor_tmulHilbert, add_apply, tmulHilbert_add_left]
        | add x y hx hy =>
          rw [Completion.coe_add, map_add, map_add, hx, hy]
    rw [map_add, inner_add_left, hu, hv, hr, add_apply, inner_add_right, Completion.coe_add,
      inner_add_left]
    ring

def pairLeftCreateCLM {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (J : Conjugation ℌ) (ψ : numFormDomain ℌ) :
    HilbertTensor ℌ ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ) :=
  HilbertTensor.liftCLM
    (LinearMap.mkContinuous (pairLeftCreateAlg ψ) (‖totalAnnihilate ψ‖ + ‖ψ.1‖) fun w => by
      have hsq : ‖pairLeftCreateAlg ψ w‖ ^ 2 =
          ‖HilbertTensor.rTensor (FockSpace ℌ) (hsOp J (w : HilbertTensor ℌ ℌ)).adjoint
            (totalAnnihilate ψ)‖ ^ 2 +
          ‖(w : HilbertTensor ℌ ℌ)‖ ^ 2 * ‖ψ.1‖ ^ 2 := by
        have h := inner_pairLeftCreateAlg J ψ w w
        simp only [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), RCLike.ofReal_eq_complex_ofReal,
          ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_add] at h
        exact Complex.ofReal_injective h
      have hr_le : ‖HilbertTensor.rTensor (FockSpace ℌ) (hsOp J (w : HilbertTensor ℌ ℌ)).adjoint
            (totalAnnihilate ψ)‖ ≤ ‖(w : HilbertTensor ℌ ℌ)‖ * ‖totalAnnihilate ψ‖ := by
        have h1 := ContinuousLinearMap.le_opNorm
          (HilbertTensor.rTensor (FockSpace ℌ) (hsOp J (w : HilbertTensor ℌ ℌ)).adjoint)
          (totalAnnihilate ψ)
        have h2 : ‖HilbertTensor.rTensor (FockSpace ℌ) (hsOp J (w : HilbertTensor ℌ ℌ)).adjoint‖ ≤
            ‖(hsOp J (w : HilbertTensor ℌ ℌ)).adjoint‖ := by
          dsimp only [HilbertTensor.rTensor]
          calc ‖HilbertTensor.mapCLM (hsOp J (w : HilbertTensor ℌ ℌ)).adjoint
                (ContinuousLinearMap.id ℂ (FockSpace ℌ))‖
              ≤ ‖(hsOp J (w : HilbertTensor ℌ ℌ)).adjoint‖ *
                  ‖ContinuousLinearMap.id ℂ (FockSpace ℌ)‖ := HilbertTensor.norm_mapCLM_le _ _
            _ ≤ ‖(hsOp J (w : HilbertTensor ℌ ℌ)).adjoint‖ * 1 :=
                mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)
            _ = ‖(hsOp J (w : HilbertTensor ℌ ℌ)).adjoint‖ := mul_one _
        have h3 : ‖(hsOp J (w : HilbertTensor ℌ ℌ)).adjoint‖ ≤ ‖(w : HilbertTensor ℌ ℌ)‖ := by
          rw [LinearIsometryEquiv.norm_map]; exact norm_hsOp_le J _
        exact h1.trans (mul_le_mul_of_nonneg_right (h2.trans h3) (norm_nonneg _))
      have hnorm_w : ‖(w : HilbertTensor ℌ ℌ)‖ = ‖w‖ := Completion.norm_coe w
      rw [hnorm_w] at hr_le hsq
      have hle_sq : ‖pairLeftCreateAlg ψ w‖ ^ 2 ≤ ((‖totalAnnihilate ψ‖ + ‖ψ.1‖) * ‖w‖) ^ 2 := by
        rw [hsq]
        have hhr2 : ‖HilbertTensor.rTensor (FockSpace ℌ) (hsOp J (w : HilbertTensor ℌ ℌ)).adjoint
              (totalAnnihilate ψ)‖ ^ 2 ≤ (‖w‖ * ‖totalAnnihilate ψ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hr_le 2
        nlinarith [mul_nonneg (norm_nonneg (totalAnnihilate ψ)) (norm_nonneg ψ.1), sq_nonneg ‖w‖]
      nlinarith [norm_nonneg (pairLeftCreateAlg ψ w),
        mul_nonneg (add_nonneg (norm_nonneg (totalAnnihilate ψ)) (norm_nonneg ψ.1)) (norm_nonneg w)])

def pairLeftCreate {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (J : Conjugation ℌ) (K : HilbertTensor ℌ ℌ) (ψ : numFormDomain ℌ) :
    HilbertTensor ℌ (FockSpace ℌ) :=
  pairLeftCreateCLM J ψ K

lemma pairLeftCreateCLM_tmulHilbert {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (J : Conjugation ℌ) (ψ : numFormDomain ℌ) (a b : ℌ) :
    pairLeftCreateCLM J ψ (tmulHilbert a b) =
      tmulHilbert b (create a ⟨ψ.1, numFormDomain_le_createDomain a ψ.2⟩) := by
  dsimp only [pairLeftCreateCLM]
  rw [HilbertTensor.liftCLM_tmulHilbert]
  rfl

lemma annihilate_arg_eq {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    {f₁ f₂ : ℌ} (hf : f₁ = f₂) (ψ : numFormDomain ℌ) :
    annihilate f₁ ⟨ψ.1, numFormDomain_le_createDomain f₁ ψ.2⟩ =
      annihilate f₂ ⟨ψ.1, numFormDomain_le_createDomain f₂ ψ.2⟩ := by
  subst hf; rfl

lemma create_arg_eq {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    {f₁ f₂ : ℌ} (hf : f₁ = f₂) (ψ : numFormDomain ℌ) :
    create f₁ ⟨ψ.1, numFormDomain_le_createDomain f₁ ψ.2⟩ =
      create f₂ ⟨ψ.1, numFormDomain_le_createDomain f₂ ψ.2⟩ := by
  subst hf; rfl

lemma norm_pairLeftCreateCLM_sq {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (J : Conjugation ℌ) (ψ : numFormDomain ℌ) (K : HilbertTensor ℌ ℌ) :
    ‖pairLeftCreateCLM J ψ K‖ ^ 2 =
      ‖HilbertTensor.rTensor (FockSpace ℌ) (hsOp J K).adjoint (totalAnnihilate ψ)‖ ^ 2 +
        ‖K‖ ^ 2 * ‖ψ.1‖ ^ 2 := by
  induction K using Completion.induction_on with
  | hp =>
    have hc1 : Continuous (fun K : HilbertTensor ℌ ℌ => ‖pairLeftCreateCLM J ψ K‖ ^ 2) :=
      (pairLeftCreateCLM J ψ).continuous.norm.pow 2
    have hc_adj : Continuous (fun K : HilbertTensor ℌ ℌ => (hsOp J K).adjoint) :=
      (ContinuousLinearMap.adjoint (E := ℌ) (F := ℌ)).continuous.comp (hsOpCLM J).continuous
    have hc_r : Continuous (fun K : HilbertTensor ℌ ℌ =>
        HilbertTensor.rTensor (FockSpace ℌ) (hsOp J K).adjoint (totalAnnihilate ψ)) := by
      have hlin : Continuous (fun A : ℌ →L[ℂ] ℌ =>
          HilbertTensor.rTensor (FockSpace ℌ) A (totalAnnihilate ψ)) := by
        refine Metric.continuous_iff.mpr fun A ε hε => ?_
        set M : ℝ := ‖totalAnnihilate ψ‖ + 1
        refine ⟨ε / M, div_pos hε (by positivity), fun B hB => ?_⟩
        rw [dist_eq_norm] at hB ⊢
        have hsub : HilbertTensor.rTensor (FockSpace ℌ) B (totalAnnihilate ψ) -
              HilbertTensor.rTensor (FockSpace ℌ) A (totalAnnihilate ψ) =
            HilbertTensor.rTensor (FockSpace ℌ) (B - A) (totalAnnihilate ψ) := by
          have heq : HilbertTensor.rTensor (FockSpace ℌ) B - HilbertTensor.rTensor (FockSpace ℌ) A =
              HilbertTensor.rTensor (FockSpace ℌ) (B - A) := by
            ext z
            induction z using Completion.induction_on with
            | hp =>
              exact isClosed_eq (HilbertTensor.rTensor (FockSpace ℌ) B -
                HilbertTensor.rTensor (FockSpace ℌ) A).continuous
                (HilbertTensor.rTensor (FockSpace ℌ) (B - A)).continuous
            | ih w =>
              induction w using TensorProduct.inductionOn with
              | tmul x φ =>
                change HilbertTensor.rTensor (FockSpace ℌ) B (tmulHilbert x φ) -
                    HilbertTensor.rTensor (FockSpace ℌ) A (tmulHilbert x φ) =
                  HilbertTensor.rTensor (FockSpace ℌ) (B - A) (tmulHilbert x φ)
                rw [HilbertTensor.rTensor_tmulHilbert, HilbertTensor.rTensor_tmulHilbert,
                  HilbertTensor.rTensor_tmulHilbert, sub_apply]
                have hneg : B x - A x = B x + (-1 : ℂ) • A x := by rw [neg_one_smul, sub_eq_add_neg]
                rw [hneg, tmulHilbert_add_left, tmulHilbert_smul_left, neg_one_smul, sub_eq_add_neg]
              | add u v hu hv =>
                rw [Completion.coe_add, map_add, map_add, hu, hv]
          exact congrArg (fun T => T (totalAnnihilate ψ)) heq
        rw [hsub]
        have hn : ‖HilbertTensor.rTensor (FockSpace ℌ) (B - A)‖ ≤ ‖B - A‖ := by
          dsimp only [HilbertTensor.rTensor]
          calc ‖HilbertTensor.mapCLM (B - A) (ContinuousLinearMap.id ℂ (FockSpace ℌ))‖
              ≤ ‖B - A‖ * ‖ContinuousLinearMap.id ℂ (FockSpace ℌ)‖ := HilbertTensor.norm_mapCLM_le _ _
            _ ≤ ‖B - A‖ * 1 := mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)
            _ = ‖B - A‖ := mul_one _
        calc ‖HilbertTensor.rTensor (FockSpace ℌ) (B - A) (totalAnnihilate ψ)‖
            ≤ ‖B - A‖ * ‖totalAnnihilate ψ‖ :=
              (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
          _ ≤ (ε / M) * ‖totalAnnihilate ψ‖ := mul_le_mul_of_nonneg_right hB.le (norm_nonneg _)
          _ < (ε / M) * M := mul_lt_mul_of_pos_left (by dsimp only [M]; linarith) (div_pos hε (by positivity))
          _ = ε := div_mul_cancel₀ ε (by positivity)
      exact hlin.comp hc_adj
    exact isClosed_eq hc1 ((hc_r.norm.pow 2).add ((continuous_norm.pow 2).mul continuous_const))
  | ih w =>
    have happly : pairLeftCreateCLM J ψ (w : HilbertTensor ℌ ℌ) = pairLeftCreateAlg ψ w :=
      ContinuousLinearMap.fromCompletion_apply_coe _ w
    rw [happly]
    have h := inner_pairLeftCreateAlg J ψ w w
    simp only [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_add] at h
    exact Complex.ofReal_injective h

lemma contractLeft_pairLeftCreateCLM {ℌ : Type u} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ] (J : Conjugation ℌ) (ψ : numFormDomain ℌ)
    (K : HilbertTensor ℌ ℌ) (h : ℌ) :
    contractLeft h (pairLeftCreateCLM J ψ K) =
      create (hsOp J K (J.toEquiv h)) ⟨ψ.1, numFormDomain_le_createDomain _ ψ.2⟩ := by
  induction K using Completion.induction_on with
  | hp =>
    have hc1 : Continuous (fun K : HilbertTensor ℌ ℌ => contractLeft h (pairLeftCreateCLM J ψ K)) :=
      (contractLeft h).continuous.comp (pairLeftCreateCLM J ψ).continuous
    have hc2 : Continuous (fun K : HilbertTensor ℌ ℌ =>
        create (hsOp J K (J.toEquiv h)) ⟨ψ.1, numFormDomain_le_createDomain _ ψ.2⟩) := by
      have hlin : Continuous (fun f : ℌ => create f ⟨ψ.1, numFormDomain_le_createDomain f ψ.2⟩) := by
        refine Metric.continuous_iff.mpr fun f ε hε => ?_
        set M : ℝ := ‖totalAnnihilate ψ‖ + ‖ψ.1‖ + 1
        refine ⟨ε / M, div_pos hε (by positivity), fun g hg => ?_⟩
        rw [dist_eq_norm] at hg ⊢
        have hsub : create g ⟨ψ.1, numFormDomain_le_createDomain g ψ.2⟩ -
              create f ⟨ψ.1, numFormDomain_le_createDomain f ψ.2⟩ =
            create (g - f) ⟨ψ.1, numFormDomain_le_createDomain (g - f) ψ.2⟩ := by
          rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℂ f, create_add_arg, create_smul_arg,
            neg_one_smul]
        rw [hsub]
        have hle := norm_create_le_totalAnnihilate (g - f) ψ
        calc ‖create (g - f) ⟨ψ.1, numFormDomain_le_createDomain (g - f) ψ.2⟩‖
            ≤ ‖g - f‖ * (‖totalAnnihilate ψ‖ + ‖ψ.1‖) := by
              have h1 : ‖totalAnnihilate ψ‖ * ‖g - f‖ + ‖g - f‖ * ‖ψ.1‖ =
                  ‖g - f‖ * (‖totalAnnihilate ψ‖ + ‖ψ.1‖) := by ring
              linarith [hle]
          _ ≤ (ε / M) * (‖totalAnnihilate ψ‖ + ‖ψ.1‖) :=
              mul_le_mul_of_nonneg_right hg.le (by positivity)
          _ < (ε / M) * M :=
              mul_lt_mul_of_pos_left (by dsimp only [M]; linarith) (div_pos hε (by positivity))
          _ = ε := div_mul_cancel₀ ε (by positivity)
      exact hlin.comp ((ContinuousLinearMap.apply ℂ ℌ (J.toEquiv h)).continuous.comp (hsOpCLM J).continuous)
    exact isClosed_eq hc1 hc2
  | ih w =>
    induction w using TensorProduct.inductionOn with
    | tmul a b =>
      have happly : pairLeftCreateCLM J ψ (tmulHilbert a b) =
          tmulHilbert b (create a ⟨ψ.1, mem_creDom a ψ.2⟩) :=
        HilbertTensor.liftCLM_tmulHilbert _ a b
      have harg : hsOp J (tmulHilbert a b) (J.toEquiv h) = ⟪h, b⟫_ℂ • a := by
        rw [hsOp_tmulHilbert, J.inner_map_map]
      change contractLeft h (pairLeftCreateCLM J ψ (tmulHilbert a b)) =
        create (hsOp J (tmulHilbert a b) (J.toEquiv h)) ⟨ψ.1, numFormDomain_le_createDomain _ ψ.2⟩
      rw [happly, contractLeft_tmulHilbert, create_arg_eq harg ψ, create_smul_arg]
    | add u v hu hv =>
      have harg : hsOp J (((u : HilbertTensor ℌ ℌ) + (v : HilbertTensor ℌ ℌ))) (J.toEquiv h) =
          hsOp J (u : HilbertTensor ℌ ℌ) (J.toEquiv h) +
          hsOp J (v : HilbertTensor ℌ ℌ) (J.toEquiv h) := by
        have hhs : hsOp J ((u : HilbertTensor ℌ ℌ) + (v : HilbertTensor ℌ ℌ)) =
            hsOp J (u : HilbertTensor ℌ ℌ) + hsOp J (v : HilbertTensor ℌ ℌ) :=
          map_add (hsOpCLM J) _ _
        rw [hhs, add_apply]
      rw [Completion.coe_add, map_add, map_add, hu, hv, create_arg_eq harg ψ, create_add_arg]

lemma inner_tmulHilbert_eq_inner_contractLeft {ℌ : Type u} {E : Type v}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (g : ℌ) (φ : E) (Z : HilbertTensor ℌ E) :
    ⟪tmulHilbert g φ, Z⟫_ℂ = ⟪φ, contractLeft g Z⟫_ℂ := by
  induction Z using Completion.induction_on with
  | hp =>
    exact isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner (contractLeft g).continuous)
  | ih w =>
    induction w using TensorProduct.inductionOn with
    | tmul x ψ =>
      change ⟪tmulHilbert g φ, tmulHilbert x ψ⟫_ℂ = ⟪φ, contractLeft g (tmulHilbert x ψ)⟫_ℂ
      rw [inner_tmulHilbert, contractLeft_tmulHilbert, inner_smul_right]
    | add a b ha hb =>
      rw [Completion.coe_add, inner_add_right, map_add, inner_add_right, ha, hb]

lemma eq_of_contractLeft_eq {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] {Z₁ Z₂ : HilbertTensor ℌ (FockSpace ℌ)}
    (h : ∀ g : ℌ, contractLeft g Z₁ = contractLeft g Z₂) : Z₁ = Z₂ := by
  have h0 : ⟪Z₁ - Z₂, Z₁ - Z₂⟫_ℂ = 0 := by
    have hclm : innerSL ℂ (Z₁ - Z₂) = 0 := by
      ext w
      induction w using Completion.induction_on with
      | hp => exact isClosed_eq (innerSL ℂ (Z₁ - Z₂)).continuous continuous_const
      | ih t =>
        induction t using TensorProduct.inductionOn with
        | tmul g φ =>
          change ⟪Z₁ - Z₂, tmulHilbert g φ⟫_ℂ = 0
          rw [← inner_conj_symm, inner_tmulHilbert_eq_inner_contractLeft, map_sub, h g, sub_self,
            inner_zero_right, map_zero]
        | add a b ha hb =>
          rw [Completion.coe_add, map_add, ha, hb]
          simp only [zero_apply, add_zero]
    exact congrArg (fun k => k (Z₁ - Z₂)) hclm
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

private lemma contractLeft_mapCLM {ℌ : Type u} {E F : Type v}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (A : ℌ →L[ℂ] ℌ) (B : E →L[ℂ] F) (g : ℌ) (Z : HilbertTensor ℌ E) :
    contractLeft g (HilbertTensor.mapCLM A.adjoint B Z) = B (contractLeft (A g) Z) := by
  induction Z using Completion.induction_on with
  | hp =>
    exact isClosed_eq ((contractLeft g).continuous.comp (HilbertTensor.mapCLM A.adjoint B).continuous)
      (B.continuous.comp (contractLeft (A g)).continuous)
  | ih w =>
    induction w using TensorProduct.inductionOn with
    | tmul x ψ =>
      change contractLeft g (HilbertTensor.mapCLM A.adjoint B (tmulHilbert x ψ)) =
        B (contractLeft (A g) (tmulHilbert x ψ))
      rw [HilbertTensor.mapCLM_tmulHilbert, contractLeft_tmulHilbert, contractLeft_tmulHilbert,
        ContinuousLinearMap.adjoint_inner_right, map_smul]
    | add u v hu hv =>
      rw [Completion.coe_add, map_add, map_add, map_add, map_add, hu, hv]

private lemma contractLeft_lTensor {ℌ : Type u} {E F : Type v}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (B : E →L[ℂ] F) (g : ℌ) (Z : HilbertTensor ℌ E) :
    contractLeft g (HilbertTensor.lTensor ℌ B Z) = B (contractLeft g Z) := by
  induction Z using Completion.induction_on with
  | hp =>
    exact isClosed_eq ((contractLeft g).continuous.comp (HilbertTensor.lTensor ℌ B).continuous)
      (B.continuous.comp (contractLeft g).continuous)
  | ih w =>
    induction w using TensorProduct.inductionOn with
    | tmul x ψ =>
      change contractLeft g (HilbertTensor.lTensor ℌ B (tmulHilbert x ψ)) =
        B (contractLeft g (tmulHilbert x ψ))
      rw [HilbertTensor.lTensor_tmulHilbert, contractLeft_tmulHilbert, contractLeft_tmulHilbert,
        map_smul]
    | add u v hu hv =>
      rw [Completion.coe_add, map_add, map_add, map_add, map_add, hu, hv]

/-- Exact action of `a(g)` on `𝒰* (coherentState f)`. -/
private lemma bogoliubovUnitary_symm_coherentState_annihilate {ℌ : Type u} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ] {J : Conjugation ℌ} (B : BogoliubovData J) (f : ℌ) :
    ∃ hmem : (bogoliubovUnitary B).symm (coherentState f) ∈ numFormDomain ℌ,
      ∀ g : ℌ,
        annihilate g ⟨(bogoliubovUnitary B).symm (coherentState f),
            numFormDomain_le_createDomain g hmem⟩ =
          (bogoliubovUnitary B).symm
            (annihilate (B.U₁ g) ⟨coherentState f,
                numFormDomain_le_createDomain _ (weylOp_mem_numFormDomain f (vacuum_mem_numFormDomain ℌ))⟩ +
              create (B.V₁ (J.toEquiv g)) ⟨coherentState f,
                numFormDomain_le_createDomain _ (weylOp_mem_numFormDomain f (vacuum_mem_numFormDomain ℌ))⟩) := by
  have hvac_num : B.vacState ∈ numFormDomain ℌ :=
    normPairExpState_mem_numFormDomain J B.K₀ B.isSelfAdjoint_hsOp_K₀ B.commutes_hsOp_K₀
      B.norm_hsOp_K₀_lt_one
  have hmem : (bogoliubovUnitary B).symm (coherentState f) ∈ numFormDomain ℌ := by
    rw [bogoliubovUnitary_symm_coherentState]
    exact weylOp_mem_numFormDomain (B.sympInv f) hvac_num
  refine ⟨hmem, fun g => ?_⟩
  -- Key relation for all `u, f'`:
  -- `(a(U₁* u) - a*(V₁* J u)) (𝒰* (W(f') Ω)) = 𝒰* (a(u) (W(f') Ω))`.
  have hkey_coh : ∀ (u f' : ℌ),
      annihilate (B.U₁.adjoint u) ⟨(bogoliubovUnitary B).symm (coherentState f'),
          numFormDomain_le_createDomain _ (by
            rw [bogoliubovUnitary_symm_coherentState]
            exact weylOp_mem_numFormDomain _ hvac_num)⟩ -
        create (B.V₁.adjoint (J.toEquiv u)) ⟨(bogoliubovUnitary B).symm (coherentState f'),
          numFormDomain_le_createDomain _ (by
            rw [bogoliubovUnitary_symm_coherentState]
            exact weylOp_mem_numFormDomain _ hvac_num)⟩ =
        (bogoliubovUnitary B).symm (annihilate u ⟨coherentState f',
          numFormDomain_le_createDomain _ (weylOp_mem_numFormDomain f' (vacuum_mem_numFormDomain ℌ))⟩) :=
    fun u f' => by
      have hann_coh : annihilate u ⟨coherentState f',
          numFormDomain_le_createDomain _ (weylOp_mem_numFormDomain f' (vacuum_mem_numFormDomain ℌ))⟩ =
          ⟪u, f'⟫_ℂ • coherentState f' := by
        have h1 : (⟨coherentState f',
            numFormDomain_le_createDomain _ (weylOp_mem_numFormDomain f' (vacuum_mem_numFormDomain ℌ))⟩ :
              (annihilate u).domain) =
            Complex.exp (-((‖f'‖ : ℂ) ^ 2 / 2)) • ⟨expVec f', expVec_mem_createDomain u f'⟩ :=
          Subtype.ext (coherentState_eq f')
        rw [h1, LinearPMap.map_smul, annihilate_expVec, smul_comm, ← coherentState_eq f']
      rw [hann_coh, map_smul]
      have hmem' : (bogoliubovUnitary B).symm (coherentState f') ∈ numFormDomain ℌ := by
        rw [bogoliubovUnitary_symm_coherentState]; exact weylOp_mem_numFormDomain _ hvac_num
      have h1 : annihilate (B.U₁.adjoint u) ⟨(bogoliubovUnitary B).symm (coherentState f'),
            numFormDomain_le_createDomain (B.U₁.adjoint u) hmem'⟩ =
          weylOp (B.sympInv f')
            (annihilate (B.U₁.adjoint u) ⟨B.vacState, numFormDomain_le_createDomain _ hvac_num⟩ +
              ⟪B.U₁.adjoint u, B.sympInv f'⟫_ℂ • B.vacState) := by
        have ha : annihilate (B.U₁.adjoint u) ⟨(bogoliubovUnitary B).symm (coherentState f'),
              numFormDomain_le_createDomain (B.U₁.adjoint u) hmem'⟩ =
            annihilate (B.U₁.adjoint u) ⟨weylOp (B.sympInv f') B.vacState,
              weylOp_mem_createDomain (B.sympInv f') (B.U₁.adjoint u)
                (numFormDomain_le_createDomain _ hvac_num)⟩ :=
          congrArg (annihilate (B.U₁.adjoint u)) (Subtype.ext (bogoliubovUnitary_symm_coherentState B f'))
        exact ha.trans (annihilate_weylOp (B.sympInv f') (B.U₁.adjoint u)
          ⟨B.vacState, numFormDomain_le_createDomain _ hvac_num⟩)
      have h2 : create (B.V₁.adjoint (J.toEquiv u)) ⟨(bogoliubovUnitary B).symm (coherentState f'),
            numFormDomain_le_createDomain (B.V₁.adjoint (J.toEquiv u)) hmem'⟩ =
          weylOp (B.sympInv f')
            (create (B.V₁.adjoint (J.toEquiv u)) ⟨B.vacState, numFormDomain_le_createDomain _ hvac_num⟩ +
              ⟪B.sympInv f', B.V₁.adjoint (J.toEquiv u)⟫_ℂ • B.vacState) := by
        have hc : create (B.V₁.adjoint (J.toEquiv u)) ⟨(bogoliubovUnitary B).symm (coherentState f'),
              numFormDomain_le_createDomain (B.V₁.adjoint (J.toEquiv u)) hmem'⟩ =
            create (B.V₁.adjoint (J.toEquiv u)) ⟨weylOp (B.sympInv f') B.vacState,
              weylOp_mem_createDomain (B.sympInv f') (B.V₁.adjoint (J.toEquiv u))
                (numFormDomain_le_createDomain _ hvac_num)⟩ :=
          congrArg (create (B.V₁.adjoint (J.toEquiv u))) (Subtype.ext (bogoliubovUnitary_symm_coherentState B f'))
        exact hc.trans (create_weylOp (B.sympInv f') (B.V₁.adjoint (J.toEquiv u))
          ⟨B.vacState, numFormDomain_le_createDomain _ hvac_num⟩)
      rw [h1, h2, ← map_sub]
      have hann_vac : annihilate (B.U₁.adjoint u) ⟨B.vacState, numFormDomain_le_createDomain _ hvac_num⟩ =
          create (B.V₁.adjoint (J.toEquiv u)) ⟨B.vacState, numFormDomain_le_createDomain _ hvac_num⟩ := by
        have ha := annihilate_normPairExpState J B.K₀ B.isSelfAdjoint_hsOp_K₀ B.commutes_hsOp_K₀
          B.norm_hsOp_K₀_lt_one (B.U₁.adjoint u)
        have harg : hsOp J B.K₀ (J.toEquiv (B.U₁.adjoint u)) = B.V₁.adjoint (J.toEquiv u) := by
          rw [B.hsOp_K₀_eq_adj, mul_apply_eq_comp, J.commutes_adjoint B.comm_U₁ u]
          have hc : B.U₁Inv.adjoint (B.U₁.adjoint (J.toEquiv u)) = J.toEquiv u :=
            congrArg (fun T : ℌ →L[ℂ] ℌ => T (J.toEquiv u)) B.U₁InvAdj_mul_U₁Adj
          rw [hc]
        exact ha.trans (create_arg_eq harg ⟨B.vacState, hvac_num⟩)
      rw [hann_vac]
      have hsc : ⟪B.U₁.adjoint u, B.sympInv f'⟫_ℂ - ⟪B.sympInv f', B.V₁.adjoint (J.toEquiv u)⟫_ℂ = ⟪u, f'⟫_ℂ := by
        rw [ContinuousLinearMap.adjoint_inner_left B.U₁,
          ContinuousLinearMap.adjoint_inner_right B.V₁]
        have hV : ⟪B.V₁ (B.sympInv f'), J.toEquiv u⟫_ℂ = ⟪u, J.toEquiv (B.V₁ (B.sympInv f'))⟫_ℂ := by
          calc ⟪B.V₁ (B.sympInv f'), J.toEquiv u⟫_ℂ
              = ⟪J.toEquiv (J.toEquiv (B.V₁ (B.sympInv f'))), J.toEquiv u⟫_ℂ := by rw [J.apply_apply]
            _ = ⟪u, J.toEquiv (B.V₁ (B.sympInv f'))⟫_ℂ := J.inner_map_map _ _
        rw [hV, ← inner_sub_right]
        change ⟪u, B.sympFwd (B.sympInv f')⟫_ℂ = ⟪u, f'⟫_ℂ
        rw [B.sympFwd_sympInv]
      have hsub_eq : (create (B.V₁.adjoint (J.toEquiv u)) ⟨B.vacState, numFormDomain_le_createDomain _ hvac_num⟩ +
            ⟪B.U₁.adjoint u, B.sympInv f'⟫_ℂ • B.vacState) -
          (create (B.V₁.adjoint (J.toEquiv u)) ⟨B.vacState, numFormDomain_le_createDomain _ hvac_num⟩ +
            ⟪B.sympInv f', B.V₁.adjoint (J.toEquiv u)⟫_ℂ • B.vacState) =
          (⟪B.U₁.adjoint u, B.sympInv f'⟫_ℂ - ⟪B.sympInv f', B.V₁.adjoint (J.toEquiv u)⟫_ℂ) • B.vacState := by
        rw [sub_smul]; abel
      rw [hsub_eq, hsc, map_smul, ← bogoliubovUnitary_symm_coherentState]
  -- Formal adjoint of `hkey_coh` gives:
  -- `(a*(U₁* v) - a(V₁* J v)) (𝒰* (W(f) Ω)) = 𝒰* (a*(v) (W(f) Ω))`!
  have hkey_create : ∀ v : ℌ,
      create (B.U₁.adjoint v) ⟨(bogoliubovUnitary B).symm (coherentState f),
          numFormDomain_le_createDomain _ hmem⟩ -
        annihilate (B.V₁.adjoint (J.toEquiv v)) ⟨(bogoliubovUnitary B).symm (coherentState f),
          numFormDomain_le_createDomain _ hmem⟩ =
        (bogoliubovUnitary B).symm (create v ⟨coherentState f,
          numFormDomain_le_createDomain _ (weylOp_mem_numFormDomain f (vacuum_mem_numFormDomain ℌ))⟩) :=
    fun v => by
      have hclm :
          (innerSL ℂ (create (B.U₁.adjoint v) ⟨(bogoliubovUnitary B).symm (coherentState f),
              numFormDomain_le_createDomain _ hmem⟩ -
            annihilate (B.V₁.adjoint (J.toEquiv v)) ⟨(bogoliubovUnitary B).symm (coherentState f),
              numFormDomain_le_createDomain _ hmem⟩)).comp
            (bogoliubovUnitary B).symm.toLinearIsometry.toContinuousLinearMap =
          (innerSL ℂ ((bogoliubovUnitary B).symm (create v ⟨coherentState f,
              numFormDomain_le_createDomain _ (weylOp_mem_numFormDomain f (vacuum_mem_numFormDomain ℌ))⟩))).comp
            (bogoliubovUnitary B).symm.toLinearIsometry.toContinuousLinearMap := by
        refine ext_expVec fun f' => ?_
        have hexp' : expVec f' = Complex.exp ((‖f'‖ : ℂ) ^ 2 / 2) • coherentState f' := by
          rw [coherentState_eq, smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]
        rw [hexp']
        simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
          LinearIsometryEquiv.coe_toLinearIsometry, map_smul, innerSL_apply_apply]
        congr 1
        have hmem' : (bogoliubovUnitary B).symm (coherentState f') ∈ numFormDomain ℌ := by
          rw [bogoliubovUnitary_symm_coherentState]; exact weylOp_mem_numFormDomain _ hvac_num
        have hcf : coherentState f ∈ numFormDomain ℌ :=
          weylOp_mem_numFormDomain f (vacuum_mem_numFormDomain ℌ)
        have hcf' : coherentState f' ∈ numFormDomain ℌ :=
          weylOp_mem_numFormDomain f' (vacuum_mem_numFormDomain ℌ)
        rw [inner_sub_left,
          inner_create_num (B.U₁.adjoint v) ⟨(bogoliubovUnitary B).symm (coherentState f), hmem⟩
            ⟨(bogoliubovUnitary B).symm (coherentState f'), hmem'⟩,
          ← inner_conj_symm (annihilate _ _),
          ← inner_create_num (B.V₁.adjoint (J.toEquiv v))
            ⟨(bogoliubovUnitary B).symm (coherentState f'), hmem'⟩
            ⟨(bogoliubovUnitary B).symm (coherentState f), hmem⟩,
          inner_conj_symm, ← inner_sub_right, hkey_coh v f',
          (bogoliubovUnitary B).symm.inner_map_map, (bogoliubovUnitary B).symm.inner_map_map,
          inner_create_num v ⟨coherentState f, hcf⟩ ⟨coherentState f', hcf'⟩]
      have hdiff := congrArg (fun k => k (bogoliubovUnitary B
          ((create (B.U₁.adjoint v) ⟨(bogoliubovUnitary B).symm (coherentState f),
              numFormDomain_le_createDomain _ hmem⟩ -
            annihilate (B.V₁.adjoint (J.toEquiv v)) ⟨(bogoliubovUnitary B).symm (coherentState f),
              numFormDomain_le_createDomain _ hmem⟩) -
          (bogoliubovUnitary B).symm (create v ⟨coherentState f,
              numFormDomain_le_createDomain _ (weylOp_mem_numFormDomain f (vacuum_mem_numFormDomain ℌ))⟩)))) hclm
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.symm_apply_apply,
        innerSL_apply_apply] at hdiff
      exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℂ)).mp (by rw [inner_sub_left, hdiff, sub_self]))
  -- Combine `hkey_coh (B.U₁ g) f` and `hkey_create (B.V₁ (J g))`!
  have hc1 := hkey_coh (B.U₁ g) f
  have hc2 := hkey_create (B.V₁ (J.toEquiv g))
  have hsum : (annihilate (B.U₁.adjoint (B.U₁ g)) ⟨(bogoliubovUnitary B).symm (coherentState f),
          numFormDomain_le_createDomain _ hmem⟩ -
        annihilate (B.V₁.adjoint (J.toEquiv (B.V₁ (J.toEquiv g))))
          ⟨(bogoliubovUnitary B).symm (coherentState f), numFormDomain_le_createDomain _ hmem⟩) +
      (create (B.U₁.adjoint (B.V₁ (J.toEquiv g))) ⟨(bogoliubovUnitary B).symm (coherentState f),
          numFormDomain_le_createDomain _ hmem⟩ -
        create (B.V₁.adjoint (J.toEquiv (B.U₁ g))) ⟨(bogoliubovUnitary B).symm (coherentState f),
          numFormDomain_le_createDomain _ hmem⟩) =
    (bogoliubovUnitary B).symm
      (annihilate (B.U₁ g) ⟨coherentState f,
          numFormDomain_le_createDomain _ (weylOp_mem_numFormDomain f (vacuum_mem_numFormDomain ℌ))⟩ +
        create (B.V₁ (J.toEquiv g)) ⟨coherentState f,
          numFormDomain_le_createDomain _ (weylOp_mem_numFormDomain f (vacuum_mem_numFormDomain ℌ))⟩) := by
    rw [map_add, ← hc1, ← hc2]; abel
  have hcancel_create : B.U₁.adjoint (B.V₁ (J.toEquiv g)) = B.V₁.adjoint (J.toEquiv (B.U₁ g)) := by
    rw [B.comm_U₁ g]
    exact congrArg (fun T : ℌ →L[ℂ] ℌ => T (J.toEquiv g)) B.adj_sym
  have hsub_ann : annihilate (B.U₁.adjoint (B.U₁ g)) ⟨(bogoliubovUnitary B).symm (coherentState f),
          numFormDomain_le_createDomain _ hmem⟩ -
        annihilate (B.V₁.adjoint (J.toEquiv (B.V₁ (J.toEquiv g))))
          ⟨(bogoliubovUnitary B).symm (coherentState f), numFormDomain_le_createDomain _ hmem⟩ =
      annihilate g ⟨(bogoliubovUnitary B).symm (coherentState f),
          numFormDomain_le_createDomain g hmem⟩ := by
    have harg : B.U₁.adjoint (B.U₁ g) - B.V₁.adjoint (J.toEquiv (B.V₁ (J.toEquiv g))) = g := by
      rw [B.comm_V₁ (J.toEquiv g), J.apply_apply]
      have h1 := congrArg (fun T : ℌ →L[ℂ] ℌ => T g) B.adj_mul_sub
      simpa [sub_apply, mul_apply_eq_comp, one_apply_eq_self] using h1
    have hsub_arg : annihilate (B.U₁.adjoint (B.U₁ g) - B.V₁.adjoint (J.toEquiv (B.V₁ (J.toEquiv g))))
          ⟨(bogoliubovUnitary B).symm (coherentState f), numFormDomain_le_createDomain _ hmem⟩ =
        annihilate (B.U₁.adjoint (B.U₁ g)) ⟨(bogoliubovUnitary B).symm (coherentState f),
            numFormDomain_le_createDomain _ hmem⟩ -
        annihilate (B.V₁.adjoint (J.toEquiv (B.V₁ (J.toEquiv g))))
          ⟨(bogoliubovUnitary B).symm (coherentState f), numFormDomain_le_createDomain _ hmem⟩ := by
      have hneg : B.U₁.adjoint (B.U₁ g) - B.V₁.adjoint (J.toEquiv (B.V₁ (J.toEquiv g))) =
          B.U₁.adjoint (B.U₁ g) + (-1 : ℂ) • B.V₁.adjoint (J.toEquiv (B.V₁ (J.toEquiv g))) := by
        rw [neg_one_smul, sub_eq_add_neg]
      rw [annihilate_arg_eq hneg ⟨(bogoliubovUnitary B).symm (coherentState f), hmem⟩,
        annihilate_add_arg, annihilate_smul_arg, map_neg, map_one, neg_one_smul, sub_eq_add_neg]
    rw [← hsub_arg]
    exact annihilate_arg_eq harg ⟨(bogoliubovUnitary B).symm (coherentState f), hmem⟩
  have hcancel_term : create (B.U₁.adjoint (B.V₁ (J.toEquiv g)))
        ⟨(bogoliubovUnitary B).symm (coherentState f), numFormDomain_le_createDomain _ hmem⟩ =
      create (B.V₁.adjoint (J.toEquiv (B.U₁ g)))
        ⟨(bogoliubovUnitary B).symm (coherentState f), numFormDomain_le_createDomain _ hmem⟩ :=
    create_arg_eq hcancel_create ⟨(bogoliubovUnitary B).symm (coherentState f), hmem⟩
  rw [hsub_ann, hcancel_term, sub_self, add_zero] at hsum
  exact hsum

/-- Exact action of `a(g)` and `totalAnnihilate` on `𝒰* φ` for `φ ∈ span {expVec f}`. -/
private lemma bogoliubovUnitary_symm_span_totalAnnihilate {ℌ : Type u} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ] {J : Conjugation ℌ} (B : BogoliubovData J)
    {φ : FockSpace ℌ} (hφ : φ ∈ Submodule.span ℂ (Set.range (expVec (ℌ := ℌ)))) :
    ∃ hmem : (bogoliubovUnitary B).symm φ ∈ numFormDomain ℌ,
      totalAnnihilate ⟨(bogoliubovUnitary B).symm φ, hmem⟩ =
        HilbertTensor.mapCLM B.U₁.adjoint
          ((bogoliubovUnitary B).symm.toLinearIsometry.toContinuousLinearMap)
          (totalAnnihilate ⟨φ, Submodule.span_le.mpr (by rintro _ ⟨f, rfl⟩; exact expVec_mem_numFormDomain f) hφ⟩) +
        HilbertTensor.lTensor ℌ
          ((bogoliubovUnitary B).symm.toLinearIsometry.toContinuousLinearMap)
          (pairLeftCreate J B.K_V ⟨φ, Submodule.span_le.mpr (by rintro _ ⟨f, rfl⟩; exact expVec_mem_numFormDomain f) hφ⟩) := by
  have hspan_num : ∀ ψ ∈ Submodule.span ℂ (Set.range (expVec (ℌ := ℌ))), ψ ∈ numFormDomain ℌ :=
    fun ψ hψ => Submodule.span_le.mpr (by rintro _ ⟨f, rfl⟩; exact expVec_mem_numFormDomain f) hψ
  have hcoh := bogoliubovUnitary_symm_coherentState_annihilate B
  -- Deduce `hmem` and the `totalAnnihilate` formula on all of `span {expVec f}` by `span_induction`.
  have hspan_ann : ∀ (ψ : FockSpace ℌ) (hψ : ψ ∈ Submodule.span ℂ (Set.range (expVec (ℌ := ℌ)))),
      ∃ hmem : (bogoliubovUnitary B).symm ψ ∈ numFormDomain ℌ,
        ∀ g : ℌ,
          annihilate g ⟨(bogoliubovUnitary B).symm ψ, mem_annDom g hmem⟩ =
            (bogoliubovUnitary B).symm
              (annihilate (B.U₁ g) ⟨ψ, mem_annDom _ (hspan_num ψ hψ)⟩ +
                create (B.V₁ (J.toEquiv g)) ⟨ψ, mem_creDom _ (hspan_num ψ hψ)⟩) := by
    intro ψ hψ
    induction hψ using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨f, rfl⟩
      rcases hcoh f with ⟨hmem_coh, hann_coh⟩
      have hexp : expVec f = Complex.exp ((‖f‖ : ℂ) ^ 2 / 2) • coherentState f := by
        rw [coherentState_eq, smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]
      have hmem : (bogoliubovUnitary B).symm (expVec f) ∈ numFormDomain ℌ := by
        rw [hexp, map_smul]; exact (numFormDomain ℌ).smul_mem _ hmem_coh
      refine ⟨hmem, fun g => ?_⟩
      have h1 : (⟨(bogoliubovUnitary B).symm (expVec f), mem_annDom g hmem⟩ :
          (annihilate g).domain) =
        Complex.exp ((‖f‖ : ℂ) ^ 2 / 2) •
          ⟨(bogoliubovUnitary B).symm (coherentState f), mem_annDom g hmem_coh⟩ := by
        apply Subtype.ext
        change (bogoliubovUnitary B).symm (expVec f) =
          Complex.exp ((‖f‖ : ℂ) ^ 2 / 2) • (bogoliubovUnitary B).symm (coherentState f)
        rw [hexp, map_smul]
      have h2 : (⟨expVec f, mem_annDom (B.U₁ g) (expVec_mem_numFormDomain f)⟩ :
          (annihilate (B.U₁ g)).domain) =
        Complex.exp ((‖f‖ : ℂ) ^ 2 / 2) •
          ⟨coherentState f, mem_annDom _ (weylOp_mem_numFormDomain f (vacuum_mem_numFormDomain ℌ))⟩ :=
        Subtype.ext hexp
      have h3 : (⟨expVec f, mem_creDom (B.V₁ (J.toEquiv g)) (expVec_mem_numFormDomain f)⟩ :
          (create (B.V₁ (J.toEquiv g))).domain) =
        Complex.exp ((‖f‖ : ℂ) ^ 2 / 2) •
          ⟨coherentState f, mem_creDom _ (weylOp_mem_numFormDomain f (vacuum_mem_numFormDomain ℌ))⟩ :=
        Subtype.ext hexp
      change annihilate g ⟨(bogoliubovUnitary B).symm (expVec f), mem_annDom g hmem⟩ =
        (bogoliubovUnitary B).symm
          (annihilate (B.U₁ g) ⟨expVec f, mem_annDom _ (expVec_mem_numFormDomain f)⟩ +
            create (B.V₁ (J.toEquiv g)) ⟨expVec f, mem_creDom _ (expVec_mem_numFormDomain f)⟩)
      have hcoh_g : annihilate g ⟨(bogoliubovUnitary B).symm (coherentState f), mem_annDom g hmem_coh⟩ =
          (bogoliubovUnitary B).symm
            (annihilate (B.U₁ g) ⟨coherentState f,
                mem_annDom _ (weylOp_mem_numFormDomain f (vacuum_mem_numFormDomain ℌ))⟩ +
              create (B.V₁ (J.toEquiv g)) ⟨coherentState f,
                mem_creDom _ (weylOp_mem_numFormDomain f (vacuum_mem_numFormDomain ℌ))⟩) :=
        hann_coh g
      rw [h1, h2, h3, LinearPMap.map_smul, LinearPMap.map_smul, LinearPMap.map_smul,
        hcoh_g, ← smul_add, map_smul]
    | zero =>
      have h0mem : (bogoliubovUnitary B).symm 0 ∈ numFormDomain ℌ := by
        rw [map_zero]; exact (numFormDomain ℌ).zero_mem
      refine ⟨h0mem, fun g => ?_⟩
      have h0 : (⟨(bogoliubovUnitary B).symm 0, mem_annDom g h0mem⟩ :
          (annihilate g).domain) = 0 := Subtype.ext (map_zero _)
      have h0a : (⟨0, mem_annDom (B.U₁ g) (numFormDomain ℌ).zero_mem⟩ :
          (annihilate (B.U₁ g)).domain) = 0 := Subtype.ext rfl
      have h0c : (⟨0, mem_creDom (B.V₁ (J.toEquiv g)) (numFormDomain ℌ).zero_mem⟩ :
          (create (B.V₁ (J.toEquiv g))).domain) = 0 := Subtype.ext rfl
      change annihilate g ⟨(bogoliubovUnitary B).symm 0, mem_annDom g h0mem⟩ =
        (bogoliubovUnitary B).symm
          (annihilate (B.U₁ g) ⟨0, mem_annDom _ (numFormDomain ℌ).zero_mem⟩ +
            create (B.V₁ (J.toEquiv g)) ⟨0, mem_creDom _ (numFormDomain ℌ).zero_mem⟩)
      rw [h0, h0a, h0c, LinearPMap.map_zero, LinearPMap.map_zero, LinearPMap.map_zero, add_zero, map_zero]
    | add x y hx hy ihx ihy =>
      rcases ihx with ⟨hmx, hax⟩
      rcases ihy with ⟨hmy, hay⟩
      have hmxy : (bogoliubovUnitary B).symm (x + y) ∈ numFormDomain ℌ := by
        rw [map_add]; exact (numFormDomain ℌ).add_mem hmx hmy
      refine ⟨hmxy, fun g => ?_⟩
      have h1 : (⟨(bogoliubovUnitary B).symm (x + y), mem_annDom g hmxy⟩ :
          (annihilate g).domain) =
          ⟨(bogoliubovUnitary B).symm x, mem_annDom g hmx⟩ +
          ⟨(bogoliubovUnitary B).symm y, mem_annDom g hmy⟩ :=
        Subtype.ext (map_add _ x y)
      have h2 : (⟨x + y, mem_annDom (B.U₁ g) (hspan_num (x + y) (Submodule.add_mem _ hx hy))⟩ :
          (annihilate (B.U₁ g)).domain) =
        ⟨x, mem_annDom _ (hspan_num x hx)⟩ +
        ⟨y, mem_annDom _ (hspan_num y hy)⟩ := Subtype.ext rfl
      have h3 : (⟨x + y, mem_creDom (B.V₁ (J.toEquiv g))
          (hspan_num (x + y) (Submodule.add_mem _ hx hy))⟩ : (create (B.V₁ (J.toEquiv g))).domain) =
        ⟨x, mem_creDom _ (hspan_num x hx)⟩ +
        ⟨y, mem_creDom _ (hspan_num y hy)⟩ := Subtype.ext rfl
      change annihilate g ⟨(bogoliubovUnitary B).symm (x + y), mem_annDom g hmxy⟩ =
        (bogoliubovUnitary B).symm
          (annihilate (B.U₁ g) ⟨x + y, mem_annDom _ (hspan_num (x + y) (Submodule.add_mem _ hx hy))⟩ +
            create (B.V₁ (J.toEquiv g)) ⟨x + y, mem_creDom _ (hspan_num (x + y) (Submodule.add_mem _ hx hy))⟩)
      rw [h1, h2, h3, LinearPMap.map_add, LinearPMap.map_add, LinearPMap.map_add, hax g, hay g, ← map_add]
      exact congrArg (bogoliubovUnitary B).symm (by abel)
    | smul c x hx ihx =>
      rcases ihx with ⟨hmx, hax⟩
      have hmcx : (bogoliubovUnitary B).symm (c • x) ∈ numFormDomain ℌ := by
        rw [map_smul]; exact (numFormDomain ℌ).smul_mem c hmx
      refine ⟨hmcx, fun g => ?_⟩
      have h1 : (⟨(bogoliubovUnitary B).symm (c • x), mem_annDom g hmcx⟩ :
          (annihilate g).domain) =
          c • ⟨(bogoliubovUnitary B).symm x, mem_annDom g hmx⟩ :=
        Subtype.ext (map_smul _ c x)
      have h2 : (⟨c • x, mem_annDom (B.U₁ g) (hspan_num (c • x) (Submodule.smul_mem _ c hx))⟩ :
          (annihilate (B.U₁ g)).domain) =
        c • ⟨x, mem_annDom _ (hspan_num x hx)⟩ := Subtype.ext rfl
      have h3 : (⟨c • x, mem_creDom (B.V₁ (J.toEquiv g))
          (hspan_num (c • x) (Submodule.smul_mem _ c hx))⟩ : (create (B.V₁ (J.toEquiv g))).domain) =
        c • ⟨x, mem_creDom _ (hspan_num x hx)⟩ := Subtype.ext rfl
      change annihilate g ⟨(bogoliubovUnitary B).symm (c • x), mem_annDom g hmcx⟩ =
        (bogoliubovUnitary B).symm
          (annihilate (B.U₁ g) ⟨c • x, mem_annDom _ (hspan_num (c • x) (Submodule.smul_mem _ c hx))⟩ +
            create (B.V₁ (J.toEquiv g)) ⟨c • x, mem_creDom _ (hspan_num (c • x) (Submodule.smul_mem _ c hx))⟩)
      rw [h1, h2, h3, LinearPMap.map_smul, LinearPMap.map_smul, LinearPMap.map_smul,
        hax g, ← smul_add, map_smul]
  rcases hspan_ann φ hφ with ⟨hmem, hann⟩
  refine ⟨hmem, eq_of_contractLeft_eq fun g => ?_⟩
  have hcl : contractLeft g (totalAnnihilate ⟨(bogoliubovUnitary B).symm φ, mem_totDom hmem⟩) =
      annihilate g ⟨(bogoliubovUnitary B).symm φ, mem_annDom g hmem⟩ :=
    contractLeft_totAnn g ⟨(bogoliubovUnitary B).symm φ, hmem⟩
  change contractLeft g (totalAnnihilate ⟨(bogoliubovUnitary B).symm φ, mem_totDom hmem⟩) = _
  rw [hcl, hann g, map_add]
  have hterm1 : contractLeft g
      (HilbertTensor.mapCLM B.U₁.adjoint
        ((bogoliubovUnitary B).symm.toLinearIsometry.toContinuousLinearMap)
        (totalAnnihilate ⟨φ, mem_totDom (hspan_num φ hφ)⟩)) =
      (bogoliubovUnitary B).symm (annihilate (B.U₁ g) ⟨φ, mem_annDom _ (hspan_num φ hφ)⟩) := by
    rw [contractLeft_mapCLM, contractLeft_totAnn (B.U₁ g) ⟨φ, hspan_num φ hφ⟩]; rfl
  have hterm2 : contractLeft g
      (HilbertTensor.lTensor ℌ
        ((bogoliubovUnitary B).symm.toLinearIsometry.toContinuousLinearMap)
        (pairLeftCreate J B.K_V ⟨φ, hspan_num φ hφ⟩)) =
      (bogoliubovUnitary B).symm
        (create (B.V₁ (J.toEquiv g)) ⟨φ, mem_creDom _ (hspan_num φ hφ)⟩) := by
    rw [contractLeft_lTensor, pairLeftCreate, contractLeft_pairLeftCreateCLM]
    exact congrArg (bogoliubovUnitary B).symm
      (create_arg_eq (congrArg (fun T : ℌ →L[ℂ] ℌ => T (J.toEquiv g)) B.V₁_eq.symm) ⟨φ, hspan_num φ hφ⟩)
  change (bogoliubovUnitary B).symm (annihilate (B.U₁ g) ⟨φ, mem_annDom _ (hspan_num φ hφ)⟩) +
      (bogoliubovUnitary B).symm (create (B.V₁ (J.toEquiv g)) ⟨φ, mem_creDom _ (hspan_num φ hφ)⟩) =
    contractLeft g
      (HilbertTensor.mapCLM B.U₁.adjoint
        ((bogoliubovUnitary B).symm.toLinearIsometry.toContinuousLinearMap)
        (totalAnnihilate ⟨φ, mem_totDom (hspan_num φ hφ)⟩) +
      HilbertTensor.lTensor ℌ
        ((bogoliubovUnitary B).symm.toLinearIsometry.toContinuousLinearMap)
        (pairLeftCreate J B.K_V ⟨φ, hspan_num φ hφ⟩))
  rw [map_add, hterm1, hterm2]

/-- **Exact Bogoliubov Domain Preservation & `totalAnnihilate` Law on `numFormDomain ℌ` (`D(N^{1/2})`)**:
for every `ψ ∈ numFormDomain ℌ`, `𝒰* ψ ∈ numFormDomain ℌ` with the exact identity
`𝔟 (𝒰* ψ) = (U₁* ⊗ 𝒰*) (𝔟 ψ) + (1 ⊗ 𝒰*) (pairLeftCreate K_V ψ)` and sharp norm bound
`‖𝔟 (𝒰* ψ)‖ ≤ (‖U₁‖ + ‖V₁‖) ‖𝔟 ψ‖ + ‖K_V‖ ‖ψ‖`. -/
theorem bogoliubovUnitary_symm_mem_numFormDomain_and_totalAnnihilate {ℌ : Type u}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ] {J : Conjugation ℌ}
    (B : BogoliubovData J) (ψ : numFormDomain ℌ) :
    ∃ hmem : (bogoliubovUnitary B).symm ψ.1 ∈ numFormDomain ℌ,
      totalAnnihilate ⟨(bogoliubovUnitary B).symm ψ.1, hmem⟩ =
        HilbertTensor.mapCLM B.U₁.adjoint
          ((bogoliubovUnitary B).symm.toLinearIsometry.toContinuousLinearMap)
          (totalAnnihilate ψ) +
        HilbertTensor.lTensor ℌ
          ((bogoliubovUnitary B).symm.toLinearIsometry.toContinuousLinearMap)
          (pairLeftCreate J B.K_V ψ) := by
  -- Approximate `ψ` in the graph norm of `totalAnnihilate` by `φ_n ∈ span {expVec f}`.
  have hex : ∀ n : ℕ, ∃ (φ : FockSpace ℌ) (hφ : φ ∈ Submodule.span ℂ (Set.range (expVec (ℌ := ℌ)))),
      ‖ψ.1 - φ‖ < ((n : ℝ) + 1)⁻¹ ∧
      ‖totalAnnihilate ψ - totalAnnihilate ⟨φ, Submodule.span_le.mpr
        (by rintro _ ⟨f, rfl⟩; exact expVec_mem_numFormDomain f) hφ⟩‖ < ((n : ℝ) + 1)⁻¹ :=
    fun n => dense_expVec_graphTotalAnnihilate ψ ((n : ℝ) + 1)⁻¹ (inv_pos.mpr (by positivity))
  choose φ_seq hφ_seq hφ_dist hφ_ann_dist using hex
  have hspan_num : ∀ n : ℕ, φ_seq n ∈ numFormDomain ℌ := fun n =>
    Submodule.span_le.mpr (by rintro _ ⟨f, rfl⟩; exact expVec_mem_numFormDomain f) (hφ_seq n)
  let totAnn : numFormDomain ℌ → HilbertTensor ℌ (FockSpace ℌ) :=
    fun χ => totalAnnihilate ⟨χ.1, mem_totDom χ.2⟩
  let RHS : numFormDomain ℌ → HilbertTensor ℌ (FockSpace ℌ) := fun χ =>
    HilbertTensor.mapCLM B.U₁.adjoint
      ((bogoliubovUnitary B).symm.toLinearIsometry.toContinuousLinearMap)
      (totAnn χ) +
    HilbertTensor.lTensor ℌ
      ((bogoliubovUnitary B).symm.toLinearIsometry.toContinuousLinearMap)
      (pairLeftCreate J B.K_V χ)
  have htot_sub : ∀ (χ₁ χ₂ : numFormDomain ℌ), totAnn (χ₁ - χ₂) = totAnn χ₁ - totAnn χ₂ :=
    fun χ₁ χ₂ => by
      have hsub : (⟨(χ₁ - χ₂).1, mem_totDom (χ₁ - χ₂).2⟩ : totalAnnihilate.domain) =
          ⟨χ₁.1, mem_totDom χ₁.2⟩ - ⟨χ₂.1, mem_totDom χ₂.2⟩ := Subtype.ext rfl
      exact (congrArg totalAnnihilate hsub).trans (LinearPMap.map_sub totalAnnihilate _ _)
  have hRHS_sub : ∀ (χ₁ χ₂ : numFormDomain ℌ),
      RHS χ₁ - RHS χ₂ = RHS (χ₁ - χ₂) := fun χ₁ χ₂ => by
    dsimp only [RHS]
    have hdiff_pl : pairLeftCreate J B.K_V χ₁ - pairLeftCreate J B.K_V χ₂ =
        pairLeftCreate J B.K_V (χ₁ - χ₂) := by
      refine eq_of_contractLeft_eq fun g => ?_
      rw [map_sub, pairLeftCreate, pairLeftCreate, pairLeftCreate,
        contractLeft_pairLeftCreateCLM, contractLeft_pairLeftCreateCLM,
        contractLeft_pairLeftCreateCLM]
      have hsub_dom : (⟨(χ₁ - χ₂).1, mem_creDom _ (χ₁ - χ₂).2⟩ :
          (create (hsOp J B.K_V (J.toEquiv g))).domain) =
        ⟨χ₁.1, mem_creDom _ χ₁.2⟩ - ⟨χ₂.1, mem_creDom _ χ₂.2⟩ := Subtype.ext rfl
      exact (LinearPMap.map_sub (create (hsOp J B.K_V (J.toEquiv g)))
        ⟨χ₁.1, mem_creDom _ χ₁.2⟩ ⟨χ₂.1, mem_creDom _ χ₂.2⟩).symm.trans
        (congrArg (create (hsOp J B.K_V (J.toEquiv g))) hsub_dom.symm)
    rw [htot_sub, ← hdiff_pl, map_sub, map_sub]
    abel
  have hRHS_norm : ∀ χ : numFormDomain ℌ,
      ‖RHS χ‖ ≤ (‖B.U₁‖ + ‖B.V₁‖) * ‖totAnn χ‖ + ‖B.K_V‖ * ‖χ.1‖ := fun χ => by
    dsimp only [RHS]
    have h1 : ‖HilbertTensor.mapCLM B.U₁.adjoint
        ((bogoliubovUnitary B).symm.toLinearIsometry.toContinuousLinearMap)
        (totAnn χ)‖ ≤ ‖B.U₁‖ * ‖totAnn χ‖ := by
      have hn : ‖HilbertTensor.mapCLM B.U₁.adjoint
          ((bogoliubovUnitary B).symm.toLinearIsometry.toContinuousLinearMap)‖ ≤ ‖B.U₁‖ := by
        calc _ ≤ ‖B.U₁.adjoint‖ * ‖(bogoliubovUnitary B).symm.toLinearIsometry.toContinuousLinearMap‖ :=
              HilbertTensor.norm_mapCLM_le _ _
          _ ≤ ‖B.U₁‖ * 1 := by
              rw [LinearIsometryEquiv.norm_map]
              exact mul_le_mul_of_nonneg_left
                (bogoliubovUnitary B).symm.toLinearIsometry.norm_toContinuousLinearMap_le (norm_nonneg _)
          _ = ‖B.U₁‖ := mul_one _
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
    have h2 : ‖HilbertTensor.lTensor ℌ
        ((bogoliubovUnitary B).symm.toLinearIsometry.toContinuousLinearMap)
        (pairLeftCreate J B.K_V χ)‖ ≤ ‖B.V₁‖ * ‖totAnn χ‖ + ‖B.K_V‖ * ‖χ.1‖ := by
      have hn1 : ‖HilbertTensor.lTensor ℌ
          ((bogoliubovUnitary B).symm.toLinearIsometry.toContinuousLinearMap)‖ ≤ 1 := by
        dsimp only [HilbertTensor.lTensor]
        calc _ ≤ ‖ContinuousLinearMap.id ℂ ℌ‖ *
              ‖(bogoliubovUnitary B).symm.toLinearIsometry.toContinuousLinearMap‖ :=
              HilbertTensor.norm_mapCLM_le _ _
          _ ≤ 1 * 1 := mul_le_mul ContinuousLinearMap.norm_id_le
              (bogoliubovUnitary B).symm.toLinearIsometry.norm_toContinuousLinearMap_le
              (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hpl : ‖pairLeftCreate J B.K_V χ‖ ≤ ‖B.V₁‖ * ‖totAnn χ‖ + ‖B.K_V‖ * ‖χ.1‖ := by
        have hsq : ‖pairLeftCreateCLM J χ B.K_V‖ ^ 2 =
            ‖HilbertTensor.rTensor (FockSpace ℌ) B.V₁.adjoint (totAnn χ)‖ ^ 2 +
              ‖B.K_V‖ ^ 2 * ‖χ.1‖ ^ 2 := by
          have h0 := norm_pairLeftCreateCLM_sq J χ B.K_V
          rw [← B.V₁_eq] at h0
          exact h0
        have hr : ‖HilbertTensor.rTensor (FockSpace ℌ) B.V₁.adjoint (totAnn χ)‖ ≤
            ‖B.V₁‖ * ‖totAnn χ‖ := by
          have hnr : ‖HilbertTensor.rTensor (FockSpace ℌ) B.V₁.adjoint‖ ≤ ‖B.V₁‖ := by
            dsimp only [HilbertTensor.rTensor]
            calc _ ≤ ‖B.V₁.adjoint‖ * ‖ContinuousLinearMap.id ℂ (FockSpace ℌ)‖ :=
                  HilbertTensor.norm_mapCLM_le _ _
              _ ≤ ‖B.V₁‖ * 1 := by
                  rw [LinearIsometryEquiv.norm_map]
                  exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)
              _ = ‖B.V₁‖ := mul_one _
          exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hnr (norm_nonneg _))
        have hsq_le : ‖pairLeftCreate J B.K_V χ‖ ^ 2 ≤
            (‖B.V₁‖ * ‖totAnn χ‖ + ‖B.K_V‖ * ‖χ.1‖) ^ 2 := by
          rw [pairLeftCreate, hsq]
          have hr2 := pow_le_pow_left₀ (norm_nonneg _) hr 2
          nlinarith [mul_nonneg (mul_nonneg (norm_nonneg B.V₁) (norm_nonneg (totAnn χ)))
            (mul_nonneg (norm_nonneg B.K_V) (norm_nonneg χ.1))]
        nlinarith [norm_nonneg (pairLeftCreate J B.K_V χ),
          add_nonneg (mul_nonneg (norm_nonneg B.V₁) (norm_nonneg (totAnn χ)))
            (mul_nonneg (norm_nonneg B.K_V) (norm_nonneg χ.1))]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul_of_nonneg_right hn1 (norm_nonneg _)).trans (by simpa using hpl))
    calc ‖RHS χ‖ ≤ ‖HilbertTensor.mapCLM B.U₁.adjoint _ (totAnn χ)‖ +
          ‖HilbertTensor.lTensor ℌ _ (pairLeftCreate J B.K_V χ)‖ := norm_add_le _ _
      _ ≤ ‖B.U₁‖ * ‖totAnn χ‖ + (‖B.V₁‖ * ‖totAnn χ‖ + ‖B.K_V‖ * ‖χ.1‖) :=
          add_le_add h1 h2
      _ = (‖B.U₁‖ + ‖B.V₁‖) * ‖totAnn χ‖ + ‖B.K_V‖ * ‖χ.1‖ := by ring
  -- Graph convergence `((𝒰* φ_n), RHS φ_n) → ((𝒰* ψ), RHS ψ)` inside closed `graphTotalAnnihilate ℌ`!
  have hmem_graph : ∀ n : ℕ,
      WithLp.toLp 2 ((bogoliubovUnitary B).symm (φ_seq n), RHS ⟨φ_seq n, hspan_num n⟩) ∈
        graphTotalAnnihilate ℌ := fun n => by
    rcases bogoliubovUnitary_symm_span_totalAnnihilate B (hφ_seq n) with ⟨hmn, heqn⟩
    exact ⟨hmn, heqn.symm⟩
  have htend_inv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htend_φ : Tendsto φ_seq atTop (𝓝 ψ.1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp htend_inv) ε hε] with n hn
    rw [dist_eq_norm, sub_zero, Real.norm_of_nonneg (by positivity)] at hn
    rw [dist_eq_norm, norm_sub_rev]
    exact (hφ_dist n).trans hn
  have htend_Uφ : Tendsto (fun n => (bogoliubovUnitary B).symm (φ_seq n)) atTop
      (𝓝 ((bogoliubovUnitary B).symm ψ.1)) :=
    (bogoliubovUnitary B).symm.continuous.continuousAt.tendsto.comp htend_φ
  have htend_RHS : Tendsto (fun n => RHS ⟨φ_seq n, hspan_num n⟩) atTop (𝓝 (RHS ψ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set M : ℝ := ‖B.U₁‖ + ‖B.V₁‖ + ‖B.K_V‖ + 1
    filter_upwards [(Metric.tendsto_nhds.mp htend_inv) (ε / M) (div_pos hε (by positivity))] with n hn
    rw [dist_eq_norm, sub_zero, Real.norm_of_nonneg (by positivity)] at hn
    rw [dist_eq_norm, norm_sub_rev, hRHS_sub ψ ⟨φ_seq n, hspan_num n⟩]
    have hdiff_ann : ‖totAnn (ψ - ⟨φ_seq n, hspan_num n⟩)‖ < ((n : ℝ) + 1)⁻¹ := by
      rw [htot_sub]
      exact hφ_ann_dist n
    have hle := hRHS_norm (ψ - ⟨φ_seq n, hspan_num n⟩)
    have hsub_val : (ψ - ⟨φ_seq n, hspan_num n⟩).1 = ψ.1 - φ_seq n := rfl
    rw [hsub_val] at hle
    calc ‖RHS (ψ - ⟨φ_seq n, hspan_num n⟩)‖
        ≤ (‖B.U₁‖ + ‖B.V₁‖) * ‖totAnn (ψ - ⟨φ_seq n, hspan_num n⟩)‖ +
            ‖B.K_V‖ * ‖ψ.1 - φ_seq n‖ := hle
      _ ≤ (‖B.U₁‖ + ‖B.V₁‖) * ((n : ℝ) + 1)⁻¹ + ‖B.K_V‖ * ((n : ℝ) + 1)⁻¹ :=
          add_le_add (mul_le_mul_of_nonneg_left hdiff_ann.le (by positivity))
            (mul_le_mul_of_nonneg_left (hφ_dist n).le (norm_nonneg _))
      _ = (‖B.U₁‖ + ‖B.V₁‖ + ‖B.K_V‖) * ((n : ℝ) + 1)⁻¹ := by ring
      _ ≤ M * ((n : ℝ) + 1)⁻¹ := mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (by positivity)
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hn (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have htend_pair : Tendsto
      (fun n => WithLp.toLp 2 ((bogoliubovUnitary B).symm (φ_seq n), RHS ⟨φ_seq n, hspan_num n⟩))
      atTop (𝓝 (WithLp.toLp 2 ((bogoliubovUnitary B).symm ψ.1, RHS ψ))) :=
    (WithLp.prod_continuous_toLp 2 (FockSpace ℌ) (HilbertTensor ℌ (FockSpace ℌ))).continuousAt.tendsto.comp
      (htend_Uφ.prodMk_nhds htend_RHS)
  have hlim_mem : WithLp.toLp 2 ((bogoliubovUnitary B).symm ψ.1, RHS ψ) ∈ graphTotalAnnihilate ℌ :=
    (isClosed_graphTotalAnnihilate (ℌ := ℌ)).mem_of_tendsto htend_pair (Eventually.of_forall hmem_graph)
  rcases hlim_mem with ⟨hmem, heq⟩
  exact ⟨hmem, heq.symm⟩

lemma bogoliubovUnitary_symm_mem_numFormDomain {ℌ : Type u} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ] {J : Conjugation ℌ} (B : BogoliubovData J)
    {ψ : FockSpace ℌ} (hψ : ψ ∈ numFormDomain ℌ) :
    (bogoliubovUnitary B).symm ψ ∈ numFormDomain ℌ :=
  (bogoliubovUnitary_symm_mem_numFormDomain_and_totalAnnihilate B ⟨ψ, hψ⟩).1

/-- Exact vacuum particle number expectation `⟨Ω_B, N Ω_B⟩ = ‖𝔟 (𝒰* Ω)‖² = ‖K_V‖² = ‖V₁‖_HS²`. -/
theorem norm_totalAnnihilate_bogoliubovUnitary_symm_vacuum_sq {ℌ : Type u} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ] {J : Conjugation ℌ} (B : BogoliubovData J) :
    ‖totalAnnihilate ⟨(bogoliubovUnitary B).symm (vacuum ℌ),
        bogoliubovUnitary_symm_mem_numFormDomain B (vacuum_mem_numFormDomain ℌ)⟩‖ ^ 2 =
      ‖B.K_V‖ ^ 2 := by
  rcases bogoliubovUnitary_symm_mem_numFormDomain_and_totalAnnihilate B
      ⟨vacuum ℌ, vacuum_mem_numFormDomain ℌ⟩ with ⟨hmem, heq⟩
  have hvac0 : totalAnnihilate ⟨vacuum ℌ, mem_totDom (vacuum_mem_numFormDomain ℌ)⟩ = 0 := by
    refine eq_of_contractLeft_eq fun g => ?_
    rw [contractLeft_totAnn g ⟨vacuum ℌ, vacuum_mem_numFormDomain ℌ⟩, map_zero]
    exact annihilate_vacuum g
  have heq' : totalAnnihilate ⟨(bogoliubovUnitary B).symm (vacuum ℌ),
        mem_totDom (bogoliubovUnitary_symm_mem_numFormDomain B (vacuum_mem_numFormDomain ℌ))⟩ =
      HilbertTensor.mapCLM B.U₁.adjoint
        ((bogoliubovUnitary B).symm.toLinearIsometry.toContinuousLinearMap)
        (totalAnnihilate ⟨vacuum ℌ, mem_totDom (vacuum_mem_numFormDomain ℌ)⟩) +
      HilbertTensor.lTensor ℌ
        ((bogoliubovUnitary B).symm.toLinearIsometry.toContinuousLinearMap)
        (pairLeftCreate J B.K_V ⟨vacuum ℌ, vacuum_mem_numFormDomain ℌ⟩) := heq
  change ‖totalAnnihilate ⟨(bogoliubovUnitary B).symm (vacuum ℌ),
      mem_totDom (bogoliubovUnitary_symm_mem_numFormDomain B (vacuum_mem_numFormDomain ℌ))⟩‖ ^ 2 = ‖B.K_V‖ ^ 2
  rw [heq', hvac0, map_zero, zero_add]
  have hl_norm : ‖HilbertTensor.lTensor ℌ
      ((bogoliubovUnitary B).symm.toLinearIsometry.toContinuousLinearMap)
      (pairLeftCreate J B.K_V ⟨vacuum ℌ, vacuum_mem_numFormDomain ℌ⟩)‖ =
      ‖pairLeftCreate J B.K_V ⟨vacuum ℌ, vacuum_mem_numFormDomain ℌ⟩‖ := by
    have heq_iso : HilbertTensor.lTensor ℌ
        ((bogoliubovUnitary B).symm.toLinearIsometry.toContinuousLinearMap) =
      (HilbertTensor.mapIsometry (LinearIsometry.id (R := ℂ) (E := ℌ))
        (bogoliubovUnitary B).symm.toLinearIsometry).toContinuousLinearMap := rfl
    rw [heq_iso]
    exact (HilbertTensor.mapIsometry (LinearIsometry.id (R := ℂ) (E := ℌ))
      (bogoliubovUnitary B).symm.toLinearIsometry).norm_map _
  have hpl_sq : ‖pairLeftCreate J B.K_V ⟨vacuum ℌ, vacuum_mem_numFormDomain ℌ⟩‖ ^ 2 =
      ‖HilbertTensor.rTensor (FockSpace ℌ) (hsOp J B.K_V).adjoint
          (totalAnnihilate ⟨vacuum ℌ, mem_totDom (vacuum_mem_numFormDomain ℌ)⟩)‖ ^ 2 +
        ‖B.K_V‖ ^ 2 * ‖vacuum ℌ‖ ^ 2 :=
    norm_pairLeftCreateCLM_sq J ⟨vacuum ℌ, vacuum_mem_numFormDomain ℌ⟩ B.K_V
  rw [hl_norm, hpl_sq, hvac0, map_zero, norm_zero,
    zero_pow two_ne_zero, zero_add, norm_vacuum, one_pow, mul_one]

/-- Exact Bogoliubov annihilation transformation on `numFormDomain ℌ`:
`𝒰 a(g) 𝒰* ψ = a(U₁ g) ψ + a*(V₁ J g) ψ`. -/
theorem bogoliubovUnitary_annihilate {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] {J : Conjugation ℌ} (B : BogoliubovData J) (g : ℌ) (ψ : numFormDomain ℌ) :
    bogoliubovUnitary B (annihilate g ⟨(bogoliubovUnitary B).symm ψ.1,
        numFormDomain_le_createDomain g (bogoliubovUnitary_symm_mem_numFormDomain B ψ.2)⟩) =
      annihilate (B.U₁ g) ⟨ψ.1, numFormDomain_le_createDomain _ ψ.2⟩ +
        create (B.V₁ (J.toEquiv g)) ⟨ψ.1, numFormDomain_le_createDomain _ ψ.2⟩ := by
  apply (bogoliubovUnitary B).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  rcases bogoliubovUnitary_symm_mem_numFormDomain_and_totalAnnihilate B ψ with ⟨hmem, heq⟩
  have hcl : contractLeft g (totalAnnihilate ⟨(bogoliubovUnitary B).symm ψ.1, mem_totDom hmem⟩) =
      annihilate g ⟨(bogoliubovUnitary B).symm ψ.1, mem_annDom g hmem⟩ :=
    contractLeft_totAnn g ⟨(bogoliubovUnitary B).symm ψ.1, hmem⟩
  have heq' : totalAnnihilate ⟨(bogoliubovUnitary B).symm ψ.1, mem_totDom hmem⟩ =
      HilbertTensor.mapCLM B.U₁.adjoint
        ((bogoliubovUnitary B).symm.toLinearIsometry.toContinuousLinearMap)
        (totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩) +
      HilbertTensor.lTensor ℌ
        ((bogoliubovUnitary B).symm.toLinearIsometry.toContinuousLinearMap)
        (pairLeftCreate J B.K_V ψ) := heq
  change annihilate g ⟨(bogoliubovUnitary B).symm ψ.1, mem_annDom g hmem⟩ = _
  rw [← hcl, heq', map_add]
  have hterm1 : contractLeft g (HilbertTensor.mapCLM B.U₁.adjoint
      ((bogoliubovUnitary B).symm.toLinearIsometry.toContinuousLinearMap)
      (totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩)) =
      (bogoliubovUnitary B).symm (annihilate (B.U₁ g) ⟨ψ.1, numFormDomain_le_createDomain _ ψ.2⟩) := by
    have hgen : ∀ Z : HilbertTensor ℌ (FockSpace ℌ),
        contractLeft g (HilbertTensor.mapCLM B.U₁.adjoint
          ((bogoliubovUnitary B).symm.toLinearIsometry.toContinuousLinearMap) Z) =
        (bogoliubovUnitary B).symm (contractLeft (B.U₁ g) Z) := fun Z => by
      induction Z using Completion.induction_on with
      | hp =>
        exact isClosed_eq ((contractLeft g).continuous.comp (HilbertTensor.mapCLM _ _).continuous)
          ((bogoliubovUnitary B).symm.continuous.comp (contractLeft (B.U₁ g)).continuous)
      | ih w =>
        induction w using TensorProduct.inductionOn with
        | tmul x φ =>
          change contractLeft g (HilbertTensor.mapCLM B.U₁.adjoint
              ((bogoliubovUnitary B).symm.toLinearIsometry.toContinuousLinearMap) (tmulHilbert x φ)) =
            (bogoliubovUnitary B).symm (contractLeft (B.U₁ g) (tmulHilbert x φ))
          rw [HilbertTensor.mapCLM_tmulHilbert, contractLeft_tmulHilbert, contractLeft_tmulHilbert,
            ContinuousLinearMap.adjoint_inner_right, map_smul]; rfl
        | add u v hu hv => rw [Completion.coe_add, map_add, map_add, map_add, map_add, hu, hv]
    rw [hgen, contractLeft_totAnn (B.U₁ g) ψ]
  have hterm2 : contractLeft g (HilbertTensor.lTensor ℌ
      ((bogoliubovUnitary B).symm.toLinearIsometry.toContinuousLinearMap) (pairLeftCreate J B.K_V ψ)) =
      (bogoliubovUnitary B).symm (create (B.V₁ (J.toEquiv g)) ⟨ψ.1, numFormDomain_le_createDomain _ ψ.2⟩) := by
    have hgen : ∀ Z : HilbertTensor ℌ (FockSpace ℌ),
        contractLeft g (HilbertTensor.lTensor ℌ
          ((bogoliubovUnitary B).symm.toLinearIsometry.toContinuousLinearMap) Z) =
        (bogoliubovUnitary B).symm (contractLeft g Z) := fun Z => by
      induction Z using Completion.induction_on with
      | hp =>
        exact isClosed_eq ((contractLeft g).continuous.comp (HilbertTensor.lTensor ℌ _).continuous)
          ((bogoliubovUnitary B).symm.continuous.comp (contractLeft g).continuous)
      | ih w =>
        induction w using TensorProduct.inductionOn with
        | tmul x φ =>
          change contractLeft g (HilbertTensor.lTensor ℌ
              ((bogoliubovUnitary B).symm.toLinearIsometry.toContinuousLinearMap) (tmulHilbert x φ)) =
            (bogoliubovUnitary B).symm (contractLeft g (tmulHilbert x φ))
          rw [HilbertTensor.lTensor_tmulHilbert, contractLeft_tmulHilbert, contractLeft_tmulHilbert,
            map_smul]; rfl
        | add u v hu hv => rw [Completion.coe_add, map_add, map_add, map_add, map_add, hu, hv]
    rw [hgen, pairLeftCreate, contractLeft_pairLeftCreateCLM,
      create_arg_eq (congrArg (fun T : ℌ →L[ℂ] ℌ => T (J.toEquiv g)) B.V₁_eq.symm) ψ]
  rw [hterm1, hterm2, map_add]

/-- Exact Bogoliubov creation transformation on `numFormDomain ℌ`:
`𝒰 a*(g) 𝒰* ψ = a*(U₁ g) ψ + a(V₁ J g) ψ`. -/
theorem bogoliubovUnitary_create {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] {J : Conjugation ℌ} (B : BogoliubovData J) (g : ℌ) (ψ : numFormDomain ℌ) :
    bogoliubovUnitary B (create g ⟨(bogoliubovUnitary B).symm ψ.1,
        numFormDomain_le_createDomain g (bogoliubovUnitary_symm_mem_numFormDomain B ψ.2)⟩) =
      create (B.U₁ g) ⟨ψ.1, numFormDomain_le_createDomain _ ψ.2⟩ +
        annihilate (B.V₁ (J.toEquiv g)) ⟨ψ.1, numFormDomain_le_createDomain _ ψ.2⟩ := by
  have hclm :
      innerSL ℂ (bogoliubovUnitary B (create g ⟨(bogoliubovUnitary B).symm ψ.1,
          numFormDomain_le_createDomain g (bogoliubovUnitary_symm_mem_numFormDomain B ψ.2)⟩)) =
      innerSL ℂ (create (B.U₁ g) ⟨ψ.1, numFormDomain_le_createDomain _ ψ.2⟩ +
          annihilate (B.V₁ (J.toEquiv g)) ⟨ψ.1, numFormDomain_le_createDomain _ ψ.2⟩) := by
    refine ext_expVec fun f => ?_
    simp only [innerSL_apply_apply]
    have hf_num : expVec f ∈ numFormDomain ℌ := expVec_mem_numFormDomain f
    have hψ' : (bogoliubovUnitary B).symm ψ.1 ∈ numFormDomain ℌ :=
      bogoliubovUnitary_symm_mem_numFormDomain B ψ.2
    have hf' : (bogoliubovUnitary B).symm (expVec f) ∈ numFormDomain ℌ :=
      bogoliubovUnitary_symm_mem_numFormDomain B hf_num
    have hV_adj : ⟪ψ.1, create (B.V₁ (J.toEquiv g)) ⟨expVec f, numFormDomain_le_createDomain _ hf_num⟩⟫_ℂ =
        ⟪annihilate (B.V₁ (J.toEquiv g)) ⟨ψ.1, numFormDomain_le_createDomain _ ψ.2⟩, expVec f⟫_ℂ := by
      have h1 := inner_create_num (B.V₁ (J.toEquiv g)) ⟨expVec f, hf_num⟩ ψ
      simpa [inner_conj_symm] using congrArg (starRingEnd ℂ) h1
    calc ⟪bogoliubovUnitary B (create g ⟨(bogoliubovUnitary B).symm ψ.1,
              numFormDomain_le_createDomain g hψ'⟩), expVec f⟫_ℂ
        = ⟪bogoliubovUnitary B (create g ⟨(bogoliubovUnitary B).symm ψ.1,
              numFormDomain_le_createDomain g hψ'⟩),
            bogoliubovUnitary B ((bogoliubovUnitary B).symm (expVec f))⟫_ℂ := by
          rw [LinearIsometryEquiv.apply_symm_apply]
      _ = ⟪create g ⟨(bogoliubovUnitary B).symm ψ.1, numFormDomain_le_createDomain g hψ'⟩,
            (bogoliubovUnitary B).symm (expVec f)⟫_ℂ :=
          (bogoliubovUnitary B).inner_map_map _ _
      _ = ⟪(bogoliubovUnitary B).symm ψ.1,
            annihilate g ⟨(bogoliubovUnitary B).symm (expVec f),
              numFormDomain_le_createDomain g hf'⟩⟫_ℂ :=
          inner_create_num g ⟨(bogoliubovUnitary B).symm ψ.1, hψ'⟩
            ⟨(bogoliubovUnitary B).symm (expVec f), hf'⟩
      _ = ⟪ψ.1, bogoliubovUnitary B (annihilate g ⟨(bogoliubovUnitary B).symm (expVec f),
              numFormDomain_le_createDomain g hf'⟩)⟫_ℂ := by
          rw [← (bogoliubovUnitary B).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
      _ = ⟪ψ.1, annihilate (B.U₁ g) ⟨expVec f, numFormDomain_le_createDomain _ hf_num⟩ +
            create (B.V₁ (J.toEquiv g)) ⟨expVec f, numFormDomain_le_createDomain _ hf_num⟩⟫_ℂ := by
          rw [bogoliubovUnitary_annihilate B g ⟨expVec f, hf_num⟩]
      _ = ⟪create (B.U₁ g) ⟨ψ.1, numFormDomain_le_createDomain _ ψ.2⟩ +
            annihilate (B.V₁ (J.toEquiv g)) ⟨ψ.1, numFormDomain_le_createDomain _ ψ.2⟩,
          expVec f⟫_ℂ := by
          rw [inner_add_right, inner_add_left,
            ← inner_create_num (B.U₁ g) ψ ⟨expVec f, hf_num⟩, hV_adj]
  have hdiff := congrArg (fun k => k (bogoliubovUnitary B (create g ⟨(bogoliubovUnitary B).symm ψ.1,
        numFormDomain_le_createDomain g (bogoliubovUnitary_symm_mem_numFormDomain B ψ.2)⟩) -
      (create (B.U₁ g) ⟨ψ.1, numFormDomain_le_createDomain _ ψ.2⟩ +
        annihilate (B.V₁ (J.toEquiv g)) ⟨ψ.1, numFormDomain_le_createDomain _ ψ.2⟩))) hclm
  simp only [innerSL_apply_apply] at hdiff
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℂ)).mp (by rw [inner_sub_left, hdiff, sub_self]))

/-- Exact Bogoliubov field-operator transformation on `numFormDomain ℌ` for `J`-real `f`:
`𝒰 Φ(f) 𝒰* ψ = Φ((U₁ + V₁) f) ψ`. -/
theorem bogoliubovUnitary_fieldOp_isReal {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] {J : Conjugation ℌ} (B : BogoliubovData J) {f : ℌ} (hf : J.IsReal f)
    (ψ : numFormDomain ℌ) :
    bogoliubovUnitary B (fieldOp f ⟨(bogoliubovUnitary B).symm ψ.1,
        numFormDomain_le_createDomain f (bogoliubovUnitary_symm_mem_numFormDomain B ψ.2)⟩) =
      fieldOp ((B.U₁ + B.V₁) f) ⟨ψ.1, numFormDomain_le_createDomain _ ψ.2⟩ := by
  have hψ' : (bogoliubovUnitary B).symm ψ.1 ∈ numFormDomain ℌ :=
    bogoliubovUnitary_symm_mem_numFormDomain B ψ.2
  rw [fieldOp_num_apply f ⟨(bogoliubovUnitary B).symm ψ.1, hψ'⟩, map_add,
    bogoliubovUnitary_create B f ψ, bogoliubovUnitary_annihilate B f ψ,
    create_arg_eq (congrArg B.V₁ hf) ψ, annihilate_arg_eq (congrArg B.V₁ hf) ψ,
    fieldOp_num_apply ((B.U₁ + B.V₁) f) ψ,
    create_arg_eq (add_apply B.U₁ B.V₁ f) ψ, annihilate_arg_eq (add_apply B.U₁ B.V₁ f) ψ,
    create_add_arg, annihilate_add_arg]
  abel

/-- Exact Bogoliubov Segal field transformation on `numFormDomain ℌ` for `J`-real `f`:
`𝒰 φ(f) 𝒰* ψ = φ((U₁ + V₁) f) ψ`. -/
theorem bogoliubovUnitary_segalField_isReal {ℌ : Type u} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ] {J : Conjugation ℌ} (B : BogoliubovData J)
    {f : ℌ} (hf : J.IsReal f) (ψ : numFormDomain ℌ) :
    bogoliubovUnitary B (segalField f ⟨(bogoliubovUnitary B).symm ψ.1,
        numFormDomain_le_createDomain f (bogoliubovUnitary_symm_mem_numFormDomain B ψ.2)⟩) =
      segalField ((B.U₁ + B.V₁) f) ⟨ψ.1, numFormDomain_le_createDomain _ ψ.2⟩ := by
  have hψ' : (bogoliubovUnitary B).symm ψ.1 ∈ numFormDomain ℌ :=
    bogoliubovUnitary_symm_mem_numFormDomain B ψ.2
  rw [segalField_num_apply f ⟨(bogoliubovUnitary B).symm ψ.1, hψ'⟩,
    segalField_num_apply ((B.U₁ + B.V₁) f) ψ, map_smul, bogoliubovUnitary_fieldOp_isReal B hf ψ]

/-- **Factorization of Bogoliubov unitaries** on a `J`-invariant orthogonal splitting
`Φ : WithLp 2 (ℌ₁ × ℌ₂) ≃ₗᵢ[ℂ] ℌ`: if `B` acts as `B₁` on `ℌ₁` and trivially (`U₁ = 1, V₁ = 0`)
on `ℌ₂`, then `bogoliubovUnitary B` factors under `fockProdEquiv ∘ secondQuantUnitary Φ.symm` as
`bogoliubovUnitary B₁ ⊗̂ 1`. -/
theorem bogoliubovUnitary_factorize {ℌ : Type u} {ℌ₁ : Type v} {ℌ₂ : Type w}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁] [CompleteSpace ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂] [CompleteSpace ℌ₂]
    {J : Conjugation ℌ} {J₁ : Conjugation ℌ₁} {J₂ : Conjugation ℌ₂}
    (Φ : WithLp 2 (ℌ₁ × ℌ₂) ≃ₗᵢ[ℂ] ℌ)
    (hJ : ∀ (x₁ : ℌ₁) (x₂ : ℌ₂),
      J.toEquiv (Φ (WithLp.toLp 2 (x₁, x₂))) = Φ (WithLp.toLp 2 (J₁.toEquiv x₁, J₂.toEquiv x₂)))
    (B : BogoliubovData J) (B₁ : BogoliubovData J₁)
    (hU : ∀ (x₁ : ℌ₁) (x₂ : ℌ₂),
      B.U₁ (Φ (WithLp.toLp 2 (x₁, x₂))) = Φ (WithLp.toLp 2 (B₁.U₁ x₁, x₂)))
    (hV : ∀ (x₁ : ℌ₁) (x₂ : ℌ₂),
      B.V₁ (Φ (WithLp.toLp 2 (x₁, x₂))) = Φ (WithLp.toLp 2 (B₁.V₁ x₁, 0))) :
    let E : FockSpace ℌ ≃ₗᵢ[ℂ] HilbertTensor (FockSpace ℌ₁) (FockSpace ℌ₂) :=
      (secondQuantUnitary Φ.symm).trans fockProdEquiv
    ∀ ψ : FockSpace ℌ,
      E ((bogoliubovUnitary B).symm ψ) =
        HilbertTensor.congrIsometry (bogoliubovUnitary B₁).symm
          (LinearIsometryEquiv.refl ℂ (FockSpace ℌ₂)) (E ψ) := by
  intro E
  -- Step 1: Identify `E (B.vacState) = tmulHilbert B₁.vacState (vacuum ℌ₂)`.
  have hUadj : ∀ (x₁ : ℌ₁) (x₂ : ℌ₂),
      B.U₁.adjoint (Φ (WithLp.toLp 2 (x₁, x₂))) = Φ (WithLp.toLp 2 (B₁.U₁.adjoint x₁, x₂)) :=
    fun x₁ x₂ => by
      apply ext_inner_left ℂ; intro y
      set y₁ := (Φ.symm y).ofLp.1
      set y₂ := (Φ.symm y).ofLp.2
      have hy : y = Φ (WithLp.toLp 2 (y₁, y₂)) := (Φ.apply_symm_apply y).symm
      rw [hy, ContinuousLinearMap.adjoint_inner_right, hU, Φ.inner_map_map, Φ.inner_map_map,
        WithLp.prod_inner_apply, WithLp.prod_inner_apply, ContinuousLinearMap.adjoint_inner_right]
  have hVadj : ∀ (x₁ : ℌ₁) (x₂ : ℌ₂),
      B.V₁.adjoint (Φ (WithLp.toLp 2 (x₁, x₂))) = Φ (WithLp.toLp 2 (B₁.V₁.adjoint x₁, 0)) :=
    fun x₁ x₂ => by
      apply ext_inner_left ℂ; intro y
      set y₁ := (Φ.symm y).ofLp.1
      set y₂ := (Φ.symm y).ofLp.2
      have hy : y = Φ (WithLp.toLp 2 (y₁, y₂)) := (Φ.apply_symm_apply y).symm
      rw [hy, ContinuousLinearMap.adjoint_inner_right, hV, Φ.inner_map_map, Φ.inner_map_map,
        WithLp.prod_inner_apply, WithLp.prod_inner_apply]
      simp [ContinuousLinearMap.adjoint_inner_right]
  have hsympInv : ∀ (x₁ : ℌ₁) (x₂ : ℌ₂),
      B.sympInv (Φ (WithLp.toLp 2 (x₁, x₂))) = Φ (WithLp.toLp 2 (B₁.sympInv x₁, x₂)) :=
    fun x₁ x₂ => by
      dsimp only [BogoliubovData.sympInv]
      rw [hUadj, hVadj, hJ, map_zero, ← map_add]
      congr 1; apply WithLp.ofLp_injective 2; ext <;> simp
  have hK₀_phi : ∀ (x₁ : ℌ₁) (x₂ : ℌ₂),
      hsOp J B.K₀ (Φ (WithLp.toLp 2 (x₁, x₂))) = Φ (WithLp.toLp 2 (hsOp J₁ B₁.K₀ x₁, 0)) :=
    fun x₁ x₂ => by
      apply B.U₁_injective
      have hL : B.U₁ (hsOp J B.K₀ (Φ (WithLp.toLp 2 (x₁, x₂)))) = B.V₁ (Φ (WithLp.toLp 2 (x₁, x₂))) := by
        rw [B.hsOp_K₀, mul_apply_eq_comp]
        exact congrArg (fun T : ℌ →L[ℂ] ℌ => T (B.V₁ (Φ (WithLp.toLp 2 (x₁, x₂))))) B.U₁_mul_U₁Inv
      have hR : B₁.U₁ (hsOp J₁ B₁.K₀ x₁) = B₁.V₁ x₁ := by
        rw [B₁.hsOp_K₀, mul_apply_eq_comp]
        exact congrArg (fun T : ℌ₁ →L[ℂ] ℌ₁ => T (B₁.V₁ x₁)) B₁.U₁_mul_U₁Inv
      rw [hL, hV, hU, hR]
  have hvac_eq : E B.vacState = tmulHilbert B₁.vacState (vacuum ℌ₂) := by
    -- Show `E.symm (tmulHilbert B₁.vacState (vacuum ℌ₂))` is a unit vector with same `expVec` ratio!
    set χ : FockSpace ℌ := E.symm (tmulHilbert B₁.vacState (vacuum ℌ₂))
    -- First show `ψ_unnorm := E.symm (tmulHilbert (pairExpState J₁ B₁.K₀ ...) (vacuum ℌ₂))`
    -- satisfies `⟪ψ_unnorm, expVec g⟫ = exp(½ ⟪B.K₀, g ⊗̂ g⟫)`, so `ψ_unnorm = pairExpState J B.K₀ ...`!
    set ψ₁ := pairExpState J₁ B₁.K₀ B₁.isSelfAdjoint_hsOp_K₀ B₁.commutes_hsOp_K₀
      B₁.norm_hsOp_K₀_lt_one
    set ψ := pairExpState J B.K₀ B.isSelfAdjoint_hsOp_K₀ B.commutes_hsOp_K₀ B.norm_hsOp_K₀_lt_one
    have hunnorm : E.symm (tmulHilbert ψ₁ (vacuum ℌ₂)) = ψ := by
      refine lp.ext (funext fun n => ?_)
      refine sector_eq_pairExpSeq_of_inner_expVec (E.symm (tmulHilbert ψ₁ (vacuum ℌ₂))) B.K₀ (fun g => ?_) n
      set g₁ := (Φ.symm g).ofLp.1
      set g₂ := (Φ.symm g).ofLp.2
      have hg : g = Φ (WithLp.toLp 2 (g₁, g₂)) := (Φ.apply_symm_apply g).symm
      have hEg : E (expVec g) = tmulHilbert (expVec g₁) (expVec g₂) := by
        dsimp only [E]
        rw [LinearIsometryEquiv.trans_apply, secondQuantUnitary_expVec, hg,
          LinearIsometryEquiv.symm_apply_apply, fockProdEquiv_expVec]
      rw [← E.inner_map_map, LinearIsometryEquiv.apply_symm_apply, hEg, inner_tmulHilbert,
        inner_pairExpState_expVec, ← expVec_zero, inner_expVec, inner_zero_left, Complex.exp_zero,
        mul_one]
      congr 2
      have hK_inner : ⟪B.K₀, tmulHilbert g g⟫_ℂ = ⟪B₁.K₀, tmulHilbert g₁ g₁⟫_ℂ := by
        calc ⟪B.K₀, tmulHilbert g g⟫_ℂ
            = starRingEnd ℂ ⟪tmulHilbert g g, B.K₀⟫_ℂ := (inner_conj_symm _ _).symm
          _ = starRingEnd ℂ ⟪tmulHilbert g (J.toEquiv (J.toEquiv g)), B.K₀⟫_ℂ := by rw [J.apply_apply]
          _ = starRingEnd ℂ ⟪g, hsOp J B.K₀ (J.toEquiv g)⟫_ℂ := by rw [inner_hsOp_right]
          _ = starRingEnd ℂ ⟪Φ (WithLp.toLp 2 (g₁, g₂)),
                Φ (WithLp.toLp 2 (hsOp J₁ B₁.K₀ (J₁.toEquiv g₁), 0))⟫_ℂ := by
              rw [hg, hJ, hK₀_phi]
          _ = starRingEnd ℂ ⟪g₁, hsOp J₁ B₁.K₀ (J₁.toEquiv g₁)⟫_ℂ := by
              rw [Φ.inner_map_map, WithLp.prod_inner_apply, inner_zero_right, add_zero]
          _ = starRingEnd ℂ ⟪tmulHilbert g₁ (J₁.toEquiv (J₁.toEquiv g₁)), B₁.K₀⟫_ℂ := by
              rw [inner_hsOp_right]
          _ = ⟪B₁.K₀, tmulHilbert g₁ g₁⟫_ℂ := by rw [J₁.apply_apply, inner_conj_symm]
      exact hK_inner.symm
    have hnorm_eq : ‖ψ‖ = ‖ψ₁‖ := by
      rw [← hunnorm, E.symm.norm_map, norm_tmulHilbert, norm_vacuum, mul_one]
    apply E.symm.injective
    rw [LinearIsometryEquiv.symm_apply_apply]
    dsimp only [BogoliubovData.vacState, normPairExpState]
    rw [tmulHilbert_smul_left, map_smul, hunnorm, hnorm_eq]
  -- Step 2: Match both linear maps on `expVec g` via `coherentState (g₁, g₂)`.
  have hclm :
      E.toLinearIsometry.toContinuousLinearMap.comp
        (bogoliubovUnitary B).symm.toLinearIsometry.toContinuousLinearMap =
      (HilbertTensor.congrIsometry (bogoliubovUnitary B₁).symm
        (LinearIsometryEquiv.refl ℂ (FockSpace ℌ₂))).toLinearIsometry.toContinuousLinearMap.comp
        E.toLinearIsometry.toContinuousLinearMap := by
    refine ext_expVec fun g => ?_
    have hexp : expVec g = Complex.exp ((‖g‖ : ℂ) ^ 2 / 2) • coherentState g := by
      rw [coherentState_eq, smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]
    rw [hexp]
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, map_smul]
    congr 1
    set g₁ := (Φ.symm g).ofLp.1
    set g₂ := (Φ.symm g).ofLp.2
    have hg : g = Φ (WithLp.toLp 2 (g₁, g₂)) := (Φ.apply_symm_apply g).symm
    have hE_symm : ∀ z, E.symm z = (secondQuantUnitary Φ.symm).symm (fockProdEquiv.symm z) := fun z => by
      apply E.injective
      dsimp only [E]
      rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.trans_apply,
        LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
    have hE_weyl : ∀ (a₁ : ℌ₁) (a₂ : ℌ₂) (χ₁ : FockSpace ℌ₁) (χ₂ : FockSpace ℌ₂),
        E (weylOp (Φ (WithLp.toLp 2 (a₁, a₂))) (E.symm (tmulHilbert χ₁ χ₂))) =
          tmulHilbert (weylOp a₁ χ₁) (weylOp a₂ χ₂) := fun a₁ a₂ χ₁ χ₂ => by
      rw [hE_symm]
      dsimp only [E]
      rw [LinearIsometryEquiv.trans_apply, secondQuantUnitary_weylOp,
        LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.apply_symm_apply, fockProdEquiv_weylOp]
    have hE_coh : E (coherentState g) = tmulHilbert (coherentState g₁) (coherentState g₂) := by
      have hvac0 : vacuum ℌ = E.symm (tmulHilbert (vacuum ℌ₁) (vacuum ℌ₂)) := by
        apply E.injective
        rw [LinearIsometryEquiv.apply_symm_apply]
        dsimp only [E]
        rw [LinearIsometryEquiv.trans_apply, secondQuantUnitary_vacuum, fockProdEquiv_vacuum]
      rw [coherentState, hg, hvac0, hE_weyl]; rfl
    rw [hE_coh, bogoliubovUnitary_symm_coherentState, hg, hsympInv,
      show B.vacState = E.symm (tmulHilbert B₁.vacState (vacuum ℌ₂)) from by
        rw [← hvac_eq, LinearIsometryEquiv.symm_apply_apply],
      hE_weyl]
    change tmulHilbert (weylOp (B₁.sympInv g₁) B₁.vacState) (weylOp g₂ (vacuum ℌ₂)) =
      HilbertTensor.congrIsometry (bogoliubovUnitary B₁).symm
        (LinearIsometryEquiv.refl ℂ (FockSpace ℌ₂))
        (tmulHilbert (coherentState g₁) (coherentState g₂))
    rw [HilbertTensor.congrIsometry_tmulHilbert, bogoliubovUnitary_symm_coherentState]
    rfl
  intro ψ
  exact congrArg (fun T => T ψ) hclm

end BogoliubovUnitary


end PauliFierzUV.Foundations.Fock
