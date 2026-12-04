import PauliFierzUV.Foundations.Operators.Friedrichs
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Deriv

/-!
# Functional Calculus, Square Roots, Semigroups, and Operator Monotonicity

This file builds the functional calculus of semibounded self-adjoint operators
`T : SelfAdjointOperator H` directly from Mathlib's `CStarAlgebra (H →L[ℂ] H)` and continuous
functional calculus on the bounded resolvent `R = (T - a)⁻¹` (requiring no projection-valued
measures):

- **Square Root & Second Representation Theorem**: `sqrtOp T h0` with domain
  `D(T^{1/2}) = Ran((T + 1)^{-1/2}) = Q(T)`, proving `ofLinearPMap (sqrtOp T h0).toPMap = T.form`,
  `(sqrtOp T h0)^2 = T`, unitary covariance, and the KLMN resolvent factorization.
- **Orthogonal-Complement Inverses**: `invOnOrtho T h0` and `invSqrtOnOrtho T h0` (the inverse of
  `T` and `T^{1/2}` restricted to `(ker T)ᗮ`).
- **Douglas Range Inclusion & Unbounded Löwner–Heinz**: `douglas_range_le`,
  `resolvent_antitone_of_form_le`, `form_le_of_resolvent_le`, `formDomain_eq_of_operatorDomain_eq`,
  and exact-constant `unbounded_lownerHeinz_of_operator_bound`.
- **Heat Semigroup `expNegSemigroup`**: shift-independent definition via `cfc` on `resolvent T a`,
  semigroup law, contractivity/norm identity, smoothing into `D(T)`, strong continuity,
  strong right-derivative at `0⁺`, operator-norm `C²` smoothness on `(0, ∞)`, moment decay
  `‖(T - E)^k e^{-t(T - E)}‖ ≤ (k / (e t))^k`, log-convexity of `t ↦ log ‖e^{-t T} g‖²`, and
  large-`t` strong convergence `e^{t E} e^{-t T} x → P_{ker(T - E)} x`.
-/

noncomputable section

open scoped InnerProductSpace ComplexConjugate CStarAlgebra
open Filter Topology

namespace PauliFierzUV.Foundations.Operators

open SemiboundedForm (FormSpace)

variable {H H₁ H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-! ### Helper C*-Algebra and Continuous Functional Calculus Lemmas -/

lemma linearIsometryEquiv_adjoint (U : H₁ ≃ₗᵢ[ℂ] H₂) :
    U.toLinearIsometry.toContinuousLinearMap.adjoint = U.symm.toLinearIsometry.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪U x, y⟫_ℂ = ⟪x, U.symm y⟫_ℂ
  have h1 := U.inner_map_map x (U.symm y)
  simpa using h1

/-- Conjugation by a unitary `U : H₁ ≃ₗᵢ[ℂ] H₂` as an `ℝ`-linear star-algebra homomorphism
`(H₁ →L[ℂ] H₁) →⋆ₐ[ℝ] (H₂ →L[ℂ] H₂)`. -/
def conjUnitaryStarAlgHom (U : H₁ ≃ₗᵢ[ℂ] H₂) : (H₁ →L[ℂ] H₁) →⋆ₐ[ℝ] (H₂ →L[ℂ] H₂) where
  toFun A := U.toLinearIsometry.toContinuousLinearMap ∘L A ∘L U.symm.toLinearIsometry.toContinuousLinearMap
  map_one' := by
    ext x
    simp
  map_mul' A B := by
    ext x
    simp
  map_zero' := by
    ext x
    simp
  map_add' A B := by
    ext x
    simp
  commutes' r := by
    ext x
    change U ((algebraMap ℝ (H₁ →L[ℂ] H₁) r) (U.symm x)) = (algebraMap ℝ (H₂ →L[ℂ] H₂) r) x
    simp only [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
    rw [← Complex.coe_smul, map_smul, LinearIsometryEquiv.apply_symm_apply, Complex.coe_smul]
  map_star' A := by
    change U.toLinearIsometry.toContinuousLinearMap ∘L A.adjoint ∘L U.symm.toLinearIsometry.toContinuousLinearMap =
      (U.toLinearIsometry.toContinuousLinearMap ∘L A ∘L U.symm.toLinearIsometry.toContinuousLinearMap).adjoint
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      linearIsometryEquiv_adjoint, linearIsometryEquiv_adjoint]
    simp [ContinuousLinearMap.comp_assoc]

lemma conjUnitaryStarAlgHom_isometry (U : H₁ ≃ₗᵢ[ℂ] H₂) :
    Isometry (conjUnitaryStarAlgHom U) := by
  refine AddMonoidHomClass.isometry_of_norm (conjUnitaryStarAlgHom U) fun A => ?_
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x => ?_
    change ‖U (A (U.symm x))‖ ≤ ‖A‖ * ‖x‖
    rw [U.norm_map]
    calc ‖A (U.symm x)‖ ≤ ‖A‖ * ‖U.symm x‖ := A.le_opNorm _
      _ = ‖A‖ * ‖x‖ := by rw [U.symm.norm_map]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    have h1 : ‖A x‖ = ‖(conjUnitaryStarAlgHom U A) (U x)‖ := by
      change ‖A x‖ = ‖U (A (U.symm (U x)))‖
      rw [U.symm_apply_apply, U.norm_map]
    rw [h1]
    calc ‖(conjUnitaryStarAlgHom U A) (U x)‖
        ≤ ‖conjUnitaryStarAlgHom U A‖ * ‖U x‖ := (conjUnitaryStarAlgHom U A).le_opNorm _
      _ = ‖conjUnitaryStarAlgHom U A‖ * ‖x‖ := by rw [U.norm_map]

lemma conjUnitary_cfc (U : H₁ ≃ₗᵢ[ℂ] H₂) (f : ℝ → ℝ) (A : H₁ →L[ℂ] H₁)
    (hA : IsSelfAdjoint A) (hf : ContinuousOn f (spectrum ℝ A)) :
    U.toLinearIsometry.toContinuousLinearMap ∘L cfc f A ∘L U.symm.toLinearIsometry.toContinuousLinearMap =
      cfc f (U.toLinearIsometry.toContinuousLinearMap ∘L A ∘L U.symm.toLinearIsometry.toContinuousLinearMap) := by
  have hcont : Continuous (conjUnitaryStarAlgHom U) :=
    (conjUnitaryStarAlgHom_isometry U).continuous
  have hA' : IsSelfAdjoint (conjUnitaryStarAlgHom U A) := hA.map (conjUnitaryStarAlgHom U)
  exact StarAlgHom.map_cfc (conjUnitaryStarAlgHom U) f A hf hcont hA hA'

lemma spectrum_resolvent_subset_Icc {T : SelfAdjointOperator H} {m a : ℝ}
    (hB : T.toPMap.IsSemiboundedBelow m) (ha : a < m) :
    spectrum ℝ (resolvent T.toPMap (a : ℂ)) ⊆ Set.Icc 0 (m - a)⁻¹ := by
  set R := resolvent T.toPMap (a : ℂ)
  have hRnn : 0 ≤ R := resolvent_real_nonneg T.isSelfAdjoint hB ha
  have hRnorm : ‖R‖ ≤ (m - a)⁻¹ :=
    (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint hB ha).2
  intro r hr
  refine ⟨spectrum_nonneg_of_nonneg hRnn hr, ?_⟩
  by_cases hH : Nontrivial H
  · calc r ≤ ‖r‖ := Real.le_norm_self r
      _ ≤ ‖R‖ := spectrum.norm_le_norm_of_mem hr
      _ ≤ (m - a)⁻¹ := hRnorm
  · rw [not_nontrivial_iff_subsingleton] at hH
    exfalso
    have : IsUnit (algebraMap ℝ (H →L[ℂ] H) r - R) :=
      ⟨⟨algebraMap ℝ (H →L[ℂ] H) r - R, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, rfl⟩
    exact hr this

lemma isSelfAdjoint_cfc_real {A : H →L[ℂ] H} (f : ℝ → ℝ) :
    IsSelfAdjoint (cfc f A) := by
  rw [IsSelfAdjoint, ← cfc_star]
  simp

lemma cfc_commute {A : H →L[ℂ] H} (_hA : IsSelfAdjoint A) (f g : ℝ → ℝ)
    (hf : ContinuousOn f (spectrum ℝ A)) (hg : ContinuousOn g (spectrum ℝ A)) :
    cfc f A * cfc g A = cfc g A * cfc f A := by
  rw [← cfc_mul f g A hf hg, ← cfc_mul g f A hg hf]
  exact cfc_congr fun x _ => mul_comm (f x) (g x)

lemma spectrum_resolvent_neg_one_subset_Icc {T : SelfAdjointOperator H}
    (h0 : T.toPMap.IsSemiboundedBelow 0) :
    spectrum ℝ (resolvent T.toPMap ((-1 : ℝ) : ℂ)) ⊆ Set.Icc 0 1 := by
  have h := spectrum_resolvent_subset_Icc h0 (a := -1) (by norm_num)
  rwa [sub_neg_eq_add, zero_add, inv_one] at h

private lemma isSelfAdjoint_mul_self {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (A * A) := by
  rw [IsSelfAdjoint, star_mul, hA.star_eq]

omit [CompleteSpace H] in
private lemma semiboundedForm_eval_eq_of_eq {q₁ q₂ : SemiboundedForm H} (h : q₁ = q₂)
    {x : H} (hx₁ : x ∈ q₁.domain) (hx₂ : x ∈ q₂.domain) :
    q₁.eval ⟨x, hx₁⟩ = q₂.eval ⟨x, hx₂⟩ := by
  subst h
  rfl

omit [CompleteSpace H] in
private lemma semiboundedForm_toSesq_eq_of_eq {q₁ q₂ : SemiboundedForm H} (h : q₁ = q₂)
    {x y : H} (hx₁ : x ∈ q₁.domain) (hy₁ : y ∈ q₁.domain)
    (hx₂ : x ∈ q₂.domain) (hy₂ : y ∈ q₂.domain) :
    q₁.toSesq ⟨x, hx₁⟩ ⟨y, hy₁⟩ = q₂.toSesq ⟨x, hx₂⟩ ⟨y, hy₂⟩ := by
  subst h
  rfl

lemma resolvent_real_injective {T : SelfAdjointOperator H} {a : ℝ}
    (ha : (a : ℂ) ∈ operatorResolventSet T.toPMap) :
    Function.Injective (resolvent T.toPMap (a : ℂ)) :=
  resolvent_injective ha

private lemma selfAdjoint_apply_eq_of_eq {A B : SelfAdjointOperator H} (h : A = B)
    {x : H} (hxA : x ∈ A.toPMap.domain) (hxB : x ∈ B.toPMap.domain) :
    A.toPMap ⟨x, hxA⟩ = B.toPMap ⟨x, hxB⟩ := by
  subst h
  rfl

omit [CompleteSpace H] in
lemma inner_re_nonneg_of_nonneg {A : H →L[ℂ] H} (hA : 0 ≤ A) (x : H) :
    0 ≤ (⟪x, A x⟫_ℂ).re :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp hA).re_inner_nonneg_right x

lemma le_of_forall_inner_re_le {A B : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (h : ∀ x : H, (⟪x, A x⟫_ℂ).re ≤ (⟪x, B x⟫_ℂ).re) : A ≤ B := by
  rw [ContinuousLinearMap.le_def]
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hB.sub hA), fun x => ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply]
  change 0 ≤ (⟪(B - A) x, x⟫_ℂ).re
  have hsub : (⟪(B - A) x, x⟫_ℂ).re = (⟪x, B x⟫_ℂ).re - (⟪x, A x⟫_ℂ).re := by
    rw [sub_apply, inner_sub_left, Complex.sub_re,
      ← inner_conj_symm (B x) x, ← inner_conj_symm (A x) x,
      Complex.conj_re, Complex.conj_re]
  linarith [h x]

/-! ### Square Root `sqrtOp` and the Second Representation Theorem -/

private lemma sqrt_one_sub_add_sqrt_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 < Real.sqrt (1 - r) + Real.sqrt r := by
  have hsq : (Real.sqrt (1 - r) + Real.sqrt r) ^ 2 ≥ 1 := by
    have h1 : Real.sqrt (1 - r) ^ 2 = 1 - r := Real.sq_sqrt (by linarith)
    have h2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0
    have h3 : 0 ≤ Real.sqrt (1 - r) * Real.sqrt r := by positivity
    nlinarith
  have hnn : 0 ≤ Real.sqrt (1 - r) + Real.sqrt r := by positivity
  nlinarith

private lemma sqrtResolvent_eq_cfc {T : SelfAdjointOperator H}
    (h0 : T.toPMap.IsSemiboundedBelow 0) :
    CFC.sqrt (resolvent T.toPMap ((-1 : ℝ) : ℂ)) = cfc Real.sqrt (resolvent T.toPMap ((-1 : ℝ) : ℂ)) := by
  set R := resolvent T.toPMap ((-1 : ℝ) : ℂ)
  have hRnn : 0 ≤ R := resolvent_real_nonneg T.isSelfAdjoint h0 (by norm_num)
  have hRsa : IsSelfAdjoint R := resolvent_real_isSelfAdjoint T.isSelfAdjoint
    (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint h0 (by norm_num)).1
  have hspec : spectrum ℝ R ⊆ Set.Icc 0 1 := spectrum_resolvent_neg_one_subset_Icc h0
  have hcont : ContinuousOn Real.sqrt (spectrum ℝ R) := Real.continuous_sqrt.continuousOn
  have hnn : 0 ≤ cfc Real.sqrt R := cfc_nonneg fun r _ => Real.sqrt_nonneg r
  apply CFC.sqrt_unique (hb := hnn)
  rw [← cfc_mul Real.sqrt Real.sqrt R hcont hcont]
  calc cfc (fun r => Real.sqrt r * Real.sqrt r) R
      = cfc id R := cfc_congr fun r hr => Real.mul_self_sqrt (hspec hr).1
    _ = R := cfc_id ℝ R

private lemma sqrtResolvent_injective {T : SelfAdjointOperator H}
    (h0 : T.toPMap.IsSemiboundedBelow 0) :
    Function.Injective (CFC.sqrt (resolvent T.toPMap ((-1 : ℝ) : ℂ)) : H →L[ℂ] H) := by
  set R := resolvent T.toPMap ((-1 : ℝ) : ℂ)
  have hres : ((-1 : ℝ) : ℂ) ∈ operatorResolventSet T.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint h0 (by norm_num)).1
  have hRnn : 0 ≤ R := resolvent_real_nonneg T.isSelfAdjoint h0 (by norm_num)
  have hsq : CFC.sqrt R * CFC.sqrt R = R := CFC.sqrt_mul_sqrt_self R hRnn
  intro u v huv
  apply resolvent_real_injective hres
  have hmul : (CFC.sqrt R * CFC.sqrt R) u = (CFC.sqrt R * CFC.sqrt R) v := by
    change CFC.sqrt R (CFC.sqrt R u) = CFC.sqrt R (CFC.sqrt R v)
    rw [huv]
  rwa [hsq] at hmul

private lemma sqrtResolvent_dense_range {T : SelfAdjointOperator H}
    (h0 : T.toPMap.IsSemiboundedBelow 0) :
    Dense (LinearMap.range (CFC.sqrt (resolvent T.toPMap ((-1 : ℝ) : ℂ))).toLinearMap : Set H) := by
  set S := CFC.sqrt (resolvent T.toPMap ((-1 : ℝ) : ℂ))
  have hSsa : IsSelfAdjoint S := by
    change IsSelfAdjoint (CFC.sqrt (resolvent T.toPMap ((-1 : ℝ) : ℂ)))
    rw [sqrtResolvent_eq_cfc h0]
    exact isSelfAdjoint_cfc_real Real.sqrt
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe]
  suffices htop : (LinearMap.range S.toLinearMap).topologicalClosure = ⊤ by
    rw [htop]; rfl
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro y hy
  have hy_ker : y ∈ LinearMap.ker S.adjoint.toLinearMap := by
    have horth : (LinearMap.range S.toLinearMap)ᗮ = LinearMap.ker S.adjoint.toLinearMap :=
      ContinuousLinearMap.orthogonal_range S
    rwa [← horth]
  have hSy : S y = 0 := by
    have h1 : S.adjoint = S := hSsa
    rw [h1] at hy_ker
    exact hy_ker
  exact sqrtResolvent_injective h0 (hSy.trans (map_zero S).symm)

/-- The unbounded nonnegative square root `T^{1/2}` as a `LinearPMap`, with domain
`Ran((T + 1)^{-1/2})` and action `S u ↦ cfc (√(1 - r)) R u`. -/
def sqrtPMap (T : SelfAdjointOperator H) (h0 : T.toPMap.IsSemiboundedBelow 0) : H →ₗ.[ℂ] H :=
  let R := resolvent T.toPMap ((-1 : ℝ) : ℂ)
  let S := CFC.sqrt R
  let B := cfc (fun r : ℝ => Real.sqrt (1 - r)) R
  { domain := LinearMap.range S.toLinearMap
    toFun :=
      { toFun := fun x => B x.2.choose
        map_add' := fun x y => by
          have hinj := sqrtResolvent_injective h0
          have hxy : S (x + y).2.choose = ((x + y : _) : H) := (x + y).2.choose_spec
          have hx : S x.2.choose = (x : H) := x.2.choose_spec
          have hy : S y.2.choose = (y : H) := y.2.choose_spec
          have hu : (x + y).2.choose = x.2.choose + y.2.choose := hinj <| by
            rw [map_add, hxy, hx, hy]
            rfl
          rw [hu, map_add]
        map_smul' := fun c x => by
          have hinj := sqrtResolvent_injective h0
          have hcx : S (c • x).2.choose = ((c • x : _) : H) := (c • x).2.choose_spec
          have hx : S x.2.choose = (x : H) := x.2.choose_spec
          have hu : (c • x).2.choose = c • x.2.choose := hinj <| by
            rw [map_smul, hcx, hx]
            rfl
          rw [hu, map_smul, RingHom.id_apply] } }

lemma sqrtPMap_apply_sqrtResolvent (T : SelfAdjointOperator H)
    (h0 : T.toPMap.IsSemiboundedBelow 0) (u : H) :
    sqrtPMap T h0 ⟨CFC.sqrt (resolvent T.toPMap ((-1 : ℝ) : ℂ)) u, ⟨u, rfl⟩⟩ =
      cfc (fun r : ℝ => Real.sqrt (1 - r)) (resolvent T.toPMap ((-1 : ℝ) : ℂ)) u := by
  change cfc (fun r : ℝ => Real.sqrt (1 - r)) (resolvent T.toPMap ((-1 : ℝ) : ℂ))
    (Exists.choose (⟨u, rfl⟩ : ∃ v, CFC.sqrt (resolvent T.toPMap ((-1 : ℝ) : ℂ)) v =
      CFC.sqrt (resolvent T.toPMap ((-1 : ℝ) : ℂ)) u)) = _
  congr 1
  exact sqrtResolvent_injective h0
    (Exists.choose_spec (⟨u, rfl⟩ : ∃ v, CFC.sqrt (resolvent T.toPMap ((-1 : ℝ) : ℂ)) v =
      CFC.sqrt (resolvent T.toPMap ((-1 : ℝ) : ℂ)) u))

lemma sqrtPMap_isSemiboundedBelow_zero (T : SelfAdjointOperator H)
    (h0 : T.toPMap.IsSemiboundedBelow 0) :
    (sqrtPMap T h0).IsSemiboundedBelow 0 := by
  set R := resolvent T.toPMap ((-1 : ℝ) : ℂ)
  set S := CFC.sqrt R
  set B := cfc (fun r : ℝ => Real.sqrt (1 - r)) R
  have hRsa : IsSelfAdjoint R := resolvent_real_isSelfAdjoint T.isSelfAdjoint
    (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint h0 (by norm_num)).1
  have hSeq : S = cfc Real.sqrt R := sqrtResolvent_eq_cfc h0
  have hSsa : IsSelfAdjoint S := hSeq ▸ isSelfAdjoint_cfc_real Real.sqrt
  have hBsa : IsSelfAdjoint B := isSelfAdjoint_cfc_real _
  have hcontS : ContinuousOn Real.sqrt (spectrum ℝ R) := Real.continuous_sqrt.continuousOn
  have hcontB : ContinuousOn (fun r : ℝ => Real.sqrt (1 - r)) (spectrum ℝ R) := by
    fun_prop
  have hcomm : B * S = S * B := by
    rw [hSeq]
    exact cfc_commute hRsa _ _ hcontB hcontS
  have hSB_nn : 0 ≤ S * B := by
    rw [hSeq, ← cfc_mul Real.sqrt (fun r => Real.sqrt (1 - r)) R hcontS hcontB]
    exact cfc_nonneg fun r _ => by positivity
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · obtain ⟨u, hu⟩ := x.2
    obtain ⟨v, hv⟩ := y.2
    have hx : x = ⟨S u, ⟨u, rfl⟩⟩ := Subtype.ext hu.symm
    have hy : y = ⟨S v, ⟨v, rfl⟩⟩ := Subtype.ext hv.symm
    rw [hx, hy, sqrtPMap_apply_sqrtResolvent, sqrtPMap_apply_sqrtResolvent]
    change ⟪B u, S v⟫_ℂ = ⟪S u, B v⟫_ℂ
    have h1 : ⟪B u, S v⟫_ℂ = ⟪u, (B * S) v⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, show B.adjoint = B from hBsa]
      rfl
    have h2 : ⟪S u, B v⟫_ℂ = ⟪u, (S * B) v⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, show S.adjoint = S from hSsa]
      rfl
    rw [h1, h2, hcomm]
  · obtain ⟨u, hu⟩ := x.2
    have hx : x = ⟨S u, ⟨u, rfl⟩⟩ := Subtype.ext hu.symm
    rw [hx, sqrtPMap_apply_sqrtResolvent, zero_mul]
    change 0 ≤ (⟪S u, B u⟫_ℂ).re
    have h1 : ⟪S u, B u⟫_ℂ = ⟪u, (S * B) u⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, show S.adjoint = S from hSsa]
      rfl
    rw [h1]
    exact inner_re_nonneg_of_nonneg hSB_nn u

lemma sqrtPMap_isSelfAdjoint (T : SelfAdjointOperator H)
    (h0 : T.toPMap.IsSemiboundedBelow 0) :
    IsSelfAdjoint (sqrtPMap T h0) := by
  set R := resolvent T.toPMap ((-1 : ℝ) : ℂ)
  set S := CFC.sqrt R
  set B := cfc (fun r : ℝ => Real.sqrt (1 - r)) R
  have hRsa : IsSelfAdjoint R := resolvent_real_isSelfAdjoint T.isSelfAdjoint
    (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint h0 (by norm_num)).1
  have hspec : spectrum ℝ R ⊆ Set.Icc 0 1 := spectrum_resolvent_neg_one_subset_Icc h0
  have hSeq : S = cfc Real.sqrt R := sqrtResolvent_eq_cfc h0
  have hcontS : ContinuousOn Real.sqrt (spectrum ℝ R) := Real.continuous_sqrt.continuousOn
  have hcontB : ContinuousOn (fun r : ℝ => Real.sqrt (1 - r)) (spectrum ℝ R) := by fun_prop
  have hcontSum : ContinuousOn (fun r : ℝ => Real.sqrt (1 - r) + Real.sqrt r) (spectrum ℝ R) :=
    hcontB.add hcontS
  have hcontInv : ContinuousOn (fun r : ℝ => (Real.sqrt (1 - r) + Real.sqrt r)⁻¹) (spectrum ℝ R) :=
    hcontSum.inv₀ fun r hr => (sqrt_one_sub_add_sqrt_pos (hspec hr).1 (hspec hr).2).ne'
  set G := cfc (fun r : ℝ => (Real.sqrt (1 - r) + Real.sqrt r)⁻¹) R
  have hBG : (B + S) * G = 1 := by
    rw [hSeq, ← cfc_add R _ _ hcontB hcontS, ← cfc_mul _ _ R hcontSum hcontInv]
    calc cfc (fun r => (Real.sqrt (1 - r) + Real.sqrt r) *
            (Real.sqrt (1 - r) + Real.sqrt r)⁻¹) R
        = cfc (fun _ => (1 : ℝ)) R := cfc_congr fun r hr =>
            mul_inv_cancel₀ (sqrt_one_sub_add_sqrt_pos (hspec hr).1 (hspec hr).2).ne'
      _ = 1 := cfc_const_one ℝ R
  refine isSelfAdjoint_of_range_subReal_eq_top (sqrtPMap_isSemiboundedBelow_zero T h0).1 (-1) ?_
  rw [Submodule.eq_top_iff']
  intro y
  refine ⟨⟨S (G y), ⟨G y, rfl⟩⟩, ?_⟩
  change sqrtPMap T h0 ⟨S (G y), ⟨G y, rfl⟩⟩ - ((-1 : ℝ) : ℂ) • S (G y) = y
  rw [sqrtPMap_apply_sqrtResolvent, Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul,
    sub_neg_eq_add]
  have happly : B (G y) + S (G y) = y := by
    have h1 := congrArg (fun L : H →L[ℂ] H => L y) hBG
    simpa [add_apply] using h1
  simpa [B, S, R] using happly

/-- The nonnegative self-adjoint square root `T^{1/2}` of a nonnegative self-adjoint operator `T`. -/
def sqrtOp (T : SelfAdjointOperator H) (h0 : T.toPMap.IsSemiboundedBelow 0) :
    SelfAdjointOperator H where
  toPMap := sqrtPMap T h0
  isSelfAdjoint := sqrtPMap_isSelfAdjoint T h0

lemma sqrtOp_domain_eq_range_sqrtResolvent (T : SelfAdjointOperator H)
    (h0 : T.toPMap.IsSemiboundedBelow 0) :
    (sqrtOp T h0).toPMap.domain =
      LinearMap.range (CFC.sqrt (resolvent T.toPMap ((-1 : ℝ) : ℂ))).toLinearMap := rfl

lemma sqrtOp_apply_sqrtResolvent (T : SelfAdjointOperator H)
    (h0 : T.toPMap.IsSemiboundedBelow 0) (u : H) :
    (sqrtOp T h0).toPMap ⟨CFC.sqrt (resolvent T.toPMap ((-1 : ℝ) : ℂ)) u, ⟨u, rfl⟩⟩ =
      cfc (fun r : ℝ => Real.sqrt (1 - r)) (resolvent T.toPMap ((-1 : ℝ) : ℂ)) u :=
  sqrtPMap_apply_sqrtResolvent T h0 u

lemma sqrtOp_isSemiboundedBelow_zero (T : SelfAdjointOperator H)
    (h0 : T.toPMap.IsSemiboundedBelow 0) :
    (sqrtOp T h0).toPMap.IsSemiboundedBelow 0 :=
  sqrtPMap_isSemiboundedBelow_zero T h0

private lemma sqrt_B_sq_add_S_sq {T : SelfAdjointOperator H}
    (h0 : T.toPMap.IsSemiboundedBelow 0) :
    let R := resolvent T.toPMap ((-1 : ℝ) : ℂ)
    let S := CFC.sqrt R
    let B := cfc (fun r : ℝ => Real.sqrt (1 - r)) R
    B * B = 1 - R ∧ B * B + S * S = 1 := by
  intro R S B
  have hRnn : 0 ≤ R := resolvent_real_nonneg T.isSelfAdjoint h0 (by norm_num)
  have hRsa : IsSelfAdjoint R := resolvent_real_isSelfAdjoint T.isSelfAdjoint
    (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint h0 (by norm_num)).1
  have hspec : spectrum ℝ R ⊆ Set.Icc 0 1 := spectrum_resolvent_neg_one_subset_Icc h0
  have hcontB : ContinuousOn (fun r : ℝ => Real.sqrt (1 - r)) (spectrum ℝ R) := by fun_prop
  have hBB : B * B = 1 - R := by
    rw [← cfc_mul _ _ R hcontB hcontB]
    calc cfc (fun r => Real.sqrt (1 - r) * Real.sqrt (1 - r)) R
        = cfc (fun r => 1 - r) R := cfc_congr fun r hr => Real.mul_self_sqrt (by linarith [(hspec hr).2])
      _ = 1 - R := by
          rw [cfc_sub (fun _ => (1 : ℝ)) (fun r => r) R continuousOn_const continuousOn_id,
            cfc_const_one ℝ R, cfc_id' ℝ R]
  refine ⟨hBB, ?_⟩
  rw [hBB, CFC.sqrt_mul_sqrt_self R hRnn, sub_add_cancel]

/-- `(T^{1/2})^2 = T`: both domain and action agree identically. -/
theorem sqrtOp_sq_iff (T : SelfAdjointOperator H) (h0 : T.toPMap.IsSemiboundedBelow 0) (x : H) :
    x ∈ T.toPMap.domain ↔
      ∃ hx : x ∈ (sqrtOp T h0).toPMap.domain,
        (sqrtOp T h0).toPMap ⟨x, hx⟩ ∈ (sqrtOp T h0).toPMap.domain := by
  set R := resolvent T.toPMap ((-1 : ℝ) : ℂ)
  set S := CFC.sqrt R
  set B := cfc (fun r : ℝ => Real.sqrt (1 - r)) R
  have hres : ((-1 : ℝ) : ℂ) ∈ operatorResolventSet T.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint h0 (by norm_num)).1
  have hRnn : 0 ≤ R := resolvent_real_nonneg T.isSelfAdjoint h0 (by norm_num)
  have hRsa : IsSelfAdjoint R := resolvent_real_isSelfAdjoint T.isSelfAdjoint hres
  have hSS : S * S = R := CFC.sqrt_mul_sqrt_self R hRnn
  have hSeq : S = cfc Real.sqrt R := sqrtResolvent_eq_cfc h0
  have hcomm : B * S = S * B := by
    rw [hSeq]
    exact cfc_commute hRsa _ _ (by fun_prop) Real.continuous_sqrt.continuousOn
  have ⟨hBB, hBBSS⟩ := sqrt_B_sq_add_S_sq h0
  constructor
  · intro hxT
    set w : H := T.toPMap ⟨x, hxT⟩ - ((-1 : ℝ) : ℂ) • x
    have hRw : R w = x := resolvent_subScalar_apply hres ⟨x, hxT⟩
    have hxS : S (S w) = x := by
      have := congrArg (fun L : H →L[ℂ] H => L w) hSS
      simpa [hRw] using this
    refine ⟨⟨S w, hxS⟩, ?_⟩
    have hval : (sqrtOp T h0).toPMap ⟨x, ⟨S w, hxS⟩⟩ = B (S w) := by
      have heq : (⟨x, ⟨S w, hxS⟩⟩ : (sqrtOp T h0).toPMap.domain) = ⟨S (S w), ⟨S w, rfl⟩⟩ :=
        Subtype.ext hxS.symm
      rw [heq, sqrtOp_apply_sqrtResolvent]
    rw [hval]
    have hBS : B (S w) = S (B w) := congrArg (fun L : H →L[ℂ] H => L w) hcomm
    exact ⟨B w, hBS.symm⟩
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    have hBu : B u = S v := by
      have heq : (⟨x, ⟨u, hu⟩⟩ : (sqrtOp T h0).toPMap.domain) = ⟨S u, ⟨u, rfl⟩⟩ :=
        Subtype.ext hu.symm
      rw [heq, sqrtOp_apply_sqrtResolvent] at hv
      exact hv.symm
    have h1 : u = S (B v + S u) := by
      have hsum : B (B u) + S (S u) = u := by
        have h' : (B * B + S * S) u = (1 : H →L[ℂ] H) u := congrArg (fun L : H →L[ℂ] H => L u) hBBSS
        exact h'
      have hBS : B (S v) = S (B v) := congrArg (fun L : H →L[ℂ] H => L v) hcomm
      have hBBu : B (B u) = S (B v) := by rw [hBu, hBS]
      calc u = B (B u) + S (S u) := hsum.symm
        _ = S (B v) + S (S u) := by rw [hBBu]
        _ = S (B v + S u) := (map_add S (B v) (S u)).symm
    have hxR : x = R (B v + S u) := by
      have hu' : S u = x := hu
      calc x = S u := hu'.symm
        _ = S (S (B v + S u)) := congrArg S h1
        _ = R (B v + S u) := congrArg (fun L : H →L[ℂ] H => L (B v + S u)) hSS
    rw [hxR]
    exact resolvent_mem_domain hres (B v + S u)

theorem sqrtOp_sq_apply (T : SelfAdjointOperator H) (h0 : T.toPMap.IsSemiboundedBelow 0)
    (x : T.toPMap.domain) :
    (sqrtOp T h0).toPMap
      ⟨(sqrtOp T h0).toPMap ⟨x.1, ((sqrtOp_sq_iff T h0 x.1).mp x.2).choose⟩,
        ((sqrtOp_sq_iff T h0 x.1).mp x.2).choose_spec⟩ = T.toPMap x := by
  set R := resolvent T.toPMap ((-1 : ℝ) : ℂ)
  set S := CFC.sqrt R
  set B := cfc (fun r : ℝ => Real.sqrt (1 - r)) R
  have hres : ((-1 : ℝ) : ℂ) ∈ operatorResolventSet T.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint h0 (by norm_num)).1
  have hRnn : 0 ≤ R := resolvent_real_nonneg T.isSelfAdjoint h0 (by norm_num)
  have hRsa : IsSelfAdjoint R := resolvent_real_isSelfAdjoint T.isSelfAdjoint hres
  have hSS : S * S = R := CFC.sqrt_mul_sqrt_self R hRnn
  have hSeq : S = cfc Real.sqrt R := sqrtResolvent_eq_cfc h0
  have hcomm : B * S = S * B := by
    rw [hSeq]
    exact cfc_commute hRsa _ _ (by fun_prop) Real.continuous_sqrt.continuousOn
  have ⟨hBB, _⟩ := sqrt_B_sq_add_S_sq h0
  set w : H := T.toPMap x - ((-1 : ℝ) : ℂ) • (x : H)
  have hRw : R w = (x : H) := resolvent_subScalar_apply hres x
  have hxS : S (S w) = (x : H) := by
    have := congrArg (fun L : H →L[ℂ] H => L w) hSS
    simpa [hRw] using this
  have h1 : (sqrtOp T h0).toPMap ⟨x.1, ((sqrtOp_sq_iff T h0 x.1).mp x.2).choose⟩ = S (B w) := by
    have heq : (⟨x.1, ((sqrtOp_sq_iff T h0 x.1).mp x.2).choose⟩ : (sqrtOp T h0).toPMap.domain) =
        ⟨S (S w), ⟨S w, rfl⟩⟩ := Subtype.ext hxS.symm
    rw [heq, sqrtOp_apply_sqrtResolvent]
    exact congrArg (fun L : H →L[ℂ] H => L w) hcomm
  have h2 : (⟨(sqrtOp T h0).toPMap ⟨x.1, ((sqrtOp_sq_iff T h0 x.1).mp x.2).choose⟩,
      ((sqrtOp_sq_iff T h0 x.1).mp x.2).choose_spec⟩ : (sqrtOp T h0).toPMap.domain) =
      ⟨S (B w), ⟨B w, rfl⟩⟩ := Subtype.ext h1
  rw [h2, sqrtOp_apply_sqrtResolvent]
  have hBBw : B (B w) = w - R w := congrArg (fun L : H →L[ℂ] H => L w) hBB
  rw [hBBw, hRw]
  dsimp [w]
  rw [neg_smul, one_smul, sub_neg_eq_add, add_sub_cancel_right]

/-- **Second Representation Theorem**: for any nonnegative self-adjoint operator `T`,
the closed form `q_S(x, y) = ⟪T^{1/2} x, T^{1/2} y⟫` coincides identically with `T.form`. -/
theorem ofLinearPMap_sqrtOp_eq_form (T : SelfAdjointOperator H)
    (h0 : T.toPMap.IsSemiboundedBelow 0) :
    SemiboundedForm.ofLinearPMap (sqrtOp T h0).toPMap = T.form ⟨0, h0⟩ := by
  set R := resolvent T.toPMap ((-1 : ℝ) : ℂ)
  set S := CFC.sqrt R
  set B := cfc (fun r : ℝ => Real.sqrt (1 - r)) R
  set qS := SemiboundedForm.ofLinearPMap (sqrtOp T h0).toPMap
  have hres : ((-1 : ℝ) : ℂ) ∈ operatorResolventSet T.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint h0 (by norm_num)).1
  have hRnn : 0 ≤ R := resolvent_real_nonneg T.isSelfAdjoint h0 (by norm_num)
  have hRsa : IsSelfAdjoint R := resolvent_real_isSelfAdjoint T.isSelfAdjoint hres
  have hSsa : IsSelfAdjoint S := by
    change IsSelfAdjoint (CFC.sqrt (resolvent T.toPMap ((-1 : ℝ) : ℂ)))
    rw [sqrtResolvent_eq_cfc h0]
    exact isSelfAdjoint_cfc_real Real.sqrt
  have hBsa : IsSelfAdjoint B := isSelfAdjoint_cfc_real _
  have hSS : S * S = R := CFC.sqrt_mul_sqrt_self R hRnn
  have ⟨_, hBBSS⟩ := sqrt_B_sq_add_S_sq h0
  have hqS_closed : qS.IsClosed := SemiboundedForm.ofLinearPMap_isClosed (sqrtOp T h0).isClosed
  have hle : T.toPMap.domain ≤ qS.domain := fun x hx => ((sqrtOp_sq_iff T h0 x).mp hx).choose
  -- Show `T.toPMap.domain` is a form core of `qS` via the isometry `u ↦ S u` from `H` to `FormSpace qS 1`
  have hqS_core : qS.HasFormCore T.toPMap.domain := by
    have hγ : qS.IsCoerciveShift 1 := fun x => by
      have hnn : 0 ≤ qS.eval x := by
        change 0 ≤ (⟪(sqrtOp T h0).toPMap x, (sqrtOp T h0).toPMap x⟫_ℂ).re
        have hsq : (⟪(sqrtOp T h0).toPMap x, (sqrtOp T h0).toPMap x⟫_ℂ).re =
            ‖(sqrtOp T h0).toPMap x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
        rw [hsq]
        positivity
      linarith
    rw [SemiboundedForm.hasFormCore_iff_of_shift hγ]
    refine ⟨hle, ?_⟩
    rw [Metric.dense_iff]
    intro x ε hε
    obtain ⟨u, hu⟩ := x.val.2
    have hdense := Metric.dense_iff.mp (sqrtResolvent_dense_range h0) u ε hε
    obtain ⟨w, hw_dist, ⟨v, rfl⟩⟩ := hdense
    have hSw_mem : S (S v) ∈ T.toPMap.domain := by
      have h1 : S (S v) = R v := congrArg (fun L : H →L[ℂ] H => L v) hSS
      rw [h1]
      exact resolvent_mem_domain hres v
    refine ⟨⟨⟨S (S v), hle hSw_mem⟩⟩, ?_, hSw_mem⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hnorm_eq : ∀ z : H, ‖(⟨⟨S z, ⟨z, rfl⟩⟩⟩ : FormSpace qS 1 hγ)‖ = ‖z‖ := fun z => by
      have hsq : ‖(⟨⟨S z, ⟨z, rfl⟩⟩⟩ : FormSpace qS 1 hγ)‖ ^ 2 = ‖z‖ ^ 2 := by
        rw [FormSpace.norm_sq_eq]
        change (⟪(sqrtOp T h0).toPMap ⟨S z, ⟨z, rfl⟩⟩, (sqrtOp T h0).toPMap ⟨S z, ⟨z, rfl⟩⟩⟫_ℂ).re +
          1 * ‖S z‖ ^ 2 = ‖z‖ ^ 2
        rw [sqrtOp_apply_sqrtResolvent, one_mul]
        change (⟪B z, B z⟫_ℂ).re + ‖S z‖ ^ 2 = ‖z‖ ^ 2
        have hS_sq : (⟪S z, S z⟫_ℂ).re = ‖S z‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (S z)
        have hz_sq : (⟪z, z⟫_ℂ).re = ‖z‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) z
        rw [← hS_sq, ← Complex.add_re]
        have h1 : ⟪B z, B z⟫_ℂ = ⟪z, (B * B) z⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right, show B.adjoint = B from hBsa]; rfl
        have h2 : ⟪S z, S z⟫_ℂ = ⟪z, (S * S) z⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right, show S.adjoint = S from hSsa]; rfl
        rw [h1, h2, ← inner_add_right]
        have h3 : (B * B) z + (S * S) z = z := by
          have h' : (B * B + S * S) z = (1 : H →L[ℂ] H) z := congrArg (fun L : H →L[ℂ] H => L z) hBBSS
          exact h'
        rw [h3, hz_sq]
      nlinarith [norm_nonneg (⟨⟨S z, ⟨z, rfl⟩⟩⟩ : FormSpace qS 1 hγ), norm_nonneg z]
    have hdiff : (⟨⟨S (S v), hle hSw_mem⟩⟩ : FormSpace qS 1 hγ) - x =
        ⟨⟨S (S v - u), ⟨S v - u, rfl⟩⟩⟩ := by
      ext
      change S (S v) - (x.val : H) = S (S v - u)
      have hu' : S u = (x.val : H) := hu
      rw [map_sub, hu']
    rw [hdiff, hnorm_eq (S v - u), ← dist_eq_norm]
    exact hw_dist
  refine SemiboundedForm.eq_of_hasFormCore_eq hqS_closed (T.form_isClosed ⟨0, h0⟩)
    hqS_core (T.form_hasFormCore_domain ⟨0, h0⟩) fun x => ?_
  rw [T.form_eval_domain ⟨0, h0⟩ x]
  change (⟪(sqrtOp T h0).toPMap ⟨x.1, hle x.2⟩, (sqrtOp T h0).toPMap ⟨x.1, hle x.2⟩⟫_ℂ).re =
    (⟪(x : H), T.toPMap x⟫_ℂ).re
  have hsym := (sqrtOp T h0).isSymmetric
  have hsq_mem := ((sqrtOp_sq_iff T h0 x.1).mp x.2).choose_spec
  have hsym_eq := hsym ⟨x.1, hle x.2⟩ ⟨(sqrtOp T h0).toPMap ⟨x.1, hle x.2⟩, hsq_mem⟩
  rw [hsym_eq, sqrtOp_sq_apply T h0 x]

theorem sqrtOp_domain_eq_form_domain (T : SelfAdjointOperator H)
    (h0 : T.toPMap.IsSemiboundedBelow 0) :
    (sqrtOp T h0).toPMap.domain = (T.form ⟨0, h0⟩).domain :=
  congrArg SemiboundedForm.domain (ofLinearPMap_sqrtOp_eq_form T h0)

theorem norm_sqrtOp_sq_eq_form_eval (T : SelfAdjointOperator H)
    (h0 : T.toPMap.IsSemiboundedBelow 0) (x : (sqrtOp T h0).toPMap.domain) :
    ‖(sqrtOp T h0).toPMap x‖ ^ 2 =
      (T.form ⟨0, h0⟩).eval ⟨x.1, (sqrtOp_domain_eq_form_domain T h0) ▸ x.2⟩ := by
  have heq := ofLinearPMap_sqrtOp_eq_form T h0
  have h1 : (SemiboundedForm.ofLinearPMap (sqrtOp T h0).toPMap).eval x =
      ‖(sqrtOp T h0).toPMap x‖ ^ 2 := by
    change (⟪(sqrtOp T h0).toPMap x, (sqrtOp T h0).toPMap x⟫_ℂ).re = _
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [← h1]
  exact semiboundedForm_eval_eq_of_eq heq x.2 _

theorem inner_sqrtOp_eq_form_toSesq (T : SelfAdjointOperator H)
    (h0 : T.toPMap.IsSemiboundedBelow 0) (x y : (sqrtOp T h0).toPMap.domain) :
    ⟪(sqrtOp T h0).toPMap x, (sqrtOp T h0).toPMap y⟫_ℂ =
      (T.form ⟨0, h0⟩).toSesq
        ⟨x.1, (sqrtOp_domain_eq_form_domain T h0) ▸ x.2⟩
        ⟨y.1, (sqrtOp_domain_eq_form_domain T h0) ▸ y.2⟩ :=
  semiboundedForm_toSesq_eq_of_eq (ofLinearPMap_sqrtOp_eq_form T h0) x.2 y.2 _ _

theorem sqrtOp_conjUnitary (U : H₁ ≃ₗᵢ[ℂ] H₂) (T : SelfAdjointOperator H₁)
    (h0 : T.toPMap.IsSemiboundedBelow 0) :
    (sqrtOp T h0).conjUnitary U =
      sqrtOp (T.conjUnitary U) (conjUnitary_isSemiboundedBelow U h0) := by
  have h0' := conjUnitary_isSemiboundedBelow U h0
  set R₁ := resolvent T.toPMap ((-1 : ℝ) : ℂ)
  set R₂ := resolvent (T.conjUnitary U).toPMap ((-1 : ℝ) : ℂ)
  have hres₁ : ((-1 : ℝ) : ℂ) ∈ operatorResolventSet T.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint h0 (by norm_num)).1
  have hR₁sa : IsSelfAdjoint R₁ := resolvent_real_isSelfAdjoint T.isSelfAdjoint hres₁
  have hR₂ : R₂ = U.toLinearIsometry.toContinuousLinearMap ∘L R₁ ∘L U.symm.toLinearIsometry.toContinuousLinearMap :=
    resolvent_conjUnitary U T.toPMap hres₁
  have hS : CFC.sqrt R₂ =
      U.toLinearIsometry.toContinuousLinearMap ∘L CFC.sqrt R₁ ∘L U.symm.toLinearIsometry.toContinuousLinearMap := by
    change CFC.sqrt (resolvent (T.conjUnitary U).toPMap ((-1 : ℝ) : ℂ)) =
      U.toLinearIsometry.toContinuousLinearMap ∘L CFC.sqrt (resolvent T.toPMap ((-1 : ℝ) : ℂ)) ∘L
        U.symm.toLinearIsometry.toContinuousLinearMap
    rw [sqrtResolvent_eq_cfc h0', sqrtResolvent_eq_cfc h0]
    change cfc Real.sqrt R₂ = _
    rw [hR₂]
    exact (conjUnitary_cfc U Real.sqrt R₁ hR₁sa Real.continuous_sqrt.continuousOn).symm
  have hB : cfc (fun r : ℝ => Real.sqrt (1 - r)) R₂ =
      U.toLinearIsometry.toContinuousLinearMap ∘L cfc (fun r : ℝ => Real.sqrt (1 - r)) R₁ ∘L
        U.symm.toLinearIsometry.toContinuousLinearMap := by
    rw [hR₂]
    exact (conjUnitary_cfc U (fun r : ℝ => Real.sqrt (1 - r)) R₁ hR₁sa (by fun_prop)).symm
  ext : 1
  refine LinearPMap.ext ?_ ?_
  · ext y
    simp only [SelfAdjointOperator.conjUnitary, LinearPMap.conjUnitary,
      sqrtOp_domain_eq_range_sqrtResolvent, Submodule.mem_map, LinearMap.mem_range,
      ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      refine ⟨U u, ?_⟩
      change CFC.sqrt R₂ (U u) = U (CFC.sqrt R₁ u)
      rw [hS]
      simp
    · rintro ⟨v, rfl⟩
      refine ⟨CFC.sqrt R₁ (U.symm v), ⟨U.symm v, rfl⟩, ?_⟩
      change U (CFC.sqrt R₁ (U.symm v)) = CFC.sqrt R₂ v
      rw [hS]
      simp
  · intro x hx₁ hx₂
    have hx₂' := hx₂
    obtain ⟨v, hv⟩ := hx₂'
    have h1 : x = U (CFC.sqrt R₁ (U.symm v)) := by
      rw [← hv]
      change CFC.sqrt R₂ v = U (CFC.sqrt R₁ (U.symm v))
      rw [hS]
      simp
    have hLHS : ((sqrtOp T h0).conjUnitary U).toPMap ⟨x, hx₁⟩ =
        U ((sqrtOp T h0).toPMap ⟨CFC.sqrt R₁ (U.symm v), ⟨U.symm v, rfl⟩⟩) := by
      have hmk : (⟨x, hx₁⟩ : ((sqrtOp T h0).conjUnitary U).toPMap.domain) =
          ⟨U (CFC.sqrt R₁ (U.symm v)), conjUnitary_mem U (sqrtOp T h0).toPMap ⟨U.symm v, rfl⟩⟩ :=
        Subtype.ext h1
      rw [hmk]
      exact conjUnitary_apply U (sqrtOp T h0).toPMap ⟨CFC.sqrt R₁ (U.symm v), ⟨U.symm v, rfl⟩⟩
    have hRHS : (sqrtOp (T.conjUnitary U) h0').toPMap ⟨x, hx₂⟩ =
        cfc (fun r : ℝ => Real.sqrt (1 - r)) R₂ v := by
      have hmk : (⟨x, hx₂⟩ : (sqrtOp (T.conjUnitary U) h0').toPMap.domain) =
          ⟨CFC.sqrt (resolvent (T.conjUnitary U).toPMap ((-1 : ℝ) : ℂ)) v, ⟨v, rfl⟩⟩ :=
        Subtype.ext hv.symm
      rw [hmk]
      exact sqrtOp_apply_sqrtResolvent (T.conjUnitary U) h0' v
    rw [hLHS, hRHS]
    dsimp only [R₁]
    rw [sqrtOp_apply_sqrtResolvent]
    change U (cfc (fun r : ℝ => Real.sqrt (1 - r)) R₁ (U.symm v)) =
      cfc (fun r : ℝ => Real.sqrt (1 - r)) R₂ v
    rw [hB]
    simp

/-! ### KLMN Shifted Resolvent Factorization -/

lemma SelfAdjointOperator.form_eval_nonneg (T : SelfAdjointOperator H)
    (h0 : T.toPMap.IsSemiboundedBelow 0) (x : (T.form ⟨0, h0⟩).domain) :
    (0 : ℝ) * ‖(x : H)‖ ^ 2 ≤ (T.form ⟨0, h0⟩).eval x := by
  rw [zero_mul]
  have hx : x.1 ∈ (sqrtOp T h0).toPMap.domain := (sqrtOp_domain_eq_form_domain T h0).symm ▸ x.2
  have hnorm : ‖(sqrtOp T h0).toPMap ⟨x.1, hx⟩‖ ^ 2 = (T.form ⟨0, h0⟩).eval x :=
    norm_sqrtOp_sq_eq_form_eval T h0 ⟨x.1, hx⟩
  linarith [sq_nonneg ‖(sqrtOp T h0).toPMap ⟨x.1, hx⟩‖]

/-- **KLMN Resolvent Factorization**: for `T ≥ 0` and a form-bounded symmetric perturbation `v`
with `|(v x x).re| ≤ a * (T.form).eval x + b * ‖x‖²` (`0 ≤ a < 1`, `0 ≤ b`), for any shift
`μ > b / (1 - a)` (with `μ > 0`), letting `S_μ := (T + μ)^{-1/2}`, the pullback `K` of `v` along
`S_μ` is bounded with `‖K‖ < 1` and `(T ∔ v + μ)⁻¹ = S_μ ∘ (1 + K)⁻¹ ∘ S_μ`. -/
theorem shiftedResolvent_formSum {T : SelfAdjointOperator H}
    (h0 : T.toPMap.IsSemiboundedBelow 0)
    (v : (T.form ⟨0, h0⟩).domain →ₗ⋆[ℂ] (T.form ⟨0, h0⟩).domain →ₗ[ℂ] ℂ)
    (hv_herm : ∀ x y, starRingEnd ℂ (v x y) = v y x)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b)
    (hv_bdd : ∀ x : (T.form ⟨0, h0⟩).domain,
      |(v x x).re| ≤ a * (T.form ⟨0, h0⟩).eval x + b * ‖(x : H)‖ ^ 2)
    {μ : ℝ} (hμ_pos : 0 < μ) (hμ : b < (1 - a) * μ) :
    let Rμ := shiftedResolvent T.toPMap μ
    let Sμ := CFC.sqrt Rμ
    ∃ (K : H →L[ℂ] H) (hK : ‖K‖ < 1),
      IsSelfAdjoint K ∧
      (∀ u w : H, ∃ hu : Sμ u ∈ (T.form ⟨0, h0⟩).domain, ∃ hw : Sμ w ∈ (T.form ⟨0, h0⟩).domain,
        ⟪u, K w⟫_ℂ = v ⟨Sμ u, hu⟩ ⟨Sμ w, hw⟩) ∧
      shiftedResolvent
        (formSum T ⟨0, h0⟩ (T.form_eval_nonneg h0) v hv_herm ha0 ha1 hb
          (fun x => by simpa using hv_bdd x)).toPMap μ =
        Sμ ∘L (↑(Units.oneSub (-K) (by simpa using hK))⁻¹ : H →L[ℂ] H) ∘L Sμ := by
  intro Rμ Sμ
  let q := T.form ⟨0, h0⟩
  have hbd0 : ∀ x : (T.form ⟨0, h0⟩).domain,
      |(v x x).re| ≤ a * ((T.form ⟨0, h0⟩).eval x - 0 * ‖(x : H)‖ ^ 2) + b * ‖(x : H)‖ ^ 2 :=
    fun x => by simpa using hv_bdd x
  set Tv := formSum T ⟨0, h0⟩ (T.form_eval_nonneg h0) v hv_herm ha0 ha1 hb hbd0
  have hresμ : (-(μ : ℝ) : ℂ) ∈ operatorResolventSet T.toPMap := by
    simpa using (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint h0 (a := -μ) (by linarith)).1
  have hRμ_nn : 0 ≤ Rμ := by
    simpa [Rμ, shiftedResolvent, Complex.ofReal_neg] using
      resolvent_real_nonneg T.isSelfAdjoint h0 (a := -μ) (by linarith)
  have hRμ_sa : IsSelfAdjoint Rμ := by
    simpa [Rμ, shiftedResolvent, Complex.ofReal_neg] using
      resolvent_real_isSelfAdjoint T.isSelfAdjoint (a := -μ) (by simpa [Complex.ofReal_neg] using hresμ)
  have hSμ_nn : 0 ≤ Sμ := CFC.sqrt_nonneg Rμ
  have hSμ_sa : IsSelfAdjoint Sμ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hSμ_nn).isSymmetric
  -- Show `Sμ = S₁ * G` and `(q + μ)(Sμ u, Sμ w) = ⟪u, w⟫` directly via `cfc`!
  set R1 := resolvent T.toPMap ((-1 : ℝ) : ℂ)
  have hres1 : ((-1 : ℝ) : ℂ) ∈ operatorResolventSet T.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint h0 (by norm_num)).1
  have hspec1 : spectrum ℝ R1 ⊆ Set.Icc 0 1 := spectrum_resolvent_neg_one_subset_Icc h0
  have hR1sa : IsSelfAdjoint R1 := resolvent_real_isSelfAdjoint T.isSelfAdjoint hres1
  have hden_pos : ∀ r ∈ spectrum ℝ R1, 0 < 1 + (μ - 1) * r := fun r hr => by
    have ⟨hr0, hr1⟩ := hspec1 hr
    by_cases hμ1 : 1 ≤ μ
    · nlinarith
    · nlinarith
  have hq_nn : ∀ x : q.domain, 0 ≤ q.eval x := fun x => by simpa using T.form_eval_nonneg h0 x
  have hSμ_eq_cfc : Sμ = cfc Real.sqrt Rμ := by
    have hspec : spectrum ℝ Rμ ⊆ Set.Icc 0 (0 - (-μ))⁻¹ := by
      simpa [Rμ, shiftedResolvent] using spectrum_resolvent_subset_Icc h0 (a := -μ) (by linarith)
    apply CFC.sqrt_unique (hb := cfc_nonneg fun r _ => Real.sqrt_nonneg r)
    rw [← cfc_mul Real.sqrt Real.sqrt Rμ Real.continuous_sqrt.continuousOn
      Real.continuous_sqrt.continuousOn]
    calc cfc (fun r => Real.sqrt r * Real.sqrt r) Rμ
        = cfc id Rμ := cfc_congr fun r hr => Real.mul_self_sqrt (hspec hr).1
      _ = Rμ := cfc_id ℝ Rμ
  have hRμ_eq_R1 : Rμ =
      cfc (fun r : ℝ => r / (1 + (μ - 1) * r)) R1 := by
    have h1st := resolvent_sub_resolvent hres1 hresμ
    have hprod : Rμ * (1 + (μ - 1) • R1) = R1 := by
      have hcomm : R1 * Rμ = Rμ * R1 := resolvent_commute hres1 hresμ
      have hsub : R1 - Rμ = ((μ - 1 : ℝ) : ℂ) • (Rμ * R1) := by
        rw [← hcomm]
        have hc : ((-1 : ℝ) : ℂ) - (-(μ : ℝ) : ℂ) = ((μ - 1 : ℝ) : ℂ) := by push_cast; ring
        rw [← hc]
        exact h1st
      have hsubR : R1 - Rμ = (μ - 1) • (Rμ * R1) := by
        rw [hsub]; exact Complex.coe_smul (μ - 1) (Rμ * R1)
      calc Rμ * (1 + (μ - 1) • R1)
          = Rμ + (μ - 1) • (Rμ * R1) := by rw [mul_add, mul_one, mul_smul_comm]
        _ = Rμ + (R1 - Rμ) := by rw [← hsubR]
        _ = R1 := by abel
    have hcontD : ContinuousOn (fun r : ℝ => 1 + (μ - 1) * r) (spectrum ℝ R1) := by fun_prop
    have hcontInv : ContinuousOn (fun r : ℝ => (1 + (μ - 1) * r)⁻¹) (spectrum ℝ R1) :=
      hcontD.inv₀ fun r hr => (hden_pos r hr).ne'
    have hD_eq : 1 + (μ - 1) • R1 = cfc (fun r : ℝ => 1 + (μ - 1) * r) R1 := by
      rw [cfc_add R1 (fun _ => (1 : ℝ)) (fun r => (μ - 1) * r) continuousOn_const (by fun_prop),
        cfc_const_one ℝ R1, cfc_const_mul (μ - 1) (fun r => r) R1 continuousOn_id, cfc_id' ℝ R1]
    have hD_inv : (1 + (μ - 1) • R1) * cfc (fun r : ℝ => (1 + (μ - 1) * r)⁻¹) R1 = 1 := by
      rw [hD_eq, ← cfc_mul _ _ R1 hcontD hcontInv]
      calc cfc (fun r => (1 + (μ - 1) * r) * (1 + (μ - 1) * r)⁻¹) R1
          = cfc (fun _ => (1 : ℝ)) R1 := cfc_congr fun r hr => mul_inv_cancel₀ (hden_pos r hr).ne'
        _ = 1 := cfc_const_one ℝ R1
    calc Rμ = Rμ * ((1 + (μ - 1) • R1) * cfc (fun r : ℝ => (1 + (μ - 1) * r)⁻¹) R1) := by
            rw [hD_inv, mul_one]
      _ = R1 * cfc (fun r : ℝ => (1 + (μ - 1) * r)⁻¹) R1 := by rw [← mul_assoc, hprod]
      _ = cfc id R1 * cfc (fun r : ℝ => (1 + (μ - 1) * r)⁻¹) R1 := by rw [cfc_id ℝ R1]
      _ = cfc (fun r : ℝ => r / (1 + (μ - 1) * r)) R1 := by
          rw [← cfc_mul _ _ R1 continuousOn_id hcontInv]
          exact cfc_congr fun r _ => by simp [div_eq_mul_inv]
  have hcontPhi : ContinuousOn (fun r : ℝ => r / (1 + (μ - 1) * r)) (spectrum ℝ R1) :=
    continuousOn_id.div (by fun_prop) fun r hr => (hden_pos r hr).ne'
  have hcontG : ContinuousOn (fun r : ℝ => (Real.sqrt (1 + (μ - 1) * r))⁻¹) (spectrum ℝ R1) :=
    (Real.continuous_sqrt.comp (by fun_prop)).continuousOn.inv₀
      fun r hr => (Real.sqrt_pos.mpr (hden_pos r hr)).ne'
  set G : H →L[ℂ] H := cfc (fun r : ℝ => (Real.sqrt (1 + (μ - 1) * r))⁻¹) R1
  have hSμ_factor : Sμ = CFC.sqrt R1 * G := by
    rw [hSμ_eq_cfc, hRμ_eq_R1, ← cfc_comp Real.sqrt _ R1 hR1sa
      Real.continuous_sqrt.continuousOn hcontPhi, sqrtResolvent_eq_cfc h0,
      ← cfc_mul _ _ R1 Real.continuous_sqrt.continuousOn hcontG]
    refine cfc_congr fun r hr => ?_
    simp only [Function.comp_apply]
    rw [Real.sqrt_div (hspec1 hr).1, div_eq_mul_inv]
  have hSμ_mem : ∀ u : H, Sμ u ∈ q.domain := fun u => by
    rw [← sqrtOp_domain_eq_form_domain T h0, sqrtOp_domain_eq_range_sqrtResolvent]
    exact ⟨G u, (congrArg (fun L : H →L[ℂ] H => L u) hSμ_factor).symm⟩
  -- Exact isometry identity `(q + μ)(Sμ u, Sμ w) = ⟪u, w⟫` via Second Representation Theorem + `cfc`!
  have hSμ_inner : ∀ u w : H,
      q.toSesq ⟨Sμ u, hSμ_mem u⟩ ⟨Sμ w, hSμ_mem w⟩ + (μ : ℂ) * ⟪Sμ u, Sμ w⟫_ℂ = ⟪u, w⟫_ℂ := by
    intro u w
    have huS : Sμ u ∈ (sqrtOp T h0).toPMap.domain := (sqrtOp_domain_eq_form_domain T h0).symm ▸ hSμ_mem u
    have hwS : Sμ w ∈ (sqrtOp T h0).toPMap.domain := (sqrtOp_domain_eq_form_domain T h0).symm ▸ hSμ_mem w
    have hq_eq : q.toSesq ⟨Sμ u, hSμ_mem u⟩ ⟨Sμ w, hSμ_mem w⟩ =
        ⟪(sqrtOp T h0).toPMap ⟨Sμ u, huS⟩, (sqrtOp T h0).toPMap ⟨Sμ w, hwS⟩⟫_ℂ :=
      (inner_sqrtOp_eq_form_toSesq T h0 ⟨Sμ u, huS⟩ ⟨Sμ w, hwS⟩).symm
    have hval : ∀ z : H, ∀ hz : Sμ z ∈ (sqrtOp T h0).toPMap.domain,
        (sqrtOp T h0).toPMap ⟨Sμ z, hz⟩ =
          (cfc (fun r : ℝ => Real.sqrt (1 - r)) R1 * G) z := fun z hz => by
      have hmk : (⟨Sμ z, hz⟩ : (sqrtOp T h0).toPMap.domain) = ⟨CFC.sqrt R1 (G z), ⟨G z, rfl⟩⟩ :=
        Subtype.ext (congrArg (fun L : H →L[ℂ] H => L z) hSμ_factor)
      rw [hmk, sqrtOp_apply_sqrtResolvent]; rfl
    rw [hq_eq, hval u huS, hval w hwS]
    set B1 := cfc (fun r : ℝ => Real.sqrt (1 - r)) R1
    set BG : H →L[ℂ] H := B1 * G
    have hBG_eq : BG = cfc (fun r : ℝ => Real.sqrt (1 - r) * (Real.sqrt (1 + (μ - 1) * r))⁻¹) R1 :=
      (cfc_mul _ _ R1 (by fun_prop) hcontG).symm
    have hBG_sa : IsSelfAdjoint BG := hBG_eq ▸ isSelfAdjoint_cfc_real _
    have h1 : ⟪BG u, BG w⟫_ℂ = ⟪u, (BG * BG) w⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, show BG.adjoint = BG from hBG_sa]; rfl
    have h2 : (μ : ℂ) * ⟪Sμ u, Sμ w⟫_ℂ = ⟪u, (μ • Rμ) w⟫_ℂ := by
      rw [smul_apply, ← Complex.coe_smul, inner_smul_right,
        ← ContinuousLinearMap.adjoint_inner_right, show Sμ.adjoint = Sμ from hSμ_sa]
      congr 2
      exact congrArg (fun L : H →L[ℂ] H => L w) (CFC.sqrt_mul_sqrt_self Rμ hRμ_nn)
    rw [h1, h2, ← inner_add_right]
    have hsum_op : BG * BG + μ • Rμ = 1 := by
      have hBG2 : BG * BG = cfc (fun r : ℝ => (1 - r) / (1 + (μ - 1) * r)) R1 := by
        rw [hBG_eq, ← cfc_mul
          (fun r : ℝ => Real.sqrt (1 - r) * (Real.sqrt (1 + (μ - 1) * r))⁻¹)
          (fun r : ℝ => Real.sqrt (1 - r) * (Real.sqrt (1 + (μ - 1) * r))⁻¹) R1
          ((by fun_prop : ContinuousOn (fun r => Real.sqrt (1 - r)) (spectrum ℝ R1)).mul hcontG)
          ((by fun_prop : ContinuousOn (fun r => Real.sqrt (1 - r)) (spectrum ℝ R1)).mul hcontG)]
        refine cfc_congr fun r hr => ?_
        have ⟨hr0, hr1⟩ := hspec1 hr
        have hd := hden_pos r hr
        calc Real.sqrt (1 - r) * (Real.sqrt (1 + (μ - 1) * r))⁻¹ *
              (Real.sqrt (1 - r) * (Real.sqrt (1 + (μ - 1) * r))⁻¹)
            = (Real.sqrt (1 - r) * Real.sqrt (1 - r)) *
                ((Real.sqrt (1 + (μ - 1) * r) * Real.sqrt (1 + (μ - 1) * r))⁻¹) := by ring
          _ = (1 - r) / (1 + (μ - 1) * r) := by
              rw [Real.mul_self_sqrt (by linarith), Real.mul_self_sqrt hd.le, div_eq_mul_inv]
      have hμR : μ • Rμ = cfc (fun r : ℝ => μ * (r / (1 + (μ - 1) * r))) R1 := by
        rw [hRμ_eq_R1, ← cfc_const_mul μ (fun r : ℝ => r / (1 + (μ - 1) * r)) R1 hcontPhi]
      rw [hBG2, hμR, ← cfc_add R1 (fun r : ℝ => (1 - r) / (1 + (μ - 1) * r))
          (fun r : ℝ => μ * (r / (1 + (μ - 1) * r)))
          ((by fun_prop : ContinuousOn (fun r : ℝ => 1 - r) (spectrum ℝ R1)).div
            (by fun_prop) fun r hr => (hden_pos r hr).ne')
          (continuousOn_const.mul hcontPhi)]
      calc cfc (fun r => (1 - r) / (1 + (μ - 1) * r) + μ * (r / (1 + (μ - 1) * r))) R1
          = cfc (fun _ => (1 : ℝ)) R1 := cfc_congr fun r hr => by
              have hd := (hden_pos r hr).ne'
              rw [← mul_div_assoc, ← add_div, div_eq_one_iff_eq hd]; ring
        _ = 1 := cfc_const_one ℝ R1
    have happly := congrArg (fun L : H →L[ℂ] H => L w) hsum_op
    simpa [add_apply] using congrArg (fun z : H => ⟪u, z⟫_ℂ) happly
  -- Now construct `K : H →L[ℂ] H` via Riesz representation with `‖K‖ ≤ a + b / μ < 1`!
  set c : ℝ := a + b / μ
  have hc_nn : 0 ≤ c := by positivity
  have hc_lt : c < 1 := by
    have : b / μ < 1 - a := (div_lt_iff₀ hμ_pos).mpr hμ
    linarith
  have hv_diag : ∀ u : H, |(v ⟨Sμ u, hSμ_mem u⟩ ⟨Sμ u, hSμ_mem u⟩).re| ≤ c * ‖u‖ ^ 2 := by
    intro u
    have h1 := hv_bdd ⟨Sμ u, hSμ_mem u⟩
    have h2 : q.eval ⟨Sμ u, hSμ_mem u⟩ + μ * ‖Sμ u‖ ^ 2 = ‖u‖ ^ 2 := by
      have hi := congrArg Complex.re (hSμ_inner u u)
      have hSu_sq : (⟪Sμ u, Sμ u⟫_ℂ).re = ‖Sμ u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (Sμ u)
      have hu_sq : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) u
      rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        hSu_sq, hu_sq] at hi
      exact hi
    have hq_le : q.eval ⟨Sμ u, hSμ_mem u⟩ ≤ ‖u‖ ^ 2 := by
      have : 0 ≤ μ * ‖Sμ u‖ ^ 2 := by positivity
      linarith
    have hnorm_le : ‖Sμ u‖ ^ 2 ≤ μ⁻¹ * ‖u‖ ^ 2 := by
      have hqn := hq_nn ⟨Sμ u, hSμ_mem u⟩
      rw [inv_mul_eq_div, le_div_iff₀ hμ_pos]
      linarith
    calc |(v ⟨Sμ u, hSμ_mem u⟩ ⟨Sμ u, hSμ_mem u⟩).re|
        ≤ a * q.eval ⟨Sμ u, hSμ_mem u⟩ + b * ‖Sμ u‖ ^ 2 := h1
      _ ≤ a * ‖u‖ ^ 2 + b * (μ⁻¹ * ‖u‖ ^ 2) := by
          gcongr
      _ = c * ‖u‖ ^ 2 := by simp [c, div_eq_mul_inv]; ring
  -- Polarization bound for `‖v (Sμ u) (Sμ w)‖ ≤ c * ‖u‖ * ‖w‖` (for Hermitian form!)
  have hv_bound : ∀ u w : H, ‖v ⟨Sμ u, hSμ_mem u⟩ ⟨Sμ w, hSμ_mem w⟩‖ ≤ c * ‖u‖ * ‖w‖ := by
    intro u w
    by_cases hw0 : w = 0
    · subst hw0
      have h0' : (⟨Sμ 0, hSμ_mem 0⟩ : q.domain) = 0 := Subtype.ext (map_zero Sμ)
      rw [h0', map_zero, norm_zero]; simp
    by_cases hu0 : u = 0
    · subst hu0
      have h0' : (⟨Sμ 0, hSμ_mem 0⟩ : q.domain) = 0 := Subtype.ext (map_zero Sμ)
      rw [h0', map_zero, LinearMap.zero_apply, norm_zero]; simp
    -- Phase rotation + scaling: choose `ζ` with `|ζ| = 1` and `ζ * v(Sμ u, Sμ w) = ‖v(Sμ u, Sμ w)‖`
    set z : ℂ := v ⟨Sμ u, hSμ_mem u⟩ ⟨Sμ w, hSμ_mem w⟩
    by_cases hz0 : z = 0
    · rw [hz0, norm_zero]; positivity
    set ζ : ℂ := (‖z‖ : ℂ) / z
    have hζ_norm : ‖ζ‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
        div_self (norm_ne_zero_iff.mpr hz0)]
    have hζ_mul : ζ * z = (‖z‖ : ℂ) := div_mul_cancel₀ _ hz0
    set t : ℝ := Real.sqrt (‖w‖ / ‖u‖)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos (norm_pos_iff.mpr hw0) (norm_pos_iff.mpr hu0))
    set x₁ : H := t • u
    set y₁ : H := (t⁻¹ : ℝ) • (ζ • w)
    have hx₁_sq : ‖x₁‖ ^ 2 = ‖u‖ * ‖w‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow, Real.sq_sqrt (by positivity),
        div_mul_eq_mul_div, sq, ← mul_assoc, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hu0), mul_comm]
    have hy₁_sq : ‖y₁‖ ^ 2 = ‖u‖ * ‖w‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), hζ_norm, one_mul,
        mul_pow, inv_pow, Real.sq_sqrt (by positivity), inv_div, div_mul_eq_mul_div,
        sq, ← mul_assoc, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hw0)]
    have hv_xy : (v ⟨Sμ x₁, hSμ_mem x₁⟩ ⟨Sμ y₁, hSμ_mem y₁⟩).re = ‖z‖ := by
      have hmk1 : (⟨Sμ x₁, hSμ_mem x₁⟩ : q.domain) = (t : ℂ) • ⟨Sμ u, hSμ_mem u⟩ := by
        ext; change Sμ (t • u) = (t : ℂ) • Sμ u; rw [← Complex.coe_smul, map_smul]
      have hmk2 : (⟨Sμ y₁, hSμ_mem y₁⟩ : q.domain) = ((t⁻¹ : ℝ) : ℂ) • (ζ • ⟨Sμ w, hSμ_mem w⟩) := by
        ext; change Sμ ((t⁻¹ : ℝ) • (ζ • w)) = ((t⁻¹ : ℝ) : ℂ) • (ζ • Sμ w)
        rw [← Complex.coe_smul, map_smul, map_smul]
      rw [hmk1, hmk2, map_smulₛₗ v, LinearMap.smul_apply, map_smul, map_smul,
        Complex.conj_ofReal, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have hcalc : (t : ℂ) * (((t⁻¹ : ℝ) : ℂ) * (ζ * z)) = (‖z‖ : ℂ) := by
        rw [hζ_mul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ht_pos.ne',
          Complex.ofReal_one, one_mul]
      rw [hcalc, Complex.ofReal_re]
    -- Polarization: `4 Re v(x₁, y₁) = Re v(x₁ + y₁, x₁ + y₁) - Re v(x₁ - y₁, x₁ - y₁)`
    have hpol : 4 * (v ⟨Sμ x₁, hSμ_mem x₁⟩ ⟨Sμ y₁, hSμ_mem y₁⟩).re =
        (v ⟨Sμ (x₁ + y₁), hSμ_mem (x₁ + y₁)⟩ ⟨Sμ (x₁ + y₁), hSμ_mem (x₁ + y₁)⟩).re -
        (v ⟨Sμ (x₁ - y₁), hSμ_mem (x₁ - y₁)⟩ ⟨Sμ (x₁ - y₁), hSμ_mem (x₁ - y₁)⟩).re := by
      have hadd : (⟨Sμ (x₁ + y₁), hSμ_mem (x₁ + y₁)⟩ : q.domain) =
          ⟨Sμ x₁, hSμ_mem x₁⟩ + ⟨Sμ y₁, hSμ_mem y₁⟩ := Subtype.ext (map_add Sμ x₁ y₁)
      have hsub : (⟨Sμ (x₁ - y₁), hSμ_mem (x₁ - y₁)⟩ : q.domain) =
          ⟨Sμ x₁, hSμ_mem x₁⟩ - ⟨Sμ y₁, hSμ_mem y₁⟩ := Subtype.ext (map_sub Sμ x₁ y₁)
      rw [hadd, hsub, map_add v, LinearMap.add_apply, map_add, map_add,
        map_sub v, LinearMap.sub_apply, map_sub, map_sub]
      have hherm : (v ⟨Sμ y₁, hSμ_mem y₁⟩ ⟨Sμ x₁, hSμ_mem x₁⟩).re =
          (v ⟨Sμ x₁, hSμ_mem x₁⟩ ⟨Sμ y₁, hSμ_mem y₁⟩).re := by
        rw [← hv_herm, Complex.conj_re]
      simp only [Complex.add_re, Complex.sub_re]
      linarith
    have hpara : ‖x₁ + y₁‖ ^ 2 + ‖x₁ - y₁‖ ^ 2 = 2 * (‖x₁‖ ^ 2 + ‖y₁‖ ^ 2) := by
      have h1 := parallelogram_law_with_norm (𝕜 := ℂ) x₁ y₁
      linarith
    have hbound1 := le_abs_self _ |>.trans (hv_diag (x₁ + y₁))
    have hbound2 := neg_le_abs _ |>.trans (hv_diag (x₁ - y₁))
    have h4 : 4 * ‖z‖ ≤ c * (‖x₁ + y₁‖ ^ 2 + ‖x₁ - y₁‖ ^ 2) := by
      rw [← hv_xy, hpol]
      linarith
    rw [hpara, hx₁_sq, hy₁_sq] at h4
    linarith
  -- Construct `K` via `InnerProductSpace.toDual` on each fixed `w`
  let kw : H → H := fun w =>
    (InnerProductSpace.toDual ℂ H).symm
      (LinearMap.mkContinuous
        { toFun := fun u => starRingEnd ℂ (v ⟨Sμ u, hSμ_mem u⟩ ⟨Sμ w, hSμ_mem w⟩)
          map_add' := fun u₁ u₂ => by
            have hmk : (⟨Sμ (u₁ + u₂), hSμ_mem (u₁ + u₂)⟩ : q.domain) =
                ⟨Sμ u₁, hSμ_mem u₁⟩ + ⟨Sμ u₂, hSμ_mem u₂⟩ := Subtype.ext (map_add Sμ u₁ u₂)
            rw [hmk, map_add v, LinearMap.add_apply, map_add]
          map_smul' := fun r u => by
            have hmk : (⟨Sμ (r • u), hSμ_mem (r • u)⟩ : q.domain) =
                r • ⟨Sμ u, hSμ_mem u⟩ := Subtype.ext (map_smul Sμ r u)
            rw [hmk, map_smulₛₗ v, LinearMap.smul_apply, smul_eq_mul, map_mul,
              Complex.conj_conj, RingHom.id_apply, smul_eq_mul] }
        (c * ‖w‖) fun u => by
          change ‖starRingEnd ℂ (v ⟨Sμ u, hSμ_mem u⟩ ⟨Sμ w, hSμ_mem w⟩)‖ ≤ c * ‖w‖ * ‖u‖
          rw [RCLike.norm_conj]
          calc ‖v ⟨Sμ u, hSμ_mem u⟩ ⟨Sμ w, hSμ_mem w⟩‖ ≤ c * ‖u‖ * ‖w‖ := hv_bound u w
            _ = c * ‖w‖ * ‖u‖ := by ring)
  have hkw_inner : ∀ u w : H, ⟪u, kw w⟫_ℂ = v ⟨Sμ u, hSμ_mem u⟩ ⟨Sμ w, hSμ_mem w⟩ := by
    intro u w
    have h1 : ⟪kw w, u⟫_ℂ = starRingEnd ℂ (v ⟨Sμ u, hSμ_mem u⟩ ⟨Sμ w, hSμ_mem w⟩) :=
      InnerProductSpace.toDual_symm_apply
    have h2 := congrArg (starRingEnd ℂ) h1
    simpa [inner_conj_symm] using h2
  let K : H →L[ℂ] H :=
    LinearMap.mkContinuous
      { toFun := kw
        map_add' := fun w₁ w₂ => by
          apply ext_inner_left ℂ
          intro u
          rw [inner_add_right, hkw_inner, hkw_inner, hkw_inner]
          have hmk : (⟨Sμ (w₁ + w₂), hSμ_mem (w₁ + w₂)⟩ : q.domain) =
              ⟨Sμ w₁, hSμ_mem w₁⟩ + ⟨Sμ w₂, hSμ_mem w₂⟩ := Subtype.ext (map_add Sμ w₁ w₂)
          rw [hmk, map_add]
        map_smul' := fun r w => by
          apply ext_inner_left ℂ
          intro u
          rw [RingHom.id_apply, inner_smul_right, hkw_inner, hkw_inner]
          have hmk : (⟨Sμ (r • w), hSμ_mem (r • w)⟩ : q.domain) =
              r • ⟨Sμ w, hSμ_mem w⟩ := Subtype.ext (map_smul Sμ r w)
          rw [hmk, map_smul, smul_eq_mul] }
      c fun w => by
        change ‖kw w‖ ≤ c * ‖w‖
        by_cases hkw0 : kw w = 0
        · rw [hkw0, norm_zero]; positivity
        have h1 : ‖kw w‖ ^ 2 ≤ c * ‖kw w‖ * ‖w‖ := by
          calc ‖kw w‖ ^ 2 = (⟪kw w, kw w⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) (kw w)).symm
            _ ≤ ‖⟪kw w, kw w⟫_ℂ‖ := Complex.re_le_norm _
            _ = ‖v ⟨Sμ (kw w), hSμ_mem (kw w)⟩ ⟨Sμ w, hSμ_mem w⟩‖ := by rw [hkw_inner]
            _ ≤ c * ‖kw w‖ * ‖w‖ := hv_bound (kw w) w
        have hpos : 0 < ‖kw w‖ := norm_pos_iff.mpr hkw0
        nlinarith
  have hK_norm : ‖K‖ < 1 := lt_of_le_of_lt
    (LinearMap.mkContinuous_norm_le _ hc_nn _) hc_lt
  have hK_sa : IsSelfAdjoint K := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u w
    change ⟪K u, w⟫_ℂ = ⟪u, K w⟫_ℂ
    rw [← inner_conj_symm (K u) w]
    change starRingEnd ℂ ⟪w, kw u⟫_ℂ = ⟪u, kw w⟫_ℂ
    rw [hkw_inner, hkw_inner, hv_herm]
  refine ⟨K, hK_norm, hK_sa, fun u w => ⟨hSμ_mem u, hSμ_mem w, hkw_inner u w⟩, ?_⟩
  -- Verify that `Sμ ∘ (1 + K)⁻¹ ∘ Sμ` is the two-sided inverse of `Tv + μ`!
  set U := Units.oneSub (-K) (by simpa using hK_norm)
  set R_rhs : H →L[ℂ] H := Sμ ∘L (↑U⁻¹ : H →L[ℂ] H) ∘L Sμ
  have hU_val : (↑U : H →L[ℂ] H) = 1 + K := by
    change 1 - (-K) = 1 + K
    abel
  set qTv := q.addFormBounded (T.form_eval_nonneg h0) v hv_herm ha0 ha1 hb hbd0
  have hSμ_surj : ∀ y : q.domain, ∃ u : H, Sμ u = (y : H) := by
    intro y
    have hy1 : (y : H) ∈ LinearMap.range (CFC.sqrt R1).toLinearMap := by
      rw [← sqrtOp_domain_eq_range_sqrtResolvent T h0, sqrtOp_domain_eq_form_domain T h0]
      exact y.2
    obtain ⟨u₁, hu₁⟩ := hy1
    have hcontSq : ContinuousOn (fun r : ℝ => Real.sqrt (1 + (μ - 1) * r)) (spectrum ℝ R1) :=
      (Real.continuous_sqrt.comp (by fun_prop)).continuousOn
    have hSμ_mul : Sμ * cfc (fun r : ℝ => Real.sqrt (1 + (μ - 1) * r)) R1 = CFC.sqrt R1 := by
      rw [hSμ_eq_cfc, hRμ_eq_R1, ← cfc_comp Real.sqrt _ R1 hR1sa
        Real.continuous_sqrt.continuousOn hcontPhi, sqrtResolvent_eq_cfc h0,
        ← cfc_mul _ _ R1 (Real.continuous_sqrt.continuousOn.comp hcontPhi (Set.mapsTo_univ _ _)) hcontSq]
      refine cfc_congr fun r hr => ?_
      simp only [Function.comp_apply]
      rw [Real.sqrt_div (hspec1 hr).1, div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hden_pos r hr)).ne']
    refine ⟨cfc (fun r : ℝ => Real.sqrt (1 + (μ - 1) * r)) R1 u₁, ?_⟩
    have h2 := congrArg (fun L : H →L[ℂ] H => L u₁) hSμ_mul
    have hu₁' : CFC.sqrt R1 u₁ = (y : H) := hu₁
    exact h2.trans hu₁'
  have hright : ∀ f : H, ∃ h : R_rhs f ∈ Tv.toPMap.domain,
      Tv.toPMap ⟨R_rhs f, h⟩ - (-(μ : ℝ) : ℂ) • R_rhs f = f := by
    intro f
    set z : H := (↑U⁻¹ : H →L[ℂ] H) (Sμ f)
    have hinner_eq : ∀ y : qTv.domain,
        qTv.toSesq y ⟨Sμ z, hSμ_mem z⟩ = ⟪(y : H), f - (μ : ℂ) • R_rhs f⟫_ℂ := by
      intro y
      obtain ⟨u, hu⟩ := hSμ_surj y
      have hy_eq : y = ⟨Sμ u, hSμ_mem u⟩ := Subtype.ext hu.symm
      rw [hy_eq, inner_sub_right, inner_smul_right]
      apply eq_sub_of_add_eq
      change q.toSesq ⟨Sμ u, hSμ_mem u⟩ ⟨Sμ z, hSμ_mem z⟩ +
          v ⟨Sμ u, hSμ_mem u⟩ ⟨Sμ z, hSμ_mem z⟩ + (μ : ℂ) * ⟪Sμ u, Sμ z⟫_ℂ = ⟪Sμ u, f⟫_ℂ
      have h1 := hSμ_inner u z
      have h2 : ⟪u, K z⟫_ℂ = v ⟨Sμ u, hSμ_mem u⟩ ⟨Sμ z, hSμ_mem z⟩ := hkw_inner u z
      have h3 : (1 + K) z = Sμ f := by
        rw [← hU_val]
        exact congrArg (fun L : H →L[ℂ] H => L (Sμ f)) U.mul_inv
      have h4 : ⟪u, z⟫_ℂ + ⟪u, K z⟫_ℂ = ⟪Sμ u, f⟫_ℂ := by
        rw [← inner_add_right]
        change ⟪u, (1 + K) z⟫_ℂ = ⟪Sμ u, f⟫_ℂ
        rw [h3, ← ContinuousLinearMap.adjoint_inner_left, show Sμ.adjoint = Sμ from hSμ_sa]
      linear_combination h1 - h2 + h4
    have hmem' : R_rhs f ∈ qTv.associatedDomain := ⟨hSμ_mem z, f - (μ : ℂ) • R_rhs f, hinner_eq⟩
    have hmem : R_rhs f ∈ Tv.toPMap.domain := hmem'
    refine ⟨hmem, ?_⟩
    have hTv_val : Tv.toPMap ⟨R_rhs f, hmem⟩ = f - (μ : ℂ) • R_rhs f :=
      SemiboundedForm.associatedPMap_eq_of_inner (q := qTv) (T.form_dense_domain ⟨0, h0⟩)
        ⟨R_rhs f, hmem'⟩ hinner_eq
    rw [hTv_val, neg_smul, sub_neg_eq_add, sub_add_cancel]
  have hleft : ∀ x : Tv.toPMap.domain,
      R_rhs (Tv.toPMap x - (-(μ : ℝ) : ℂ) • (x : H)) = (x : H) := by
    intro x
    obtain ⟨w, hw⟩ := hSμ_surj ⟨x.1, x.2.1⟩
    have hKw : (1 + K) w = Sμ (Tv.toPMap x - (-(μ : ℝ) : ℂ) • (x : H)) := by
      apply ext_inner_left ℂ
      intro u
      conv_rhs => rw [← ContinuousLinearMap.adjoint_inner_left, show Sμ.adjoint = Sμ from hSμ_sa]
      rw [inner_sub_right, neg_smul, inner_neg_right, sub_neg_eq_add, inner_smul_right]
      have hinner := SemiboundedForm.associatedPMap_inner qTv (T.form_dense_domain ⟨0, h0⟩)
        x ⟨Sμ u, hSμ_mem u⟩
      change ⟪Sμ u, Tv.toPMap x⟫_ℂ = qTv.toSesq ⟨Sμ u, hSμ_mem u⟩ ⟨x.1, x.2.1⟩ at hinner
      have hsub : (⟨x.1, x.2.1⟩ : q.domain) = ⟨Sμ w, hSμ_mem w⟩ := Subtype.ext hw.symm
      have hxw : (x : H) = Sμ w := hw.symm
      change ⟪u, w + K w⟫_ℂ = ⟪Sμ u, Tv.toPMap x⟫_ℂ + (μ : ℂ) * ⟪Sμ u, (x : H)⟫_ℂ
      rw [inner_add_right, hinner]
      change ⟪u, w⟫_ℂ + ⟪u, K w⟫_ℂ =
        q.toSesq ⟨Sμ u, hSμ_mem u⟩ ⟨x.1, x.2.1⟩ + v ⟨Sμ u, hSμ_mem u⟩ ⟨x.1, x.2.1⟩ +
          (μ : ℂ) * ⟪Sμ u, (x : H)⟫_ℂ
      have hKw_eq : ⟪u, K w⟫_ℂ = v ⟨Sμ u, hSμ_mem u⟩ ⟨Sμ w, hSμ_mem w⟩ := hkw_inner u w
      rw [hsub, hxw, hKw_eq]
      linear_combination (hSμ_inner u w).symm
    change Sμ ((↑U⁻¹ : H →L[ℂ] H) (Sμ (Tv.toPMap x - (-(μ : ℝ) : ℂ) • (x : H)))) = (x : H)
    rw [← hKw, ← hU_val]
    change Sμ (((↑U⁻¹ : H →L[ℂ] H) * ↑U) w) = (x : H)
    rw [show (↑U⁻¹ : H →L[ℂ] H) * ↑U = 1 from U.inv_mul]
    simpa using hw
  exact resolvent_eq_of_spec hright hleft

/-! ### Orthogonal-Complement Inverses `invOnOrtho` and `invSqrtOnOrtho` -/

/-- Kernel submodule `ker T := {x ∈ D(T) | T x = 0}` of a self-adjoint operator `T`. -/
def SelfAdjointOperator.kerSub (T : SelfAdjointOperator H) : Submodule ℂ H where
  carrier := {x : H | ∃ h : x ∈ T.toPMap.domain, T.toPMap ⟨x, h⟩ = 0}
  zero_mem' := ⟨T.toPMap.domain.zero_mem, T.toPMap.map_zero⟩
  add_mem' := by
    rintro x y ⟨hx, hTx⟩ ⟨hy, hTy⟩
    refine ⟨T.toPMap.domain.add_mem hx hy, ?_⟩
    have hadd : (⟨x + y, T.toPMap.domain.add_mem hx hy⟩ : T.toPMap.domain) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [hadd, T.toPMap.map_add, hTx, hTy, add_zero]
  smul_mem' := by
    rintro c x ⟨hx, hTx⟩
    refine ⟨T.toPMap.domain.smul_mem c hx, ?_⟩
    have hsmul : (⟨c • x, T.toPMap.domain.smul_mem c hx⟩ : T.toPMap.domain) = c • ⟨x, hx⟩ := rfl
    rw [hsmul, T.toPMap.map_smul, hTx, smul_zero]

lemma SelfAdjointOperator.kerSub_le_domain (T : SelfAdjointOperator H) :
    T.kerSub ≤ T.toPMap.domain := fun _ hx => hx.1

lemma SelfAdjointOperator.isClosed_kerSub (T : SelfAdjointOperator H) :
    IsClosed (T.kerSub : Set H) := by
  have hres : Complex.I ∈ operatorResolventSet T.toPMap :=
    (mem_operatorResolventSet_of_im_ne_zero T.isSelfAdjoint (by simp)).1
  set R := resolvent T.toPMap Complex.I
  have heq : (T.kerSub : Set H) = (LinearMap.ker (Complex.I • R + 1).toLinearMap : Set H) := by
    ext x
    simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      add_apply, smul_apply,
      one_apply_eq_self]
    constructor
    · rintro ⟨hx, hTx⟩
      have h1 := resolvent_subScalar_apply hres ⟨x, hx⟩
      change R (T.toPMap ⟨x, hx⟩ - Complex.I • x) = x at h1
      rw [hTx, zero_sub, map_neg, map_smul] at h1
      rw [add_comm, add_eq_zero_iff_eq_neg]
      exact h1.symm
    · intro hIR
      have hx_eq : x = -(Complex.I • R x) := eq_neg_of_add_eq_zero_right hIR
      have hx_dom : x ∈ T.toPMap.domain := by
        rw [hx_eq]
        exact T.toPMap.domain.neg_mem (T.toPMap.domain.smul_mem Complex.I (resolvent_mem_domain hres x))
      refine ⟨hx_dom, ?_⟩
      have hsub := subScalar_resolvent_apply hres x
      have hRx_eq : R x = Complex.I • x := by
        calc R x = (-1 : ℂ) • (-R x) := by simp
          _ = Complex.I • (Complex.I • (-R x)) := by rw [smul_smul, Complex.I_mul_I]
          _ = Complex.I • (-(Complex.I • R x)) := by rw [smul_neg, smul_neg]
          _ = Complex.I • x := by rw [← hx_eq]
      have hsub_dom : (⟨R x, resolvent_mem_domain hres x⟩ : T.toPMap.domain) =
          Complex.I • ⟨x, hx_dom⟩ := Subtype.ext hRx_eq
      rw [hsub_dom, T.toPMap.map_smul, hRx_eq, smul_smul, Complex.I_mul_I, neg_one_smul,
        sub_neg_eq_add] at hsub
      -- `I • T x + x = x`, so `I • T x = 0`, so `T x = 0`
      have hITx : Complex.I • T.toPMap ⟨x, hx_dom⟩ = 0 := add_right_cancel (hsub.trans (zero_add x).symm)
      have := congrArg (fun v : H => (-Complex.I) • v) hITx
      simpa [smul_smul, Complex.I_mul_I] using this
  rw [heq]
  exact isClosed_eq (Complex.I • R + 1).continuous continuous_const

instance SelfAdjointOperator.kerSub_hasOrthogonalProjection (T : SelfAdjointOperator H) :
    T.kerSub.HasOrthogonalProjection := by
  have : CompleteSpace T.kerSub := T.isClosed_kerSub.completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace T.kerSub

lemma SelfAdjointOperator.kerSub_eq_of_shifted (T : SelfAdjointOperator H) {a : ℝ}
    (ha : (a : ℂ) ∈ operatorResolventSet T.toPMap) (ha0 : a ≠ 0) :
    T.kerSub = LinearMap.ker ((a : ℂ) • resolvent T.toPMap (a : ℂ) + 1).toLinearMap := by
  ext x
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, add_apply,
    smul_apply, one_apply_eq_self]
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha0
  constructor
  · rintro ⟨hx, hTx⟩
    have h1 := resolvent_subScalar_apply ha ⟨x, hx⟩
    change resolvent T.toPMap (a : ℂ) (T.toPMap ⟨x, hx⟩ - (a : ℂ) • x) = x at h1
    rw [hTx, zero_sub, map_neg, map_smul] at h1
    rw [add_comm, add_eq_zero_iff_eq_neg]
    exact h1.symm
  · intro hR
    have hx_eq : x = -((a : ℂ) • resolvent T.toPMap (a : ℂ) x) := eq_neg_of_add_eq_zero_right hR
    have hx_dom : x ∈ T.toPMap.domain := by
      rw [hx_eq]
      exact T.toPMap.domain.neg_mem (T.toPMap.domain.smul_mem _ (resolvent_mem_domain ha x))
    refine ⟨hx_dom, ?_⟩
    have hRx_eq : resolvent T.toPMap (a : ℂ) x = (-(a : ℂ)⁻¹) • x := by
      calc resolvent T.toPMap (a : ℂ) x
          = (-(a : ℂ)⁻¹) • (-((a : ℂ) • resolvent T.toPMap (a : ℂ) x)) := by
            rw [smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ haC, one_smul]
        _ = (-(a : ℂ)⁻¹) • x := by rw [← hx_eq]
    have hsub := subScalar_resolvent_apply ha x
    have hsub_dom : (⟨resolvent T.toPMap (a : ℂ) x, resolvent_mem_domain ha x⟩ : T.toPMap.domain) =
        (-(a : ℂ)⁻¹) • ⟨x, hx_dom⟩ := Subtype.ext hRx_eq
    rw [hsub_dom, T.toPMap.map_smul, hRx_eq, smul_smul, mul_neg, mul_inv_cancel₀ haC, neg_one_smul,
      sub_neg_eq_add] at hsub
    have h1 : (-(a : ℂ)⁻¹) • T.toPMap ⟨x, hx_dom⟩ = 0 :=
      add_right_cancel (hsub.trans (zero_add x).symm)
    have h2 := congrArg (fun v : H => (-(a : ℂ)) • v) h1
    simpa [smul_smul, mul_inv_cancel₀ haC] using h2

/-- Inverse of a nonnegative self-adjoint operator `T` restricted to `(ker T)ᗮ`, with domain
`Ran T` and value `P_{(ker T)ᗮ} x` for any `x ∈ D(T)` with `T x = y`. -/
def invOnOrtho (T : SelfAdjointOperator H) (_h0 : T.toPMap.IsSemiboundedBelow 0) : H →ₗ.[ℂ] H where
  domain := LinearMap.range T.toPMap.toFun
  toFun :=
    { toFun := fun y => T.kerSubᗮ.starProjection (y.2.choose : H)
      map_add' := fun y₁ y₂ => by
        have hdiff : ((y₁ + y₂).2.choose : H) - ((y₁.2.choose : H) + (y₂.2.choose : H)) ∈ T.kerSub := by
          have hmem : ((y₁ + y₂).2.choose : H) - ((y₁.2.choose : H) + (y₂.2.choose : H)) ∈
              T.toPMap.domain :=
            T.toPMap.domain.sub_mem (y₁ + y₂).2.choose.2
              (T.toPMap.domain.add_mem y₁.2.choose.2 y₂.2.choose.2)
          refine ⟨hmem, ?_⟩
          have hmk : (⟨_, hmem⟩ : T.toPMap.domain) =
              (y₁ + y₂).2.choose - (y₁.2.choose + y₂.2.choose) := rfl
          have h12 : T.toPMap (y₁ + y₂).2.choose = ((y₁ + y₂ : _) : H) := (y₁ + y₂).2.choose_spec
          have h1 : T.toPMap y₁.2.choose = (y₁ : H) := y₁.2.choose_spec
          have h2 : T.toPMap y₂.2.choose = (y₂ : H) := y₂.2.choose_spec
          rw [hmk, T.toPMap.map_sub, T.toPMap.map_add, h12, h1, h2]
          exact sub_self _
        have hkill : T.kerSubᗮ.starProjection
            (((y₁ + y₂).2.choose : H) - ((y₁.2.choose : H) + (y₂.2.choose : H))) = 0 := by
          rw [Submodule.starProjection_orthogonal_val,
            Submodule.starProjection_eq_self_iff.mpr hdiff, sub_self]
        rw [map_sub, map_add, sub_eq_zero] at hkill
        exact hkill
      map_smul' := fun c y => by
        have hdiff : ((c • y).2.choose : H) - c • (y.2.choose : H) ∈ T.kerSub := by
          have hmem : ((c • y).2.choose : H) - c • (y.2.choose : H) ∈ T.toPMap.domain :=
            T.toPMap.domain.sub_mem (c • y).2.choose.2 (T.toPMap.domain.smul_mem c y.2.choose.2)
          refine ⟨hmem, ?_⟩
          have hmk : (⟨_, hmem⟩ : T.toPMap.domain) = (c • y).2.choose - c • y.2.choose := rfl
          have hcy : T.toPMap (c • y).2.choose = ((c • y : _) : H) := (c • y).2.choose_spec
          have hy : T.toPMap y.2.choose = (y : H) := y.2.choose_spec
          rw [hmk, T.toPMap.map_sub, T.toPMap.map_smul, hcy, hy]
          exact sub_self _
        have hkill : T.kerSubᗮ.starProjection (((c • y).2.choose : H) - c • (y.2.choose : H)) = 0 := by
          rw [Submodule.starProjection_orthogonal_val,
            Submodule.starProjection_eq_self_iff.mpr hdiff, sub_self]
        rw [map_sub, map_smul, sub_eq_zero] at hkill
        simpa using hkill }

lemma invOnOrtho_apply_eq (T : SelfAdjointOperator H) (h0 : T.toPMap.IsSemiboundedBelow 0)
    (x : T.toPMap.domain) :
    invOnOrtho T h0 ⟨T.toPMap x, ⟨x, rfl⟩⟩ = T.kerSubᗮ.starProjection (x : H) := by
  set u : T.toPMap.domain :=
    (⟨x, rfl⟩ : T.toPMap x ∈ LinearMap.range T.toPMap.toFun).choose
  have hu : T.toPMap u = T.toPMap x :=
    (⟨x, rfl⟩ : T.toPMap x ∈ LinearMap.range T.toPMap.toFun).choose_spec
  change T.kerSubᗮ.starProjection (u : H) = T.kerSubᗮ.starProjection (x : H)
  have hdiff : (u : H) - (x : H) ∈ T.kerSub := by
    refine ⟨T.toPMap.domain.sub_mem u.2 x.2, ?_⟩
    have hmk : (⟨(u : H) - (x : H), T.toPMap.domain.sub_mem u.2 x.2⟩ : T.toPMap.domain) = u - x := rfl
    rw [hmk, T.toPMap.map_sub, hu, sub_self]
  have hkill : T.kerSubᗮ.starProjection ((u : H) - (x : H)) = 0 := by
    rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_eq_self_iff.mpr hdiff,
      sub_self]
  rw [map_sub, sub_eq_zero] at hkill
  exact hkill

lemma invOnOrtho_apply_mem_domain (T : SelfAdjointOperator H) (h0 : T.toPMap.IsSemiboundedBelow 0)
    (y : (invOnOrtho T h0).domain) :
    invOnOrtho T h0 y ∈ T.toPMap.domain := by
  obtain ⟨x, hx⟩ := y.2
  have hy : y = ⟨T.toPMap x, ⟨x, rfl⟩⟩ := Subtype.ext hx.symm
  rw [hy, invOnOrtho_apply_eq, Submodule.starProjection_orthogonal_val]
  exact T.toPMap.domain.sub_mem x.2 (T.kerSub_le_domain (Submodule.starProjection_apply_mem _ _))

lemma apply_invOnOrtho (T : SelfAdjointOperator H) (h0 : T.toPMap.IsSemiboundedBelow 0)
    (y : (invOnOrtho T h0).domain) :
    T.toPMap ⟨invOnOrtho T h0 y, invOnOrtho_apply_mem_domain T h0 y⟩ = (y : H) := by
  obtain ⟨x, hx⟩ := y.2
  have hy : y = ⟨T.toPMap x, ⟨x, rfl⟩⟩ := Subtype.ext hx.symm
  have hmem := invOnOrtho_apply_mem_domain T h0 y
  have hker_mem : T.kerSub.starProjection (x : H) ∈ T.kerSub :=
    Submodule.starProjection_apply_mem _ _
  have hval : invOnOrtho T h0 y = (x : H) - T.kerSub.starProjection (x : H) := by
    rw [hy, invOnOrtho_apply_eq, Submodule.starProjection_orthogonal_val]
  have hmk : (⟨invOnOrtho T h0 y, hmem⟩ : T.toPMap.domain) =
      x - ⟨T.kerSub.starProjection (x : H), T.kerSub_le_domain hker_mem⟩ :=
    Subtype.ext hval
  have hx' : T.toPMap x = (y : H) := hx
  rw [hmk, T.toPMap.map_sub, hker_mem.2, sub_zero, hx']

lemma invOnOrtho_apply_mem_ortho_ker (T : SelfAdjointOperator H)
    (h0 : T.toPMap.IsSemiboundedBelow 0) (y : (invOnOrtho T h0).domain) :
    invOnOrtho T h0 y ∈ T.kerSubᗮ :=
  Submodule.starProjection_apply_mem _ _

lemma invOnOrtho_isSemiboundedBelow_zero (T : SelfAdjointOperator H)
    (h0 : T.toPMap.IsSemiboundedBelow 0) :
    (invOnOrtho T h0).IsSemiboundedBelow 0 := by
  refine ⟨fun y₁ y₂ => ?_, fun y => ?_⟩
  · set x₁ : T.toPMap.domain := ⟨invOnOrtho T h0 y₁, invOnOrtho_apply_mem_domain T h0 y₁⟩
    set x₂ : T.toPMap.domain := ⟨invOnOrtho T h0 y₂, invOnOrtho_apply_mem_domain T h0 y₂⟩
    have h1 : T.toPMap x₁ = (y₁ : H) := apply_invOnOrtho T h0 y₁
    have h2 : T.toPMap x₂ = (y₂ : H) := apply_invOnOrtho T h0 y₂
    change ⟪(x₁ : H), (y₂ : H)⟫_ℂ = ⟪(y₁ : H), (x₂ : H)⟫_ℂ
    rw [← h1, ← h2]
    exact (T.isSymmetric x₁ x₂).symm
  · set x : T.toPMap.domain := ⟨invOnOrtho T h0 y, invOnOrtho_apply_mem_domain T h0 y⟩
    have h1 : T.toPMap x = (y : H) := apply_invOnOrtho T h0 y
    rw [zero_mul]
    change 0 ≤ (⟪(y : H), (x : H)⟫_ℂ).re
    rw [← h1, ← inner_conj_symm, Complex.conj_re]
    simpa [zero_mul] using h0.2 x

/-- Inverse square root `T^{-1/2}` on `(ker T)ᗮ`, defined as `invOnOrtho (sqrtOp T h0)`. -/
def invSqrtOnOrtho (T : SelfAdjointOperator H) (h0 : T.toPMap.IsSemiboundedBelow 0) : H →ₗ.[ℂ] H :=
  invOnOrtho (sqrtOp T h0) (sqrtOp_isSemiboundedBelow_zero T h0)

lemma kerSub_sqrtOp (T : SelfAdjointOperator H) (h0 : T.toPMap.IsSemiboundedBelow 0) :
    (sqrtOp T h0).kerSub = T.kerSub := by
  ext x
  constructor
  · rintro ⟨hx, hSx⟩
    have h0mem : (sqrtOp T h0).toPMap ⟨x, hx⟩ ∈ (sqrtOp T h0).toPMap.domain := by
      rw [hSx]; exact (sqrtOp T h0).toPMap.domain.zero_mem
    have hxT : x ∈ T.toPMap.domain := (sqrtOp_sq_iff T h0 x).mpr ⟨hx, h0mem⟩
    refine ⟨hxT, ?_⟩
    have hsq := sqrtOp_sq_apply T h0 ⟨x, hxT⟩
    have harg : (⟨(sqrtOp T h0).toPMap ⟨x, ((sqrtOp_sq_iff T h0 x).mp hxT).choose⟩,
        ((sqrtOp_sq_iff T h0 x).mp hxT).choose_spec⟩ : (sqrtOp T h0).toPMap.domain) = 0 := by
      ext
      exact hSx
    rw [harg, (sqrtOp T h0).toPMap.map_zero] at hsq
    exact hsq.symm
  · rintro ⟨hxT, hTx⟩
    have hxS : x ∈ (sqrtOp T h0).toPMap.domain := ((sqrtOp_sq_iff T h0 x).mp hxT).choose
    refine ⟨hxS, ?_⟩
    have hnorm := norm_sqrtOp_sq_eq_form_eval T h0 ⟨x, hxS⟩
    have heval : (T.form ⟨0, h0⟩).eval ⟨x, (sqrtOp_domain_eq_form_domain T h0) ▸ hxS⟩ = 0 := by
      have h1 := T.form_eval_domain ⟨0, h0⟩ ⟨x, hxT⟩
      have hsub : (⟨x, (sqrtOp_domain_eq_form_domain T h0) ▸ hxS⟩ : (T.form ⟨0, h0⟩).domain) =
          ⟨x, (T.form_hasFormCore_domain ⟨0, h0⟩).le_domain hxT⟩ := rfl
      rw [hsub, h1, hTx, inner_zero_right, Complex.zero_re]
    rw [heval] at hnorm
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

lemma sqrtOp_invSqrtOnOrtho (T : SelfAdjointOperator H) (h0 : T.toPMap.IsSemiboundedBelow 0)
    (f : (invSqrtOnOrtho T h0).domain) :
    (sqrtOp T h0).toPMap
      ⟨invSqrtOnOrtho T h0 f, invOnOrtho_apply_mem_domain (sqrtOp T h0) _ f⟩ = (f : H) :=
  apply_invOnOrtho (sqrtOp T h0) (sqrtOp_isSemiboundedBelow_zero T h0) f

lemma inner_invSqrtOnOrtho_eq (T : SelfAdjointOperator H) (h0 : T.toPMap.IsSemiboundedBelow 0)
    (f : (invSqrtOnOrtho T h0).domain) (x : (sqrtOp T h0).toPMap.domain) :
    ⟪(f : H), (x : H)⟫_ℂ =
      ⟪invSqrtOnOrtho T h0 f, (sqrtOp T h0).toPMap x⟫_ℂ := by
  have hmem := invOnOrtho_apply_mem_domain (sqrtOp T h0) (sqrtOp_isSemiboundedBelow_zero T h0) f
  have hSf := sqrtOp_invSqrtOnOrtho T h0 f
  rw [← hSf]
  exact (sqrtOp T h0).isSymmetric ⟨invSqrtOnOrtho T h0 f, hmem⟩ x

lemma norm_inner_le_invSqrtOnOrtho_mul_sqrtOp (T : SelfAdjointOperator H)
    (h0 : T.toPMap.IsSemiboundedBelow 0)
    (f : (invSqrtOnOrtho T h0).domain) (x : (sqrtOp T h0).toPMap.domain) :
    ‖⟪(f : H), (x : H)⟫_ℂ‖ ≤ ‖invSqrtOnOrtho T h0 f‖ * ‖(sqrtOp T h0).toPMap x‖ := by
  rw [inner_invSqrtOnOrtho_eq T h0 f x]
  exact norm_inner_le_norm (𝕜 := ℂ) _ _

lemma norm_invSqrtOnOrtho_le_of_lowerBound (T : SelfAdjointOperator H) {c : ℝ}
    (hc : 0 < c) (hB : T.toPMap.IsSemiboundedBelow c) :
    have h0 : T.toPMap.IsSemiboundedBelow 0 :=
      ⟨hB.1, fun x => le_trans (mul_le_mul_of_nonneg_right hc.le (sq_nonneg _)) (hB.2 x)⟩
    (invSqrtOnOrtho T h0).domain = ⊤ ∧
    ∀ f : (invSqrtOnOrtho T h0).domain,
      ‖invSqrtOnOrtho T h0 f‖ ≤ (Real.sqrt c)⁻¹ * ‖(f : H)‖ := by
  have h0 : T.toPMap.IsSemiboundedBelow 0 :=
    ⟨hB.1, fun x => le_trans (mul_le_mul_of_nonneg_right hc.le (sq_nonneg _)) (hB.2 x)⟩
  -- For `x ∈ D(sqrtOp)`: `c ‖x‖² ≤ ‖sqrtOp x‖²` because `D(T)` is a core of `T.form`!
  have hlb : ∀ x : (sqrtOp T h0).toPMap.domain,
      c * ‖(x : H)‖ ^ 2 ≤ ‖(sqrtOp T h0).toPMap x‖ ^ 2 := by
    intro x
    rw [norm_sqrtOp_sq_eq_form_eval T h0 x]
    have hq_lb : ∀ y : (T.form ⟨0, h0⟩).domain, c * ‖(y : H)‖ ^ 2 ≤ (T.form ⟨0, h0⟩).eval y := by
      intro y
      have hcore := T.form_hasFormCore_domain ⟨0, h0⟩
      obtain ⟨γ, hγ⟩ := (T.form ⟨0, h0⟩).exists_coerciveShift
      have hdense := (SemiboundedForm.hasFormCore_iff_of_shift hγ).mp hcore |>.2
      -- Approximate `y` in `FormSpace` by `u_n ∈ D(T)`
      have hseq : ∀ n : ℕ, ∃ u : T.toPMap.domain,
          ‖(⟨⟨u.1, hcore.le_domain u.2⟩⟩ : FormSpace (T.form ⟨0, h0⟩) γ hγ) - ⟨y⟩‖ <
            ((n : ℝ) + 1)⁻¹ := fun n => by
        obtain ⟨z, hz_ball, hz_mem⟩ := Metric.dense_iff.mp hdense ⟨y⟩ ((n : ℝ) + 1)⁻¹ (by positivity)
        exact ⟨⟨z.val.1, hz_mem⟩, by rwa [Metric.mem_ball, dist_eq_norm] at hz_ball⟩
      choose u hu using hseq
      have htend : Tendsto
          (fun n => (⟨⟨(u n).1, hcore.le_domain (u n).2⟩⟩ : FormSpace (T.form ⟨0, h0⟩) γ hγ))
          atTop (nhds ⟨y⟩) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
        refine ⟨N, fun n hn => ?_⟩
        rw [dist_eq_norm]
        calc _ < ((n : ℝ) + 1)⁻¹ := hu n
          _ < ε := by
            rw [inv_lt_comm₀ (by positivity) hε]
            have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
      have htendH : Tendsto (fun n => ((u n).1 : H)) atTop (nhds (y : H)) := by
        have h := ((FormSpace.toHilbert (T.form ⟨0, h0⟩) γ hγ).continuous.tendsto ⟨y⟩).comp htend
        exact h
      have hLHS : Tendsto (fun n => (c + γ) * ‖((u n).1 : H)‖ ^ 2) atTop
          (nhds ((c + γ) * ‖(y : H)‖ ^ 2)) :=
        ((continuous_const.mul (continuous_norm.pow 2)).tendsto _).comp htendH
      have hRHS : Tendsto
          (fun n => ‖(⟨⟨(u n).1, hcore.le_domain (u n).2⟩⟩ : FormSpace (T.form ⟨0, h0⟩) γ hγ)‖ ^ 2)
          atTop (nhds (‖(⟨y⟩ : FormSpace (T.form ⟨0, h0⟩) γ hγ)‖ ^ 2)) :=
        ((continuous_norm.pow 2).tendsto _).comp htend
      have hle_n : ∀ n, (c + γ) * ‖((u n).1 : H)‖ ^ 2 ≤
          ‖(⟨⟨(u n).1, hcore.le_domain (u n).2⟩⟩ : FormSpace (T.form ⟨0, h0⟩) γ hγ)‖ ^ 2 := fun n => by
        rw [FormSpace.norm_sq_eq, T.form_eval_domain ⟨0, h0⟩ (u n)]
        have := hB.2 (u n)
        linarith
      have hlim := le_of_tendsto_of_tendsto hLHS hRHS (Eventually.of_forall hle_n)
      rw [FormSpace.norm_sq_eq] at hlim
      linarith
    exact hq_lb ⟨x.1, (sqrtOp_domain_eq_form_domain T h0) ▸ x.2⟩
  have hsqrt_lb : ∀ x : (sqrtOp T h0).toPMap.domain,
      Real.sqrt c * ‖(x : H)‖ ≤ ‖(sqrtOp T h0).toPMap x‖ := fun x => by
    have h1 := hlb x
    have hsq : (Real.sqrt c * ‖(x : H)‖) ^ 2 ≤ ‖(sqrtOp T h0).toPMap x‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc.le]
      exact h1
    nlinarith [norm_nonneg (x : H), norm_nonneg ((sqrtOp T h0).toPMap x), Real.sqrt_nonneg c]
  have hdom : (invSqrtOnOrtho T h0).domain = ⊤ := by
    -- `0 ∈ operatorResolventSet (sqrtOp T h0)` since `(sqrtOp T h0)` is self-adjoint and `‖S x‖ ≥ √c ‖x‖`!
    have hS_ker : (sqrtOp T h0).kerSub = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x ⟨hx, hSx⟩
      have h1 := hsqrt_lb ⟨x, hx⟩
      rw [hSx, norm_zero] at h1
      have hpos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
      exact norm_eq_zero.mp (le_antisymm (by nlinarith) (norm_nonneg x))
    -- Range of `sqrtOp T h0` is closed and dense (`Ran Sᗮ = ker S = ⊥`)
    have hclosed : IsClosed (LinearMap.range (sqrtOp T h0).toPMap.toFun : Set H) := by
      rw [← isSeqClosed_iff_isClosed]
      intro u y hu hy
      choose x hx using hu
      have hxcauchy : CauchySeq (fun n => (x n : H)) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (Real.sqrt c * ε)
          (mul_pos (Real.sqrt_pos.mpr hc) hε)
        refine ⟨N, fun n hn m hm => ?_⟩
        rw [dist_eq_norm]
        have h1 := hsqrt_lb (x n - x m)
        have hxn : (sqrtOp T h0).toPMap (x n) = u n := hx n
        have hxm : (sqrtOp T h0).toPMap (x m) = u m := hx m
        rw [(sqrtOp T h0).toPMap.map_sub, hxn, hxm] at h1
        change Real.sqrt c * ‖(x n : H) - (x m : H)‖ ≤ ‖u n - u m‖ at h1
        have h2 := hN n hn m hm
        rw [dist_eq_norm] at h2
        have hpos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
        nlinarith
      obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hxcauchy
      have hcl := (sqrtOp T h0).isClosed
      have hmem_graph : (x₀, y) ∈ (sqrtOp T h0).toPMap.graph := by
        have hseq_mem : ∀ n, ((x n : H), u n) ∈ (sqrtOp T h0).toPMap.graph := fun n => by
          have hxn : (sqrtOp T h0).toPMap (x n) = u n := hx n
          rw [← hxn]
          exact (sqrtOp T h0).toPMap.mem_graph (x n)
        exact hcl.mem_of_tendsto (hx₀.prodMk_nhds hy) (Eventually.of_forall hseq_mem)
      rw [LinearPMap.mem_graph_iff] at hmem_graph
      obtain ⟨z, hz⟩ := hmem_graph
      exact ⟨z, hz.2⟩
    have hdense : Dense (LinearMap.range (sqrtOp T h0).toPMap.toFun : Set H) := by
      rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe]
      suffices (LinearMap.range (sqrtOp T h0).toPMap.toFun).topologicalClosure = ⊤ by rw [this]; rfl
      rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
      intro z hz
      have hz_dom : z ∈ (sqrtOp T h0).toPMap.adjoint.domain := by
        apply LinearPMap.mem_adjoint_domain_of_exists
        refine ⟨0, fun x => ?_⟩
        have h0' : ⟪z, (sqrtOp T h0).toPMap x⟫_ℂ = 0 :=
          (Submodule.mem_orthogonal' _ z).mp hz _ ⟨x, rfl⟩
        rw [h0', inner_zero_left]
      have hz_S : z ∈ (sqrtOp T h0).toPMap.domain := by
        rwa [LinearPMap.isSelfAdjoint_def.mp (sqrtOp T h0).isSelfAdjoint] at hz_dom
      have hSz : (sqrtOp T h0).toPMap ⟨z, hz_S⟩ = 0 := by
        have h1 := LinearPMap.adjoint_apply_eq (sqrtOp T h0).dense_domain ⟨z, hz_dom⟩ (x₀ := 0) fun x => by
          have h0' : ⟪z, (sqrtOp T h0).toPMap x⟫_ℂ = 0 :=
            (Submodule.mem_orthogonal' _ z).mp hz _ ⟨x, rfl⟩
          rw [h0', inner_zero_left]
        have h2 : (sqrtOp T h0).toPMap.adjoint ⟨z, hz_dom⟩ = (sqrtOp T h0).toPMap ⟨z, hz_S⟩ :=
          (LinearPMap.dExt_iff.mp (LinearPMap.isSelfAdjoint_def.mp (sqrtOp T h0).isSelfAdjoint)).2 rfl
        exact h2.symm.trans h1
      have hz_ker : z ∈ (sqrtOp T h0).kerSub := ⟨hz_S, hSz⟩
      rw [hS_ker] at hz_ker
      exact hz_ker
    rw [Submodule.eq_top_iff']
    intro y
    have hmem : y ∈ _root_.closure (LinearMap.range (sqrtOp T h0).toPMap.toFun : Set H) := hdense y
    rwa [hclosed.closure_eq] at hmem
  refine ⟨hdom, fun f => ?_⟩
  have hmem := invOnOrtho_apply_mem_domain (sqrtOp T h0) (sqrtOp_isSemiboundedBelow_zero T h0) f
  have h1 := hsqrt_lb ⟨invSqrtOnOrtho T h0 f, hmem⟩
  rw [sqrtOp_invSqrtOnOrtho T h0 f] at h1
  have hpos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  rw [inv_mul_eq_div, le_div_iff₀' hpos]
  exact h1

/-! ### Douglas Range Inclusion and Unbounded Löwner–Heinz Theorem -/

/-- **Douglas Range Inclusion Lemma**: if `A, B : H →L[ℂ] H` satisfy `‖A.adjoint x‖ ≤ c * ‖B.adjoint x‖` for all
`x` (`0 ≤ c`), then there exists `C : H →L[ℂ] H` with `‖C‖ ≤ c` and `A = B ∘L C` (in particular,
`Ran A ≤ Ran B`). -/
theorem douglas_range_le {A B : H →L[ℂ] H} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : H, ‖A.adjoint x‖ ≤ c * ‖B.adjoint x‖) :
    ∃ C : H →L[ℂ] H, ‖C‖ ≤ c ∧ A = B ∘L C := by
  set R : Submodule ℂ H := LinearMap.range B.adjoint.toLinearMap
  set clR : Submodule ℂ H := R.topologicalClosure
  have : CompleteSpace clR := R.isClosed_topologicalClosure.completeSpace_coe
  have : clR.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace clR
  -- Define `D₀ : R →ₗ[ℂ] H` by `B.adjoint x ↦ A.adjoint x`
  let D₀ : R →ₗ[ℂ] H :=
    { toFun := fun y => A.adjoint y.2.choose
      map_add' := fun y₁ y₂ => by
        have h12 : B.adjoint (y₁ + y₂).2.choose = ((y₁ + y₂ : _) : H) := (y₁ + y₂).2.choose_spec
        have h1 : B.adjoint y₁.2.choose = (y₁ : H) := y₁.2.choose_spec
        have h2 : B.adjoint y₂.2.choose = (y₂ : H) := y₂.2.choose_spec
        have hdiff : B.adjoint ((y₁ + y₂).2.choose - (y₁.2.choose + y₂.2.choose)) = 0 := by
          rw [map_sub, map_add, h12, h1, h2]
          exact sub_self _
        have hA0 : A.adjoint ((y₁ + y₂).2.choose - (y₁.2.choose + y₂.2.choose)) = 0 := by
          have hb := h ((y₁ + y₂).2.choose - (y₁.2.choose + y₂.2.choose))
          rw [hdiff, norm_zero, mul_zero] at hb
          exact norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))
        rw [map_sub, map_add, sub_eq_zero] at hA0
        exact hA0
      map_smul' := fun r y => by
        have hry : B.adjoint (r • y).2.choose = ((r • y : _) : H) := (r • y).2.choose_spec
        have hy : B.adjoint y.2.choose = (y : H) := y.2.choose_spec
        have hdiff : B.adjoint ((r • y).2.choose - r • y.2.choose) = 0 := by
          rw [map_sub, map_smul, hry, hy]
          exact sub_self _
        have hA0 : A.adjoint ((r • y).2.choose - r • y.2.choose) = 0 := by
          have hb := h ((r • y).2.choose - r • y.2.choose)
          rw [hdiff, norm_zero, mul_zero] at hb
          exact norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))
        rw [map_sub, map_smul, sub_eq_zero] at hA0
        simpa using hA0 }
  have hD₀_apply : ∀ x : H, D₀ ⟨B.adjoint x, ⟨x, rfl⟩⟩ = A.adjoint x := fun x => by
    change A.adjoint (Exists.choose (⟨x, rfl⟩ : ∃ u, B.adjoint u = B.adjoint x)) = A.adjoint x
    set u := Exists.choose (⟨x, rfl⟩ : ∃ u, B.adjoint u = B.adjoint x)
    have hu : B.adjoint u = B.adjoint x :=
      Exists.choose_spec (⟨x, rfl⟩ : ∃ u, B.adjoint u = B.adjoint x)
    have h0 := h (u - x)
    rw [map_sub, map_sub, hu, sub_self, norm_zero, mul_zero] at h0
    have hA0 : A.adjoint u - A.adjoint x = 0 := norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))
    exact sub_eq_zero.mp hA0
  let D₀C : R →L[ℂ] H := LinearMap.mkContinuous D₀ c fun y => by
    obtain ⟨x, hx⟩ := y.2
    have hy : y = ⟨B.adjoint x, ⟨x, rfl⟩⟩ := Subtype.ext hx.symm
    rw [hy, hD₀_apply]
    exact h x
  -- Extend `D₀C` by continuity from dense `R` to `clR`
  let ι : R →ₗᵢ[ℂ] clR :=
    { toFun := fun y => ⟨y.1, R.le_topologicalClosure y.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      norm_map' := fun _ => rfl }
  have hι_dense : DenseRange ι.toContinuousLinearMap := by
    intro ⟨z, hz⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hz' : z ∈ _root_.closure (R : Set H) := hz
    obtain ⟨w, hw, hzw⟩ := Metric.mem_closure_iff.mp hz' ε hε
    exact ⟨⟨w, R.le_topologicalClosure hw⟩, ⟨⟨w, hw⟩, rfl⟩, hzw⟩
  let D₁ : clR →L[ℂ] H := D₀C.extend ι.toContinuousLinearMap
  have hD₁_eq : ∀ y : R, D₁ (ι y) = D₀C y := fun y =>
    ContinuousLinearMap.extend_eq D₀C hι_dense ι.isometry.isUniformInducing y
  have hD₁_norm : ‖D₁‖ ≤ c := by
    refine ContinuousLinearMap.opNorm_le_bound _ hc fun z => ?_
    have hmem : z ∈ _root_.closure (Set.range ι) := hι_dense z
    have hclosed : IsClosed {w : clR | ‖D₁ w‖ ≤ c * ‖w‖} :=
      isClosed_le (continuous_norm.comp D₁.continuous) (continuous_const.mul continuous_norm)
    have hsub : Set.range ι ⊆ {w : clR | ‖D₁ w‖ ≤ c * ‖w‖} := by
      rintro _ ⟨y, rfl⟩
      simp only [Set.mem_ofPred_eq, hD₁_eq]
      calc ‖D₀C y‖ ≤ ‖D₀C‖ * ‖y‖ := D₀C.le_opNorm y
        _ ≤ c * ‖y‖ := mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ hc _) (norm_nonneg _)
        _ = c * ‖ι y‖ := by rw [ι.norm_map]
    exact closure_minimal hsub hclosed hmem
  let D : H →L[ℂ] H := D₁.comp clR.orthogonalProjectionOnto
  have hD_norm : ‖D‖ ≤ c := by
    calc ‖D‖ ≤ ‖D₁‖ * ‖clR.orthogonalProjectionOnto‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ c * 1 := mul_le_mul hD₁_norm clR.orthogonalProjectionOnto_norm_le
          (norm_nonneg clR.orthogonalProjectionOnto) hc
      _ = c := mul_one c
  have hDB : D ∘L B.adjoint = A.adjoint := by
    ext x
    change D₁ (clR.orthogonalProjectionOnto (B.adjoint x)) = A.adjoint x
    have hproj : clR.orthogonalProjectionOnto (B.adjoint x) = ι ⟨B.adjoint x, ⟨x, rfl⟩⟩ := by
      ext
      change clR.starProjection (B.adjoint x) = B.adjoint x
      exact Submodule.starProjection_eq_self_iff.mpr (R.le_topologicalClosure ⟨x, rfl⟩)
    rw [hproj, hD₁_eq]
    exact hD₀_apply x
  refine ⟨D.adjoint, ?_, ?_⟩
  · rwa [LinearIsometryEquiv.norm_map]
  · have hadj := congrArg ContinuousLinearMap.adjoint hDB
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.adjoint_adjoint] at hadj
    exact hadj.symm

/-- **Resolvent Order Reversal**: if `A, B ≥ 0` are self-adjoint and `A.form ≤ B.form`
(i.e. `Q(B) ≤ Q(A)` and `q_A ≤ q_B` on `Q(B)`), then for every `μ > 0`,
`(B + μ)⁻¹ ≤ (A + μ)⁻¹` in the Loewner order. -/
theorem resolvent_antitone_of_form_le {A B : SelfAdjointOperator H}
    (hA0 : A.toPMap.IsSemiboundedBelow 0) (hB0 : B.toPMap.IsSemiboundedBelow 0)
    (hle_dom : (B.form ⟨0, hB0⟩).domain ≤ (A.form ⟨0, hA0⟩).domain)
    (hle_eval : ∀ x : (B.form ⟨0, hB0⟩).domain,
      (A.form ⟨0, hA0⟩).eval ⟨x.1, hle_dom x.2⟩ ≤ (B.form ⟨0, hB0⟩).eval x)
    {μ : ℝ} (hμ : 0 < μ) :
    shiftedResolvent B.toPMap μ ≤ shiftedResolvent A.toPMap μ := by
  set RA := shiftedResolvent A.toPMap μ
  set RB := shiftedResolvent B.toPMap μ
  have hresA : (-(μ : ℝ) : ℂ) ∈ operatorResolventSet A.toPMap := by
    simpa using (mem_operatorResolventSet_of_lt_lowerBound A.isSelfAdjoint hA0 (a := -μ) (by linarith)).1
  have hresB : (-(μ : ℝ) : ℂ) ∈ operatorResolventSet B.toPMap := by
    simpa using (mem_operatorResolventSet_of_lt_lowerBound B.isSelfAdjoint hB0 (a := -μ) (by linarith)).1
  have hRAsa : IsSelfAdjoint RA := by
    simpa [RA, shiftedResolvent] using
      resolvent_real_isSelfAdjoint A.isSelfAdjoint (a := -μ) (by simpa using hresA)
  have hRBsa : IsSelfAdjoint RB := by
    simpa [RB, shiftedResolvent] using
      resolvent_real_isSelfAdjoint B.isSelfAdjoint (a := -μ) (by simpa using hresB)
  set qA := A.form ⟨0, hA0⟩
  set qB := B.form ⟨0, hB0⟩
  refine le_of_forall_inner_re_le hRBsa hRAsa fun f => ?_
  have hxB : RB f ∈ B.toPMap.domain := resolvent_mem_domain hresB f
  have hyA : RA f ∈ A.toPMap.domain := resolvent_mem_domain hresA f
  have hxQ : RB f ∈ qB.domain := (B.form_hasFormCore_domain ⟨0, hB0⟩).le_domain hxB
  have hxQA : RB f ∈ qA.domain := hle_dom hxQ
  have hyQA : RA f ∈ qA.domain := (A.form_hasFormCore_domain ⟨0, hA0⟩).le_domain hyA
  set xA : qA.domain := ⟨RB f, hxQA⟩
  set yA : qA.domain := ⟨RA f, hyQA⟩
  -- `0 ≤ (qA + μ)(xA - yA)`
  have hnn : 0 ≤ qA.eval (xA - yA) + μ * ‖(xA : H) - (yA : H)‖ ^ 2 := by
    have hqA_nn : 0 ≤ qA.eval (xA - yA) := by simpa using A.form_eval_nonneg hA0 (xA - yA)
    positivity
  -- Expand `qA.eval (xA - yA)` and `‖xA - yA‖²`
  have hq_exp : qA.eval (xA - yA) =
      qA.eval xA - 2 * (qA.toSesq xA yA).re + qA.eval yA := by
    change (qA.toSesq (xA - yA) (xA - yA)).re = _
    rw [map_sub qA.toSesq, LinearMap.sub_apply, map_sub, map_sub]
    have hherm : (qA.toSesq yA xA).re = (qA.toSesq xA yA).re := by
      rw [← qA.isHermitian xA yA, Complex.conj_re]
    simp only [Complex.sub_re]
    change qA.eval xA - (qA.toSesq xA yA).re - ((qA.toSesq yA xA).re - qA.eval yA) = _
    linarith
  have hn_exp : ‖(xA : H) - (yA : H)‖ ^ 2 =
      ‖(xA : H)‖ ^ 2 - 2 * (⟪(xA : H), (yA : H)⟫_ℂ).re + ‖(yA : H)‖ ^ 2 := by
    have hre : RCLike.re ⟪(xA : H), (yA : H)⟫_ℂ = (⟪(xA : H), (yA : H)⟫_ℂ).re := rfl
    rw [norm_sub_sq (𝕜 := ℂ), hre]
  -- Compute `(qA + μ)(xA, yA) = ⟪RB f, f⟫`, `(qA + μ)(yA) = Re ⟪RA f, f⟫`, `(qB + μ)(x) = Re ⟪RB f, f⟫`
  have hAform := A.form_toSelfAdjointOperator ⟨0, hA0⟩
  have hdom_eq : A.toPMap.domain = qA.associatedDomain :=
    (congrArg (fun S : SelfAdjointOperator H => S.toPMap.domain) hAform).symm
  have hy_assoc : RA f ∈ qA.associatedDomain := hdom_eq ▸ hyA
  have hxy : qA.toSesq xA yA + (μ : ℂ) * ⟪(xA : H), (yA : H)⟫_ℂ = ⟪RB f, f⟫_ℂ := by
    have hinner := SemiboundedForm.associatedPMap_inner qA (A.form_dense_domain ⟨0, hA0⟩)
      ⟨RA f, hy_assoc⟩ xA
    have hval : qA.associatedPMap (A.form_dense_domain ⟨0, hA0⟩) ⟨RA f, hy_assoc⟩ =
        A.toPMap ⟨RA f, hyA⟩ := selfAdjoint_apply_eq_of_eq hAform hy_assoc hyA
    have hAR : A.toPMap ⟨RA f, hyA⟩ + (μ : ℂ) • RA f = f := by
      have h1 := subScalar_resolvent_apply hresA f
      rw [neg_smul, sub_neg_eq_add] at h1
      exact h1
    change qA.toSesq xA ⟨RA f, qA.associatedDomain_le hy_assoc⟩ + (μ : ℂ) * ⟪RB f, RA f⟫_ℂ = _
    rw [← hinner, hval, ← inner_smul_right, ← inner_add_right, hAR]
  have hyy : qA.eval yA + μ * ‖(yA : H)‖ ^ 2 = (⟪f, RA f⟫_ℂ).re := by
    rw [A.form_eval_domain ⟨0, hA0⟩ ⟨RA f, hyA⟩]
    have hAR : A.toPMap ⟨RA f, hyA⟩ + (μ : ℂ) • RA f = f := by
      have h1 := subScalar_resolvent_apply hresA f
      rw [neg_smul, sub_neg_eq_add] at h1
      exact h1
    have h1 : ⟪RA f, f⟫_ℂ = ⟪RA f, A.toPMap ⟨RA f, hyA⟩⟫_ℂ + (μ : ℂ) * ⟪RA f, RA f⟫_ℂ := by
      calc ⟪RA f, f⟫_ℂ = ⟪RA f, A.toPMap ⟨RA f, hyA⟩ + (μ : ℂ) • RA f⟫_ℂ := by rw [hAR]
        _ = ⟪RA f, A.toPMap ⟨RA f, hyA⟩⟫_ℂ + (μ : ℂ) * ⟪RA f, RA f⟫_ℂ := by
            rw [inner_add_right, inner_smul_right]
    have h2 := congrArg Complex.re h1
    have hRA_sq : (⟪RA f, RA f⟫_ℂ).re = ‖RA f‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (RA f)
    rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      hRA_sq, ← inner_conj_symm (RA f) f, Complex.conj_re] at h2
    exact h2.symm
  have hxx : qA.eval xA + μ * ‖(xA : H)‖ ^ 2 ≤ (⟪f, RB f⟫_ℂ).re := by
    have hle := hle_eval ⟨RB f, hxQ⟩
    have hB_eval : qB.eval ⟨RB f, hxQ⟩ + μ * ‖RB f‖ ^ 2 = (⟪f, RB f⟫_ℂ).re := by
      rw [B.form_eval_domain ⟨0, hB0⟩ ⟨RB f, hxB⟩]
      have hBR : B.toPMap ⟨RB f, hxB⟩ + (μ : ℂ) • RB f = f := by
        have h1 := subScalar_resolvent_apply hresB f
        rw [neg_smul, sub_neg_eq_add] at h1
        exact h1
      have h1 : ⟪RB f, f⟫_ℂ = ⟪RB f, B.toPMap ⟨RB f, hxB⟩⟫_ℂ + (μ : ℂ) * ⟪RB f, RB f⟫_ℂ := by
        calc ⟪RB f, f⟫_ℂ = ⟪RB f, B.toPMap ⟨RB f, hxB⟩ + (μ : ℂ) • RB f⟫_ℂ := by rw [hBR]
          _ = ⟪RB f, B.toPMap ⟨RB f, hxB⟩⟫_ℂ + (μ : ℂ) * ⟪RB f, RB f⟫_ℂ := by
              rw [inner_add_right, inner_smul_right]
      have h2 := congrArg Complex.re h1
      have hRB_sq : (⟪RB f, RB f⟫_ℂ).re = ‖RB f‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (RB f)
      rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        hRB_sq, ← inner_conj_symm (RB f) f, Complex.conj_re] at h2
      exact h2.symm
    linarith
  have hxy_re : (qA.toSesq xA yA).re + μ * (⟪(xA : H), (yA : H)⟫_ℂ).re = (⟪f, RB f⟫_ℂ).re := by
    have h1 := congrArg Complex.re hxy
    rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ← inner_conj_symm (RB f) f, Complex.conj_re] at h1
    exact h1
  rw [hq_exp, hn_exp] at hnn
  linarith

/-- **Form Dominance from Resolvent Dominance**: if `A, B ≥ 0` are self-adjoint and
`(B + 1)⁻¹ ≤ c • (A + 1)⁻¹` (`0 ≤ c`), then `Q(B) ≤ Q(A)` and for all `x ∈ Q(B)`,
`(A.form).eval x + ‖x‖² ≤ c * ((B.form).eval x + ‖x‖²)`. -/
theorem form_le_of_resolvent_le {A B : SelfAdjointOperator H}
    (hA0 : A.toPMap.IsSemiboundedBelow 0) (hB0 : B.toPMap.IsSemiboundedBelow 0)
    {c : ℝ} (hc : 0 ≤ c)
    (hR : resolvent B.toPMap ((-1 : ℝ) : ℂ) ≤ c • resolvent A.toPMap ((-1 : ℝ) : ℂ)) :
    ∃ hdom : (B.form ⟨0, hB0⟩).domain ≤ (A.form ⟨0, hA0⟩).domain,
      ∀ x : (B.form ⟨0, hB0⟩).domain,
        (A.form ⟨0, hA0⟩).eval ⟨x.1, hdom x.2⟩ + ‖(x : H)‖ ^ 2 ≤
          c * ((B.form ⟨0, hB0⟩).eval x + ‖(x : H)‖ ^ 2) := by
  set RA := resolvent A.toPMap ((-1 : ℝ) : ℂ)
  set RB := resolvent B.toPMap ((-1 : ℝ) : ℂ)
  set SA := CFC.sqrt RA
  set SB := CFC.sqrt RB
  have hRAnn : 0 ≤ RA := resolvent_real_nonneg A.isSelfAdjoint hA0 (by norm_num)
  have hRBnn : 0 ≤ RB := resolvent_real_nonneg B.isSelfAdjoint hB0 (by norm_num)
  have hSAsa : IsSelfAdjoint SA := by
    change IsSelfAdjoint (CFC.sqrt (resolvent A.toPMap ((-1 : ℝ) : ℂ)))
    rw [sqrtResolvent_eq_cfc hA0]; exact isSelfAdjoint_cfc_real Real.sqrt
  have hSBsa : IsSelfAdjoint SB := by
    change IsSelfAdjoint (CFC.sqrt (resolvent B.toPMap ((-1 : ℝ) : ℂ)))
    rw [sqrtResolvent_eq_cfc hB0]; exact isSelfAdjoint_cfc_real Real.sqrt
  have hSA_sq : SA * SA = RA := CFC.sqrt_mul_sqrt_self RA hRAnn
  have hSB_sq : SB * SB = RB := CFC.sqrt_mul_sqrt_self RB hRBnn
  have hnorm_le : ∀ u : H, ‖SB.adjoint u‖ ≤ Real.sqrt c * ‖SA.adjoint u‖ := fun u => by
    rw [show SB.adjoint = SB from hSBsa, show SA.adjoint = SA from hSAsa]
    have hpos : 0 ≤ (⟪u, (c • RA - RB) u⟫_ℂ).re := inner_re_nonneg_of_nonneg
      (ContinuousLinearMap.le_def.mp hR |> ContinuousLinearMap.nonneg_iff_isPositive.mpr) u
    have h1 : ‖SB u‖ ^ 2 = (⟪u, RB u⟫_ℂ).re := by
      have hsq' : (⟪SB u, SB u⟫_ℂ).re = ‖SB u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (SB u)
      rw [← hsq', ← ContinuousLinearMap.adjoint_inner_right, show SB.adjoint = SB from hSBsa]
      exact congrArg (fun L : H →L[ℂ] H => (⟪u, L u⟫_ℂ).re) hSB_sq
    have h2 : ‖SA u‖ ^ 2 = (⟪u, RA u⟫_ℂ).re := by
      have hsq' : (⟪SA u, SA u⟫_ℂ).re = ‖SA u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (SA u)
      rw [← hsq', ← ContinuousLinearMap.adjoint_inner_right, show SA.adjoint = SA from hSAsa]
      exact congrArg (fun L : H →L[ℂ] H => (⟪u, L u⟫_ℂ).re) hSA_sq
    have hsub : (⟪u, (c • RA - RB) u⟫_ℂ).re = c * (⟪u, RA u⟫_ℂ).re - (⟪u, RB u⟫_ℂ).re := by
      rw [sub_apply, smul_apply, inner_sub_right, Complex.sub_re, ← Complex.coe_smul,
        inner_smul_right, Complex.re_ofReal_mul]
    have hsq : ‖SB u‖ ^ 2 ≤ (Real.sqrt c * ‖SA u‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc, h1, h2]
      linarith
    nlinarith [norm_nonneg (SB u), mul_nonneg (Real.sqrt_nonneg c) (norm_nonneg (SA u))]
  obtain ⟨C, hC_norm, hSB_eq⟩ := douglas_range_le (Real.sqrt_nonneg c) hnorm_le
  have hdom : (B.form ⟨0, hB0⟩).domain ≤ (A.form ⟨0, hA0⟩).domain := by
    intro x hx
    rw [← sqrtOp_domain_eq_form_domain A hA0, sqrtOp_domain_eq_range_sqrtResolvent]
    rw [← sqrtOp_domain_eq_form_domain B hB0, sqrtOp_domain_eq_range_sqrtResolvent] at hx
    obtain ⟨u, rfl⟩ := hx
    refine ⟨C u, ?_⟩
    change SA (C u) = SB u
    rw [hSB_eq]; rfl
  refine ⟨hdom, fun x => ?_⟩
  have hxB : x.1 ∈ (sqrtOp B hB0).toPMap.domain := (sqrtOp_domain_eq_form_domain B hB0).symm ▸ x.2
  obtain ⟨u, hu⟩ := hxB
  have hnorm_id : ∀ (T : SelfAdjointOperator H) (h0 : T.toPMap.IsSemiboundedBelow 0) (v : H),
      (T.form ⟨0, h0⟩).eval
        ⟨CFC.sqrt (resolvent T.toPMap ((-1 : ℝ) : ℂ)) v,
          (sqrtOp_domain_eq_form_domain T h0) ▸ ⟨v, rfl⟩⟩ +
        ‖CFC.sqrt (resolvent T.toPMap ((-1 : ℝ) : ℂ)) v‖ ^ 2 = ‖v‖ ^ 2 := by
    intro T h0 v
    have h1 := norm_sqrtOp_sq_eq_form_eval T h0 ⟨CFC.sqrt (resolvent T.toPMap ((-1 : ℝ) : ℂ)) v, ⟨v, rfl⟩⟩
    rw [← h1, sqrtOp_apply_sqrtResolvent]
    set RT := resolvent T.toPMap ((-1 : ℝ) : ℂ)
    set ST := CFC.sqrt RT
    set BT := cfc (fun r : ℝ => Real.sqrt (1 - r)) RT
    have hSTsa : IsSelfAdjoint ST := by
      change IsSelfAdjoint (CFC.sqrt (resolvent T.toPMap ((-1 : ℝ) : ℂ)))
      rw [sqrtResolvent_eq_cfc h0]; exact isSelfAdjoint_cfc_real Real.sqrt
    have hBTsa : IsSelfAdjoint BT := isSelfAdjoint_cfc_real _
    have ⟨_, hBBSS⟩ := sqrt_B_sq_add_S_sq h0
    have hBT_sq : (⟪BT v, BT v⟫_ℂ).re = ‖BT v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (BT v)
    have hST_sq : (⟪ST v, ST v⟫_ℂ).re = ‖ST v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (ST v)
    rw [← hBT_sq, ← hST_sq, ← Complex.add_re]
    have hb1 : ⟪BT v, BT v⟫_ℂ = ⟪v, (BT * BT) v⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, show BT.adjoint = BT from hBTsa]; rfl
    have hs1 : ⟪ST v, ST v⟫_ℂ = ⟪v, (ST * ST) v⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, show ST.adjoint = ST from hSTsa]; rfl
    rw [hb1, hs1, ← inner_add_right]
    have hsum : (BT * BT) v + (ST * ST) v = v := by
      have h' : (BT * BT + ST * ST) v = (1 : H →L[ℂ] H) v := congrArg (fun L : H →L[ℂ] H => L v) hBBSS
      exact h'
    have hv_sq : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
    rw [hsum, hv_sq]
  have hB_eq : (B.form ⟨0, hB0⟩).eval x + ‖(x : H)‖ ^ 2 = ‖u‖ ^ 2 := by
    have hmk : x = ⟨SB u, (sqrtOp_domain_eq_form_domain B hB0) ▸ ⟨u, rfl⟩⟩ := Subtype.ext hu.symm
    rw [hmk]
    exact hnorm_id B hB0 u
  have hA_eq : (A.form ⟨0, hA0⟩).eval ⟨x.1, hdom x.2⟩ + ‖(x : H)‖ ^ 2 = ‖C u‖ ^ 2 := by
    have hSA_Cu : SA (C u) = x.1 := by
      have hSBu : SB u = x.1 := hu
      rw [← hSBu, hSB_eq]; rfl
    have hmk : (⟨x.1, hdom x.2⟩ : (A.form ⟨0, hA0⟩).domain) =
        ⟨SA (C u), (sqrtOp_domain_eq_form_domain A hA0) ▸ ⟨C u, rfl⟩⟩ := Subtype.ext hSA_Cu.symm
    have hx_eq : (x : H) = SA (C u) := hSA_Cu.symm
    rw [hmk, hx_eq]
    exact hnorm_id A hA0 (C u)
  rw [hA_eq, hB_eq]
  calc ‖C u‖ ^ 2 ≤ (‖C‖ * ‖u‖) ^ 2 := by gcongr; exact C.le_opNorm u
    _ ≤ (Real.sqrt c * ‖u‖) ^ 2 := by gcongr
    _ = c * ‖u‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hc]

/-- **Form-Domain Inclusion from Relative Operator Bound**: if `A, B ≥ 0` are self-adjoint,
`D(B) ≤ D(A)`, and `‖A x‖ ≤ a * ‖B x‖ + b * ‖x‖` on `D(B)` (`a, b ≥ 0`), then
`Q(B) ≤ Q(A)` and `(A.form).eval x + ‖x‖² ≤ (a + b + 1) * ((B.form).eval x + ‖x‖²)`. -/
theorem form_le_of_operator_bound {A B : SelfAdjointOperator H}
    (hA0 : A.toPMap.IsSemiboundedBelow 0) (hB0 : B.toPMap.IsSemiboundedBelow 0)
    (hdom : B.toPMap.domain ≤ A.toPMap.domain)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbdd : ∀ x : B.toPMap.domain,
      ‖A.toPMap ⟨x.1, hdom x.2⟩‖ ≤ a * ‖B.toPMap x‖ + b * ‖(x : H)‖) :
    ∃ hQ : (B.form ⟨0, hB0⟩).domain ≤ (A.form ⟨0, hA0⟩).domain,
      ∀ x : (B.form ⟨0, hB0⟩).domain,
        (A.form ⟨0, hA0⟩).eval ⟨x.1, hQ x.2⟩ + ‖(x : H)‖ ^ 2 ≤
          (a + b + 1) * ((B.form ⟨0, hB0⟩).eval x + ‖(x : H)‖ ^ 2) := by
  set RA := resolvent A.toPMap ((-1 : ℝ) : ℂ)
  set RB := resolvent B.toPMap ((-1 : ℝ) : ℂ)
  have hresA : ((-1 : ℝ) : ℂ) ∈ operatorResolventSet A.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound A.isSelfAdjoint hA0 (by norm_num)).1
  have hresB : ((-1 : ℝ) : ℂ) ∈ operatorResolventSet B.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound B.isSelfAdjoint hB0 (by norm_num)).1
  have hRAsa : IsSelfAdjoint RA := resolvent_real_isSelfAdjoint A.isSelfAdjoint hresA
  have hRBsa : IsSelfAdjoint RB := resolvent_real_isSelfAdjoint B.isSelfAdjoint hresB
  have hRAnn : 0 ≤ RA := resolvent_real_nonneg A.isSelfAdjoint hA0 (by norm_num)
  have hRBnn : 0 ≤ RB := resolvent_real_nonneg B.isSelfAdjoint hB0 (by norm_num)
  set c : ℝ := a + b + 1
  have hc : 0 ≤ c := by linarith
  -- Define bounded `K := (A + 1) RB` with `‖K‖ ≤ c` and `RB = RA ∘L K`
  let K : H →L[ℂ] H :=
    LinearMap.mkContinuous
      { toFun := fun y => A.toPMap ⟨RB y, hdom (resolvent_mem_domain hresB y)⟩ + RB y
        map_add' := fun y₁ y₂ => by
          have hmk : (⟨RB (y₁ + y₂), hdom (resolvent_mem_domain hresB (y₁ + y₂))⟩ : A.toPMap.domain) =
              ⟨RB y₁, hdom (resolvent_mem_domain hresB y₁)⟩ +
              ⟨RB y₂, hdom (resolvent_mem_domain hresB y₂)⟩ := Subtype.ext (map_add RB y₁ y₂)
          rw [hmk, A.toPMap.map_add, map_add]
          abel
        map_smul' := fun r y => by
          have hmk : (⟨RB (r • y), hdom (resolvent_mem_domain hresB (r • y))⟩ : A.toPMap.domain) =
              r • ⟨RB y, hdom (resolvent_mem_domain hresB y)⟩ := Subtype.ext (map_smul RB r y)
          rw [hmk, A.toPMap.map_smul, map_smul, RingHom.id_apply, smul_add] }
      c fun y => by
        set x : B.toPMap.domain := ⟨RB y, resolvent_mem_domain hresB y⟩
        have hBx : B.toPMap x + (x : H) = y := by
          have h1 : B.toPMap x - ((-1 : ℝ) : ℂ) • (x : H) = y := subScalar_resolvent_apply hresB y
          rw [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, sub_neg_eq_add] at h1
          exact h1
        have hsq : ‖B.toPMap x‖ ^ 2 + ‖(x : H)‖ ^ 2 ≤ ‖y‖ ^ 2 := by
          rw [← hBx, norm_add_sq (𝕜 := ℂ)]
          have hre : 0 ≤ RCLike.re ⟪B.toPMap x, (x : H)⟫_ℂ := by
            change 0 ≤ (⟪B.toPMap x, (x : H)⟫_ℂ).re
            rw [← inner_conj_symm, Complex.conj_re]
            simpa [zero_mul] using hB0.2 x
          linarith
        have hB_le : ‖B.toPMap x‖ ≤ ‖y‖ := by nlinarith [norm_nonneg (B.toPMap x), norm_nonneg y]
        have hx_le : ‖(x : H)‖ ≤ ‖y‖ := by nlinarith [norm_nonneg (x : H), norm_nonneg y]
        change ‖A.toPMap ⟨x.1, hdom x.2⟩ + (x : H)‖ ≤ c * ‖y‖
        calc ‖A.toPMap ⟨x.1, hdom x.2⟩ + (x : H)‖
            ≤ ‖A.toPMap ⟨x.1, hdom x.2⟩‖ + ‖(x : H)‖ := norm_add_le _ _
          _ ≤ (a * ‖B.toPMap x‖ + b * ‖(x : H)‖) + ‖(x : H)‖ := by linarith [hbdd x]
          _ ≤ a * ‖y‖ + b * ‖y‖ + ‖y‖ := by nlinarith
          _ = c * ‖y‖ := by ring
  have hK_norm : ‖K‖ ≤ c := LinearMap.mkContinuous_norm_le _ hc _
  have hRB_eq : RB = RA ∘L K := by
    ext y
    change RB y = RA (A.toPMap ⟨RB y, hdom (resolvent_mem_domain hresB y)⟩ + RB y)
    have h1 : RA (A.toPMap ⟨RB y, hdom (resolvent_mem_domain hresB y)⟩ -
        ((-1 : ℝ) : ℂ) • RB y) = RB y :=
      resolvent_subScalar_apply hresA ⟨RB y, hdom (resolvent_mem_domain hresB y)⟩
    have hneg : ((-1 : ℝ) : ℂ) • RB y = -(RB y) := by simp
    rw [hneg, sub_neg_eq_add] at h1
    exact h1.symm
  have hRB_adj : RB = K.adjoint ∘L RA := by
    have h1 := congrArg ContinuousLinearMap.adjoint hRB_eq
    rw [ContinuousLinearMap.adjoint_comp, show RB.adjoint = RB from hRBsa, show RA.adjoint = RA from hRAsa] at h1
    exact h1
  -- Therefore `RB * RB ≤ c² • (RA * RA)`!
  have hsq_le : RB * RB ≤ (c ^ 2) • (RA * RA) := by
    have hRB2_sa : IsSelfAdjoint (RB * RB) := isSelfAdjoint_mul_self hRBsa
    have hRA2_sa : IsSelfAdjoint ((c ^ 2) • (RA * RA)) := by
      rw [IsSelfAdjoint, star_smul, star_trivial, (isSelfAdjoint_mul_self hRAsa).star_eq]
    refine le_of_forall_inner_re_le hRB2_sa hRA2_sa fun y => ?_
    have h1 : (⟪y, (RB * RB) y⟫_ℂ).re = ‖RB y‖ ^ 2 := by
      have hsq' : (⟪RB y, RB y⟫_ℂ).re = ‖RB y‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (RB y)
      rw [← hsq', ← ContinuousLinearMap.adjoint_inner_right, show RB.adjoint = RB from hRBsa]; rfl
    have h2 : (⟪y, ((c ^ 2) • (RA * RA)) y⟫_ℂ).re = c ^ 2 * ‖RA y‖ ^ 2 := by
      have hsq' : (⟪RA y, RA y⟫_ℂ).re = ‖RA y‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (RA y)
      rw [smul_apply, ← Complex.coe_smul, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, ← hsq', ← ContinuousLinearMap.adjoint_inner_right,
        show RA.adjoint = RA from hRAsa]; rfl
    rw [h1, h2]
    have hnorm : ‖RB y‖ ≤ c * ‖RA y‖ := by
      rw [hRB_adj]
      calc ‖K.adjoint (RA y)‖ ≤ ‖K.adjoint‖ * ‖RA y‖ := K.adjoint.le_opNorm _
        _ = ‖K‖ * ‖RA y‖ := by rw [LinearIsometryEquiv.norm_map]
        _ ≤ c * ‖RA y‖ := mul_le_mul_of_nonneg_right hK_norm (norm_nonneg _)
    calc ‖RB y‖ ^ 2 ≤ (c * ‖RA y‖) ^ 2 := by gcongr
      _ = c ^ 2 * ‖RA y‖ ^ 2 := mul_pow _ _ _
  -- Apply operator monotonicity of `CFC.sqrt` (`CFC.monotone_sqrt`)!
  have hR_le : RB ≤ c • RA := by
    have hmono := CFC.monotone_sqrt hsq_le
    have hL : CFC.sqrt (RB * RB) = RB := CFC.sqrt_mul_self RB hRBnn
    have hR : CFC.sqrt ((c ^ 2) • (RA * RA)) = c • RA := by
      apply CFC.sqrt_unique (hb := smul_nonneg hc hRAnn)
      rw [smul_mul_smul_comm, sq]
    rw [hL, hR] at hmono
    exact hmono
  exact form_le_of_resolvent_le hA0 hB0 hc hR_le

/-- If two nonnegative self-adjoint operators have equal operator domains with mutual relative
bounds, then their quadratic form domains coincide: `Q(A) = Q(B)`. -/
theorem formDomain_eq_of_operatorDomain_eq {A B : SelfAdjointOperator H}
    (hA0 : A.toPMap.IsSemiboundedBelow 0) (hB0 : B.toPMap.IsSemiboundedBelow 0)
    (hdom : A.toPMap.domain = B.toPMap.domain)
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (hAB : ∀ x : B.toPMap.domain,
      ‖A.toPMap ⟨x.1, hdom.symm ▸ x.2⟩‖ ≤ a₁ * ‖B.toPMap x‖ + b₁ * ‖(x : H)‖)
    (hBA : ∀ x : A.toPMap.domain,
      ‖B.toPMap ⟨x.1, hdom ▸ x.2⟩‖ ≤ a₂ * ‖A.toPMap x‖ + b₂ * ‖(x : H)‖) :
    (A.form ⟨0, hA0⟩).domain = (B.form ⟨0, hB0⟩).domain :=
  le_antisymm
    (form_le_of_operator_bound hB0 hA0 hdom.le ha₂ hb₂ hBA).1
    (form_le_of_operator_bound hA0 hB0 hdom.symm.le ha₁ hb₁ hAB).1

private lemma resolvent_imag_sq_eq_cfc (T : SelfAdjointOperator H)
    (h0 : T.toPMap.IsSemiboundedBelow 0) {ε : ℝ} (hε : 0 < ε) :
    resolvent T.toPMap (-(Complex.I * (ε : ℂ))) ∘L resolvent T.toPMap (Complex.I * (ε : ℂ)) =
      cfc (fun r : ℝ => r ^ 2 / ((1 - r) ^ 2 + ε ^ 2 * r ^ 2))
        (resolvent T.toPMap ((-1 : ℝ) : ℂ)) := by
  set R := resolvent T.toPMap ((-1 : ℝ) : ℂ)
  set Rp := resolvent T.toPMap (Complex.I * (ε : ℂ))
  set Rm := resolvent T.toPMap (-(Complex.I * (ε : ℂ)))
  have hres1 : ((-1 : ℝ) : ℂ) ∈ operatorResolventSet T.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint h0 (by norm_num)).1
  have hresp : Complex.I * (ε : ℂ) ∈ operatorResolventSet T.toPMap :=
    (mem_operatorResolventSet_of_im_ne_zero T.isSelfAdjoint (by simp [hε.ne'])).1
  have hresm : -(Complex.I * (ε : ℂ)) ∈ operatorResolventSet T.toPMap :=
    (mem_operatorResolventSet_of_im_ne_zero T.isSelfAdjoint (by simp [hε.ne'])).1
  have hRsa : IsSelfAdjoint R := resolvent_real_isSelfAdjoint T.isSelfAdjoint hres1
  -- `(T - z)(R w) = (1 - (1 + z) R) w` so `R(z) (1 - (1 + z) R) = R`!
  have hfactor : ∀ (z : ℂ) (hz : z ∈ operatorResolventSet T.toPMap),
      resolvent T.toPMap z * (1 - (1 + z) • R) = R := fun z hz => by
    ext w
    change resolvent T.toPMap z (w - (1 + z) • R w) = R w
    have hRw_dom : R w ∈ T.toPMap.domain := resolvent_mem_domain hres1 w
    have hTRw : T.toPMap ⟨R w, hRw_dom⟩ + R w = w := by
      have h1 : T.toPMap ⟨R w, hRw_dom⟩ - ((-1 : ℝ) : ℂ) • R w = w := subScalar_resolvent_apply hres1 w
      rw [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, sub_neg_eq_add] at h1
      exact h1
    have hsub : w - (1 + z) • R w = T.toPMap ⟨R w, hRw_dom⟩ - z • R w := by
      calc w - (1 + z) • R w = (T.toPMap ⟨R w, hRw_dom⟩ + R w) - (1 + z) • R w := by rw [hTRw]
        _ = T.toPMap ⟨R w, hRw_dom⟩ - z • R w := by rw [add_smul, one_smul]; abel
    rw [hsub]
    exact resolvent_subScalar_apply hz ⟨R w, hRw_dom⟩
  have hf1 : Rm * (1 - (1 - Complex.I * (ε : ℂ)) • R) = R := by
    simpa [sub_eq_add_neg] using hfactor (-(Complex.I * (ε : ℂ))) hresm
  have hf2 : Rp * (1 - (1 + Complex.I * (ε : ℂ)) • R) = R := hfactor (Complex.I * (ε : ℂ)) hresp
  have hcomm_p : Rp * (1 - (1 - Complex.I * (ε : ℂ)) • R) =
      (1 - (1 - Complex.I * (ε : ℂ)) • R) * Rp := by
    have hcommR : Rp * R = R * Rp := resolvent_commute hresp hres1
    simp [mul_sub, sub_mul, hcommR]
  have hprod_factors :
      (1 - (1 - Complex.I * (ε : ℂ)) • R) * (1 - (1 + Complex.I * (ε : ℂ)) • R) =
        (1 - R) * (1 - R) + (ε ^ 2) • (R * R) := by
    have h1 : (1 - Complex.I * (ε : ℂ)) * (1 + Complex.I * (ε : ℂ)) = ((1 + ε ^ 2 : ℝ) : ℂ) := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    have h2 : (1 - Complex.I * (ε : ℂ)) + (1 + Complex.I * (ε : ℂ)) = (2 : ℂ) := by ring
    have hfactor_mul : ∀ c₁ c₂ : ℂ,
        (1 - c₁ • R) * (1 - c₂ • R) = 1 - (c₁ + c₂) • R + (c₁ * c₂) • (R * R) := fun c₁ c₂ => by
      ext v
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, sub_apply,
        add_apply, smul_apply, one_apply_eq_self, map_sub, map_smul, smul_sub, smul_smul,
        add_smul]
      abel_nf
      rw [mul_comm c₂ c₁]
    calc (1 - (1 - Complex.I * (ε : ℂ)) • R) * (1 - (1 + Complex.I * (ε : ℂ)) • R)
        = 1 - ((1 - Complex.I * (ε : ℂ)) + (1 + Complex.I * (ε : ℂ))) • R +
            ((1 - Complex.I * (ε : ℂ)) * (1 + Complex.I * (ε : ℂ))) • (R * R) :=
          hfactor_mul _ _
      _ = 1 - (2 : ℂ) • R + ((1 + ε ^ 2 : ℝ) : ℂ) • (R * R) := by rw [h1, h2]
      _ = (1 - R) * (1 - R) + (ε ^ 2) • (R * R) := by
          have h2R : (2 : ℂ) • R = R + R := two_smul ℂ R
          have h1e : ((1 + ε ^ 2 : ℝ) : ℂ) • (R * R) = R * R + (ε ^ 2) • (R * R) := by
            rw [Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]
            rfl
          rw [h2R, h1e, sub_mul, one_mul, mul_sub, mul_one]
          abel
  have hprod : (Rm * Rp) * ((1 - R) * (1 - R) + (ε ^ 2) • (R * R)) = R * R := by
    calc (Rm * Rp) * ((1 - R) * (1 - R) + (ε ^ 2) • (R * R))
        = Rm * (Rp * ((1 - (1 - Complex.I * (ε : ℂ)) • R) *
            (1 - (1 + Complex.I * (ε : ℂ)) • R))) := by rw [hprod_factors, mul_assoc]
      _ = Rm * ((1 - (1 - Complex.I * (ε : ℂ)) • R) *
            (Rp * (1 - (1 + Complex.I * (ε : ℂ)) • R))) := by
          rw [← mul_assoc Rp, hcomm_p, mul_assoc]
      _ = (Rm * (1 - (1 - Complex.I * (ε : ℂ)) • R)) * R := by rw [hf2, mul_assoc]
      _ = R * R := by rw [hf1]
  have hden_pos : ∀ r : ℝ, 0 < (1 - r) ^ 2 + ε ^ 2 * r ^ 2 := fun r => by
    by_cases hr : r = 0
    · subst hr; norm_num
    · have : 0 < ε ^ 2 * r ^ 2 := by positivity
      linarith [sq_nonneg (1 - r)]
  have hcontD : ContinuousOn (fun r : ℝ => (1 - r) ^ 2 + ε ^ 2 * r ^ 2) (spectrum ℝ R) := by
    fun_prop
  have hcontInv : ContinuousOn (fun r : ℝ => ((1 - r) ^ 2 + ε ^ 2 * r ^ 2)⁻¹) (spectrum ℝ R) :=
    hcontD.inv₀ fun r _ => (hden_pos r).ne'
  have hD_eq : (1 - R) * (1 - R) + (ε ^ 2) • (R * R) =
      cfc (fun r : ℝ => (1 - r) ^ 2 + ε ^ 2 * r ^ 2) R := by
    have h1 : 1 - R = cfc (fun r : ℝ => 1 - r) R := by
      rw [cfc_sub (fun _ => (1 : ℝ)) (fun r => r) R continuousOn_const continuousOn_id,
        cfc_const_one ℝ R, cfc_id' ℝ R]
    have h2 : (1 - R) * (1 - R) = cfc (fun r : ℝ => (1 - r) ^ 2) R := by
      rw [h1, ← cfc_mul _ _ R (by fun_prop) (by fun_prop)]
      exact cfc_congr fun r _ => (sq (1 - r)).symm
    have h3 : (ε ^ 2) • (R * R) = cfc (fun r : ℝ => ε ^ 2 * r ^ 2) R := by
      rw [← sq, ← cfc_pow_id (R := ℝ) R 2 hRsa, ← cfc_const_mul (ε ^ 2) (· ^ 2) R (by fun_prop)]
    rw [h2, h3, ← cfc_add R _ _ (by fun_prop) (by fun_prop)]
  have hD_inv : ((1 - R) * (1 - R) + (ε ^ 2) • (R * R)) *
      cfc (fun r : ℝ => ((1 - r) ^ 2 + ε ^ 2 * r ^ 2)⁻¹) R = 1 := by
    rw [hD_eq, ← cfc_mul _ _ R hcontD hcontInv]
    calc cfc (fun r => ((1 - r) ^ 2 + ε ^ 2 * r ^ 2) * ((1 - r) ^ 2 + ε ^ 2 * r ^ 2)⁻¹) R
        = cfc (fun _ => (1 : ℝ)) R := cfc_congr fun r _ => mul_inv_cancel₀ (hden_pos r).ne'
      _ = 1 := cfc_const_one ℝ R
  change Rm * Rp = _
  calc Rm * Rp = (Rm * Rp) * (((1 - R) * (1 - R) + (ε ^ 2) • (R * R)) *
          cfc (fun r : ℝ => ((1 - r) ^ 2 + ε ^ 2 * r ^ 2)⁻¹) R) := by rw [hD_inv, mul_one]
    _ = (R * R) * cfc (fun r : ℝ => ((1 - r) ^ 2 + ε ^ 2 * r ^ 2)⁻¹) R := by
          rw [← mul_assoc, hprod]
    _ = cfc (fun r : ℝ => r ^ 2) R * cfc (fun r : ℝ => ((1 - r) ^ 2 + ε ^ 2 * r ^ 2)⁻¹) R := by
          rw [← sq, cfc_pow_id (R := ℝ) R 2 hRsa]
    _ = cfc (fun r : ℝ => r ^ 2 / ((1 - r) ^ 2 + ε ^ 2 * r ^ 2)) R := by
          rw [← cfc_mul _ _ R (by fun_prop) hcontInv]
          exact cfc_congr fun r _ => by simp [div_eq_mul_inv]

/-- Resolvent-square operator inequality `(B² + ε²)⁻¹ ≤ c² (A² + (cε)²)⁻¹` from `‖A x‖ ≤ c ‖B x‖`. -/
private lemma unbounded_lownerHeinz_resolvent_sq_le {A B : SelfAdjointOperator H}
    (hdom : B.toPMap.domain ≤ A.toPMap.domain)
    {c : ℝ} (hc : 0 < c)
    (hbdd : ∀ x : B.toPMap.domain, ‖A.toPMap ⟨x.1, hdom x.2⟩‖ ≤ c * ‖B.toPMap x‖)
    {ε : ℝ} (hε : 0 < ε) :
    resolvent B.toPMap (-(Complex.I * (ε : ℂ))) ∘L resolvent B.toPMap (Complex.I * (ε : ℂ)) ≤
      (c ^ 2) • (resolvent A.toPMap (-(Complex.I * ((c * ε : ℝ) : ℂ))) ∘L
        resolvent A.toPMap (Complex.I * ((c * ε : ℝ) : ℂ))) := by
  have hcε : 0 < c * ε := mul_pos hc hε
  have hresAp : Complex.I * ((c * ε : ℝ) : ℂ) ∈ operatorResolventSet A.toPMap :=
    (mem_operatorResolventSet_of_im_ne_zero A.isSelfAdjoint (by simp [hcε.ne'])).1
  have hresAm : -(Complex.I * ((c * ε : ℝ) : ℂ)) ∈ operatorResolventSet A.toPMap :=
    (mem_operatorResolventSet_of_im_ne_zero A.isSelfAdjoint (by simp [hcε.ne'])).1
  have hresBp : Complex.I * (ε : ℂ) ∈ operatorResolventSet B.toPMap :=
    (mem_operatorResolventSet_of_im_ne_zero B.isSelfAdjoint (by simp [hε.ne'])).1
  have hresBm : -(Complex.I * (ε : ℂ)) ∈ operatorResolventSet B.toPMap :=
    (mem_operatorResolventSet_of_im_ne_zero B.isSelfAdjoint (by simp [hε.ne'])).1
  set RAp := resolvent A.toPMap (Complex.I * ((c * ε : ℝ) : ℂ))
  set RAm := resolvent A.toPMap (-(Complex.I * ((c * ε : ℝ) : ℂ)))
  set RBp := resolvent B.toPMap (Complex.I * (ε : ℂ))
  set RBm := resolvent B.toPMap (-(Complex.I * (ε : ℂ)))
  have hpyth : ∀ (T : SelfAdjointOperator H) (η : ℝ) (u : T.toPMap.domain),
      ‖T.toPMap u + (Complex.I * (η : ℂ)) • (u : H)‖ ^ 2 =
        ‖T.toPMap u‖ ^ 2 + η ^ 2 * ‖(u : H)‖ ^ 2 := fun T η u => by
    have h1 := T.isSymmetric.norm_subScalar_sq (-(Complex.I * (η : ℂ))) u
    simpa [LinearPMap.subScalar, sub_neg_eq_add] using h1
  let K : H →L[ℂ] H :=
    LinearMap.mkContinuous
      { toFun := fun y =>
          A.toPMap ⟨RBm y, hdom (resolvent_mem_domain hresBm y)⟩ +
            (Complex.I * ((c * ε : ℝ) : ℂ)) • RBm y
        map_add' := fun y₁ y₂ => by
          have hmk : (⟨RBm (y₁ + y₂), hdom (resolvent_mem_domain hresBm (y₁ + y₂))⟩ : A.toPMap.domain) =
              ⟨RBm y₁, hdom (resolvent_mem_domain hresBm y₁)⟩ +
              ⟨RBm y₂, hdom (resolvent_mem_domain hresBm y₂)⟩ := Subtype.ext (map_add RBm y₁ y₂)
          rw [hmk, A.toPMap.map_add, map_add, smul_add]; abel
        map_smul' := fun r y => by
          have hmk : (⟨RBm (r • y), hdom (resolvent_mem_domain hresBm (r • y))⟩ : A.toPMap.domain) =
              r • ⟨RBm y, hdom (resolvent_mem_domain hresBm y)⟩ := Subtype.ext (map_smul RBm r y)
          rw [hmk, A.toPMap.map_smul, map_smul, RingHom.id_apply, smul_add, smul_comm] }
      c fun y => by
        set u : B.toPMap.domain := ⟨RBm y, resolvent_mem_domain hresBm y⟩
        have hBu : B.toPMap u + (Complex.I * (ε : ℂ)) • (u : H) = y := by
          have h1 := subScalar_resolvent_apply hresBm y
          simpa [sub_neg_eq_add] using h1
        have hsqA := hpyth A (c * ε) ⟨u.1, hdom u.2⟩
        have hsqB := hpyth B ε u
        rw [hBu] at hsqB
        have hle_sq : ‖A.toPMap ⟨u.1, hdom u.2⟩ + (Complex.I * ((c * ε : ℝ) : ℂ)) • (u : H)‖ ^ 2 ≤
            (c * ‖y‖) ^ 2 := by
          rw [hsqA, mul_pow, mul_pow, hsqB]
          have hb2 : ‖A.toPMap ⟨u.1, hdom u.2⟩‖ ^ 2 ≤ (c * ‖B.toPMap u‖) ^ 2 := by
            gcongr; exact hbdd u
          rw [mul_pow] at hb2
          nlinarith
        change ‖A.toPMap ⟨u.1, hdom u.2⟩ + (Complex.I * ((c * ε : ℝ) : ℂ)) • (u : H)‖ ≤ c * ‖y‖
        nlinarith [norm_nonneg (A.toPMap ⟨u.1, hdom u.2⟩ + (Complex.I * ((c * ε : ℝ) : ℂ)) • (u : H)),
          mul_nonneg hc.le (norm_nonneg y)]
  have hK_norm : ‖K‖ ≤ c := LinearMap.mkContinuous_norm_le _ hc.le _
  have hRBm_eq : RBm = RAm ∘L K := by
    ext y
    change RBm y = RAm (A.toPMap ⟨RBm y, hdom (resolvent_mem_domain hresBm y)⟩ +
      (Complex.I * ((c * ε : ℝ) : ℂ)) • RBm y)
    have h1 : RAm (A.toPMap ⟨RBm y, hdom (resolvent_mem_domain hresBm y)⟩ -
        (-(Complex.I * ((c * ε : ℝ) : ℂ))) • RBm y) = RBm y :=
      resolvent_subScalar_apply hresAm ⟨RBm y, hdom (resolvent_mem_domain hresBm y)⟩
    rw [neg_smul, sub_neg_eq_add] at h1
    exact h1.symm
  have hRAm_adj : RAm.adjoint = RAp := by
    have hconj : starRingEnd ℂ (-(Complex.I * ((c * ε : ℝ) : ℂ))) = Complex.I * ((c * ε : ℝ) : ℂ) := by
      simp [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    have h1 := resolvent_adjoint A.isSelfAdjoint hresAm (hconj.symm ▸ hresAp)
    rwa [hconj] at h1
  have hRBm_adj : RBm.adjoint = RBp := by
    have hconj : starRingEnd ℂ (-(Complex.I * (ε : ℂ))) = Complex.I * (ε : ℂ) := by
      simp [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    have h1 := resolvent_adjoint B.isSelfAdjoint hresBm (hconj.symm ▸ hresBp)
    rwa [hconj] at h1
  have hRBp_eq : RBp = K.adjoint ∘L RAp := by
    have h1 := congrArg ContinuousLinearMap.adjoint hRBm_eq
    rw [ContinuousLinearMap.adjoint_comp, hRBm_adj, hRAm_adj] at h1
    exact h1
  have hL_sa : IsSelfAdjoint (RBm ∘L RBp) := by
    change (RBm ∘L RBp).adjoint = RBm ∘L RBp
    rw [ContinuousLinearMap.adjoint_comp, ← hRBm_adj, ContinuousLinearMap.adjoint_adjoint]
  have hR_sa : IsSelfAdjoint ((c ^ 2) • (RAm ∘L RAp)) := by
    have h1 : IsSelfAdjoint (RAm ∘L RAp) := by
      change (RAm ∘L RAp).adjoint = RAm ∘L RAp
      rw [ContinuousLinearMap.adjoint_comp, ← hRAm_adj, ContinuousLinearMap.adjoint_adjoint]
    rw [IsSelfAdjoint, star_smul, star_trivial, h1.star_eq]
  refine le_of_forall_inner_re_le hL_sa hR_sa fun y => ?_
  have h1 : (⟪y, (RBm ∘L RBp) y⟫_ℂ).re = ‖RBp y‖ ^ 2 := by
    have hsq' : (⟪RBp y, RBp y⟫_ℂ).re = ‖RBp y‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (RBp y)
    change (⟪y, RBm (RBp y)⟫_ℂ).re = _
    rw [← hsq', ← ContinuousLinearMap.adjoint_inner_right, ← hRBm_adj,
      ContinuousLinearMap.adjoint_adjoint]
  have h2 : (⟪y, ((c ^ 2) • (RAm ∘L RAp)) y⟫_ℂ).re = c ^ 2 * ‖RAp y‖ ^ 2 := by
    have hsq' : (⟪RAp y, RAp y⟫_ℂ).re = ‖RAp y‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (RAp y)
    rw [smul_apply, ← Complex.coe_smul, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    change c ^ 2 * (⟪y, RAm (RAp y)⟫_ℂ).re = _
    rw [← hsq', ← ContinuousLinearMap.adjoint_inner_right, ← hRAm_adj,
      ContinuousLinearMap.adjoint_adjoint]
  rw [h1, h2]
  have hnorm : ‖RBp y‖ ≤ c * ‖RAp y‖ := by
    rw [hRBp_eq]
    calc ‖K.adjoint (RAp y)‖ ≤ ‖K.adjoint‖ * ‖RAp y‖ := K.adjoint.le_opNorm _
      _ = ‖K‖ * ‖RAp y‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ c * ‖RAp y‖ := mul_le_mul_of_nonneg_right hK_norm (norm_nonneg _)
  calc ‖RBp y‖ ^ 2 ≤ (c * ‖RAp y‖) ^ 2 := by gcongr
    _ = c ^ 2 * ‖RAp y‖ ^ 2 := mul_pow _ _ _

/-- Core `ε`-regularized form inequality for the unbounded Löwner–Heinz theorem. -/
private lemma unbounded_lownerHeinz_core_eps {A B : SelfAdjointOperator H}
    (hA0 : A.toPMap.IsSemiboundedBelow 0) (hB0 : B.toPMap.IsSemiboundedBelow 0)
    (hdom : B.toPMap.domain ≤ A.toPMap.domain)
    {c : ℝ} (hc : 0 < c)
    (hbdd : ∀ x : B.toPMap.domain, ‖A.toPMap ⟨x.1, hdom x.2⟩‖ ≤ c * ‖B.toPMap x‖)
    (hQ : (B.form ⟨0, hB0⟩).domain ≤ (A.form ⟨0, hA0⟩).domain)
    (x : B.toPMap.domain) {ε : ℝ} (hε : 0 < ε) :
    (A.form ⟨0, hA0⟩).eval ⟨x.1, hQ ((B.form_hasFormCore_domain ⟨0, hB0⟩).le_domain x.2)⟩ ≤
      c * ((⟪(x : H), B.toPMap x⟫_ℂ).re + ε * ‖(x : H)‖ ^ 2) := by
  have hcε : 0 < c * ε := mul_pos hc hε
  set RA := resolvent A.toPMap ((-1 : ℝ) : ℂ)
  set RB := resolvent B.toPMap ((-1 : ℝ) : ℂ)
  have hresB1 : ((-1 : ℝ) : ℂ) ∈ operatorResolventSet B.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound B.isSelfAdjoint hB0 (by norm_num)).1
  have hRBsa : IsSelfAdjoint RB := resolvent_real_isSelfAdjoint B.isSelfAdjoint hresB1
  have hspecA : spectrum ℝ RA ⊆ Set.Icc 0 1 := spectrum_resolvent_neg_one_subset_Icc hA0
  have hspecB : spectrum ℝ RB ⊆ Set.Icc 0 1 := spectrum_resolvent_neg_one_subset_Icc hB0
  set RAp := resolvent A.toPMap (Complex.I * ((c * ε : ℝ) : ℂ))
  set RAm := resolvent A.toPMap (-(Complex.I * ((c * ε : ℝ) : ℂ)))
  set RBp := resolvent B.toPMap (Complex.I * (ε : ℂ))
  set RBm := resolvent B.toPMap (-(Complex.I * (ε : ℂ)))
  have hM2_le : RBm ∘L RBp ≤ (c ^ 2) • (RAm ∘L RAp) :=
    unbounded_lownerHeinz_resolvent_sq_le hdom hc hbdd hε
  -- Identify `MA := CFC.sqrt (RAm ∘L RAp)` and `MB := CFC.sqrt (RBm ∘L RBp)` via real `cfc`
  have hdenA_pos : ∀ r : ℝ, 0 < (1 - r) ^ 2 + (c * ε) ^ 2 * r ^ 2 := fun r => by
    by_cases hr : r = 0
    · subst hr; norm_num
    · have : 0 < (c * ε) ^ 2 * r ^ 2 := by positivity
      linarith [sq_nonneg (1 - r)]
  have hdenB_pos : ∀ r : ℝ, 0 < (1 - r) ^ 2 + ε ^ 2 * r ^ 2 := fun r => by
    by_cases hr : r = 0
    · subst hr; norm_num
    · have : 0 < ε ^ 2 * r ^ 2 := by positivity
      linarith [sq_nonneg (1 - r)]
  set fA : ℝ → ℝ := fun r => r / Real.sqrt ((1 - r) ^ 2 + (c * ε) ^ 2 * r ^ 2)
  set fB : ℝ → ℝ := fun r => r / Real.sqrt ((1 - r) ^ 2 + ε ^ 2 * r ^ 2)
  have hfA_cont : ContinuousOn fA (spectrum ℝ RA) :=
    continuousOn_id.div (Real.continuous_sqrt.comp (by fun_prop)).continuousOn
      fun r _ => (Real.sqrt_pos.mpr (hdenA_pos r)).ne'
  have hfB_cont : ContinuousOn fB (spectrum ℝ RB) :=
    continuousOn_id.div (Real.continuous_sqrt.comp (by fun_prop)).continuousOn
      fun r _ => (Real.sqrt_pos.mpr (hdenB_pos r)).ne'
  set MA : H →L[ℂ] H := cfc fA RA
  set MB : H →L[ℂ] H := cfc fB RB
  have hMA_nn : 0 ≤ MA := cfc_nonneg fun r hr =>
    div_nonneg (hspecA hr).1 (Real.sqrt_nonneg _)
  have hMB_nn : 0 ≤ MB := cfc_nonneg fun r hr =>
    div_nonneg (hspecB hr).1 (Real.sqrt_nonneg _)
  have hMA_sq : MA * MA = RAm ∘L RAp := by
    rw [resolvent_imag_sq_eq_cfc A hA0 hcε, ← cfc_mul fA fA RA hfA_cont hfA_cont]
    refine cfc_congr fun r _ => ?_
    dsimp [fA]
    rw [div_mul_div_comm, ← sq, Real.mul_self_sqrt (hdenA_pos r).le]
  have hMB_sq : MB * MB = RBm ∘L RBp := by
    rw [resolvent_imag_sq_eq_cfc B hB0 hε, ← cfc_mul fB fB RB hfB_cont hfB_cont]
    refine cfc_congr fun r _ => ?_
    dsimp [fB]
    rw [div_mul_div_comm, ← sq, Real.mul_self_sqrt (hdenB_pos r).le]
  -- Apply `CFC.monotone_sqrt` to get `MB ≤ c • MA`!
  have hM_le : MB ≤ c • MA := by
    have hmono := CFC.monotone_sqrt hM2_le
    have hL : CFC.sqrt (RBm ∘L RBp) = MB := CFC.sqrt_unique hMB_sq hMB_nn
    have hR : CFC.sqrt ((c ^ 2) • (RAm ∘L RAp)) = c • MA := by
      apply CFC.sqrt_unique (hb := smul_nonneg hc.le hMA_nn)
      rw [smul_mul_smul_comm, sq, hMA_sq]
    rw [hL, hR] at hmono
    exact hmono
  -- Use `douglas_range_le` on `CFC.sqrt MB` and `CFC.sqrt MA`!
  set sqA := CFC.sqrt MA
  set sqB := CFC.sqrt MB
  have hsqA_sa : IsSelfAdjoint sqA :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg MA)).isSymmetric |>
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  have hsqB_sa : IsSelfAdjoint sqB :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg MB)).isSymmetric |>
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  have hsq_bound : ∀ v : H, ‖sqB.adjoint v‖ ≤ Real.sqrt c * ‖sqA.adjoint v‖ := fun v => by
    rw [show sqB.adjoint = sqB from hsqB_sa, show sqA.adjoint = sqA from hsqA_sa]
    have hpos : 0 ≤ (⟪v, (c • MA - MB) v⟫_ℂ).re := inner_re_nonneg_of_nonneg
      (ContinuousLinearMap.le_def.mp hM_le |> ContinuousLinearMap.nonneg_iff_isPositive.mpr) v
    have h1 : ‖sqB v‖ ^ 2 = (⟪v, MB v⟫_ℂ).re := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right,
        show sqB.adjoint = sqB from hsqB_sa]
      exact congrArg (fun L : H →L[ℂ] H => (⟪v, L v⟫_ℂ).re) (CFC.sqrt_mul_sqrt_self MB hMB_nn)
    have h2 : ‖sqA v‖ ^ 2 = (⟪v, MA v⟫_ℂ).re := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right,
        show sqA.adjoint = sqA from hsqA_sa]
      exact congrArg (fun L : H →L[ℂ] H => (⟪v, L v⟫_ℂ).re) (CFC.sqrt_mul_sqrt_self MA hMA_nn)
    have hsub : (⟪v, (c • MA - MB) v⟫_ℂ).re = c * (⟪v, MA v⟫_ℂ).re - (⟪v, MB v⟫_ℂ).re := by
      rw [sub_apply, smul_apply, inner_sub_right, Complex.sub_re, ← Complex.coe_smul,
        inner_smul_right, Complex.re_ofReal_mul]
    have hsq : ‖sqB v‖ ^ 2 ≤ (Real.sqrt c * ‖sqA v‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc.le, h1, h2]; linarith
    nlinarith [norm_nonneg (sqB v), mul_nonneg (Real.sqrt_nonneg c) (norm_nonneg (sqA v))]
  obtain ⟨C, hC_norm, hsqB_eq⟩ := douglas_range_le (Real.sqrt_nonneg c) hsq_bound
  -- Represent `x = RB w = MB u` with `u = cfc (√((1-r)² + ε² r²)) RB w`
  set w : H := B.toPMap x + (x : H)
  have hRw : RB w = (x : H) := by
    have h1 := resolvent_subScalar_apply hresB1 x
    have hneg : ((-1 : ℝ) : ℂ) • (x : H) = -(x : H) := by simp
    rw [hneg, sub_neg_eq_add] at h1
    exact h1
  set gB : ℝ → ℝ := fun r => Real.sqrt ((1 - r) ^ 2 + ε ^ 2 * r ^ 2)
  have hgB_cont : ContinuousOn gB (spectrum ℝ RB) :=
    (Real.continuous_sqrt.comp (by fun_prop)).continuousOn
  set u : H := cfc gB RB w
  have hMBu : MB u = (x : H) := by
    have hmul : MB * cfc gB RB = RB := by
      rw [← cfc_mul fB gB RB hfB_cont hgB_cont]
      calc cfc (fun r => fB r * gB r) RB
          = cfc id RB := cfc_congr fun r _ => div_mul_cancel₀ r (Real.sqrt_pos.mpr (hdenB_pos r)).ne'
        _ = RB := cfc_id ℝ RB
    change (MB * cfc gB RB) w = (x : H)
    rw [hmul, hRw]
  -- Bound `Re ⟪u, MB u⟫ ≤ Re ⟪x, B x⟫ + ε ‖x‖²`
  have hu_bound : (⟪u, MB u⟫_ℂ).re ≤ (⟪(x : H), B.toPMap x⟫_ℂ).re + ε * ‖(x : H)‖ ^ 2 := by
    rw [hMBu, ← hRw]
    have hgB_sa : IsSelfAdjoint (cfc gB RB) := isSelfAdjoint_cfc_real gB
    have h1 : ⟪cfc gB RB w, RB w⟫_ℂ = ⟪w, (cfc gB RB * RB) w⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, show (cfc gB RB).adjoint = cfc gB RB from hgB_sa]; rfl
    rw [h1]
    have hle_op : cfc gB RB * RB ≤ (1 - RB) * RB + ε • (RB * RB) := by
      have hL : cfc gB RB * RB = cfc (fun r => gB r * r) RB := by
        calc cfc gB RB * RB = cfc gB RB * cfc id RB := by rw [cfc_id ℝ RB]
          _ = cfc (fun r => gB r * id r) RB := (cfc_mul gB id RB hgB_cont continuousOn_id).symm
          _ = cfc (fun r => gB r * r) RB := rfl
      have hR : (1 - RB) * RB + ε • (RB * RB) = cfc (fun r => (1 - r) * r + ε * r ^ 2) RB := by
        have h1' : ((1 : H →L[ℂ] H) - RB) * RB = cfc (fun r : ℝ => (1 - r) * r) RB := by
          have ha : (1 : H →L[ℂ] H) - RB = cfc (fun r : ℝ => 1 - r) RB := by
            rw [cfc_sub (fun _ => (1 : ℝ)) (fun r => r) RB continuousOn_const continuousOn_id,
              cfc_const_one ℝ RB, cfc_id' ℝ RB]
          calc ((1 : H →L[ℂ] H) - RB) * RB = cfc (fun r : ℝ => 1 - r) RB * cfc id RB := by rw [ha, cfc_id ℝ RB]
            _ = cfc (fun r => (1 - r) * id r) RB := (cfc_mul (fun r : ℝ => 1 - r) id RB (by fun_prop) continuousOn_id).symm
            _ = cfc (fun r => (1 - r) * r) RB := rfl
        have h2' : ε • (RB * RB) = cfc (fun r => ε * r ^ 2) RB := by
          rw [← sq, ← cfc_pow_id (R := ℝ) RB 2 hRBsa, ← cfc_const_mul ε (· ^ 2) RB (by fun_prop)]
        rw [h1', h2', ← cfc_add RB (fun r => (1 - r) * r) (fun r => ε * r ^ 2) (by fun_prop) (by fun_prop)]
      rw [hL, hR]
      refine cfc_mono fun r hr => ?_
      have ⟨hr0, hr1⟩ := hspecB hr
      have hsq_le : gB r ≤ (1 - r) + ε * r := by
        have hnn : 0 ≤ (1 - r) + ε * r := by nlinarith
        have hcross : 0 ≤ (1 - r) * (ε * r) := mul_nonneg (by linarith) (mul_nonneg hε.le hr0)
        have hsq : gB r ^ 2 ≤ ((1 - r) + ε * r) ^ 2 := by
          rw [Real.sq_sqrt (hdenB_pos r).le]
          nlinarith
        nlinarith [Real.sqrt_nonneg ((1 - r) ^ 2 + ε ^ 2 * r ^ 2)]
      calc gB r * r ≤ ((1 - r) + ε * r) * r := mul_le_mul_of_nonneg_right hsq_le hr0
        _ = (1 - r) * r + ε * r ^ 2 := by ring
    have hdiff_nn := inner_re_nonneg_of_nonneg
      (ContinuousLinearMap.le_def.mp hle_op |> ContinuousLinearMap.nonneg_iff_isPositive.mpr) w
    have hRHS_eq : (⟪w, ((1 - RB) * RB + ε • (RB * RB)) w⟫_ℂ).re =
        (⟪(x : H), B.toPMap x⟫_ℂ).re + ε * ‖(x : H)‖ ^ 2 := by
      have h1R : (1 - RB) w = B.toPMap x := by
        change w - RB w = B.toPMap x
        rw [hRw]; dsimp [w]; abel
      have hcomm1 : ((1 - RB) * RB) w = RB ((1 - RB) w) := by
        simp [sub_mul]
      have hterm1 : ⟪w, ((1 - RB) * RB) w⟫_ℂ = ⟪(x : H), B.toPMap x⟫_ℂ := by
        rw [hcomm1, ← ContinuousLinearMap.adjoint_inner_left, show RB.adjoint = RB from hRBsa, hRw, h1R]
      have hterm2 : ⟪w, (ε • (RB * RB)) w⟫_ℂ = (ε : ℂ) * ⟪(x : H), (x : H)⟫_ℂ := by
        rw [smul_apply, ← Complex.coe_smul, inner_smul_right]
        change (ε : ℂ) * ⟪w, RB (RB w)⟫_ℂ = _
        rw [← ContinuousLinearMap.adjoint_inner_left, show RB.adjoint = RB from hRBsa, hRw]
      have hx_sq : (⟪(x : H), (x : H)⟫_ℂ).re = ‖(x : H)‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (x : H)
      rw [add_apply, inner_add_right, Complex.add_re, hterm1, hterm2,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hx_sq]
    have hsub : (⟪w, (((1 - RB) * RB + ε • (RB * RB)) - cfc gB RB * RB) w⟫_ℂ).re =
        (⟪w, ((1 - RB) * RB + ε • (RB * RB)) w⟫_ℂ).re - (⟪w, (cfc gB RB * RB) w⟫_ℂ).re := by
      rw [sub_apply, inner_sub_right, Complex.sub_re]
    rw [hRw]
    linarith
  -- Now set `z := C (sqB u)`; then `sqA z = x` and `‖z‖² ≤ c * Re ⟪u, MB u⟫`!
  set z : H := C (sqB u)
  have hsqA_z : sqA z = (x : H) := by
    have h1 : sqA (C (sqB u)) = (sqA ∘L C) (sqB u) := rfl
    rw [h1, ← hsqB_eq]
    change (sqB * sqB) u = (x : H)
    rw [CFC.sqrt_mul_sqrt_self MB hMB_nn, hMBu]
  have hz_norm : ‖z‖ ^ 2 ≤ c * (⟪u, MB u⟫_ℂ).re := by
    have hsqBu : ‖sqB u‖ ^ 2 = (⟪u, MB u⟫_ℂ).re := by
      have hsq' : (⟪sqB u, sqB u⟫_ℂ).re = ‖sqB u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (sqB u)
      rw [← hsq', ← ContinuousLinearMap.adjoint_inner_right,
        show sqB.adjoint = sqB from hsqB_sa]
      exact congrArg (fun L : H →L[ℂ] H => (⟪u, L u⟫_ℂ).re) (CFC.sqrt_mul_sqrt_self MB hMB_nn)
    calc ‖z‖ ^ 2 ≤ (‖C‖ * ‖sqB u‖) ^ 2 := by gcongr; exact C.le_opNorm _
      _ ≤ (Real.sqrt c * ‖sqB u‖) ^ 2 := by gcongr
      _ = c * ‖sqB u‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hc.le]
      _ = c * (⟪u, MB u⟫_ℂ).re := by rw [hsqBu]
  -- Show `(A.form).eval x ≤ ‖z‖²` by expressing `sqA = SA * cfc hA RA`!
  set hA_fn : ℝ → ℝ := fun r => (Real.sqrt (Real.sqrt ((1 - r) ^ 2 + (c * ε) ^ 2 * r ^ 2)))⁻¹
  have hhA_cont : ContinuousOn hA_fn (spectrum ℝ RA) :=
    (Real.continuous_sqrt.comp (Real.continuous_sqrt.comp (by fun_prop))).continuousOn.inv₀ fun r _ =>
        (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (hdenA_pos r))).ne'
  have hsqA_factor : sqA = CFC.sqrt RA * cfc hA_fn RA := by
    have hsqA_eq : sqA = cfc (fun r => Real.sqrt (fA r)) RA := by
      apply CFC.sqrt_unique (hb := cfc_nonneg fun r _ => Real.sqrt_nonneg _)
      rw [← cfc_mul (fun r => Real.sqrt (fA r)) (fun r => Real.sqrt (fA r)) RA
        (Real.continuous_sqrt.continuousOn.comp hfA_cont (Set.mapsTo_univ _ _))
        (Real.continuous_sqrt.continuousOn.comp hfA_cont (Set.mapsTo_univ _ _))]
      exact cfc_congr fun r hr => Real.mul_self_sqrt (div_nonneg (hspecA hr).1 (Real.sqrt_nonneg _))
    rw [hsqA_eq, sqrtResolvent_eq_cfc hA0,
      ← cfc_mul Real.sqrt hA_fn RA Real.continuous_sqrt.continuousOn hhA_cont]
    refine cfc_congr fun r hr => ?_
    dsimp [fA, hA_fn]
    rw [Real.sqrt_div (hspecA hr).1, div_eq_mul_inv]
  set v : H := cfc hA_fn RA z
  have hx_SA : CFC.sqrt RA v = (x : H) := by
    rw [← hsqA_z, hsqA_factor]; rfl
  have hqA_le_z : (A.form ⟨0, hA0⟩).eval
      ⟨x.1, hQ ((B.form_hasFormCore_domain ⟨0, hB0⟩).le_domain x.2)⟩ ≤ ‖z‖ ^ 2 := by
    have hmk : (⟨x.1, hQ ((B.form_hasFormCore_domain ⟨0, hB0⟩).le_domain x.2)⟩ :
        (A.form ⟨0, hA0⟩).domain) =
        ⟨CFC.sqrt RA v, (sqrtOp_domain_eq_form_domain A hA0) ▸ ⟨v, rfl⟩⟩ := Subtype.ext hx_SA.symm
    rw [hmk, ← norm_sqrtOp_sq_eq_form_eval A hA0 ⟨CFC.sqrt RA v, ⟨v, rfl⟩⟩,
      sqrtOp_apply_sqrtResolvent]
    set BA := cfc (fun r : ℝ => Real.sqrt (1 - r)) RA
    have hB_prod : BA * cfc hA_fn RA =
        cfc (fun r => Real.sqrt (1 - r) * hA_fn r) RA :=
      (cfc_mul _ _ RA (by fun_prop) hhA_cont).symm
    change ‖(BA * cfc hA_fn RA) z‖ ^ 2 ≤ ‖z‖ ^ 2
    rw [hB_prod]
    have hnorm_op : ‖cfc (fun r => Real.sqrt (1 - r) * hA_fn r) RA‖ ≤ 1 := by
      refine norm_cfc_le zero_le_one fun r hr => ?_
      have ⟨hr0, hr1⟩ := hspecA hr
      rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _)))]
      rw [mul_inv_le_iff₀ (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (hdenA_pos r))), one_mul]
      apply Real.sqrt_le_sqrt
      have h1 : (1 - r) ^ 2 ≤ (1 - r) ^ 2 + (c * ε) ^ 2 * r ^ 2 := by
        linarith [show 0 ≤ (c * ε) ^ 2 * r ^ 2 by positivity]
      calc 1 - r = Real.sqrt ((1 - r) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ Real.sqrt ((1 - r) ^ 2 + (c * ε) ^ 2 * r ^ 2) := Real.sqrt_le_sqrt h1
    have h1 : ‖cfc (fun r => Real.sqrt (1 - r) * hA_fn r) RA z‖ ≤ 1 * ‖z‖ :=
      (ContinuousLinearMap.le_opNorm _ z).trans (mul_le_mul_of_nonneg_right hnorm_op (norm_nonneg z))
    rw [one_mul] at h1
    nlinarith only [h1, norm_nonneg z, norm_nonneg (cfc (fun r => Real.sqrt (1 - r) * hA_fn r) RA z)]
  calc (A.form ⟨0, hA0⟩).eval ⟨x.1, hQ ((B.form_hasFormCore_domain ⟨0, hB0⟩).le_domain x.2)⟩
      ≤ ‖z‖ ^ 2 := hqA_le_z
    _ ≤ c * (⟪u, MB u⟫_ℂ).re := hz_norm
    _ ≤ c * ((⟪(x : H), B.toPMap x⟫_ℂ).re + ε * ‖(x : H)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hu_bound hc.le

/-- **Unbounded Löwner–Heinz Theorem (Exact Constant)**: if `A, B ≥ 0` are self-adjoint,
`D(B) ≤ D(A)`, and `‖A x‖ ≤ c * ‖B x‖` for all `x ∈ D(B)` (`c > 0`), then `Q(B) ≤ Q(A)` and
`(A.form).eval x ≤ c * (B.form).eval x` for all `x ∈ Q(B)`. -/
theorem unbounded_lownerHeinz_of_operator_bound {A B : SelfAdjointOperator H}
    (hA0 : A.toPMap.IsSemiboundedBelow 0) (hB0 : B.toPMap.IsSemiboundedBelow 0)
    (hdom : B.toPMap.domain ≤ A.toPMap.domain)
    {c : ℝ} (hc : 0 < c)
    (hbdd : ∀ x : B.toPMap.domain, ‖A.toPMap ⟨x.1, hdom x.2⟩‖ ≤ c * ‖B.toPMap x‖) :
    ∃ hQ : (B.form ⟨0, hB0⟩).domain ≤ (A.form ⟨0, hA0⟩).domain,
      ∀ x : (B.form ⟨0, hB0⟩).domain,
        (A.form ⟨0, hA0⟩).eval ⟨x.1, hQ x.2⟩ ≤ c * (B.form ⟨0, hB0⟩).eval x := by
  have hQ : (B.form ⟨0, hB0⟩).domain ≤ (A.form ⟨0, hA0⟩).domain :=
    (form_le_of_operator_bound hA0 hB0 hdom hc.le le_rfl fun x => by
      simpa using hbdd x).1
  refine ⟨hQ, ?_⟩
  have hcore_ineq : ∀ x : B.toPMap.domain,
      (A.form ⟨0, hA0⟩).eval ⟨x.1, hQ ((B.form_hasFormCore_domain ⟨0, hB0⟩).le_domain x.2)⟩ ≤
        c * (⟪(x : H), B.toPMap x⟫_ℂ).re := by
    intro x
    suffices hε_all : ∀ ε : ℝ, 0 < ε →
        (A.form ⟨0, hA0⟩).eval ⟨x.1, hQ ((B.form_hasFormCore_domain ⟨0, hB0⟩).le_domain x.2)⟩ ≤
          c * ((⟪(x : H), B.toPMap x⟫_ℂ).re + ε * ‖(x : H)‖ ^ 2) by
      by_contra hlt
      push Not at hlt
      set δ : ℝ := (A.form ⟨0, hA0⟩).eval
        ⟨x.1, hQ ((B.form_hasFormCore_domain ⟨0, hB0⟩).le_domain x.2)⟩ -
        c * (⟪(x : H), B.toPMap x⟫_ℂ).re
      have hδ : 0 < δ := sub_pos.mpr hlt
      set ε : ℝ := δ / (2 * c * (‖(x : H)‖ ^ 2 + 1))
      have hε : 0 < ε := by positivity
      have h1 := hε_all ε hε
      have h2 : c * (ε * ‖(x : H)‖ ^ 2) < δ := by
        have hden : 0 < 2 * c * (‖(x : H)‖ ^ 2 + 1) := by positivity
        calc c * (ε * ‖(x : H)‖ ^ 2)
            = δ * (c * ‖(x : H)‖ ^ 2 / (2 * c * (‖(x : H)‖ ^ 2 + 1))) := by dsimp [ε]; ring
          _ < δ * 1 := by
              apply mul_lt_mul_of_pos_left _ hδ
              rw [div_lt_one hden]
              nlinarith [sq_nonneg ‖(x : H)‖]
          _ = δ := mul_one δ
      linarith
    intro ε hε
    exact unbounded_lownerHeinz_core_eps hA0 hB0 hdom hc hbdd hQ x hε
  -- Extend from the form core `D(B)` to ALL of `Q(B)` using Fatou / continuity in `FormSpace`!
  intro x
  -- Since `qA + 1 ≤ (c + 1)(qB + 1)` on `Q(B)`, the inclusion `FormSpace qB 1 → FormSpace qA 1` is continuous!
  have hqA_nn : ∀ y : (A.form ⟨0, hA0⟩).domain, 0 ≤ (A.form ⟨0, hA0⟩).eval y := fun y => by
    simpa using A.form_eval_nonneg hA0 y
  have hqB_nn : ∀ y : (B.form ⟨0, hB0⟩).domain, 0 ≤ (B.form ⟨0, hB0⟩).eval y := fun y => by
    simpa using B.form_eval_nonneg hB0 y
  have hγA : (A.form ⟨0, hA0⟩).IsCoerciveShift 1 := fun y => by
    linarith [hqA_nn y]
  have hγB : (B.form ⟨0, hB0⟩).IsCoerciveShift 1 := fun y => by
    linarith [hqB_nn y]
  have hbound := (form_le_of_operator_bound hA0 hB0 hdom hc.le le_rfl fun u => by
    simpa using hbdd u).2
  let ι : FormSpace (B.form ⟨0, hB0⟩) 1 hγB →L[ℂ] FormSpace (A.form ⟨0, hA0⟩) 1 hγA :=
    LinearMap.mkContinuous
      { toFun := fun y => ⟨⟨y.val.1, hQ y.val.2⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (Real.sqrt (c + 1)) fun y => by
        have hsq : ‖(⟨⟨y.val.1, hQ y.val.2⟩⟩ : FormSpace (A.form ⟨0, hA0⟩) 1 hγA)‖ ^ 2 ≤
            (Real.sqrt (c + 1) * ‖y‖) ^ 2 := by
          rw [FormSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by linarith), FormSpace.norm_sq_eq,
            one_mul]
          have hb := hbound y.val
          rw [add_zero] at hb
          exact hb
        change ‖(⟨⟨y.val.1, hQ y.val.2⟩⟩ : FormSpace (A.form ⟨0, hA0⟩) 1 hγA)‖ ≤ Real.sqrt (c + 1) * ‖y‖
        nlinarith [norm_nonneg (⟨⟨y.val.1, hQ y.val.2⟩⟩ : FormSpace (A.form ⟨0, hA0⟩) 1 hγA),
          mul_nonneg (Real.sqrt_nonneg (c + 1)) (norm_nonneg y)]
  have hcore := B.form_hasFormCore_domain ⟨0, hB0⟩
  have hdense := (SemiboundedForm.hasFormCore_iff_of_shift hγB).mp hcore |>.2
  have hseq : ∀ n : ℕ, ∃ u : B.toPMap.domain,
      ‖(⟨⟨u.1, hcore.le_domain u.2⟩⟩ : FormSpace (B.form ⟨0, hB0⟩) 1 hγB) - ⟨x⟩‖ <
        ((n : ℝ) + 1)⁻¹ := fun n => by
    obtain ⟨z, hz_ball, hz_mem⟩ := Metric.dense_iff.mp hdense ⟨x⟩ ((n : ℝ) + 1)⁻¹ (by positivity)
    exact ⟨⟨z.val.1, hz_mem⟩, by rwa [Metric.mem_ball, dist_eq_norm] at hz_ball⟩
  choose u hu using hseq
  have htendB : Tendsto
      (fun n => (⟨⟨(u n).1, hcore.le_domain (u n).2⟩⟩ : FormSpace (B.form ⟨0, hB0⟩) 1 hγB))
      atTop (nhds ⟨x⟩) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    calc _ < ((n : ℝ) + 1)⁻¹ := hu n
      _ < ε := by
        rw [inv_lt_comm₀ (by positivity) hε]
        have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
  have htendA := (ι.continuous.tendsto ⟨x⟩).comp htendB
  have htendH := ((FormSpace.toHilbert (B.form ⟨0, hB0⟩) 1 hγB).continuous.tendsto ⟨x⟩).comp htendB
  have hL : Tendsto (fun n => ‖ι ⟨⟨(u n).1, hcore.le_domain (u n).2⟩⟩‖ ^ 2 - ‖((u n).1 : H)‖ ^ 2)
      atTop (nhds (‖ι ⟨x⟩‖ ^ 2 - ‖(x : H)‖ ^ 2)) :=
    (((continuous_norm.pow 2).tendsto _).comp htendA).sub
      (((continuous_norm.pow 2).tendsto _).comp htendH)
  have hR : Tendsto (fun n => c * (‖(⟨⟨(u n).1, hcore.le_domain (u n).2⟩⟩ :
      FormSpace (B.form ⟨0, hB0⟩) 1 hγB)‖ ^ 2 - ‖((u n).1 : H)‖ ^ 2))
      atTop (nhds (c * (‖(⟨x⟩ : FormSpace (B.form ⟨0, hB0⟩) 1 hγB)‖ ^ 2 - ‖(x : H)‖ ^ 2))) :=
    tendsto_const_nhds.mul
      ((((continuous_norm.pow 2).tendsto _).comp htendB).sub
        (((continuous_norm.pow 2).tendsto _).comp htendH))
  have hle_n : ∀ n, ‖ι ⟨⟨(u n).1, hcore.le_domain (u n).2⟩⟩‖ ^ 2 - ‖((u n).1 : H)‖ ^ 2 ≤
      c * (‖(⟨⟨(u n).1, hcore.le_domain (u n).2⟩⟩ : FormSpace (B.form ⟨0, hB0⟩) 1 hγB)‖ ^ 2 -
        ‖((u n).1 : H)‖ ^ 2) := fun n => by
    change ‖(⟨⟨(u n).1, hQ (hcore.le_domain (u n).2)⟩⟩ : FormSpace (A.form ⟨0, hA0⟩) 1 hγA)‖ ^ 2 -
        ‖((u n).1 : H)‖ ^ 2 ≤ _
    simp only [FormSpace.norm_sq_eq, one_mul, add_sub_cancel_right]
    rw [B.form_eval_domain ⟨0, hB0⟩ (u n)]
    exact hcore_ineq (u n)
  have hlim := le_of_tendsto_of_tendsto hL hR (Eventually.of_forall hle_n)
  change ‖(⟨⟨x.1, hQ x.2⟩⟩ : FormSpace (A.form ⟨0, hA0⟩) 1 hγA)‖ ^ 2 - ‖(x : H)‖ ^ 2 ≤ _ at hlim
  simp only [FormSpace.norm_sq_eq, one_mul, add_sub_cancel_right] at hlim
  exact hlim

/-! ### Heat Semigroup `expNegSemigroup` -/

/-- Scalar spectral function `r ↦ exp(-t * (a + r⁻¹))` (extended continuously by `0` for `r ≤ 0`),
representing `e^{-t T}` via the bounded resolvent `R = (T - a)⁻¹`. -/
def expNegFun (a t r : ℝ) : ℝ :=
  if r ≤ 0 then 0 else Real.exp (-t * (a + r⁻¹))

private lemma pow_mul_exp_neg_le_sharp {k : ℕ} {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) :
    s ^ k * Real.exp (-t * s) ≤ ((k : ℝ) / (Real.exp 1 * t)) ^ k := by
  cases k with
  | zero =>
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_div]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  | succ n =>
    set m : ℝ := ((n + 1 : ℕ) : ℝ)
    have hm : 0 < m := by positivity
    -- `Real.add_one_le_exp` at `u = t * s / m - 1` gives `t * s / m ≤ exp(t * s / m - 1)`
    have h1 : t * s / m ≤ Real.exp (t * s / m - 1) := by
      have := Real.add_one_le_exp (t * s / m - 1)
      linarith
    have hpow : (t * s / m) ^ (n + 1) ≤ (Real.exp (t * s / m - 1)) ^ (n + 1) :=
      pow_le_pow_left₀ (by positivity) h1 (n + 1)
    rw [← Real.exp_nat_mul] at hpow
    have hexp_eq : ((n + 1 : ℕ) : ℝ) * (t * s / m - 1) = t * s - m := by
      dsimp [m]; field_simp [hm.ne']
    rw [hexp_eq] at hpow
    -- Multiply both sides by `exp(-t * s) * (m / t)^(n+1)`!
    have h2 : (t * s / m) ^ (n + 1) * Real.exp (-t * s) ≤ Real.exp (-m) := by
      calc (t * s / m) ^ (n + 1) * Real.exp (-t * s)
          ≤ Real.exp (t * s - m) * Real.exp (-t * s) :=
            mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
        _ = Real.exp (-m) := by rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (-m) = (Real.exp 1)⁻¹ ^ (n + 1) := by
      rw [inv_pow, ← Real.exp_nat_mul, mul_one, ← Real.exp_neg]
    have h4 : (t * s / m) ^ (n + 1) = (t / m) ^ (n + 1) * s ^ (n + 1) := by
      rw [← mul_pow]; congr 1; ring
    rw [h3, h4] at h2
    have htm_pos : 0 < (t / m) ^ (n + 1) := by positivity
    have h5 : s ^ (n + 1) * Real.exp (-t * s) ≤ (m / t) ^ (n + 1) * (Real.exp 1)⁻¹ ^ (n + 1) := by
      have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (m / t) ^ (n + 1) by positivity)
      have hcancel : (m / t) ^ (n + 1) * ((t / m) ^ (n + 1) * s ^ (n + 1) * Real.exp (-t * s)) =
          s ^ (n + 1) * Real.exp (-t * s) := by
        rw [← mul_assoc, ← mul_assoc, ← mul_pow]
        have : m / t * (t / m) = 1 := by field_simp [ht.ne', hm.ne']
        rw [this, one_pow, one_mul]
      linarith
    calc s ^ (n + 1) * Real.exp (-t * s)
        ≤ (m / t) ^ (n + 1) * (Real.exp 1)⁻¹ ^ (n + 1) := h5
      _ = (m / (Real.exp 1 * t)) ^ (n + 1) := by
          rw [← mul_pow]; congr 1; field_simp [ht.ne', (Real.exp_pos 1).ne']

private lemma tendsto_pow_mul_expNegFun_zero {a E t : ℝ} (ht : 0 < t) (k : ℕ) :
    Tendsto (fun r : ℝ => if r ≤ 0 then 0 else (a + r⁻¹ - E) ^ k * Real.exp (-t * (a + r⁻¹ - E)))
      (nhds 0) (nhds 0) := by
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  -- For `0 < r < δ`, `s := a + r⁻¹ - E` is large, so `|s^k exp(-t s)| ≤ ((k+1)/(e t))^(k+1) / s < ε`!
  set C : ℝ := (((k + 1 : ℕ) : ℝ) / (Real.exp 1 * t)) ^ (k + 1)
  have hC : 0 ≤ C := by positivity
  set M : ℝ := max 1 (C / ε + |a - E| + 1)
  have hM : 0 < M := by positivity
  refine ⟨M⁻¹, inv_pos.mpr hM, fun r hr => ?_⟩
  rw [Real.dist_eq, sub_zero] at hr ⊢
  by_cases hr0 : r ≤ 0
  · simp [hr0, hε]
  · push Not at hr0
    simp only [not_le.mpr hr0, ↓reduceIte]
    have hr_lt : r < M⁻¹ := by rwa [abs_of_pos hr0] at hr
    have hr_inv : M < r⁻¹ := (lt_inv_comm₀ hM hr0).mpr hr_lt
    set s : ℝ := a + r⁻¹ - E
    have hs_gt : C / ε + 1 < s := by
      have hM1 : C / ε + |a - E| + 1 ≤ M := le_max_right _ _
      have h1 : -(a - E) ≤ |a - E| := neg_le_abs _
      dsimp [s]
      linarith
    have hs_pos : 0 < s := by linarith [div_nonneg hC hε.le]
    have hbound := pow_mul_exp_neg_le_sharp (k := k + 1) ht hs_pos.le
    have hpow : s ^ (k + 1) * Real.exp (-t * s) = s * (s ^ k * Real.exp (-t * s)) := by
      rw [pow_succ']; ring
    rw [hpow] at hbound
    have hnn : 0 ≤ s ^ k * Real.exp (-t * s) := by positivity
    rw [abs_of_nonneg hnn]
    have hdiv : s ^ k * Real.exp (-t * s) ≤ C / s := (le_div_iff₀' hs_pos).mpr hbound
    have hlt : C / s < ε := by
      rw [div_lt_iff₀ hs_pos]
      have h1 : C < ε * (C / ε + 1) := by
        rw [mul_add, mul_div_cancel₀ _ hε.ne', mul_one]
        linarith
      nlinarith
    exact lt_of_le_of_lt hdiv hlt

private lemma continuous_pow_mul_expNegFun_shift {a E t : ℝ} (ht : 0 < t) (k : ℕ) :
    Continuous (fun r : ℝ =>
      if r ≤ 0 then 0 else (a + r⁻¹ - E) ^ k * Real.exp (-t * (a + r⁻¹ - E))) := by
  rw [continuous_iff_continuousAt]
  intro r₀
  rcases lt_trichotomy r₀ 0 with hr | rfl | hr
  · have hev : (fun r : ℝ =>
        if r ≤ 0 then 0 else (a + r⁻¹ - E) ^ k * Real.exp (-t * (a + r⁻¹ - E))) =ᶠ[nhds r₀]
        fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hr] with r hr'
      simp [hr'.le]
    exact continuousAt_const.congr hev.symm
  · have h0 : (if (0 : ℝ) ≤ 0 then (0 : ℝ) else
        (a + (0 : ℝ)⁻¹ - E) ^ k * Real.exp (-t * (a + (0 : ℝ)⁻¹ - E))) = 0 := by simp
    change Tendsto _ (nhds 0) (nhds _)
    dsimp only
    rw [h0]
    exact tendsto_pow_mul_expNegFun_zero ht k
  · have hev : (fun r : ℝ =>
        if r ≤ 0 then 0 else (a + r⁻¹ - E) ^ k * Real.exp (-t * (a + r⁻¹ - E))) =ᶠ[nhds r₀]
        fun r => (a + r⁻¹ - E) ^ k * Real.exp (-t * (a + r⁻¹ - E)) := by
      filter_upwards [lt_mem_nhds hr] with r hr'
      simp [not_le.mpr hr']
    refine ContinuousAt.congr ?_ hev.symm
    have hinv : ContinuousAt (fun r : ℝ => r⁻¹) r₀ := continuousAt_inv₀ hr.ne'
    have hlin : ContinuousAt (fun r : ℝ => a + r⁻¹ - E) r₀ :=
      (continuousAt_const.add hinv).sub continuousAt_const
    exact (hlin.pow k).mul (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul hlin))

private lemma continuous_expNegFun {a t : ℝ} (ht : 0 < t) :
    Continuous (expNegFun a t) := by
  have heq : expNegFun a t =
      fun r : ℝ => if r ≤ 0 then 0 else (a + r⁻¹ - 0) ^ 0 * Real.exp (-t * (a + r⁻¹ - 0)) := by
    ext r; simp [expNegFun]
  rw [heq]
  exact continuous_pow_mul_expNegFun_shift ht 0

private lemma continuous_inv_mul_expNegFun {a t : ℝ} (ht : 0 < t) :
    Continuous (fun r : ℝ => if r ≤ 0 then 0 else r⁻¹ * Real.exp (-t * (a + r⁻¹))) := by
  have h1 := continuous_pow_mul_expNegFun_shift (a := a) (E := a) ht 1
  have h2 : (fun r : ℝ => if r ≤ 0 then 0 else r⁻¹ * Real.exp (-t * (a + r⁻¹))) =
      fun r => Real.exp (-t * a) *
        (if r ≤ 0 then 0 else (a + r⁻¹ - a) ^ 1 * Real.exp (-t * (a + r⁻¹ - a))) := by
    ext r
    by_cases hr : r ≤ 0
    · simp [hr]
    · simp only [hr, ↓reduceIte, add_sub_cancel_left, pow_one]
      rw [← mul_assoc, mul_comm (Real.exp (-t * a)) r⁻¹, mul_assoc, ← Real.exp_add]
      congr 2; ring
  rw [h2]
  exact continuous_const.mul h1

/-- Heat semigroup constructed from a chosen real resolvent shift `a`. -/
def expNegSemigroupAt (T : SelfAdjointOperator H) (a t : ℝ) : H →L[ℂ] H :=
  if t ≤ 0 then 1 else cfc (expNegFun a t) (resolvent T.toPMap (a : ℂ))

/-- **Shift independence** of `expNegSemigroupAt`: any two shifts `a₁, a₂ < m` below a lower bound
`m` of `T` define the exact same operator. -/
theorem expNegSemigroupAt_eq {T : SelfAdjointOperator H} {m a₁ a₂ : ℝ}
    (hB : T.toPMap.IsSemiboundedBelow m) (ha₁ : a₁ < m) (ha₂ : a₂ < m) (t : ℝ) :
    expNegSemigroupAt T a₁ t = expNegSemigroupAt T a₂ t := by
  unfold expNegSemigroupAt
  split_ifs with ht
  · rfl
  · push Not at ht
    set R₁ := resolvent T.toPMap (a₁ : ℂ)
    set R₂ := resolvent T.toPMap (a₂ : ℂ)
    have hres₁ : (a₁ : ℂ) ∈ operatorResolventSet T.toPMap :=
      (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint hB ha₁).1
    have hres₂ : (a₂ : ℂ) ∈ operatorResolventSet T.toPMap :=
      (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint hB ha₂).1
    have hR₁sa : IsSelfAdjoint R₁ := resolvent_real_isSelfAdjoint T.isSelfAdjoint hres₁
    have hspec₁ : spectrum ℝ R₁ ⊆ Set.Icc 0 (m - a₁)⁻¹ := spectrum_resolvent_subset_Icc hB ha₁
    have hden_pos : ∀ r ∈ spectrum ℝ R₁, 0 < 1 + (a₁ - a₂) * r := fun r hr => by
      have ⟨hr0, hr1⟩ := hspec₁ hr
      have hma₁ : 0 < m - a₁ := sub_pos.mpr ha₁
      have hma₂ : 0 < m - a₂ := sub_pos.mpr ha₂
      by_cases h12 : a₂ ≤ a₁
      · nlinarith
      · have hprod : (a₂ - a₁) * r ≤ (a₂ - a₁) * (m - a₁)⁻¹ :=
          mul_le_mul_of_nonneg_left hr1 (by linarith)
        have hlt : (a₂ - a₁) * (m - a₁)⁻¹ < 1 := by
          rw [mul_inv_lt_iff₀ hma₁, one_mul]; linarith
        linarith
    have hprod : R₂ * (1 + (a₁ - a₂) • R₁) = R₁ := by
      have h1st := resolvent_sub_resolvent hres₁ hres₂
      have hcomm : R₁ * R₂ = R₂ * R₁ := resolvent_commute hres₁ hres₂
      have hsub : R₁ - R₂ = ((a₁ - a₂ : ℝ) : ℂ) • (R₂ * R₁) := by
        rw [← hcomm, Complex.ofReal_sub]
        exact h1st
      have hsubR : R₁ - R₂ = (a₁ - a₂) • (R₂ * R₁) := by
        rw [hsub]
        exact Complex.coe_smul (a₁ - a₂) (R₂ * R₁)
      calc R₂ * (1 + (a₁ - a₂) • R₁)
          = R₂ + (a₁ - a₂) • (R₂ * R₁) := by rw [mul_add, mul_one, mul_smul_comm]
        _ = R₂ + (R₁ - R₂) := by rw [← hsubR]
        _ = R₁ := by abel
    have hcontD : ContinuousOn (fun r : ℝ => 1 + (a₁ - a₂) * r) (spectrum ℝ R₁) := by fun_prop
    have hcontInv : ContinuousOn (fun r : ℝ => (1 + (a₁ - a₂) * r)⁻¹) (spectrum ℝ R₁) :=
      hcontD.inv₀ fun r hr => (hden_pos r hr).ne'
    have hD_inv : (1 + (a₁ - a₂) • R₁) * cfc (fun r : ℝ => (1 + (a₁ - a₂) * r)⁻¹) R₁ = 1 := by
      have hD : 1 + (a₁ - a₂) • R₁ = cfc (fun r : ℝ => 1 + (a₁ - a₂) * r) R₁ := by
        rw [cfc_add R₁ (fun _ => (1 : ℝ)) (fun r => (a₁ - a₂) * r) continuousOn_const (by fun_prop),
          cfc_const_one ℝ R₁, cfc_const_mul (a₁ - a₂) (fun r => r) R₁ continuousOn_id, cfc_id' ℝ R₁]
      rw [hD, ← cfc_mul _ _ R₁ hcontD hcontInv]
      calc cfc (fun r => (1 + (a₁ - a₂) * r) * (1 + (a₁ - a₂) * r)⁻¹) R₁
          = cfc (fun _ => (1 : ℝ)) R₁ := cfc_congr fun r hr => mul_inv_cancel₀ (hden_pos r hr).ne'
        _ = 1 := cfc_const_one ℝ R₁
    set φ : ℝ → ℝ := fun r => r / (1 + (a₁ - a₂) * r)
    have hcontφ : ContinuousOn φ (spectrum ℝ R₁) :=
      continuousOn_id.div hcontD fun r hr => (hden_pos r hr).ne'
    have hR₂_eq : R₂ = cfc φ R₁ := by
      calc R₂ = R₂ * ((1 + (a₁ - a₂) • R₁) * cfc (fun r : ℝ => (1 + (a₁ - a₂) * r)⁻¹) R₁) := by
              rw [hD_inv, mul_one]
        _ = R₁ * cfc (fun r : ℝ => (1 + (a₁ - a₂) * r)⁻¹) R₁ := by rw [← mul_assoc, hprod]
        _ = cfc id R₁ * cfc (fun r : ℝ => (1 + (a₁ - a₂) * r)⁻¹) R₁ := by rw [cfc_id ℝ R₁]
        _ = cfc φ R₁ := by
            rw [← cfc_mul id _ R₁ continuousOn_id hcontInv]
            exact cfc_congr fun r _ => by simp [φ, div_eq_mul_inv]
    rw [hR₂_eq, ← cfc_comp (expNegFun a₂ t) φ R₁ hR₁sa
      (continuous_expNegFun ht).continuousOn hcontφ]
    refine cfc_congr fun r hr => ?_
    have hr0 : 0 ≤ r := (hspec₁ hr).1
    have hd : 0 < 1 + (a₁ - a₂) * r := hden_pos r hr
    simp only [Function.comp_apply, expNegFun, φ]
    rcases hr0.eq_or_lt with rfl | hr_pos
    · simp
    · have hφ_pos : 0 < r / (1 + (a₁ - a₂) * r) := div_pos hr_pos hd
      simp only [not_le.mpr hr_pos, not_le.mpr hφ_pos, ↓reduceIte]
      congr 2
      field_simp [hr_pos.ne', hd.ne']
      ring

/-- The heat / contraction semigroup `e^{-t T}` associated to a semibounded self-adjoint operator
`T` (for `t ≥ 0`; returns `1` for `t ≤ 0`). -/
def expNegSemigroup (T : SelfAdjointOperator H) (hB : T.toPMap.BddBelow) (t : ℝ) : H →L[ℂ] H :=
  expNegSemigroupAt T (hB.choose - 1) t

theorem expNegSemigroup_eq_at {T : SelfAdjointOperator H} (hB : T.toPMap.BddBelow)
    {m a : ℝ} (hm : T.toPMap.IsSemiboundedBelow m) (ha : a < m) (t : ℝ) :
    expNegSemigroup T hB t = expNegSemigroupAt T a t := by
  have hm0 := hB.choose_spec
  set m' : ℝ := min m hB.choose
  have hm' : T.toPMap.IsSemiboundedBelow m' :=
    ⟨hm.1, fun x => le_trans (mul_le_mul_of_nonneg_right (min_le_left m hB.choose) (sq_nonneg _)) (hm.2 x)⟩
  set a₀ : ℝ := min a (hB.choose - 1) - 1
  have ha₀_m : a₀ < m := by dsimp [a₀]; linarith [min_le_left a (hB.choose - 1)]
  have ha₀_c : a₀ < hB.choose := by dsimp [a₀]; linarith [min_le_right a (hB.choose - 1)]
  have h1 : expNegSemigroupAt T (hB.choose - 1) t = expNegSemigroupAt T a₀ t :=
    expNegSemigroupAt_eq hm0 (by linarith) ha₀_c t
  have h2 : expNegSemigroupAt T a t = expNegSemigroupAt T a₀ t :=
    expNegSemigroupAt_eq hm ha ha₀_m t
  exact h1.trans h2.symm

theorem expNegSemigroup_irrel {T : SelfAdjointOperator H} (hB₁ hB₂ : T.toPMap.BddBelow) (t : ℝ) :
    expNegSemigroup T hB₁ t = expNegSemigroup T hB₂ t :=
  expNegSemigroup_eq_at hB₁ hB₂.choose_spec (by linarith) t

@[simp]
theorem expNegSemigroup_zero (T : SelfAdjointOperator H) (hB : T.toPMap.BddBelow) :
    expNegSemigroup T hB 0 = 1 := by
  simp [expNegSemigroup, expNegSemigroupAt]

theorem expNegSemigroup_isSelfAdjoint (T : SelfAdjointOperator H) (hB : T.toPMap.BddBelow) (t : ℝ) :
    IsSelfAdjoint (expNegSemigroup T hB t) := by
  unfold expNegSemigroup expNegSemigroupAt
  split_ifs
  · exact IsSelfAdjoint.one (H →L[ℂ] H)
  · exact isSelfAdjoint_cfc_real _

theorem expNegSemigroup_nonneg (T : SelfAdjointOperator H) (hB : T.toPMap.BddBelow) (t : ℝ) :
    0 ≤ expNegSemigroup T hB t := by
  unfold expNegSemigroup expNegSemigroupAt
  split_ifs
  · exact zero_le_one
  · refine cfc_nonneg fun r _ => ?_
    unfold expNegFun
    split_ifs
    · exact le_rfl
    · exact (Real.exp_pos _).le

theorem expNegSemigroup_add (T : SelfAdjointOperator H) (hB : T.toPMap.BddBelow)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    expNegSemigroup T hB (s + t) = expNegSemigroup T hB s ∘L expNegSemigroup T hB t := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · ext x; simp
  rcases ht.eq_or_lt with rfl | ht_pos
  · ext x; simp
  have hst : 0 < s + t := add_pos hs_pos ht_pos
  set a := hB.choose - 1
  set R := resolvent T.toPMap (a : ℂ)
  change expNegSemigroupAt T a (s + t) = expNegSemigroupAt T a s * expNegSemigroupAt T a t
  simp only [expNegSemigroupAt, not_le.mpr hst, not_le.mpr hs_pos, not_le.mpr ht_pos, ↓reduceIte]
  rw [← cfc_mul (expNegFun a s) (expNegFun a t) R
    (continuous_expNegFun hs_pos).continuousOn (continuous_expNegFun ht_pos).continuousOn]
  refine cfc_congr fun r _ => ?_
  unfold expNegFun
  split_ifs
  · simp
  · rw [← Real.exp_add]; congr 1; ring

theorem norm_expNegSemigroup_le (T : SelfAdjointOperator H) (hB : T.toPMap.BddBelow)
    {m t : ℝ} (hm : T.toPMap.IsSemiboundedBelow m) (ht : 0 ≤ t) :
    ‖expNegSemigroup T hB t‖ ≤ Real.exp (-t * m) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [expNegSemigroup_zero, neg_zero, zero_mul, Real.exp_zero]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
  set a := m - 1
  have ha : a < m := by linarith
  rw [expNegSemigroup_eq_at hB hm ha t]
  simp only [expNegSemigroupAt, not_le.mpr ht_pos, ↓reduceIte]
  have hspec : spectrum ℝ (resolvent T.toPMap (a : ℂ)) ⊆ Set.Icc 0 (m - a)⁻¹ :=
    spectrum_resolvent_subset_Icc hm ha
  refine norm_cfc_le (Real.exp_pos _).le fun r hr => ?_
  have ⟨hr0, hr1⟩ := hspec hr
  unfold expNegFun
  split_ifs with hle
  · simp [(Real.exp_pos _).le]
  · push Not at hle
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    have hma : m - a = 1 := by dsimp [a]; ring
    rw [hma, inv_one] at hr1
    have hinv : 1 ≤ r⁻¹ := (one_le_inv₀ hle).mpr hr1
    have hge : m ≤ a + r⁻¹ := by dsimp [a]; linarith
    nlinarith

theorem expNegSemigroup_conjUnitary (U : H₁ ≃ₗᵢ[ℂ] H₂) (T : SelfAdjointOperator H₁)
    (hB : T.toPMap.BddBelow) (t : ℝ) :
    U.toLinearIsometry.toContinuousLinearMap ∘L expNegSemigroup T hB t ∘L U.symm.toLinearIsometry.toContinuousLinearMap =
      expNegSemigroup (T.conjUnitary U)
        ⟨hB.choose, conjUnitary_isSemiboundedBelow U hB.choose_spec⟩ t := by
  set m := hB.choose
  set a := m - 1
  have hm := hB.choose_spec
  have hm' := conjUnitary_isSemiboundedBelow U hm
  have hres : (a : ℂ) ∈ operatorResolventSet T.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint hm (by linarith)).1
  have hRsa : IsSelfAdjoint (resolvent T.toPMap (a : ℂ)) :=
    resolvent_real_isSelfAdjoint T.isSelfAdjoint hres
  rw [expNegSemigroup_eq_at hB hm (by linarith : a < m) t,
    expNegSemigroup_eq_at ⟨m, hm'⟩ hm' (by linarith : a < m) t]
  unfold expNegSemigroupAt
  split_ifs with ht
  · ext x; simp
  · push Not at ht
    have hR := resolvent_conjUnitary U T.toPMap hres
    change U.toLinearIsometry.toContinuousLinearMap ∘L cfc (expNegFun a t) (resolvent T.toPMap (a : ℂ)) ∘L
        U.symm.toLinearIsometry.toContinuousLinearMap =
      cfc (expNegFun a t) (resolvent (LinearPMap.conjUnitary U T.toPMap) (a : ℂ))
    rw [hR]
    exact conjUnitary_cfc U (expNegFun a t) (resolvent T.toPMap (a : ℂ)) hRsa
      (continuous_expNegFun ht).continuousOn

theorem expNegSemigroup_comm_resolvent (T : SelfAdjointOperator H) (hB : T.toPMap.BddBelow)
    {m a : ℝ} (hm : T.toPMap.IsSemiboundedBelow m) (ha : a < m) (t : ℝ) :
    expNegSemigroup T hB t * resolvent T.toPMap (a : ℂ) =
      resolvent T.toPMap (a : ℂ) * expNegSemigroup T hB t := by
  rw [expNegSemigroup_eq_at hB hm ha t]
  unfold expNegSemigroupAt
  split_ifs with ht
  · simp
  · push Not at ht
    set R := resolvent T.toPMap (a : ℂ)
    have hRsa : IsSelfAdjoint R := resolvent_real_isSelfAdjoint T.isSelfAdjoint
      (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint hm ha).1
    calc cfc (expNegFun a t) R * R
        = cfc (expNegFun a t) R * cfc id R := by rw [cfc_id ℝ R]
      _ = cfc id R * cfc (expNegFun a t) R :=
          cfc_commute hRsa (expNegFun a t) id (continuous_expNegFun ht).continuousOn continuousOn_id
      _ = R * cfc (expNegFun a t) R := by rw [cfc_id ℝ R]

/-- For every `t > 0`, `e^{-t T}` maps all of `H` into `D(T)`. -/
theorem expNegSemigroup_maps_into_domain (T : SelfAdjointOperator H) (hB : T.toPMap.BddBelow)
    {t : ℝ} (ht : 0 < t) (x : H) :
    expNegSemigroup T hB t x ∈ T.toPMap.domain := by
  set m := hB.choose
  set a := m - 1
  have hm := hB.choose_spec
  have ha : a < m := by linarith
  have hres : (a : ℂ) ∈ operatorResolventSet T.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint hm ha).1
  set R := resolvent T.toPMap (a : ℂ)
  have hRsa : IsSelfAdjoint R := resolvent_real_isSelfAdjoint T.isSelfAdjoint hres
  rw [expNegSemigroup_eq_at hB hm ha t]
  simp only [expNegSemigroupAt, not_le.mpr ht, ↓reduceIte]
  set g : ℝ → ℝ := fun r => if r ≤ 0 then 0 else r⁻¹ * Real.exp (-t * (a + r⁻¹))
  have hfactor : cfc (expNegFun a t) R = R * cfc g R := by
    calc cfc (expNegFun a t) R
        = cfc (fun r => id r * g r) R := by
          refine cfc_congr fun r _ => ?_
          simp only [expNegFun, g, id_eq]
          split_ifs with hle
          · simp
          · push Not at hle
            rw [← mul_assoc, mul_inv_cancel₀ hle.ne', one_mul]
      _ = cfc id R * cfc g R :=
          cfc_mul id g R continuousOn_id (continuous_inv_mul_expNegFun ht).continuousOn
      _ = R * cfc g R := by rw [cfc_id ℝ R]
  rw [hfactor]
  exact resolvent_mem_domain hres (cfc g R x)

/-- Action of `T` on `e^{-t T} x` (`t > 0`) as a bounded continuous functional calculus operator. -/
theorem apply_expNegSemigroup_eq_cfc (T : SelfAdjointOperator H) (hB : T.toPMap.BddBelow)
    {m a t : ℝ} (hm : T.toPMap.IsSemiboundedBelow m) (ha : a < m) (ht : 0 < t) (x : H) :
    T.toPMap ⟨expNegSemigroup T hB t x, expNegSemigroup_maps_into_domain T hB ht x⟩ =
      cfc (fun r : ℝ => if r ≤ 0 then 0 else (a + r⁻¹) * Real.exp (-t * (a + r⁻¹)))
        (resolvent T.toPMap (a : ℂ)) x := by
  have hres : (a : ℂ) ∈ operatorResolventSet T.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint hm ha).1
  set R := resolvent T.toPMap (a : ℂ)
  have hRsa : IsSelfAdjoint R := resolvent_real_isSelfAdjoint T.isSelfAdjoint hres
  set g : ℝ → ℝ := fun r => if r ≤ 0 then 0 else r⁻¹ * Real.exp (-t * (a + r⁻¹))
  have hfactor : expNegSemigroup T hB t = R * cfc g R := by
    rw [expNegSemigroup_eq_at hB hm ha t]
    simp only [expNegSemigroupAt, not_le.mpr ht, ↓reduceIte]
    calc cfc (expNegFun a t) R
        = cfc (fun r => id r * g r) R := by
          refine cfc_congr fun r _ => ?_
          simp only [expNegFun, g, id_eq]
          split_ifs with hle
          · simp
          · push Not at hle
            rw [← mul_assoc, mul_inv_cancel₀ hle.ne', one_mul]
      _ = cfc id R * cfc g R :=
          cfc_mul id g R continuousOn_id (continuous_inv_mul_expNegFun ht).continuousOn
      _ = R * cfc g R := by rw [cfc_id ℝ R]
  have hmemR : R (cfc g R x) ∈ T.toPMap.domain := resolvent_mem_domain hres (cfc g R x)
  have hmk : (⟨expNegSemigroup T hB t x, expNegSemigroup_maps_into_domain T hB ht x⟩ : T.toPMap.domain) =
      ⟨R (cfc g R x), hmemR⟩ := Subtype.ext (congrArg (fun L : H →L[ℂ] H => L x) hfactor)
  rw [hmk]
  have hTR : T.toPMap ⟨R (cfc g R x), hmemR⟩ = cfc g R x + (a : ℂ) • R (cfc g R x) := by
    have h1 := subScalar_resolvent_apply hres (cfc g R x)
    exact eq_add_of_sub_eq h1
  rw [hTR]
  have hsum : cfc g R + a • (R * cfc g R) =
      cfc (fun r : ℝ => if r ≤ 0 then 0 else (a + r⁻¹) * Real.exp (-t * (a + r⁻¹))) R := by
    rw [← hfactor, expNegSemigroup_eq_at hB hm ha t]
    simp only [expNegSemigroupAt, not_le.mpr ht, ↓reduceIte]
    rw [← cfc_const_mul a (expNegFun a t) R (continuous_expNegFun ht).continuousOn,
      ← cfc_add R g (fun x => a * expNegFun a t x) (continuous_inv_mul_expNegFun ht).continuousOn
        (continuous_const.mul (continuous_expNegFun ht)).continuousOn]
    refine cfc_congr fun r _ => ?_
    simp only [g, expNegFun]
    split_ifs
    · simp
    · ring
  have happly := congrArg (fun L : H →L[ℂ] H => L x) hsum
  simpa [Complex.coe_smul] using happly

/-- Bounded operator `(T - E)^k e^{-t(T - E)}` for `t > 0`, `k : ℕ`, constructed via `cfc`. -/
def powSubExpNeg (T : SelfAdjointOperator H) (hB : T.toPMap.BddBelow)
    (E : ℝ) (k : ℕ) (t : ℝ) : H →L[ℂ] H :=
  let a := min hB.choose E - 1
  if t ≤ 0 then if k = 0 then 1 else 0
  else cfc (fun r : ℝ => if r ≤ 0 then 0 else (a + r⁻¹ - E) ^ k * Real.exp (-t * (a + r⁻¹ - E)))
    (resolvent T.toPMap (a : ℂ))

/-- **Moment Decay Bound**: for `T ≥ E`, `t > 0`, `k : ℕ`,
`‖(T - E)^k e^{-t(T - E)}‖ ≤ (k / (e t))^k`. -/
theorem norm_powSubExpNeg_le (T : SelfAdjointOperator H) (hB : T.toPMap.BddBelow)
    {E t : ℝ} (hE : T.toPMap.IsSemiboundedBelow E) (k : ℕ) (ht : 0 < t) :
    ‖powSubExpNeg T hB E k t‖ ≤ ((k : ℝ) / (Real.exp 1 * t)) ^ k := by
  set a := min hB.choose E - 1
  have ha : a < E := by dsimp [a]; linarith [min_le_right hB.choose E]
  have hspec : spectrum ℝ (resolvent T.toPMap (a : ℂ)) ⊆ Set.Icc 0 (E - a)⁻¹ :=
    spectrum_resolvent_subset_Icc hE ha
  simp only [powSubExpNeg, not_le.mpr ht, ↓reduceIte]
  refine norm_cfc_le (by positivity) fun r hr => ?_
  have ⟨hr0, hr1⟩ := hspec hr
  split_ifs with hle
  · simp; positivity
  · push Not at hle
    have hEa : 0 < E - a := sub_pos.mpr ha
    have hinv : E - a ≤ r⁻¹ := (le_inv_comm₀ hEa hle).mpr hr1
    have hs : 0 ≤ a + r⁻¹ - E := by linarith
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_mul_exp_neg_le_sharp ht hs

/-- Strong continuity at `t = 0⁺`: `e^{-t T} x → x` as `t → 0⁺` for every `x : H`. -/
theorem expNegSemigroup_tendsto_self (T : SelfAdjointOperator H) (hB : T.toPMap.BddBelow) (x : H) :
    Tendsto (fun t : ℝ => expNegSemigroup T hB t x) (nhdsWithin 0 (Set.Ici 0)) (nhds x) := by
  set m := hB.choose
  set a := m - 1
  have hm := hB.choose_spec
  have ha : a < m := by linarith
  have hres : (a : ℂ) ∈ operatorResolventSet T.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint hm ha).1
  set R := resolvent T.toPMap (a : ℂ)
  have hRsa : IsSelfAdjoint R := resolvent_real_isSelfAdjoint T.isSelfAdjoint hres
  have hspec : spectrum ℝ R ⊆ Set.Icc 0 1 := by
    have h := spectrum_resolvent_subset_Icc hm ha
    have h1 : hB.choose - a = 1 := by dsimp [a, m]; ring
    simpa [R, h1] using h
  -- First prove convergence on `Ran R = D(T)`
  have hdom : ∀ y : H, Tendsto (fun t : ℝ => expNegSemigroup T hB t (R y))
      (nhdsWithin 0 (Set.Ici 0)) (nhds (R y)) := by
    intro y
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    set M := max 1 (Real.exp (|m|)) * (|a| + 1) * (‖y‖ + 1)
    have hM : 0 < M := by positivity
    refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM), fun t ht0 ht_dist => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht0] at ht_dist
    have ht_le1 : t ≤ 1 := (lt_of_lt_of_le ht_dist (min_le_left _ _)).le
    have ht_lt : t < ε / M := lt_of_lt_of_le ht_dist (min_le_right _ _)
    rw [dist_eq_norm]
    rcases (Set.mem_Ici.mp ht0).eq_or_lt with rfl | ht_pos
    · simp [hε]
    · rw [expNegSemigroup_eq_at hB hm ha t]
      simp only [expNegSemigroupAt, not_le.mpr ht_pos, ↓reduceIte]
      have hdiff : cfc (expNegFun a t) R (R y) - R y =
          cfc (fun r : ℝ => (expNegFun a t r - 1) * r) R y := by
        have h1 : cfc (expNegFun a t) R * R - R = cfc (fun r : ℝ => (expNegFun a t r - 1) * r) R := by
          calc cfc (expNegFun a t) R * R - R
              = cfc (expNegFun a t) R * cfc id R - cfc id R := by rw [cfc_id ℝ R]
            _ = cfc (fun r => expNegFun a t r * id r) R - cfc id R := by
                rw [← cfc_mul (expNegFun a t) id R (continuous_expNegFun ht_pos).continuousOn continuousOn_id]
            _ = cfc (fun r => expNegFun a t r * id r - id r) R := by
                rw [← cfc_sub (fun r => expNegFun a t r * id r) id R
                  ((continuous_expNegFun ht_pos).continuousOn.mul continuousOn_id) continuousOn_id]
            _ = cfc (fun r => (expNegFun a t r - 1) * r) R :=
                cfc_congr fun r _ => by simp [sub_mul]
        exact congrArg (fun L : H →L[ℂ] H => L y) h1
      rw [hdiff]
      have hnorm : ‖cfc (fun r : ℝ => (expNegFun a t r - 1) * r) R‖ ≤
          t * max 1 (Real.exp (|m|)) * (|a| + 1) := by
        refine norm_cfc_le (by positivity) fun r hr => ?_
        have ⟨hr0, hr1⟩ := hspec hr
        rcases hr0.eq_or_lt with rfl | hr_pos
        · simp; positivity
        · unfold expNegFun
          simp only [not_le.mpr hr_pos, ↓reduceIte]
          -- `|exp(u) - 1| ≤ |u| * max 1 (exp u)` for all `u : ℝ`!
          have hexp_lip : ∀ u : ℝ, |Real.exp u - 1| ≤ |u| * max 1 (Real.exp u) := fun u => by
            by_cases hu : 0 ≤ u
            · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hu)), abs_of_nonneg hu,
                max_eq_right (Real.one_le_exp hu)]
              have h1 : 1 - u ≤ Real.exp (-u) := by
                have := Real.add_one_le_exp (-u); linarith
              have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos u).le
              rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
              nlinarith
            · push Not at hu
              rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hu.le)),
                abs_of_neg hu, max_eq_left (Real.exp_le_one_iff.mpr hu.le), mul_one]
              have := Real.add_one_le_exp u
              linarith
          set lam : ℝ := a + r⁻¹
          have hlam_ge : m ≤ lam := by
            have : 1 ≤ r⁻¹ := (one_le_inv₀ hr_pos).mpr hr1
            dsimp [lam, a]; linarith
          have hmax : max 1 (Real.exp (-t * lam)) ≤ max 1 (Real.exp (|m|)) := by
            apply max_le_max_left 1
            apply Real.exp_le_exp.mpr
            have h1 : -t * lam ≤ -t * m := by nlinarith
            have h2 : -t * m ≤ t * |m| := by
              have : -m ≤ |m| := neg_le_abs m
              nlinarith
            have h3 : t * |m| ≤ |m| := by nlinarith [abs_nonneg m]
            linarith
          have hprod_abs : |(-t * lam)| * r ≤ t * (|a| + 1) := by
            rw [abs_mul, abs_neg, abs_of_pos ht_pos, mul_assoc]
            apply mul_le_mul_of_nonneg_left _ ht_pos.le
            have h1 : |lam| * r = |a * r + 1| := by
              calc |lam| * r = |lam| * |r| := by rw [abs_of_pos hr_pos]
                _ = |lam * r| := (abs_mul lam r).symm
                _ = |a * r + 1| := by congr 1; dsimp [lam]; rw [add_mul, inv_mul_cancel₀ hr_pos.ne']
            rw [h1]
            calc |a * r + 1| ≤ |a * r| + |1| := abs_add_le _ _
              _ = |a| * r + 1 := by rw [abs_mul, abs_of_pos hr_pos, abs_one]
              _ ≤ |a| * 1 + 1 := by gcongr
              _ = |a| + 1 := by rw [mul_one]
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr_pos]
          calc |Real.exp (-t * lam) - 1| * r
              ≤ (|-t * lam| * max 1 (Real.exp (-t * lam))) * r :=
                mul_le_mul_of_nonneg_right (hexp_lip _) hr_pos.le
            _ = (|-t * lam| * r) * max 1 (Real.exp (-t * lam)) := by ring
            _ ≤ (t * (|a| + 1)) * max 1 (Real.exp (|m|)) :=
                mul_le_mul hprod_abs hmax (by positivity) (by positivity)
            _ = t * max 1 (Real.exp (|m|)) * (|a| + 1) := by ring
      calc ‖cfc (fun r : ℝ => (expNegFun a t r - 1) * r) R y‖
          ≤ ‖cfc (fun r : ℝ => (expNegFun a t r - 1) * r) R‖ * ‖y‖ :=
            ContinuousLinearMap.le_opNorm _ y
        _ ≤ (t * max 1 (Real.exp (|m|)) * (|a| + 1)) * ‖y‖ :=
            mul_le_mul_of_nonneg_right hnorm (norm_nonneg y)
        _ < (t * max 1 (Real.exp (|m|)) * (|a| + 1)) * (‖y‖ + 1) := by
            have : 0 < t * max 1 (Real.exp (|m|)) * (|a| + 1) := by positivity
            linarith
        _ = t * M := by dsimp [M]; ring
        _ < (ε / M) * M := mul_lt_mul_of_pos_right ht_lt hM
        _ = ε := div_mul_cancel₀ ε hM.ne'
  -- Density `ε/3` argument from `Ran R = D(T)` to all `x : H`!
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set K : ℝ := max 1 (Real.exp (|m|))
  have hK : 0 < K := by positivity
  have hdense : Dense (LinearMap.range R.toLinearMap : Set H) := by
    rw [range_resolvent_eq_domain hres]
    exact T.dense_domain
  obtain ⟨u, hu, ⟨y, rfl⟩⟩ := Metric.dense_iff.mp hdense x (ε / (3 * (K + 1))) (by positivity)
  rw [Metric.mem_ball, dist_eq_norm] at hu
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hdom y) (ε / 3) (by positivity)
  refine ⟨min 1 δ, lt_min zero_lt_one hδ_pos, fun t ht0 ht_dist => ?_⟩
  have ht0' : 0 ≤ t := ht0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ht0'] at ht_dist
  have ht_le1 : t ≤ 1 := (lt_of_lt_of_le ht_dist (min_le_left _ _)).le
  have ht_ltδ : t < δ := lt_of_lt_of_le ht_dist (min_le_right _ _)
  have hnorm_S : ‖expNegSemigroup T hB t‖ ≤ K := by
    calc ‖expNegSemigroup T hB t‖ ≤ Real.exp (-t * m) := norm_expNegSemigroup_le T hB hm ht0'
      _ ≤ Real.exp (|m|) := by
          apply Real.exp_le_exp.mpr
          have : -m ≤ |m| := neg_le_abs m
          nlinarith [abs_nonneg m]
      _ ≤ K := le_max_right _ _
  have hmid : ‖expNegSemigroup T hB t (R y) - R y‖ < ε / 3 := by
    have := hδ ht0 (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht0']; exact ht_ltδ)
    rwa [dist_eq_norm] at this
  have h1 : ‖expNegSemigroup T hB t (x - R y)‖ ≤ K * ‖x - R y‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hnorm_S (norm_nonneg _))
  have hdiff : expNegSemigroup T hB t x - x =
      expNegSemigroup T hB t (x - R y) + (expNegSemigroup T hB t (R y) - R y) + (R y - x) := by
    rw [map_sub]; abel
  rw [dist_eq_norm, hdiff]
  calc ‖expNegSemigroup T hB t (x - R y) + (expNegSemigroup T hB t (R y) - R y) + (R y - x)‖
      ≤ ‖expNegSemigroup T hB t (x - R y)‖ + ‖expNegSemigroup T hB t (R y) - R y‖ + ‖R y - x‖ := by
        have htri1 := norm_add_le (expNegSemigroup T hB t (x - R y) + (expNegSemigroup T hB t (R y) - R y)) (R y - x)
        have htri2 := norm_add_le (expNegSemigroup T hB t (x - R y)) (expNegSemigroup T hB t (R y) - R y)
        linarith
    _ ≤ K * ‖x - R y‖ + ‖expNegSemigroup T hB t (R y) - R y‖ + ‖R y - x‖ := by linarith
    _ = (K + 1) * ‖R y - x‖ + ‖expNegSemigroup T hB t (R y) - R y‖ := by
        rw [norm_sub_rev (R y) x]; ring
    _ < (K + 1) * (ε / (3 * (K + 1))) + ε / 3 := by
        have hlt1 : (K + 1) * ‖R y - x‖ < (K + 1) * (ε / (3 * (K + 1))) :=
          mul_lt_mul_of_pos_left hu (by positivity)
        linarith
    _ < ε := by
        have hEq : (K + 1) * (ε / (3 * (K + 1))) = ε / 3 := by field_simp [(show K + 1 ≠ 0 by positivity)]
        linarith

/-- Strong continuity on `[0, ∞)` for every `x : H`. -/
theorem expNegSemigroup_continuousOn (T : SelfAdjointOperator H) (hB : T.toPMap.BddBelow) (x : H) :
    ContinuousOn (fun t : ℝ => expNegSemigroup T hB t x) (Set.Ici 0) := by
  intro t₀ ht₀
  rcases (Set.mem_Ici.mp ht₀).eq_or_lt with rfl | ht₀_pos
  · rw [ContinuousWithinAt, expNegSemigroup_zero, one_apply_eq_self]
    exact expNegSemigroup_tendsto_self T hB x
  · set m := hB.choose
    have hm := hB.choose_spec
    set K : ℝ := max 1 (Real.exp (-t₀ * m))
    have hK : 0 < K := by positivity
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (expNegSemigroup_tendsto_self T hB x) (ε / K) (div_pos hε hK)
    refine ⟨min t₀ δ, lt_min ht₀_pos hδ_pos, fun t ht0 ht_dist => ?_⟩
    have ht0' : 0 ≤ t := ht0
    rw [Real.dist_eq] at ht_dist
    have ht_ltδ : |t - t₀| < δ := lt_of_lt_of_le ht_dist (min_le_right _ _)
    rw [dist_eq_norm]
    by_cases hle : t₀ ≤ t
    · set h : ℝ := t - t₀
      have hh0 : 0 ≤ h := sub_nonneg.mpr hle
      have ht_eq : t = t₀ + h := by dsimp [h]; ring
      rw [ht_eq, expNegSemigroup_add T hB ht₀_pos.le hh0]
      have hsub : (expNegSemigroup T hB t₀ ∘L expNegSemigroup T hB h) x -
          expNegSemigroup T hB t₀ x =
          expNegSemigroup T hB t₀ (expNegSemigroup T hB h x - x) := by
        simp [map_sub]
      rw [hsub]
      have hS0 : ‖expNegSemigroup T hB t₀‖ ≤ K :=
        (norm_expNegSemigroup_le T hB hm ht₀_pos.le).trans (le_max_right _ _)
      have hh_small : ‖expNegSemigroup T hB h x - x‖ < ε / K := by
        have h1 := hδ hh0 (by rw [Real.dist_eq, sub_zero]; exact ht_ltδ)
        rwa [dist_eq_norm] at h1
      calc ‖expNegSemigroup T hB t₀ (expNegSemigroup T hB h x - x)‖
          ≤ ‖expNegSemigroup T hB t₀‖ * ‖expNegSemigroup T hB h x - x‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ K * ‖expNegSemigroup T hB h x - x‖ :=
            mul_le_mul_of_nonneg_right hS0 (norm_nonneg _)
        _ < K * (ε / K) := mul_lt_mul_of_pos_left hh_small hK
        _ = ε := mul_div_cancel₀ ε hK.ne'
    · push Not at hle
      set h : ℝ := t₀ - t
      have hh0 : 0 ≤ h := sub_nonneg.mpr hle.le
      have ht₀_eq : t₀ = t + h := by dsimp [h]; ring
      rw [ht₀_eq, expNegSemigroup_add T hB ht0' hh0]
      have hsub : expNegSemigroup T hB t x -
          (expNegSemigroup T hB t ∘L expNegSemigroup T hB h) x =
          -(expNegSemigroup T hB t (expNegSemigroup T hB h x - x)) := by
        simp [map_sub]
      rw [hsub, norm_neg]
      have hSt : ‖expNegSemigroup T hB t‖ ≤ K := by
        calc ‖expNegSemigroup T hB t‖ ≤ Real.exp (-t * m) := norm_expNegSemigroup_le T hB hm ht0'
          _ ≤ max 1 (Real.exp (-t₀ * m)) := by
              by_cases hm0 : 0 ≤ m
              · exact (Real.exp_le_one_iff.mpr (by nlinarith)).trans (le_max_left _ _)
              · exact (Real.exp_le_exp.mpr (by nlinarith)).trans (le_max_right _ _)
      have hh_small : ‖expNegSemigroup T hB h x - x‖ < ε / K := by
        have h1 := hδ hh0 (by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hh0]
          have : h = |t - t₀| := by dsimp [h]; rw [abs_of_neg (sub_neg.mpr hle)]; ring
          rwa [this])
        rwa [dist_eq_norm] at h1
      calc ‖expNegSemigroup T hB t (expNegSemigroup T hB h x - x)‖
          ≤ ‖expNegSemigroup T hB t‖ * ‖expNegSemigroup T hB h x - x‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ K * ‖expNegSemigroup T hB h x - x‖ :=
            mul_le_mul_of_nonneg_right hSt (norm_nonneg _)
        _ < K * (ε / K) := mul_lt_mul_of_pos_left hh_small hK
        _ = ε := mul_div_cancel₀ ε hK.ne'

/-- Injectivity of `e^{-t T}` for all `t ≥ 0` (via repeated halving and strong continuity at `0⁺`). -/
theorem expNegSemigroup_injective (T : SelfAdjointOperator H) (hB : T.toPMap.BddBelow)
    {t : ℝ} (ht : 0 ≤ t) :
    Function.Injective (expNegSemigroup T hB t) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hhalf : ∀ n : ℕ, expNegSemigroup T hB (t / (2 : ℝ) ^ n) x = 0 := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ k ih =>
      set s : ℝ := t / (2 : ℝ) ^ (k + 1)
      have hs0 : 0 ≤ s := by positivity
      have h2s : s + s = t / (2 : ℝ) ^ k := by dsimp [s]; rw [pow_succ]; ring
      have hsq : ‖expNegSemigroup T hB s x‖ ^ 2 = 0 := by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right,
          show (expNegSemigroup T hB s).adjoint = expNegSemigroup T hB s from
            expNegSemigroup_isSelfAdjoint T hB s]
        change (⟪x, (expNegSemigroup T hB s ∘L expNegSemigroup T hB s) x⟫_ℂ).re = 0
        rw [← expNegSemigroup_add T hB hs0 hs0, h2s, ih, inner_zero_right, Complex.zero_re]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have htend_t : Tendsto (fun n : ℕ => t / (2 : ℝ) ^ n) atTop (nhdsWithin 0 (Set.Ici 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n => Set.mem_Ici.mpr (by positivity)⟩
    have hpow : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hpow)
  have h1 : Tendsto (fun n : ℕ => expNegSemigroup T hB (t / (2 : ℝ) ^ n) x) atTop (nhds x) :=
    (expNegSemigroup_tendsto_self T hB x).comp htend_t
  have h2 : Tendsto (fun n : ℕ => expNegSemigroup T hB (t / (2 : ℝ) ^ n) x) atTop (nhds 0) := by
    simp only [hhalf]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique h1 h2

private lemma abs_exp_sub_one_sub_le (x : ℝ) :
    |Real.exp x - 1 - x| ≤ x ^ 2 * Real.exp |x| := by
  have hnn : 0 ≤ Real.exp x - 1 - x := by linarith [Real.add_one_le_exp x]
  rw [abs_of_nonneg hnn]
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    have h1 : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
    have h2 : 1 - Real.exp (-x) - x ≤ 0 := by linarith
    have h3 : x * (1 - Real.exp (-x)) ≤ x ^ 2 := by nlinarith
    have hfac : Real.exp x - 1 - x =
        Real.exp x * ((1 - Real.exp (-x) - x) + x * (1 - Real.exp (-x))) := by
      have hmul : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linear_combination (1 + x) * hmul
    rw [hfac]
    have hsum : (1 - Real.exp (-x) - x) + x * (1 - Real.exp (-x)) ≤ x ^ 2 := by linarith
    nlinarith [Real.exp_pos x]
  · push Not at hx
    set u : ℝ := -x
    have hu : 0 < u := neg_pos.mpr hx
    have hx_eq : x = -u := by dsimp [u]; ring
    rw [abs_of_neg hx, show -x = u from rfl, hx_eq, neg_sq]
    have h1 : 1 + u - Real.exp u ≤ 0 := by linarith [Real.add_one_le_exp u]
    have h2 : Real.exp u - 1 ≤ u * Real.exp u := by
      have h' : 1 - Real.exp (-u) ≤ u := by linarith [Real.add_one_le_exp (-u)]
      have hmul : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos u]
    have hfac : Real.exp (-u) - 1 - -u =
        Real.exp (-u) * ((1 + u - Real.exp u) + u * (Real.exp u - 1)) := by
      have hmul : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      linear_combination -(u - 1) * hmul
    rw [hfac]
    have hprod : Real.exp (-u) * ((1 + u - Real.exp u) + u * (Real.exp u - 1)) ≤ u ^ 2 := by
      have hinner : (1 + u - Real.exp u) + u * (Real.exp u - 1) ≤ u ^ 2 * Real.exp u := by nlinarith
      have hmul : Real.exp (-u) * (u ^ 2 * Real.exp u) = u ^ 2 := by
        have : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        linear_combination u ^ 2 * this
      nlinarith [Real.exp_pos (-u)]
    have h1le : 1 ≤ Real.exp u := Real.one_le_exp hu.le
    nlinarith [sq_nonneg u]

private lemma abs_exp_neg_sub_one_add_le {u : ℝ} (hu : 0 ≤ u) :
    |Real.exp (-u) - 1 + u| ≤ u ^ 2 := by
  have hnn : 0 ≤ Real.exp (-u) - 1 + u := by linarith [Real.add_one_le_exp (-u)]
  rw [abs_of_nonneg hnn]
  have h1 : 1 + u - Real.exp u ≤ 0 := by linarith [Real.add_one_le_exp u]
  have h2 : Real.exp u - 1 ≤ u * Real.exp u := by
    have h' : 1 - Real.exp (-u) ≤ u := by linarith [Real.add_one_le_exp (-u)]
    have hmul : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos u]
  have hfac : Real.exp (-u) - 1 + u =
      Real.exp (-u) * ((1 + u - Real.exp u) + u * (Real.exp u - 1)) := by
    have hmul : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linear_combination -(u - 1) * hmul
  rw [hfac]
  have hinner : (1 + u - Real.exp u) + u * (Real.exp u - 1) ≤ u ^ 2 * Real.exp u := by nlinarith
  have hmul : Real.exp (-u) * (u ^ 2 * Real.exp u) = u ^ 2 := by
    have : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linear_combination u ^ 2 * this
  nlinarith [Real.exp_pos (-u)]

/-- **Operator-norm derivative of `(T - E)^k e^{-t(T - E)}`** on `t₀ > 0` for every `k : ℕ`. -/
theorem hasDerivAt_powSubExpNeg (T : SelfAdjointOperator H) (hB : T.toPMap.BddBelow)
    {E t₀ : ℝ} (hE : T.toPMap.IsSemiboundedBelow E) (k : ℕ) (ht₀ : 0 < t₀) :
    HasDerivAt (fun t : ℝ => powSubExpNeg T hB E k t)
      (-powSubExpNeg T hB E (k + 1) t₀) t₀ := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  set a := min hB.choose E - 1
  have ha : a < E := by dsimp [a]; linarith [min_le_right hB.choose E]
  set R := resolvent T.toPMap (a : ℂ)
  have hspec : spectrum ℝ R ⊆ Set.Icc 0 (E - a)⁻¹ := spectrum_resolvent_subset_Icc hE ha
  set C : ℝ := (((k + 2 : ℕ) : ℝ) / (Real.exp 1 * (t₀ / 2))) ^ (k + 2)
  have hC : 0 ≤ C := by positivity
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨min (t₀ / 2) (ε / (C + 1)), lt_min (by linarith) (by positivity), fun h hh0 hh_dist => ?_⟩
  rw [Real.dist_eq, sub_zero] at hh_dist
  have hh_half : |h| < t₀ / 2 := lt_of_lt_of_le hh_dist (min_le_left _ _)
  have hh_eps : |h| < ε / (C + 1) := lt_of_lt_of_le hh_dist (min_le_right _ _)
  have ht_pos : 0 < t₀ + h := by linarith [(abs_lt.mp hh_half).1]
  have hh_ne : h ≠ 0 := Set.mem_compl_singleton_iff.mp hh0
  rw [dist_eq_norm, sub_neg_eq_add]
  simp only [powSubExpNeg, not_le.mpr ht_pos, not_le.mpr ht₀, ↓reduceIte]
  set f1 : ℝ → ℝ := fun r => if r ≤ 0 then 0 else (a + r⁻¹ - E) ^ k * Real.exp (-(t₀ + h) * (a + r⁻¹ - E))
  set f0 : ℝ → ℝ := fun r => if r ≤ 0 then 0 else (a + r⁻¹ - E) ^ k * Real.exp (-t₀ * (a + r⁻¹ - E))
  set fp : ℝ → ℝ := fun r => if r ≤ 0 then 0 else (a + r⁻¹ - E) ^ (k + 1) * Real.exp (-t₀ * (a + r⁻¹ - E))
  have hcomb : h⁻¹ • (cfc f1 R - cfc f0 R) + cfc fp R =
      cfc (fun r => h⁻¹ * (f1 r - f0 r) + fp r) R := by
    have hc1 : ContinuousOn f1 (spectrum ℝ R) :=
      (continuous_pow_mul_expNegFun_shift (a := a) (E := E) ht_pos k).continuousOn
    have hc0 : ContinuousOn f0 (spectrum ℝ R) :=
      (continuous_pow_mul_expNegFun_shift (a := a) (E := E) ht₀ k).continuousOn
    have hcp : ContinuousOn fp (spectrum ℝ R) :=
      (continuous_pow_mul_expNegFun_shift (a := a) (E := E) ht₀ (k + 1)).continuousOn
    rw [← cfc_sub f1 f0 R hc1 hc0, ← cfc_const_mul h⁻¹ (fun r => f1 r - f0 r) R (hc1.sub hc0),
      ← cfc_add R (fun r => h⁻¹ * (f1 r - f0 r)) fp (continuousOn_const.mul (hc1.sub hc0)) hcp]
  rw [hcomb]
  have hnorm : ‖cfc (fun r => h⁻¹ * (f1 r - f0 r) + fp r) R‖ ≤ |h| * C := by
    refine norm_cfc_le (by positivity) fun r hr => ?_
    have ⟨hr0, hr1⟩ := hspec hr
    rcases hr0.eq_or_lt with rfl | hr_pos
    · simp [f1, f0, fp]; positivity
    · have hEa : 0 < E - a := sub_pos.mpr ha
      have hinv : E - a ≤ r⁻¹ := (le_inv_comm₀ hEa hr_pos).mpr hr1
      set s : ℝ := a + r⁻¹ - E
      have hs : 0 ≤ s := by dsimp [s]; linarith
      have hval : h⁻¹ * (f1 r - f0 r) + fp r =
          h⁻¹ * (s ^ k * Real.exp (-t₀ * s) * (Real.exp (-h * s) - 1 - (-h * s))) := by
        simp only [f1, f0, fp, not_le.mpr hr_pos, ↓reduceIte]
        have hexp : Real.exp (-(t₀ + h) * s) = Real.exp (-t₀ * s) * Real.exp (-h * s) := by
          rw [← Real.exp_add]; congr 1; ring
        have hpow : s ^ (k + 1) = s ^ k * s := pow_succ s k
        change h⁻¹ * (s ^ k * Real.exp (-(t₀ + h) * s) - s ^ k * Real.exp (-t₀ * s)) +
            s ^ (k + 1) * Real.exp (-t₀ * s) = _
        rw [hexp, hpow]
        field_simp [hh_ne]
        ring
      rw [Real.norm_eq_abs, hval, abs_mul, abs_inv, abs_mul, abs_mul,
        abs_of_nonneg (pow_nonneg hs k), abs_of_pos (Real.exp_pos _)]
      have hrem := abs_exp_sub_one_sub_le (-h * s)
      rw [show (-h * s) ^ 2 = h ^ 2 * s ^ 2 by ring,
        show |-h * s| = |h| * s by rw [abs_mul, abs_neg, abs_of_nonneg hs]] at hrem
      have h1 : |h|⁻¹ * (s ^ k * Real.exp (-t₀ * s) * |Real.exp (-h * s) - 1 - -h * s|) ≤
          |h| * (s ^ (k + 2) * Real.exp (-(t₀ / 2) * s)) := by
        have hstep1 : |h|⁻¹ * (s ^ k * Real.exp (-t₀ * s) * |Real.exp (-h * s) - 1 - -h * s|) ≤
            |h|⁻¹ * (s ^ k * Real.exp (-t₀ * s) * (h ^ 2 * s ^ 2 * Real.exp (|h| * s))) := by
          gcongr
        have hsimp : |h|⁻¹ * (s ^ k * Real.exp (-t₀ * s) * (h ^ 2 * s ^ 2 * Real.exp (|h| * s))) =
            |h| * (s ^ (k + 2) * Real.exp (-(t₀ - |h|) * s)) := by
          have hh2 : |h|⁻¹ * h ^ 2 = |h| := by
            rw [← sq_abs, sq, ← mul_assoc, inv_mul_cancel₀ (abs_pos.mpr hh_ne).ne', one_mul]
          have hexp : Real.exp (-t₀ * s) * Real.exp (|h| * s) = Real.exp (-(t₀ - |h|) * s) := by
            rw [← Real.exp_add]; congr 1; ring
          have hpow2 : s ^ k * s ^ 2 = s ^ (k + 2) := (pow_add s k 2).symm
          calc |h|⁻¹ * (s ^ k * Real.exp (-t₀ * s) * (h ^ 2 * s ^ 2 * Real.exp (|h| * s)))
              = (|h|⁻¹ * h ^ 2) * ((s ^ k * s ^ 2) * (Real.exp (-t₀ * s) * Real.exp (|h| * s))) := by ring
            _ = |h| * (s ^ (k + 2) * Real.exp (-(t₀ - |h|) * s)) := by rw [hh2, hpow2, hexp]
        have hexp_le : Real.exp (-(t₀ - |h|) * s) ≤ Real.exp (-(t₀ / 2) * s) :=
          Real.exp_le_exp.mpr (by nlinarith)
        calc _ ≤ _ := hstep1
          _ = |h| * (s ^ (k + 2) * Real.exp (-(t₀ - |h|) * s)) := hsimp
          _ ≤ |h| * (s ^ (k + 2) * Real.exp (-(t₀ / 2) * s)) := by gcongr
      calc _ ≤ |h| * (s ^ (k + 2) * Real.exp (-(t₀ / 2) * s)) := h1
        _ ≤ |h| * C := mul_le_mul_of_nonneg_left
            (pow_mul_exp_neg_le_sharp (k := k + 2) (by linarith) hs) (abs_nonneg h)
  calc ‖cfc (fun r => h⁻¹ * (f1 r - f0 r) + fp r) R‖
      ≤ |h| * C := hnorm
    _ < |h| * (C + 1) := by linarith [abs_pos.mpr hh_ne]
    _ < (ε / (C + 1)) * (C + 1) := mul_lt_mul_of_pos_right hh_eps (by positivity)
    _ = ε := div_mul_cancel₀ ε (by positivity)

private lemma powSubExpNeg_zero_eq (T : SelfAdjointOperator H) (hB : T.toPMap.BddBelow)
    {E : ℝ} (hE : T.toPMap.IsSemiboundedBelow E) {t : ℝ} (ht : 0 < t) :
    powSubExpNeg T hB E 0 t = Real.exp (t * E) • expNegSemigroup T hB t := by
  set a := min hB.choose E - 1
  have ha : a < E := by dsimp [a]; linarith [min_le_right hB.choose E]
  rw [expNegSemigroup_eq_at hB hE ha t]
  simp only [powSubExpNeg, expNegSemigroupAt, not_le.mpr ht, ↓reduceIte, pow_zero, one_mul]
  rw [← cfc_const_mul (Real.exp (t * E)) (expNegFun a t) (resolvent T.toPMap (a : ℂ))
    (continuous_expNegFun ht).continuousOn]
  refine cfc_congr fun r _ => ?_
  unfold expNegFun
  split_ifs
  · simp
  · rw [← Real.exp_add]; congr 1; ring

/-- Operator-norm differentiability of `t ↦ e^{-t T}` on `(0, ∞)`:
its derivative at `t₀ > 0` equals `-T e^{-t₀ T}` on every vector `x : H`. -/
theorem expNegSemigroup_hasDerivAt_of_pos (T : SelfAdjointOperator H) (hB : T.toPMap.BddBelow)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (x : H) :
    HasDerivAt (fun t : ℝ => expNegSemigroup T hB t x)
      (-T.toPMap ⟨expNegSemigroup T hB t₀ x, expNegSemigroup_maps_into_domain T hB ht₀ x⟩) t₀ := by
  set m := hB.choose
  have hm := hB.choose_spec
  set a := min hB.choose m - 1
  have ha : a < m := by dsimp [a]; linarith [min_le_right hB.choose m]
  -- `e^{-t T} = exp(-t * m) • powSubExpNeg T hB m 0 t` near `t₀ > 0`!
  have hev : (fun t : ℝ => expNegSemigroup T hB t) =ᶠ[nhds t₀]
      fun t : ℝ => Real.exp (-t * m) • powSubExpNeg T hB m 0 t := by
    filter_upwards [lt_mem_nhds ht₀] with t ht
    rw [powSubExpNeg_zero_eq T hB hm ht, smul_smul, ← Real.exp_add]
    have : -t * m + t * m = 0 := by ring
    rw [this, Real.exp_zero, one_smul]
  have hd_exp : HasDerivAt (fun t : ℝ => Real.exp (-t * m)) ((-m) * Real.exp (-t₀ * m)) t₀ := by
    have hlin : HasDerivAt (fun t : ℝ => -t * m) (-m) t₀ := by
      simpa using (hasDerivAt_id t₀).neg.mul_const m
    convert hlin.exp using 1
    ring
  have hd_pow := hasDerivAt_powSubExpNeg T hB hm 0 ht₀
  have hd_prod : HasDerivAt (fun t : ℝ => Real.exp (-t * m) • powSubExpNeg T hB m 0 t)
      (((-m) * Real.exp (-t₀ * m)) • powSubExpNeg T hB m 0 t₀ +
        Real.exp (-t₀ * m) • (-powSubExpNeg T hB m 1 t₀)) t₀ := by
    rw [add_comm]
    exact hd_exp.smul hd_pow
  have hd_op : HasDerivAt (fun t : ℝ => expNegSemigroup T hB t)
      (((-m) * Real.exp (-t₀ * m)) • powSubExpNeg T hB m 0 t₀ +
        Real.exp (-t₀ * m) • (-powSubExpNeg T hB m 1 t₀)) t₀ :=
    hd_prod.congr_of_eventuallyEq hev
  have hd_vec := ((ContinuousLinearMap.apply ℂ H x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t₀ hd_op
  -- Identify the derivative value with `-T (e^{-t₀ T} x)`!
  have hval_eq : (((-m) * Real.exp (-t₀ * m)) • powSubExpNeg T hB m 0 t₀ +
        Real.exp (-t₀ * m) • (-powSubExpNeg T hB m 1 t₀)) x =
      -T.toPMap ⟨expNegSemigroup T hB t₀ x, expNegSemigroup_maps_into_domain T hB ht₀ x⟩ := by
    rw [apply_expNegSemigroup_eq_cfc T hB hm ha ht₀ x]
    set R := resolvent T.toPMap (a : ℂ)
    simp only [powSubExpNeg, not_le.mpr ht₀, ↓reduceIte, pow_zero, one_mul, pow_one,
      add_apply, smul_apply, neg_apply]
    have h1 : (((-m) * Real.exp (-t₀ * m)) •
          cfc (fun r : ℝ => if r ≤ 0 then 0 else Real.exp (-t₀ * (a + r⁻¹ - m))) R +
          Real.exp (-t₀ * m) • (-cfc (fun r : ℝ =>
            if r ≤ 0 then 0 else (a + r⁻¹ - m) * Real.exp (-t₀ * (a + r⁻¹ - m))) R)) =
        -cfc (fun r : ℝ => if r ≤ 0 then 0 else (a + r⁻¹) * Real.exp (-t₀ * (a + r⁻¹))) R := by
      have hc0 : ContinuousOn (fun r : ℝ => if r ≤ 0 then 0 else Real.exp (-t₀ * (a + r⁻¹ - m))) (spectrum ℝ R) := by
        simpa using (continuous_pow_mul_expNegFun_shift (a := a) (E := m) ht₀ 0).continuousOn
      have hc1 : ContinuousOn (fun r : ℝ => if r ≤ 0 then 0 else (a + r⁻¹ - m) * Real.exp (-t₀ * (a + r⁻¹ - m))) (spectrum ℝ R) := by
        simpa using (continuous_pow_mul_expNegFun_shift (a := a) (E := m) ht₀ 1).continuousOn
      have hcR : ContinuousOn (fun r : ℝ => if r ≤ 0 then 0 else (a + r⁻¹) * Real.exp (-t₀ * (a + r⁻¹))) (spectrum ℝ R) := by
        have h' : ContinuousOn (fun r : ℝ => if r ≤ 0 then 0 else (a + r⁻¹ - 0) ^ 1 * Real.exp (-t₀ * (a + r⁻¹ - 0))) (spectrum ℝ R) :=
          (continuous_pow_mul_expNegFun_shift (a := a) (E := 0) ht₀ 1).continuousOn
        simpa using h'
      rw [smul_neg, ← sub_eq_add_neg,
        ← cfc_const_mul ((-m) * Real.exp (-t₀ * m)) (fun r => if r ≤ 0 then 0 else Real.exp (-t₀ * (a + r⁻¹ - m))) R hc0,
        ← cfc_const_mul (Real.exp (-t₀ * m)) (fun r => if r ≤ 0 then 0 else (a + r⁻¹ - m) * Real.exp (-t₀ * (a + r⁻¹ - m))) R hc1,
        ← cfc_sub (fun x => (-m) * Real.exp (-t₀ * m) * if x ≤ 0 then 0 else Real.exp (-t₀ * (a + x⁻¹ - m)))
          (fun x => Real.exp (-t₀ * m) * if x ≤ 0 then 0 else (a + x⁻¹ - m) * Real.exp (-t₀ * (a + x⁻¹ - m))) R
          (continuousOn_const.mul hc0) (continuousOn_const.mul hc1),
        ← cfc_neg _ R]
      refine cfc_congr fun r _ => ?_
      split_ifs
      · simp
      · have hexp : Real.exp (-t₀ * m) * Real.exp (-t₀ * (a + r⁻¹ - m)) =
            Real.exp (-t₀ * (a + r⁻¹)) := by rw [← Real.exp_add]; congr 1; ring
        linear_combination -(a + r⁻¹) * hexp
    have happly := congrArg (fun L : H →L[ℂ] H => L x) h1
    exact happly
  have hd_vec' : HasDerivAt (fun t : ℝ => expNegSemigroup T hB t x)
      ((((-m) * Real.exp (-t₀ * m)) • powSubExpNeg T hB m 0 t₀ +
        Real.exp (-t₀ * m) • (-powSubExpNeg T hB m 1 t₀)) x) t₀ := hd_vec
  rwa [hval_eq] at hd_vec'

/-- **Strong right-derivative at `t = 0⁺`** on `D(T)`: for every `x ∈ D(T)`,
`t⁻¹ • (e^{-t T} x - x) → -T x` as `t → 0⁺`. -/
theorem expNegSemigroup_tendsto_deriv_zero (T : SelfAdjointOperator H) (hB : T.toPMap.BddBelow)
    (x : T.toPMap.domain) :
    Tendsto (fun t : ℝ => t⁻¹ • (expNegSemigroup T hB t (x : H) - (x : H)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-T.toPMap x)) := by
  set m := hB.choose
  have hm := hB.choose_spec
  set a := m - 1
  have ha : a < m := by linarith
  have hres : (a : ℂ) ∈ operatorResolventSet T.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint hm ha).1
  set R := resolvent T.toPMap (a : ℂ)
  have hRsa : IsSelfAdjoint R := resolvent_real_isSelfAdjoint T.isSelfAdjoint hres
  have hspec : spectrum ℝ R ⊆ Set.Icc 0 1 := by
    have h := spectrum_resolvent_subset_Icc hm ha
    have h1 : hB.choose - a = 1 := by dsimp [a, m]; ring
    simpa [R, h1] using h
  -- Rewrite `x = R y`, `T x = y + a • R y`!
  set y : H := T.toPMap x - (a : ℂ) • (x : H)
  have hRy : R y = (x : H) := resolvent_subScalar_apply hres x
  have hTx : T.toPMap x = y + (a : ℂ) • R y := by
    rw [hRy]; dsimp [y]; abel
  -- For `t > 0`, `(t⁻¹ • (e^{-t T} - 1) + T) (R w) = cfc (g_t) R w`!
  let g : ℝ → ℝ → ℝ := fun t r =>
    (if r ≤ 0 then 0 else t⁻¹ * (Real.exp (-t * (a + r⁻¹)) - 1) * r) + (1 + a * r)
  have hg_cont : ∀ t : ℝ, 0 < t → ContinuousOn (g t) (spectrum ℝ R) := fun t ht => by
    have h1 : ContinuousOn (fun r : ℝ => t⁻¹ * (expNegFun a t r - 1) * r) (spectrum ℝ R) :=
      (continuousOn_const.mul ((continuous_expNegFun ht).continuousOn.sub continuousOn_const)).mul
        continuousOn_id
    refine ContinuousOn.add ?_ (by fun_prop)
    refine h1.congr fun r hr => ?_
    rcases (hspec hr).1.eq_or_lt with rfl | hr_pos
    · simp [expNegFun]
    · simp [expNegFun, not_le.mpr hr_pos]
  have hdiff_eq : ∀ (t : ℝ) (ht : 0 < t) (w : H),
      t⁻¹ • (expNegSemigroup T hB t (R w) - R w) + (w + (a : ℂ) • R w) = cfc (g t) R w := by
    intro t ht w
    rw [expNegSemigroup_eq_at hB hm ha t]
    simp only [expNegSemigroupAt, not_le.mpr ht, ↓reduceIte]
    have h1 : t⁻¹ • (cfc (expNegFun a t) R * R - R) + (1 + a • R) = cfc (g t) R := by
      have hsub : cfc (expNegFun a t) R * R - R = cfc (fun r => (expNegFun a t r - 1) * r) R := by
        calc cfc (expNegFun a t) R * R - R
            = cfc (expNegFun a t) R * cfc id R - cfc id R := by rw [cfc_id ℝ R]
          _ = cfc (fun r => expNegFun a t r * id r) R - cfc id R := by
              rw [← cfc_mul (expNegFun a t) id R (continuous_expNegFun ht).continuousOn continuousOn_id]
          _ = cfc (fun r => expNegFun a t r * id r - id r) R := by
              rw [← cfc_sub (fun r => expNegFun a t r * id r) id R
                ((continuous_expNegFun ht).continuousOn.mul continuousOn_id) continuousOn_id]
          _ = cfc (fun r => (expNegFun a t r - 1) * r) R :=
              cfc_congr fun r _ => by simp [sub_mul]
      have h1a : 1 + a • R = cfc (fun r : ℝ => 1 + a * r) R := by
        rw [cfc_add R (fun _ => (1 : ℝ)) (fun r => a * r) continuousOn_const (by fun_prop),
          cfc_const_one ℝ R, cfc_const_mul a (fun r => r) R continuousOn_id, cfc_id' ℝ R]
      rw [hsub, h1a,
        ← cfc_const_mul t⁻¹ (fun r => (expNegFun a t r - 1) * r) R
          (((continuous_expNegFun ht).continuousOn.sub continuousOn_const).mul continuousOn_id),
        ← cfc_add R (fun r => t⁻¹ * ((expNegFun a t r - 1) * r)) (fun r => 1 + a * r)
          (continuousOn_const.mul (((continuous_expNegFun ht).continuousOn.sub continuousOn_const).mul continuousOn_id)) (by fun_prop)]
      refine cfc_congr fun r hr => ?_
      rcases (hspec hr).1.eq_or_lt with rfl | hr_pos
      · simp [g, expNegFun]
      · simp [g, expNegFun, not_le.mpr hr_pos]; ring
    simpa [Complex.coe_smul, add_apply, smul_apply, one_apply_eq_self] using
      congrArg (fun L : H →L[ℂ] H => L w) h1
  -- Uniform bound `‖cfc (g t) R‖ ≤ M₁` for all `t ∈ (0, 1]`!
  set M₁ : ℝ := Real.exp (|m|) * (|m| + 2) + |m| + 3
  have hM₁_pos : 0 < M₁ := by positivity
  have hnorm_g : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖cfc (g t) R‖ ≤ M₁ := fun t ht ht1 => by
    refine norm_cfc_le hM₁_pos.le fun r hr => ?_
    have ⟨hr0, hr1⟩ := hspec hr
    rcases hr0.eq_or_lt with rfl | hr_pos
    · simp only [g, le_refl, ↓reduceIte, mul_zero, add_zero, zero_add, Real.norm_eq_abs, abs_one]
      have : 0 ≤ Real.exp (|m|) * (|m| + 2) := by positivity
      linarith [abs_nonneg m]
    · set lam := a + r⁻¹
      set s := lam - m
      have hs : 0 ≤ s := by
        have : 1 ≤ r⁻¹ := (one_le_inv₀ hr_pos).mpr hr1
        dsimp [s, lam, a]; linarith
      have hlam_r : lam * r = 1 + a * r := by dsimp [lam]; field_simp [hr_pos.ne']; ring
      have hsr : s * r ≤ 1 := by
        have h1 : s * r = 1 - r := by dsimp [s, lam, a]; field_simp [hr_pos.ne']; ring
        linarith
      -- `g t r = (t⁻¹ * (exp(-t * lam) - 1) + lam) * r`
      have hgr : g t r = t⁻¹ * (Real.exp (-t * lam) - 1) * r + (1 + a * r) := by
        simp [g, not_le.mpr hr_pos, lam]
      -- Bound `|t⁻¹ * (exp(-t * lam) - 1) * r| ≤ Real.exp |m| * (|m| + 1)`
      have hterm1 : |t⁻¹ * (Real.exp (-t * lam) - 1) * r| ≤ Real.exp (|m|) * (|m| + 1) := by
        -- `exp(-t * lam) - 1 = (exp(-t * m) - 1) * exp(-t * s) + (exp(-t * s) - 1)`
        have hsplit : Real.exp (-t * lam) - 1 =
            (Real.exp (-t * m) - 1) * Real.exp (-t * s) + (Real.exp (-t * s) - 1) := by
          have hexp : Real.exp (-t * lam) = Real.exp (-t * m) * Real.exp (-t * s) := by
            rw [← Real.exp_add]; congr 1; dsimp [s]; ring
          linarith
        have h_em : |Real.exp (-t * m) - 1| ≤ t * |m| * Real.exp (|m|) := by
          have hlip : ∀ u : ℝ, |Real.exp u - 1| ≤ |u| * Real.exp |u| := fun u => by
            have h1 := abs_exp_sub_one_sub_le u
            -- Simpler direct bound: for `u ≥ 0`, `exp u - 1 = exp u * (1 - exp(-u)) ≤ u * exp u`; for `u ≤ 0`, `1 - exp u ≤ -u ≤ |u| * exp |u|`!
            by_cases hu : 0 ≤ u
            · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hu)), abs_of_nonneg hu]
              have h' : 1 - Real.exp (-u) ≤ u := by linarith [Real.add_one_le_exp (-u)]
              have hmul : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
              nlinarith [Real.exp_pos u]
            · push Not at hu
              rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hu.le)), abs_of_neg hu]
              have h' : 1 - Real.exp u ≤ -u := by linarith [Real.add_one_le_exp u]
              have hge1 : 1 ≤ Real.exp (-u) := Real.one_le_exp (by linarith)
              nlinarith
          have h1 := hlip (-t * m)
          rw [abs_mul, abs_neg, abs_of_pos ht] at h1
          have hexp_le : Real.exp (t * |m|) ≤ Real.exp (|m|) :=
            Real.exp_le_exp.mpr (by nlinarith [abs_nonneg m])
          calc |Real.exp (-t * m) - 1| ≤ t * |m| * Real.exp (t * |m|) := h1
            _ ≤ t * |m| * Real.exp (|m|) := by gcongr
        have h_es : |Real.exp (-t * s) - 1| ≤ t * s := by
          rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))]
          linarith [Real.add_one_le_exp (-t * s)]
        have h_es_le1 : Real.exp (-t * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have h_es_nn : 0 ≤ Real.exp (-t * s) := (Real.exp_pos _).le
        rw [hsplit, abs_mul, abs_mul, abs_inv, abs_of_pos ht, abs_of_pos hr_pos]
        calc t⁻¹ * |(Real.exp (-t * m) - 1) * Real.exp (-t * s) + (Real.exp (-t * s) - 1)| * r
            ≤ t⁻¹ * (|Real.exp (-t * m) - 1| * Real.exp (-t * s) + |Real.exp (-t * s) - 1|) * r := by
              gcongr
              calc _ ≤ |(Real.exp (-t * m) - 1) * Real.exp (-t * s)| + |Real.exp (-t * s) - 1| := abs_add_le _ _
                _ = _ := by rw [abs_mul, abs_of_nonneg h_es_nn]
          _ ≤ t⁻¹ * (t * |m| * Real.exp (|m|) * 1 + t * s) * r := by gcongr
          _ = |m| * Real.exp (|m|) * r + s * r := by field_simp [ht.ne']
          _ ≤ |m| * Real.exp (|m|) * 1 + 1 := by gcongr
          _ ≤ Real.exp (|m|) * (|m| + 1) := by
              have : 1 ≤ Real.exp (|m|) := Real.one_le_exp (abs_nonneg m)
              nlinarith
      have hterm2 : |1 + a * r| ≤ |m| + 2 := by
        have ha_abs : |a| ≤ |m| + 1 := by
          dsimp [a]
          calc |m - 1| ≤ |m| + |-1| := by simpa [sub_eq_add_neg] using abs_add_le m (-1)
            _ = |m| + 1 := by norm_num
        calc |1 + a * r| ≤ |1| + |a * r| := abs_add_le _ _
          _ = 1 + |a| * r := by rw [abs_one, abs_mul, abs_of_pos hr_pos]
          _ ≤ 1 + (|m| + 1) * 1 := by gcongr
          _ = |m| + 2 := by ring
      rw [Real.norm_eq_abs, hgr]
      calc |t⁻¹ * (Real.exp (-t * lam) - 1) * r + (1 + a * r)|
          ≤ |t⁻¹ * (Real.exp (-t * lam) - 1) * r| + |1 + a * r| := abs_add_le _ _
        _ ≤ Real.exp (|m|) * (|m| + 1) + (|m| + 2) := add_le_add hterm1 hterm2
        _ ≤ M₁ := by
            have : 0 ≤ Real.exp (|m|) := (Real.exp_pos _).le
            dsimp [M₁]; linarith
  -- Convergence on dense `Ran R`: `‖cfc (g t) R (R z)‖ ≤ t * M₂ * ‖z‖`!
  have hnorm_gR : ∀ (t : ℝ), 0 < t → t ≤ 1 →
      ‖cfc (g t) R * R‖ ≤ t * (m ^ 2 * Real.exp (|m|) + 2 * |m| + 3) := fun t ht ht1 => by
    have hmul : cfc (g t) R * R = cfc (fun r => g t r * r) R := by
      calc cfc (g t) R * R = cfc (g t) R * cfc id R := by rw [cfc_id ℝ R]
        _ = cfc (fun r => g t r * id r) R :=
            (cfc_mul (g t) id R (hg_cont t ht) continuousOn_id).symm
        _ = cfc (fun r => g t r * r) R := rfl
    rw [hmul]
    refine norm_cfc_le (by positivity) fun r hr => ?_
    have ⟨hr0, hr1⟩ := hspec hr
    rcases hr0.eq_or_lt with rfl | hr_pos
    · simp; positivity
    · set lam := a + r⁻¹
      set s := lam - m
      have hs : 0 ≤ s := by
        have : 1 ≤ r⁻¹ := (one_le_inv₀ hr_pos).mpr hr1
        dsimp [s, lam, a]; linarith
      have hsr : s * r ≤ 1 := by
        have h1 : s * r = 1 - r := by dsimp [s, lam, a]; field_simp [hr_pos.ne']; ring
        linarith
      have hlam_r : lam * r = 1 + a * r := by
        dsimp [lam]; rw [add_mul, inv_mul_cancel₀ hr_pos.ne']; ring
      have hval : g t r * r = t⁻¹ * (Real.exp (-t * (m + s)) - 1 + t * (m + s)) * r ^ 2 := by
        simp only [g, not_le.mpr hr_pos, ↓reduceIte]
        have hms : m + s = lam := by dsimp [s]; ring
        rw [hms]
        change (t⁻¹ * (Real.exp (-t * lam) - 1) * r + (1 + a * r)) * r = _
        have h1 : (1 + a * r) * r = lam * r ^ 2 := by rw [← hlam_r]; ring
        rw [add_mul, h1]
        field_simp [ht.ne']
      have hsplit : Real.exp (-t * (m + s)) - 1 + t * (m + s) =
          (Real.exp (-t * m) - 1 + t * m) * Real.exp (-t * s) +
            (Real.exp (-t * s) - 1 + t * s) +
            t * m * (1 - Real.exp (-t * s)) := by
        have hexp : Real.exp (-t * (m + s)) = Real.exp (-t * m) * Real.exp (-t * s) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]; ring
      have h1 : |Real.exp (-t * m) - 1 + t * m| ≤ t ^ 2 * m ^ 2 * Real.exp (|m|) := by
        have hb := abs_exp_sub_one_sub_le (-t * m)
        have h1eq : Real.exp (-t * m) - 1 + t * m = Real.exp (-t * m) - 1 - (-t * m) := by ring
        rw [← h1eq, show (-t * m) ^ 2 = t ^ 2 * m ^ 2 by ring,
          show |-t * m| = t * |m| by rw [abs_mul, abs_neg, abs_of_pos ht]] at hb
        have hexp_le : Real.exp (t * |m|) ≤ Real.exp (|m|) :=
          Real.exp_le_exp.mpr (by nlinarith [abs_nonneg m])
        calc |Real.exp (-t * m) - 1 + t * m| ≤ t ^ 2 * m ^ 2 * Real.exp (t * |m|) := hb
          _ ≤ t ^ 2 * m ^ 2 * Real.exp (|m|) := by gcongr
      have h2 : |Real.exp (-t * s) - 1 + t * s| ≤ t ^ 2 * s ^ 2 := by
        simpa [neg_mul, mul_pow] using abs_exp_neg_sub_one_add_le (mul_nonneg ht.le hs)
      have h3 : |1 - Real.exp (-t * s)| ≤ t * s := by
        rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith only [ht, hs])))]
        linarith [Real.add_one_le_exp (-t * s)]
      have h_es_le1 : Real.exp (-t * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [ht, hs])
      rw [Real.norm_eq_abs, hval, hsplit, abs_mul, abs_mul, abs_inv, abs_of_pos ht,
        abs_of_nonneg (sq_nonneg r)]
      have htri : |(Real.exp (-t * m) - 1 + t * m) * Real.exp (-t * s) +
            (Real.exp (-t * s) - 1 + t * s) +
            t * m * (1 - Real.exp (-t * s))| ≤
          t ^ 2 * m ^ 2 * Real.exp (|m|) + t ^ 2 * s ^ 2 + t * |m| * (t * s) := by
        have ha1 := abs_add_le ((Real.exp (-t * m) - 1 + t * m) * Real.exp (-t * s) +
            (Real.exp (-t * s) - 1 + t * s)) (t * m * (1 - Real.exp (-t * s)))
        have ha2 := abs_add_le ((Real.exp (-t * m) - 1 + t * m) * Real.exp (-t * s))
            (Real.exp (-t * s) - 1 + t * s)
        have hp1 : |(Real.exp (-t * m) - 1 + t * m) * Real.exp (-t * s)| ≤
            t ^ 2 * m ^ 2 * Real.exp (|m|) := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          calc |Real.exp (-t * m) - 1 + t * m| * Real.exp (-t * s)
              ≤ (t ^ 2 * m ^ 2 * Real.exp (|m|)) * 1 :=
                mul_le_mul h1 h_es_le1 (Real.exp_pos _).le (by positivity)
            _ = t ^ 2 * m ^ 2 * Real.exp (|m|) := mul_one _
        have hp3 : |t * m * (1 - Real.exp (-t * s))| ≤ t * |m| * (t * s) := by
          rw [abs_mul, abs_mul, abs_of_pos ht]
          exact mul_le_mul_of_nonneg_left h3 (by positivity)
        linarith
      have hsr2 : s ^ 2 * r ^ 2 ≤ 1 := by
        have h1' : s ^ 2 * r ^ 2 = (s * r) ^ 2 := (mul_pow s r 2).symm
        have hsr0 : 0 ≤ s * r := mul_nonneg hs hr0
        rw [h1']
        nlinarith only [hsr0, hsr]
      have hsr_r : s * r ^ 2 ≤ 1 := by
        calc s * r ^ 2 = (s * r) * r := by ring
          _ ≤ 1 * 1 := mul_le_mul hsr hr1 hr0 zero_le_one
          _ = 1 := one_mul 1
      have hr2_le : r ^ 2 ≤ 1 := by nlinarith only [hr0, hr1]
      have hstep1 : t⁻¹ * |(Real.exp (-t * m) - 1 + t * m) * Real.exp (-t * s) +
              (Real.exp (-t * s) - 1 + t * s) +
              t * m * (1 - Real.exp (-t * s))| * r ^ 2 ≤
            t⁻¹ * (t ^ 2 * m ^ 2 * Real.exp (|m|) + t ^ 2 * s ^ 2 +
              t * |m| * (t * s)) * r ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr ht.le)) (sq_nonneg r)
      have hstep2 : t⁻¹ * (t ^ 2 * m ^ 2 * Real.exp (|m|) + t ^ 2 * s ^ 2 +
              t * |m| * (t * s)) * r ^ 2 =
            t * (m ^ 2 * Real.exp (|m|) * r ^ 2 + s ^ 2 * r ^ 2 + |m| * (s * r ^ 2)) := by
        field_simp [ht.ne']
      have hstep3 : m ^ 2 * Real.exp (|m|) * r ^ 2 + s ^ 2 * r ^ 2 + |m| * (s * r ^ 2) ≤
          m ^ 2 * Real.exp (|m|) + 2 * |m| + 3 := by
        have a1 : m ^ 2 * Real.exp (|m|) * r ^ 2 ≤ m ^ 2 * Real.exp (|m|) * 1 :=
          mul_le_mul_of_nonneg_left hr2_le (by positivity)
        have a3 : |m| * (s * r ^ 2) ≤ |m| * 1 :=
          mul_le_mul_of_nonneg_left hsr_r (abs_nonneg m)
        linarith [abs_nonneg m]
      calc _ ≤ _ := hstep1
        _ = _ := hstep2
        _ ≤ t * (m ^ 2 * Real.exp (|m|) + 2 * |m| + 3) := mul_le_mul_of_nonneg_left hstep3 ht.le
  -- Final `ε/2` argument: approximate `y` by `R z` using density of `Ran R = D(T)`!
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hdense : Dense (LinearMap.range R.toLinearMap : Set H) := by
    rw [range_resolvent_eq_domain hres]
    exact T.dense_domain
  obtain ⟨u, hz, ⟨z, rfl⟩⟩ := Metric.dense_iff.mp hdense y (ε / (2 * M₁)) (by positivity)
  rw [Metric.mem_ball, dist_eq_norm] at hz
  set M₂ : ℝ := (m ^ 2 * Real.exp (|m|) + 2 * |m| + 3) * (‖z‖ + 1)
  have hM₂ : 0 < M₂ := by positivity
  refine ⟨min 1 (ε / (2 * M₂)), lt_min zero_lt_one (by positivity), fun t ht_pos ht_dist => ?_⟩
  have ht_pos' : 0 < t := ht_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos'] at ht_dist
  have ht1 : t ≤ 1 := (lt_of_lt_of_le ht_dist (min_le_left _ _)).le
  have ht_eps : t < ε / (2 * M₂) := lt_of_lt_of_le ht_dist (min_le_right _ _)
  rw [dist_eq_norm, sub_neg_eq_add, ← hRy, hTx, hdiff_eq t ht_pos y]
  have hsplit : cfc (g t) R y = cfc (g t) R (y - R z) + (cfc (g t) R * R) z := by
    change _ = cfc (g t) R (y - R z) + cfc (g t) R (R z)
    rw [← map_add, sub_add_cancel]
  rw [hsplit]
  have hterm1 : ‖cfc (g t) R (y - R z)‖ < ε / 2 := by
    calc ‖cfc (g t) R (y - R z)‖ ≤ ‖cfc (g t) R‖ * ‖y - R z‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M₁ * ‖y - R z‖ := mul_le_mul_of_nonneg_right (hnorm_g t ht_pos ht1) (norm_nonneg _)
      _ = M₁ * ‖R z - y‖ := by rw [norm_sub_rev]
      _ < M₁ * (ε / (2 * M₁)) := mul_lt_mul_of_pos_left hz hM₁_pos
      _ = ε / 2 := by field_simp [hM₁_pos.ne']
  have hterm2 : ‖(cfc (g t) R * R) z‖ < ε / 2 := by
    calc ‖(cfc (g t) R * R) z‖ ≤ ‖cfc (g t) R * R‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (t * (m ^ 2 * Real.exp (|m|) + 2 * |m| + 3)) * ‖z‖ :=
          mul_le_mul_of_nonneg_right (hnorm_gR t ht_pos ht1) (norm_nonneg _)
      _ < (t * (m ^ 2 * Real.exp (|m|) + 2 * |m| + 3)) * (‖z‖ + 1) := by
          have : 0 < t * (m ^ 2 * Real.exp (|m|) + 2 * |m| + 3) := by positivity
          linarith
      _ = t * M₂ := by dsimp [M₂]; ring
      _ < (ε / (2 * M₂)) * M₂ := mul_lt_mul_of_pos_right ht_eps hM₂
      _ = ε / 2 := by field_simp [hM₂.ne']
  calc ‖cfc (g t) R (y - R z) + (cfc (g t) R * R) z‖
      ≤ ‖cfc (g t) R (y - R z)‖ + ‖(cfc (g t) R * R) z‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hterm1 hterm2
    _ = ε := add_halves ε

/-- **Log-Convexity of the Heat Semigroup Norm**: for every semibounded self-adjoint operator `T`
and every nonzero vector `g ≠ 0`, `t ↦ log ‖e^{-t T} g‖²` is convex on `(0, ∞)`. -/
theorem convexOn_log_norm_sq_expNegSemigroup (T : SelfAdjointOperator H) (hB : T.toPMap.BddBelow)
    {g : H} (hg : g ≠ 0) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ => Real.log (‖expNegSemigroup T hB t g‖ ^ 2)) := by
  set m := hB.choose
  have hm := hB.choose_spec
  set a := min hB.choose m - 1
  have ha : a < m := by dsimp [a]; linarith [min_le_right hB.choose m]
  set R := resolvent T.toPMap (a : ℂ)
  -- Define `ψ(t) := (⟪g, powSubExpNeg T hB m 0 (2 * t) g⟫).re`; then `log ‖e^{-t T} g‖² = -2 m t + log (ψ t)`.
  set ψ : ℝ → ℝ := fun t => (⟪g, powSubExpNeg T hB m 0 (2 * t) g⟫_ℂ).re
  set ψ' : ℝ → ℝ := fun t => -2 * (⟪g, powSubExpNeg T hB m 1 (2 * t) g⟫_ℂ).re
  set ψ'' : ℝ → ℝ := fun t => 4 * (⟪g, powSubExpNeg T hB m 2 (2 * t) g⟫_ℂ).re
  -- Product identities `P₀(t) * P₀(t) = P₀(2t)`, `P₀(t) * P₁(t) = P₁(2t)`, `P₁(t) * P₁(t) = P₂(2t)`
  have hmul_P : ∀ (j k : ℕ) (t : ℝ), 0 < t →
      powSubExpNeg T hB m j t * powSubExpNeg T hB m k t =
        powSubExpNeg T hB m (j + k) (2 * t) := fun j k t ht => by
    have h2t : 0 < 2 * t := by linarith
    simp only [powSubExpNeg, not_le.mpr ht, not_le.mpr h2t, ↓reduceIte]
    rw [← cfc_mul _ _ R (continuous_pow_mul_expNegFun_shift ht j).continuousOn
      (continuous_pow_mul_expNegFun_shift ht k).continuousOn]
    refine cfc_congr fun r _ => ?_
    split_ifs
    · simp
    · calc (a + r⁻¹ - m) ^ j * Real.exp (-t * (a + r⁻¹ - m)) *
            ((a + r⁻¹ - m) ^ k * Real.exp (-t * (a + r⁻¹ - m)))
          = ((a + r⁻¹ - m) ^ j * (a + r⁻¹ - m) ^ k) *
              (Real.exp (-t * (a + r⁻¹ - m)) * Real.exp (-t * (a + r⁻¹ - m))) := by ring
        _ = (a + r⁻¹ - m) ^ (j + k) * Real.exp (-(2 * t) * (a + r⁻¹ - m)) := by
            rw [← pow_add, ← Real.exp_add]; congr 2; ring
  have hP_sa : ∀ (k : ℕ) (t : ℝ), 0 < t → IsSelfAdjoint (powSubExpNeg T hB m k t) := fun k t ht => by
    simp only [powSubExpNeg, not_le.mpr ht, ↓reduceIte]
    exact isSelfAdjoint_cfc_real _
  have hψ_eq : ∀ t : ℝ, 0 < t → ψ t = ‖powSubExpNeg T hB m 0 t g‖ ^ 2 := fun t ht => by
    dsimp [ψ]
    rw [← hmul_P 0 0 t ht]
    change (⟪g, powSubExpNeg T hB m 0 t (powSubExpNeg T hB m 0 t g)⟫_ℂ).re = _
    rw [← ContinuousLinearMap.adjoint_inner_left,
      show (powSubExpNeg T hB m 0 t).adjoint = powSubExpNeg T hB m 0 t from hP_sa 0 t ht]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hψ_pos : ∀ t : ℝ, 0 < t → 0 < ψ t := fun t ht => by
    rw [hψ_eq t ht, powSubExpNeg_zero_eq T hB hm ht, smul_apply,
      norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hne : expNegSemigroup T hB t g ≠ 0 := by
      intro h0
      exact hg (expNegSemigroup_injective T hB ht.le (h0.trans (map_zero _).symm))
    positivity
  have hlog_eq : Set.EqOn (fun t : ℝ => Real.log (‖expNegSemigroup T hB t g‖ ^ 2))
      (fun t : ℝ => (-2 * m) * t + Real.log (ψ t)) (Set.Ioi 0) := fun t ht => by
    dsimp only
    rw [hψ_eq t ht, powSubExpNeg_zero_eq T hB hm ht, smul_apply,
      norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul]
    have hne : expNegSemigroup T hB t g ≠ 0 := fun h0 =>
      hg (expNegSemigroup_injective T hB ht.le (h0.trans (map_zero _).symm))
    rw [Real.log_mul (Real.exp_pos _).ne' (sq_pos_of_pos (norm_pos_iff.mpr hne)).ne', Real.log_exp]
    push_cast
    ring
  -- Show `HasDerivAt ψ (ψ' t) t` and `HasDerivAt ψ' (ψ'' t) t` for `t > 0`!
  let ℓ : (H →L[ℂ] H) →L[ℝ] ℝ :=
    Complex.reCLM.comp ((innerSL ℂ g).restrictScalars ℝ |>.comp (ContinuousLinearMap.apply ℂ H g |>.restrictScalars ℝ))
  have hℓ_apply : ∀ A : H →L[ℂ] H, ℓ A = (⟪g, A g⟫_ℂ).re := fun _ => rfl
  have hdψ : ∀ t : ℝ, 0 < t → HasDerivAt ψ (ψ' t) t := fun t ht => by
    have h1 := hasDerivAt_powSubExpNeg T hB hm 0 (by linarith : 0 < 2 * t)
    have h2 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    have h3 := HasDerivAt.scomp t h1 h2
    have h4 : HasDerivAt ψ (ℓ ((2 : ℝ) • (-powSubExpNeg T hB m 1 (2 * t)))) t :=
      ℓ.hasFDerivAt.comp_hasDerivAt t h3
    convert h4 using 1
    dsimp [ψ']
    rw [map_smul, map_neg, hℓ_apply, smul_eq_mul]
    ring
  have hdψ' : ∀ t : ℝ, 0 < t → HasDerivAt ψ' (ψ'' t) t := fun t ht => by
    have h1 := hasDerivAt_powSubExpNeg T hB hm 1 (by linarith : 0 < 2 * t)
    have h2 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    have h3 := HasDerivAt.scomp t h1 h2
    have h4 : HasDerivAt ψ' ((-2 : ℝ) * ℓ ((2 : ℝ) • (-powSubExpNeg T hB m 2 (2 * t)))) t :=
      (ℓ.hasFDerivAt.comp_hasDerivAt t h3).const_mul (-2)
    convert h4 using 1
    dsimp [ψ'']
    rw [map_smul, map_neg, hℓ_apply, smul_eq_mul]
    ring
  -- Cauchy–Schwarz: `(ψ' t)² ≤ ψ t * ψ'' t`!
  have hcs : ∀ t : ℝ, 0 < t → (ψ' t) ^ 2 ≤ ψ t * ψ'' t := fun t ht => by
    have h0 : ψ t = ‖powSubExpNeg T hB m 0 t g‖ ^ 2 := hψ_eq t ht
    have h1 : ψ' t = -2 * (⟪powSubExpNeg T hB m 0 t g, powSubExpNeg T hB m 1 t g⟫_ℂ).re := by
      dsimp [ψ']
      rw [← hmul_P 0 1 t ht]
      congr 1
      change (⟪g, powSubExpNeg T hB m 0 t (powSubExpNeg T hB m 1 t g)⟫_ℂ).re = _
      rw [← ContinuousLinearMap.adjoint_inner_left,
        show (powSubExpNeg T hB m 0 t).adjoint = powSubExpNeg T hB m 0 t from hP_sa 0 t ht]
    have h2 : ψ'' t = 4 * ‖powSubExpNeg T hB m 1 t g‖ ^ 2 := by
      dsimp [ψ'']
      rw [← hmul_P 1 1 t ht]
      congr 1
      change (⟪g, powSubExpNeg T hB m 1 t (powSubExpNeg T hB m 1 t g)⟫_ℂ).re = _
      rw [← ContinuousLinearMap.adjoint_inner_left,
        show (powSubExpNeg T hB m 1 t).adjoint = powSubExpNeg T hB m 1 t from hP_sa 1 t ht]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [h0, h1, h2]
    have hre : |(⟪powSubExpNeg T hB m 0 t g, powSubExpNeg T hB m 1 t g⟫_ℂ).re| ≤
        ‖powSubExpNeg T hB m 0 t g‖ * ‖powSubExpNeg T hB m 1 t g‖ :=
      (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) _ _)
    have hsq : ((⟪powSubExpNeg T hB m 0 t g, powSubExpNeg T hB m 1 t g⟫_ℂ).re) ^ 2 ≤
        (‖powSubExpNeg T hB m 0 t g‖ * ‖powSubExpNeg T hB m 1 t g‖) ^ 2 := by
      rw [← sq_abs]
      gcongr
    rw [mul_pow] at hsq
    nlinarith
  -- Apply `convexOn_of_hasDerivWithinAt2_nonneg` to `t ↦ Real.log (ψ t)` on `Set.Ioi 0`!
  have hlog_conv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ => Real.log (ψ t)) := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi 0)
      (f' := fun t => ψ' t / ψ t)
      (f'' := fun t => (ψ'' t * ψ t - (ψ' t) ^ 2) / (ψ t) ^ 2) ?_ ?_ ?_ ?_
    · intro t ht
      exact ((hdψ t ht).log (hψ_pos t ht).ne').continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      exact ((hdψ t ht).log (hψ_pos t ht).ne').hasDerivWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      have hdiv := (hdψ' t ht).div (hdψ t ht) (hψ_pos t ht).ne'
      convert hdiv.hasDerivWithinAt using 1
      ring
    · intro t ht
      rw [interior_Ioi] at ht
      have hnum : 0 ≤ ψ'' t * ψ t - (ψ' t) ^ 2 := by linarith [hcs t ht]
      exact div_nonneg hnum (sq_nonneg _)
  have haff : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ => (-2 * m) * t) := by
    refine ⟨convex_Ioi 0, fun x _ y _ a b _ _ hab => ?_⟩
    simp only [smul_eq_mul]
    linarith
  exact (haff.add hlog_conv).congr hlog_eq.symm

/-- **Large-`t` Ground-State Projection Limit**: if `T` is self-adjoint and `T ≥ E`, then as
`t → ∞`, `e^{t E} e^{-t T} x` converges in norm to the orthogonal projection of `x` onto
`ker(T - E)` for every `x : H`. -/
theorem expNegSemigroup_tendsto_kerProjection (T : SelfAdjointOperator H)
    {E : ℝ} (hE : T.toPMap.IsSemiboundedBelow E) (x : H) :
    let K : Submodule ℂ H := LinearMap.ker ((1 : H →L[ℂ] H) - resolvent T.toPMap ((E - 1 : ℝ) : ℂ)).toLinearMap
    haveI : K.HasOrthogonalProjection := by
      have hcl : IsClosed (K : Set H) :=
        isClosed_eq ((1 : H →L[ℂ] H) - resolvent T.toPMap ((E - 1 : ℝ) : ℂ)).continuous continuous_const
      have : CompleteSpace K := hcl.completeSpace_coe
      exact Submodule.HasOrthogonalProjection.ofCompleteSpace K
    Tendsto (fun t : ℝ => Real.exp (t * E) • expNegSemigroup T (⟨E, hE⟩ : T.toPMap.BddBelow) t x)
      atTop (nhds (K.starProjection x)) := by
  intro K
  let hB : T.toPMap.BddBelow := ⟨E, hE⟩
  set a : ℝ := E - 1
  have ha : a < E := by dsimp [a]; linarith
  have hres : (a : ℂ) ∈ operatorResolventSet T.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint hE ha).1
  set R : H →L[ℂ] H := resolvent T.toPMap (a : ℂ)
  have hRsa : IsSelfAdjoint R := resolvent_real_isSelfAdjoint T.isSelfAdjoint hres
  have hspec : spectrum ℝ R ⊆ Set.Icc 0 1 := by
    have h := spectrum_resolvent_subset_Icc hE ha
    have h1 : E - a = 1 := by dsimp [a]; ring
    simpa [R, h1] using h
  -- Denote `P t := Real.exp (t * E) • expNegSemigroup T hB t`
  set P : ℝ → (H →L[ℂ] H) := fun t => Real.exp (t * E) • expNegSemigroup T hB t
  have hP_norm : ∀ t : ℝ, 0 ≤ t → ‖P t‖ ≤ 1 := fun t ht => by
    dsimp [P]
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (t * E) * ‖expNegSemigroup T hB t‖
        ≤ Real.exp (t * E) * Real.exp (-t * E) :=
          mul_le_mul_of_nonneg_left (norm_expNegSemigroup_le T hB hE ht) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hP_cfc : ∀ t : ℝ, 0 < t →
      P t = cfc (fun r : ℝ => if r ≤ 0 then 0 else Real.exp (-t * (r⁻¹ - 1))) R := fun t ht => by
    dsimp [P]
    rw [expNegSemigroup_eq_at hB hE ha t]
    simp only [expNegSemigroupAt, not_le.mpr ht, ↓reduceIte]
    rw [← cfc_const_mul (Real.exp (t * E)) (expNegFun a t) R (continuous_expNegFun ht).continuousOn]
    refine cfc_congr fun r _ => ?_
    unfold expNegFun
    split_ifs
    · simp
    · rw [← Real.exp_add]; congr 1; dsimp [a]; ring
  -- 1. On `v ∈ K` (`R v = v`, i.e., `T v = E • v`), `P t v = v` for all `t ≥ 0`!
  have hP_ker : ∀ v ∈ K, ∀ t : ℝ, 0 ≤ t → P t v = v := by
    intro v hv t ht
    have hRv : R v = v := by
      have h0 : v - R v = 0 := hv
      exact (sub_eq_zero.mp h0).symm
    -- Show `t ↦ P t v` is continuous on `[0, ∞)` and has derivative `0` on `(0, ∞)`!
    have hcont : ContinuousOn (fun s : ℝ => P s v) (Set.Ici 0) :=
      (Real.continuous_exp.comp (continuous_id.mul continuous_const)).continuousOn.smul
        (expNegSemigroup_continuousOn T hB v)
    have hderiv0 : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun s : ℝ => P s v) 0 s := by
      intro s hs
      have hd1 : HasDerivAt (fun s : ℝ => Real.exp (s * E)) (E * Real.exp (s * E)) s := by
        have hlin : HasDerivAt (fun s : ℝ => s * E) E s := by
          simpa using (hasDerivAt_id s).mul_const E
        convert hlin.exp using 1
        ring
      have hd2 := expNegSemigroup_hasDerivAt_of_pos T hB hs v
      have hd := hd1.smul hd2
      convert hd using 1
      -- Since `P s` commutes with `R`, `R (expNegSemigroup s v) = expNegSemigroup s v`, so `T (...) = E • (...)`!
      have hcomm := expNegSemigroup_comm_resolvent T hB hE ha s
      have hRe : R (expNegSemigroup T hB s v) = expNegSemigroup T hB s v := by
        have h1 := congrArg (fun L : H →L[ℂ] H => L v) hcomm
        change expNegSemigroup T hB s (R v) = R (expNegSemigroup T hB s v) at h1
        rw [hRv] at h1
        exact h1.symm
      have hTe : T.toPMap ⟨expNegSemigroup T hB s v, expNegSemigroup_maps_into_domain T hB hs v⟩ =
          (E : ℂ) • expNegSemigroup T hB s v := by
        have hsub := subScalar_resolvent_apply hres (expNegSemigroup T hB s v)
        have hmk : (⟨R (expNegSemigroup T hB s v),
            resolvent_mem_domain hres (expNegSemigroup T hB s v)⟩ : T.toPMap.domain) =
            ⟨expNegSemigroup T hB s v, expNegSemigroup_maps_into_domain T hB hs v⟩ :=
          Subtype.ext hRe
        rw [hmk, hRe] at hsub
        have h2 := eq_add_of_sub_eq hsub
        rw [h2, Complex.coe_smul, Complex.coe_smul]
        dsimp [a]
        rw [sub_smul, one_smul]
        abel
      rw [hTe, smul_neg, Complex.coe_smul, smul_smul, mul_comm (Real.exp (s * E)) E]
      abel
    rcases ht.eq_or_lt with rfl | ht_pos
    · simp [P]
    · have hconst_Ioi : ∀ s ∈ Set.Ioi (0 : ℝ), P s v = P t v := fun s hs =>
        isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
          (fun u hu => (hderiv0 u hu).differentiableAt.differentiableWithinAt)
          (fun u hu => (hderiv0 u hu).deriv) hs ht_pos
      have hlim1 : Tendsto (fun s : ℝ => P s v) (nhdsWithin 0 (Set.Ioi 0)) (nhds (P 0 v)) :=
        (hcont 0 (Set.mem_Ici.mpr le_rfl)).mono_left
          (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
      have hlim2 : Tendsto (fun s : ℝ => P s v) (nhdsWithin 0 (Set.Ioi 0)) (nhds (P t v)) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with s hs
          exact (hconst_Ioi s hs).symm)
      have heq : P t v = P 0 v := tendsto_nhds_unique hlim2 hlim1
      simpa [P] using heq
  -- 2. On `Ran (1 - R)`: `‖P t ((1 - R) u)‖ ≤ (e t)⁻¹ ‖u‖ → 0`!
  have hP_ran : ∀ u : H, Tendsto (fun t : ℝ => P t (((1 : H →L[ℂ] H) - R) u)) atTop (nhds 0) := by
    intro u
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨(‖u‖ + 1) / (Real.exp 1 * ε) + 1, fun t ht => ?_⟩
    have ht_pos : 0 < t := by linarith [show 0 ≤ (‖u‖ + 1) / (Real.exp 1 * ε) by positivity]
    rw [dist_zero_right, hP_cfc t ht_pos]
    have hprod : cfc (fun r : ℝ => if r ≤ 0 then 0 else Real.exp (-t * (r⁻¹ - 1))) R * (1 - R) =
        cfc (fun r : ℝ => if r ≤ 0 then 0 else Real.exp (-t * (r⁻¹ - 1)) * (1 - r)) R := by
      have h1R : (1 : H →L[ℂ] H) - R = cfc (fun r : ℝ => 1 - r) R := by
        rw [cfc_sub (fun _ => (1 : ℝ)) (fun r => r) R continuousOn_const continuousOn_id,
          cfc_const_one ℝ R, cfc_id' ℝ R]
      have hcontP : ContinuousOn (fun r : ℝ => if r ≤ 0 then 0 else Real.exp (-t * (r⁻¹ - 1))) (spectrum ℝ R) := by
        have h' : ContinuousOn (fun r : ℝ => if r ≤ 0 then 0 else (0 + r⁻¹ - 1) ^ 0 * Real.exp (-t * (0 + r⁻¹ - 1))) (spectrum ℝ R) :=
          (continuous_pow_mul_expNegFun_shift (a := 0) (E := 1) ht_pos 0).continuousOn
        simpa using h'
      rw [h1R, ← cfc_mul _ _ R hcontP (by fun_prop)]
      refine cfc_congr fun r _ => ?_
      split_ifs <;> simp
    change ‖(cfc (fun r : ℝ => if r ≤ 0 then 0 else Real.exp (-t * (r⁻¹ - 1))) R * (1 - R)) u‖ < ε
    rw [hprod]
    have hnorm : ‖cfc (fun r : ℝ => if r ≤ 0 then 0 else Real.exp (-t * (r⁻¹ - 1)) * (1 - r)) R‖ ≤
        (Real.exp 1 * t)⁻¹ := by
      refine norm_cfc_le (by positivity) fun r hr => ?_
      have ⟨hr0, hr1⟩ := hspec hr
      rcases hr0.eq_or_lt with rfl | hr_pos
      · simp; positivity
      · simp only [not_le.mpr hr_pos, ↓reduceIte]
        set s : ℝ := r⁻¹ - 1
        have hs : 0 ≤ s := by
          have : 1 ≤ r⁻¹ := (one_le_inv₀ hr_pos).mpr hr1
          dsimp [s]; linarith
        have h1r : 1 - r ≤ s := by
          have h1 : 1 - r = r * s := by dsimp [s]; field_simp [hr_pos.ne']
          rw [h1]; nlinarith
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith))]
        calc Real.exp (-t * s) * (1 - r)
            ≤ Real.exp (-t * s) * s := mul_le_mul_of_nonneg_left h1r (Real.exp_pos _).le
          _ = s ^ 1 * Real.exp (-t * s) := by ring
          _ ≤ ((1 : ℕ) / (Real.exp 1 * t)) ^ 1 := pow_mul_exp_neg_le_sharp (k := 1) ht_pos hs
          _ = (Real.exp 1 * t)⁻¹ := by simp
    calc ‖cfc (fun r : ℝ => if r ≤ 0 then 0 else Real.exp (-t * (r⁻¹ - 1)) * (1 - r)) R u‖
        ≤ (Real.exp 1 * t)⁻¹ * ‖u‖ :=
          (ContinuousLinearMap.le_opNorm _ u).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg u))
      _ < (Real.exp 1 * t)⁻¹ * (‖u‖ + 1) := by
          have : 0 < (Real.exp 1 * t)⁻¹ := by positivity
          linarith
      _ < ε := by
          rw [inv_mul_eq_div, div_lt_iff₀ (by positivity)]
          have h1 : (‖u‖ + 1) / (Real.exp 1 * ε) < t := by linarith
          have h2 := (div_lt_iff₀ (by positivity)).mp h1
          linarith
  -- 3. Combine: `x = v + y` with `v = K.starProjection x ∈ K` and `y = x - v ∈ Kᗮ = cl(Ran (1 - R))`!
  have hK_ortho : Kᗮ = (LinearMap.range ((1 : H →L[ℂ] H) - R).toLinearMap).topologicalClosure := by
    have h1R_sa : IsSelfAdjoint ((1 : H →L[ℂ] H) - R) := (IsSelfAdjoint.one (H →L[ℂ] H)).sub hRsa
    set cl : Submodule ℂ H := (LinearMap.range ((1 : H →L[ℂ] H) - R).toLinearMap).topologicalClosure
    have : CompleteSpace cl :=
      (LinearMap.range ((1 : H →L[ℂ] H) - R).toLinearMap).isClosed_topologicalClosure.completeSpace_coe
    have : cl.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace cl
    have h1 : clᗮ = K := by
      apply le_antisymm
      · intro z hz
        have hz' : z ∈ (LinearMap.range ((1 : H →L[ℂ] H) - R).toLinearMap)ᗮ :=
          Submodule.orthogonal_le (Submodule.le_topologicalClosure _) hz
        rwa [ContinuousLinearMap.orthogonal_range,
          show ((1 : H →L[ℂ] H) - R).adjoint = (1 : H →L[ℂ] H) - R from h1R_sa] at hz'
      · intro z hz
        rw [Submodule.mem_orthogonal']
        intro w hw
        have hclosed : IsClosed {u : H | ⟪z, u⟫_ℂ = 0} :=
          isClosed_eq (continuous_const.inner continuous_id) continuous_const
        have hsub : (LinearMap.range ((1 : H →L[ℂ] H) - R).toLinearMap : Set H) ⊆ {u : H | ⟪z, u⟫_ℂ = 0} := by
          rintro _ ⟨u, rfl⟩
          change ⟪z, ((1 : H →L[ℂ] H) - R) u⟫_ℂ = 0
          rw [← ContinuousLinearMap.adjoint_inner_left,
            show ((1 : H →L[ℂ] H) - R).adjoint = (1 : H →L[ℂ] H) - R from h1R_sa]
          have hz0 : ((1 : H →L[ℂ] H) - R) z = 0 := hz
          rw [hz0, inner_zero_left]
        exact closure_minimal hsub hclosed hw
    rw [← h1, Submodule.orthogonal_orthogonal]
  set v : H := K.starProjection x
  set y : H := x - v
  have hv_mem : v ∈ K := Submodule.starProjection_apply_mem K x
  have hy_mem : y ∈ (LinearMap.range ((1 : H →L[ℂ] H) - R).toLinearMap).topologicalClosure :=
    hK_ortho ▸ Submodule.sub_starProjection_mem_orthogonal x
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨w, ⟨u, rfl⟩, hw⟩ := Metric.mem_closure_iff.mp hy_mem (ε / 2) (by positivity)
  rw [dist_eq_norm] at hw
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp (hP_ran u) (ε / 2) (by positivity)
  refine ⟨max 0 T₀, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := le_trans (le_max_left _ _) ht
  have htT : T₀ ≤ t := le_trans (le_max_right _ _) ht
  rw [dist_eq_norm]
  have hdiff : P t x - v = P t (y - ((1 : H →L[ℂ] H) - R) u) + P t (((1 : H →L[ℂ] H) - R) u) := by
    have hx : x = v + y := (add_sub_cancel v x).symm
    have hPv : P t v = v := hP_ker v hv_mem t ht0
    rw [hx, map_add, hPv, add_sub_cancel_left, ← map_add, sub_add_cancel]
  change ‖P t x - v‖ < ε
  rw [hdiff]
  have h1 : ‖P t (y - ((1 : H →L[ℂ] H) - R) u)‖ < ε / 2 := by
    calc ‖P t (y - ((1 : H →L[ℂ] H) - R) u)‖
        ≤ ‖P t‖ * ‖y - ((1 : H →L[ℂ] H) - R) u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖y - ((1 : H →L[ℂ] H) - R) u‖ := mul_le_mul_of_nonneg_right (hP_norm t ht0) (norm_nonneg _)
      _ = ‖y - ((1 : H →L[ℂ] H) - R) u‖ := one_mul _
      _ < ε / 2 := hw
  have h2 : ‖P t (((1 : H →L[ℂ] H) - R) u)‖ < ε / 2 := by
    simpa [dist_zero_right] using hT₀ t htT
  calc ‖P t (y - ((1 : H →L[ℂ] H) - R) u) + P t (((1 : H →L[ℂ] H) - R) u)‖
      ≤ ‖P t (y - ((1 : H →L[ℂ] H) - R) u)‖ + ‖P t (((1 : H →L[ℂ] H) - R) u)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

end PauliFierzUV.Foundations.Operators
