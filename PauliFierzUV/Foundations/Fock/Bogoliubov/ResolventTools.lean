import PauliFierzUV.Foundations.Fock.Bogoliubov.QuadraticTools
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Resolvent Integral Identities and Yosida Approximants for Infinite-Dimensional Bogoliubov Theory

This module provides general 1-particle self-adjoint operator calculus and Fock-space Yosida
approximation tools for unbounded nonnegative self-adjoint dispersion operators `A ≥ 0` (without
assuming a spectral mass gap):

- Operator square `sqOp A` with `sqrtOp (sqOp A) = A`.
- General Bochner `intervalIntegral` commutation with the real continuous functional calculus
  (`intervalIntegral_cfc`) on `C([0, 1], ℝ)`.
- Exact representation of `shiftedResolvent T (t ^ 2)` and `(sqrtOp T + 1)⁻¹` via `cfc` of
  `(T + 1)⁻¹`.
- Three elementary resolvent integral identities (proved via uniform `1/N + δ` bounds on `[0, 1]`):
  1. `∫_δ^N (y - t² R_T(t) y) dt → (π/2) A y` for `y = (T + 1)⁻¹ u`;
  2. `∫_0^∞ Re ⟪A^{1/2} u, R_T(t) (A^{1/2} u)⟫ dt = (π/2) ‖u‖²` for `u ∈ D(A^{1/2})`;
  3. `∫_0^∞ t² ‖R_T(t) (A^{1/2} u)‖² dt = (π/4) ‖u‖²` for `u ∈ D(A^{1/2})`.
- Yosida approximants `yosidaOp A hA0 ε := A (1 + ε A)⁻¹` and the general Yosida form-domain
  criterion `mem_dGamma_form_and_eval_eq_of_yosida_tendsto` for `dΓ(A)` (valid for massless `A`).
-/

namespace PauliFierzUV.Foundations.Fock

open scoped InnerProductSpace ContinuousLinearMap NNReal
open MeasureTheory Filter Topology Set UniformSpace
open PauliFierzUV.Foundations.Operators

universe u

variable {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]

/-! ### Section 0: Small Shared Helpers -/

private lemma inner_selfAdjoint_left {A : ℌ →L[ℂ] ℌ} (hA : IsSelfAdjoint A) (x y : ℌ) :
    ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA x y

private lemma cfcSqrt_eq_cfc {A : ℌ →L[ℂ] ℌ} (_hAnn : 0 ≤ A) (hAsa : IsSelfAdjoint A)
    (hspec : ∀ r ∈ spectrum ℝ A, 0 ≤ r) : CFC.sqrt A = cfc Real.sqrt A := by
  have hcont : ContinuousOn Real.sqrt (spectrum ℝ A) := Real.continuous_sqrt.continuousOn
  have hnn : 0 ≤ cfc Real.sqrt A := cfc_nonneg fun r _ => Real.sqrt_nonneg r
  apply CFC.sqrt_unique (hb := hnn)
  rw [← cfc_mul Real.sqrt Real.sqrt A hcont hcont]
  calc cfc (fun r => Real.sqrt r * Real.sqrt r) A
      = cfc id A := cfc_congr fun r hr => Real.mul_self_sqrt (hspec r hr)
    _ = A := cfc_id ℝ A

private lemma dense_range_of_selfAdjoint_injective {P : ℌ →L[ℂ] ℌ}
    (hP_sa : IsSelfAdjoint P) (hP_inj : ∀ z : ℌ, P z = 0 → z = 0) :
    Dense (LinearMap.range P.toLinearMap : Set ℌ) := by
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe]
  suffices htop : (LinearMap.range P.toLinearMap).topologicalClosure = ⊤ by
    rw [htop]; rfl
  rw [← Submodule.orthogonal_eq_bot_iff]
  ext z
  simp only [Submodule.mem_orthogonal, Submodule.mem_bot]
  constructor
  · intro hz
    have hPz0 : P z = 0 := by
      apply ext_inner_left ℂ; intro w
      have h1 := hz (P w) (Submodule.le_topologicalClosure _ ⟨w, rfl⟩)
      rw [inner_selfAdjoint_left hP_sa w z] at h1
      rw [inner_zero_right]
      exact h1
    exact hP_inj z hPz0
  · rintro rfl u _; exact inner_zero_right _

private lemma dense_range_resolvent_mul_one_sub {T : SelfAdjointOperator ℌ}
    (hT0 : T.toPMap.IsSemiboundedBelow 0) (hker : T.kerSub = ⊥) :
    let R₁ := resolvent T.toPMap ((-1 : ℝ) : ℂ)
    Dense (LinearMap.range (R₁ * (1 - R₁)).toLinearMap : Set ℌ) := by
  intro R₁
  have hres1 : ((-1 : ℝ) : ℂ) ∈ operatorResolventSet T.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint hT0 (by norm_num)).1
  have hR1_sa : IsSelfAdjoint R₁ := resolvent_real_isSelfAdjoint T.isSelfAdjoint hres1
  have hP_sa : IsSelfAdjoint (R₁ * (1 - R₁)) := by
    rw [IsSelfAdjoint, star_mul, star_sub, star_one, hR1_sa.star_eq]
    rw [mul_sub, sub_mul, mul_one, one_mul]
  refine dense_range_of_selfAdjoint_injective hP_sa fun z hz => ?_
  have h1 : R₁ ((1 - R₁) z) = 0 := hz
  have h2 : (1 - R₁) z = 0 := resolvent_real_injective hres1 (h1.trans (map_zero _).symm)
  have hR1z : R₁ z = z := (sub_eq_zero.mp h2).symm
  have hz_dom : z ∈ T.toPMap.domain := hR1z ▸ resolvent_mem_domain hres1 z
  have hTz : T.toPMap ⟨z, hz_dom⟩ = 0 := by
    have hsub := subScalar_resolvent_apply hres1 z
    have hsub_arg : (⟨resolvent T.toPMap ((-1 : ℝ) : ℂ) z, resolvent_mem_domain hres1 z⟩ : T.toPMap.domain) =
        ⟨z, hz_dom⟩ := Subtype.ext hR1z
    rw [hsub_arg] at hsub
    have hR1z' : resolvent T.toPMap ((-1 : ℝ) : ℂ) z = z := hR1z
    rw [hR1z'] at hsub
    have h3 : T.toPMap ⟨z, hz_dom⟩ + z = z := by
      simpa [sub_neg_eq_add] using hsub
    exact add_right_cancel (h3.trans (zero_add z).symm)
  have hz_ker : z ∈ T.kerSub := ⟨hz_dom, hTz⟩
  rw [hker] at hz_ker
  exact hz_ker

/-! ### Section 1: Operator Square `sqOp` and Form Uniqueness -/

/-- Equality of closed semibounded forms implies equality of their associated self-adjoint
operators. -/
lemma toSelfAdjointOperator_eq_of_form_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {q₁ q₂ : SemiboundedForm H} (hq₁ : q₁.IsClosed) (hq₂ : q₂.IsClosed)
    (hD₁ : Dense (q₁.domain : Set H)) (hD₂ : Dense (q₂.domain : Set H))
    (hdom : q₁.domain = q₂.domain)
    (heval : ∀ x : q₁.domain, q₁.eval x = q₂.eval ⟨x.1, hdom ▸ x.2⟩) :
    q₁.toSelfAdjointOperator hq₁ hD₁ = q₂.toSelfAdjointOperator hq₂ hD₂ := by
  set S := q₂.toSelfAdjointOperator hq₂ hD₂
  have hcore2 : q₂.HasFormCore S.toPMap.domain :=
    q₂.hasFormCore_associatedDomain hq₂ hD₂
  have hle1 : S.toPMap.domain ≤ q₁.domain := hdom ▸ hcore2.le_domain
  have hsesq : ∀ x y : q₁.domain,
      q₁.toSesq x y = q₂.toSesq ⟨x.1, hdom ▸ x.2⟩ ⟨y.1, hdom ▸ y.2⟩ := by
    intro x y
    have h4 : (4 : ℂ) * q₁.toSesq x y = (4 : ℂ) * q₂.toSesq ⟨x.1, hdom ▸ x.2⟩ ⟨y.1, hdom ▸ y.2⟩ := by
      rw [q₁.polarization x y, q₂.polarization ⟨x.1, hdom ▸ x.2⟩ ⟨y.1, hdom ▸ y.2⟩]
      have ha := heval (x + y)
      have hb := heval (x - y)
      have hc := heval (x + Complex.I • y)
      have hd := heval (x - Complex.I • y)
      rw [ha, hb, hc, hd]
      rfl
    exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h4
  refine (SemiboundedForm.eq_toSelfAdjointOperator_of_inner_eq hq₁ hD₁ hle1 fun x y => ?_).symm
  rw [hsesq y ⟨x.1, hle1 x.2⟩]
  exact (SemiboundedForm.associatedPMap_inner q₂ hD₂ x ⟨y.1, hdom ▸ y.2⟩).symm

/-- The self-adjoint operator square `A²` of a self-adjoint operator `A`,
defined via the closed form `q[x] = ‖A x‖²` on `D(A)`. -/
noncomputable def sqOp (A : SelfAdjointOperator ℌ) : SelfAdjointOperator ℌ :=
  (SemiboundedForm.ofLinearPMap A.toPMap).toSelfAdjointOperator
    (SemiboundedForm.ofLinearPMap_isClosed A.isClosed) A.isSelfAdjoint.dense_domain

lemma sqOp_isSemiboundedBelow_zero (A : SelfAdjointOperator ℌ) :
    (sqOp A).toPMap.IsSemiboundedBelow 0 :=
  (SemiboundedForm.ofLinearPMap A.toPMap).associatedPMap_isSemiboundedBelow A.isSelfAdjoint.dense_domain
    (fun x => by
      rw [zero_mul]
      change 0 ≤ (⟪A.toPMap x, A.toPMap x⟫_ℂ).re
      rw [inner_self_re_eq_norm_sq]
      exact sq_nonneg _)

lemma sqOp_form_eq (A : SelfAdjointOperator ℌ) :
    (sqOp A).form (⟨0, sqOp_isSemiboundedBelow_zero A⟩ : (sqOp A).toPMap.BddBelow) =
      SemiboundedForm.ofLinearPMap A.toPMap := by
  set q := SemiboundedForm.ofLinearPMap A.toPMap
  have hq : q.IsClosed := SemiboundedForm.ofLinearPMap_isClosed A.isClosed
  have hD : Dense (q.domain : Set ℌ) := A.isSelfAdjoint.dense_domain
  have hB : (sqOp A).toPMap.BddBelow := ⟨0, sqOp_isSemiboundedBelow_zero A⟩
  refine SemiboundedForm.eq_of_hasFormCore_eq
    ((sqOp A).form_isClosed hB) hq
    ((sqOp A).form_hasFormCore_domain hB)
    (SemiboundedForm.hasFormCore_associatedDomain hq hD) fun x => ?_
  have hev := (sqOp A).form_eval_domain hB x
  rw [hev]
  have h1 := SemiboundedForm.associatedPMap_inner q hD x ⟨x.1, x.2.1⟩
  change (⟪(x : ℌ), q.associatedPMap hD x⟫_ℂ).re = q.eval ⟨x.1, x.2.1⟩
  rw [h1]; rfl

lemma sqOp_form_domain (A : SelfAdjointOperator ℌ) :
    ((sqOp A).form ⟨0, sqOp_isSemiboundedBelow_zero A⟩).domain = A.toPMap.domain :=
  congrArg SemiboundedForm.domain (sqOp_form_eq A)

lemma sqOp_form_eval (A : SelfAdjointOperator ℌ) (x : A.toPMap.domain) :
    ((sqOp A).form ⟨0, sqOp_isSemiboundedBelow_zero A⟩).eval
        ⟨x.1, (sqOp_form_domain A).symm ▸ x.2⟩ = ‖A.toPMap x‖ ^ 2 := by
  have hev : ∀ (q : SemiboundedForm ℌ) (h : q = SemiboundedForm.ofLinearPMap A.toPMap),
      q.eval ⟨x.1, (congrArg SemiboundedForm.domain h).symm ▸ x.2⟩ = ‖A.toPMap x‖ ^ 2 := by
    rintro _ rfl
    change (⟪A.toPMap x, A.toPMap x⟫_ℂ).re = ‖A.toPMap x‖ ^ 2
    exact inner_self_re_eq_norm_sq _
  exact hev _ (sqOp_form_eq A)

/-- For any nonnegative self-adjoint `A ≥ 0`, `sqrtOp (sqOp A) = A`. -/
theorem sqrtOp_sqOp_eq (A : SelfAdjointOperator ℌ) (hA0 : A.toPMap.IsSemiboundedBelow 0) :
    sqrtOp (sqOp A) (sqOp_isSemiboundedBelow_zero A) = A := by
  set S := sqrtOp (sqOp A) (sqOp_isSemiboundedBelow_zero A)
  have hS0 : S.toPMap.IsSemiboundedBelow 0 := sqrtOp_isSemiboundedBelow_zero _ _
  have hdom : S.toPMap.domain = A.toPMap.domain :=
    (sqrtOp_domain_eq_form_domain (sqOp A) (sqOp_isSemiboundedBelow_zero A)).trans (sqOp_form_domain A)
  have hnorm : ∀ x : A.toPMap.domain, ‖S.toPMap ⟨x.1, hdom.symm ▸ x.2⟩‖ = ‖A.toPMap x‖ := fun x => by
    have h1 := norm_sqrtOp_sq_eq_form_eval (sqOp A) (sqOp_isSemiboundedBelow_zero A) ⟨x.1, hdom.symm ▸ x.2⟩
    have h2 := sqOp_form_eval A x
    have hsq : ‖S.toPMap ⟨x.1, hdom.symm ▸ x.2⟩‖ ^ 2 = ‖A.toPMap x‖ ^ 2 := by rw [h1]; exact h2
    nlinarith [norm_nonneg (S.toPMap ⟨x.1, hdom.symm ▸ x.2⟩), norm_nonneg (A.toPMap x)]
  have hle1 := unbounded_lownerHeinz_of_operator_bound hS0 hA0 (le_of_eq hdom.symm) zero_lt_one
    (fun x => by rw [one_mul]; exact (hnorm x).le)
  have hle2 := unbounded_lownerHeinz_of_operator_bound hA0 hS0 (le_of_eq hdom) zero_lt_one
    (fun x => by
      rw [one_mul]
      have hx : ‖S.toPMap x‖ = ‖A.toPMap ⟨x.1, hdom ▸ x.2⟩‖ := hnorm ⟨x.1, hdom ▸ x.2⟩
      exact hx.symm.le)
  have hqdom : (S.form ⟨0, hS0⟩).domain = (A.form ⟨0, hA0⟩).domain :=
    le_antisymm hle2.1 hle1.1
  have hqeval : ∀ x : (S.form ⟨0, hS0⟩).domain,
      (S.form ⟨0, hS0⟩).eval x = (A.form ⟨0, hA0⟩).eval ⟨x.1, hqdom ▸ x.2⟩ := fun x => by
    have ha := hle1.2 ⟨x.1, hqdom ▸ x.2⟩
    have hb := hle2.2 x
    rw [one_mul] at ha hb
    exact le_antisymm ha hb
  rw [← S.form_toSelfAdjointOperator ⟨0, hS0⟩, ← A.form_toSelfAdjointOperator ⟨0, hA0⟩]
  exact toSelfAdjointOperator_eq_of_form_eq _ _ _ _ hqdom hqeval

lemma sqOp_kerSub_eq (A : SelfAdjointOperator ℌ) (hA0 : A.toPMap.IsSemiboundedBelow 0) :
    (sqOp A).kerSub = A.kerSub := by
  rw [← kerSub_sqrtOp (sqOp A) (sqOp_isSemiboundedBelow_zero A), sqrtOp_sqOp_eq A hA0]

lemma commutesPMap_sqOp (J : Conjugation ℌ) {A : SelfAdjointOperator ℌ}
    (hJA : J.CommutesPMap A.toPMap) : J.CommutesPMap (sqOp A).toPMap := by
  set q := SemiboundedForm.ofLinearPMap A.toPMap
  have hD : Dense (q.domain : Set ℌ) := A.isSelfAdjoint.dense_domain
  have hJ_sesq : ∀ (x y : q.domain),
      q.toSesq ⟨J.toEquiv x.1, hJA.domain_mem x.2⟩ ⟨J.toEquiv y.1, hJA.domain_mem y.2⟩ =
        starRingEnd ℂ (q.toSesq x y) := fun x y => by
    change ⟪A.toPMap ⟨J.toEquiv x.1, hJA.domain_mem x.2⟩,
      A.toPMap ⟨J.toEquiv y.1, hJA.domain_mem y.2⟩⟫_ℂ = starRingEnd ℂ ⟪A.toPMap x, A.toPMap y⟫_ℂ
    rw [← hJA.map_apply x, ← hJA.map_apply y, J.inner_map_map, inner_conj_symm]
  have hmaps : ∀ {x : ℌ}, x ∈ (sqOp A).toPMap.domain → J.toEquiv x ∈ (sqOp A).toPMap.domain := by
    intro x hx
    change x ∈ q.associatedDomain at hx
    change J.toEquiv x ∈ q.associatedDomain
    refine ⟨hJA.domain_mem hx.1, ?_⟩
    obtain ⟨w, hw⟩ := hx.2
    refine ⟨J.toEquiv w, fun y => ?_⟩
    have h1 := hJ_sesq ⟨J.toEquiv y.1, hJA.domain_mem y.2⟩ ⟨x, hx.1⟩
    have hJJ : (⟨J.toEquiv (J.toEquiv y.1), hJA.domain_mem (hJA.domain_mem y.2)⟩ : q.domain) = y :=
      Subtype.ext (J.apply_apply y.1)
    rw [hJJ] at h1
    rw [h1, hw ⟨J.toEquiv y.1, hJA.domain_mem y.2⟩, ← inner_conj_symm, ← J.inner_map_map,
      J.apply_apply, starRingEnd_self_apply]
  refine ⟨fun {x} hx => hmaps hx, fun x => ?_⟩
  apply ext_inner_left ℂ
  intro y
  have hcl : ∀ u : q.domain,
      ⟪(u : ℌ), (sqOp A).toPMap ⟨J.toEquiv x.1, hmaps x.2⟩⟫_ℂ =
        ⟪(u : ℌ), J.toEquiv ((sqOp A).toPMap x)⟫_ℂ := fun u => by
    have h1 := SemiboundedForm.associatedPMap_inner q hD ⟨J.toEquiv x.1, hmaps x.2⟩ u
    have h2 := SemiboundedForm.associatedPMap_inner q hD x ⟨J.toEquiv u.1, hJA.domain_mem u.2⟩
    change ⟪(u : ℌ), q.associatedPMap hD ⟨J.toEquiv x.1, hmaps x.2⟩⟫_ℂ =
      ⟪(u : ℌ), J.toEquiv (q.associatedPMap hD x)⟫_ℂ
    rw [h1]
    have h3 := hJ_sesq ⟨J.toEquiv u.1, hJA.domain_mem u.2⟩ ⟨x.1, x.2.1⟩
    have hJJ : (⟨J.toEquiv (J.toEquiv u.1), hJA.domain_mem (hJA.domain_mem u.2)⟩ : q.domain) = u :=
      Subtype.ext (J.apply_apply u.1)
    rw [hJJ] at h3
    rw [h3, ← h2, ← inner_conj_symm, ← J.inner_map_map, J.apply_apply, starRingEnd_self_apply]
  have hcont : Continuous (fun z : ℌ =>
      ⟪z, (sqOp A).toPMap ⟨J.toEquiv x.1, hmaps x.2⟩⟫_ℂ - ⟪z, J.toEquiv ((sqOp A).toPMap x)⟫_ℂ) :=
    (continuous_id.inner continuous_const).sub (continuous_id.inner continuous_const)
  have hzero : ⟪y, (sqOp A).toPMap ⟨J.toEquiv x.1, hmaps x.2⟩⟫_ℂ - ⟪y, J.toEquiv ((sqOp A).toPMap x)⟫_ℂ = 0 := by
    have hmem : y ∈ closure (q.domain : Set ℌ) := by rw [hD.closure_eq]; trivial
    rw [mem_closure_iff_seq_limit] at hmem
    obtain ⟨u, hu_mem, hu_lim⟩ := hmem
    have htend : Tendsto (fun n => ⟪u n, (sqOp A).toPMap ⟨J.toEquiv x.1, hmaps x.2⟩⟫_ℂ -
        ⟪u n, J.toEquiv ((sqOp A).toPMap x)⟫_ℂ) atTop
        (𝓝 (⟪y, (sqOp A).toPMap ⟨J.toEquiv x.1, hmaps x.2⟩⟫_ℂ - ⟪y, J.toEquiv ((sqOp A).toPMap x)⟫_ℂ)) :=
      (hcont.continuousAt.tendsto).comp hu_lim
    have hev : ∀ n, ⟪u n, (sqOp A).toPMap ⟨J.toEquiv x.1, hmaps x.2⟩⟫_ℂ -
        ⟪u n, J.toEquiv ((sqOp A).toPMap x)⟫_ℂ = 0 := fun n => sub_eq_zero.mpr (hcl ⟨u n, hu_mem n⟩)
    exact tendsto_nhds_unique htend (by simpa only [hev] using (tendsto_const_nhds (x := (0 : ℂ))))
  exact (sub_eq_zero.mp hzero).symm

/-! ### Section 2: `intervalIntegral` Commutation with `cfc` -/

/-- Bounded `ℝ`-linear lifting of `C([0, 1], ℝ)` into `ℌ →L[ℂ] ℌ` via `cfcHom` for a self-adjoint
operator `S` with `spectrum ℝ S ⊆ [0, 1]`. -/
noncomputable def cfcIccCLM {S : ℌ →L[ℂ] ℌ} (hS : IsSelfAdjoint S)
    (hspec : spectrum ℝ S ⊆ Set.Icc 0 1) :
    C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] (ℌ →L[ℂ] ℌ) :=
  LinearMap.mkContinuous
    { toFun := fun g =>
        cfcHom (R := ℝ) hS (g.comp ⟨Set.inclusion hspec, continuous_inclusion hspec⟩)
      map_add' := fun g₁ g₂ => by
        change cfcHom (R := ℝ) hS ((g₁ + g₂).comp _) = _
        have hcomp : (g₁ + g₂).comp ⟨Set.inclusion hspec, continuous_inclusion hspec⟩ =
            g₁.comp ⟨Set.inclusion hspec, continuous_inclusion hspec⟩ +
            g₂.comp ⟨Set.inclusion hspec, continuous_inclusion hspec⟩ := by ext x; rfl
        rw [hcomp, map_add]
      map_smul' := fun c g => by
        change cfcHom (R := ℝ) hS ((c • g).comp _) = _
        have hcomp : (c • g).comp ⟨Set.inclusion hspec, continuous_inclusion hspec⟩ =
            c • (g.comp ⟨Set.inclusion hspec, continuous_inclusion hspec⟩) := by ext x; rfl
        rw [hcomp, map_smul]; rfl }
    1
    (fun g => by
      change ‖cfcHom (R := ℝ) hS (g.comp ⟨Set.inclusion hspec, continuous_inclusion hspec⟩)‖ ≤ 1 * ‖g‖
      rw [one_mul, norm_cfcHom (𝕜 := ℝ) (ha := hS)]
      rw [ContinuousMap.norm_le _ (norm_nonneg g)]
      intro x
      exact ContinuousMap.norm_coe_le_norm g ⟨x.1, hspec x.2⟩)

lemma cfcIccCLM_apply {S : ℌ →L[ℂ] ℌ} (hS : IsSelfAdjoint S)
    (hspec : spectrum ℝ S ⊆ Set.Icc 0 1) (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1)) :
    cfcIccCLM hS hspec ⟨fun s => f s.1, hf.comp_continuous continuous_subtype_val (fun s => s.2)⟩ =
      cfc f S := by
  change cfcHom (R := ℝ) hS _ = cfc f S
  rw [cfc_apply f S hS (hf.mono hspec)]
  rfl

private def clampFamily {a b : ℝ} (hab : a ≤ b) (F : ℝ → ℝ → ℝ)
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Set.Icc a b ×ˢ Set.Icc 0 1)) :
    ℝ → C(Set.Icc (0 : ℝ) 1, ℝ) := fun t =>
  ⟨fun s : Set.Icc (0 : ℝ) 1 => F (max a (min b t)) s.1,
    hF.comp_continuous (continuous_const.prodMk continuous_subtype_val)
      (fun s => ⟨⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩, s.2⟩)⟩

private lemma continuous_clampFamily {a b : ℝ} (hab : a ≤ b) (F : ℝ → ℝ → ℝ)
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Set.Icc a b ×ˢ Set.Icc 0 1)) :
    Continuous (clampFamily hab F hF) := by
  refine ContinuousMap.continuous_of_continuous_uncurry (clampFamily hab F hF) ?_
  have hcomp : Continuous (fun p : ℝ × Set.Icc (0 : ℝ) 1 => (max a (min b p.1), p.2.1)) :=
    (continuous_const.max (continuous_const.min continuous_fst)).prodMk
      (continuous_subtype_val.comp continuous_snd)
  exact hF.comp_continuous hcomp (fun p => ⟨⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩, p.2.2⟩)

private lemma continuousOn_intervalIntegral_Icc {a b : ℝ} (hab : a ≤ b) (F : ℝ → ℝ → ℝ)
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Set.Icc a b ×ˢ Set.Icc 0 1)) :
    ContinuousOn (fun s => ∫ t in a..b, F t s) (Set.Icc 0 1) := by
  have hG_int : IntervalIntegrable (clampFamily hab F hF) volume a b :=
    (continuous_clampFamily hab F hF).intervalIntegrable a b
  set IG : C(Set.Icc (0 : ℝ) 1, ℝ) := ∫ t in a..b, clampFamily hab F hF t
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (Set.Icc (0 : ℝ) 1).domRestrict (fun s => ∫ t in a..b, F t s) = fun s => IG s := by
    ext s
    let ev : C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] ℝ :=
      LinearMap.mkContinuous { toFun := fun g => g s, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        1 (fun g => by rw [one_mul]; exact ContinuousMap.norm_coe_le_norm g s)
    have h1 : ev IG = ∫ t in a..b, ev (clampFamily hab F hF t) := (ev.intervalIntegral_comp_comm hG_int).symm
    change (∫ t in a..b, F t s.1) = ev IG
    rw [h1]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hab] at ht
    have hcl : max a (min b t) = t := by rw [min_eq_right ht.2, max_eq_right ht.1]
    exact (congrArg (fun r => F r s.1) hcl).symm
  rw [heq]
  exact IG.continuous

private lemma continuousOn_cfc_of_continuousOn {S : ℌ →L[ℂ] ℌ} (hS : IsSelfAdjoint S)
    (hspec : spectrum ℝ S ⊆ Set.Icc 0 1) {a b : ℝ} (hab : a ≤ b) (F : ℝ → ℝ → ℝ)
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Set.Icc a b ×ˢ Set.Icc 0 1)) :
    ContinuousOn (fun t => cfc (F t) S) (Set.Icc a b) := by
  have h1 : ContinuousOn (fun t => cfcIccCLM hS hspec (clampFamily hab F hF t)) (Set.Icc a b) :=
    (cfcIccCLM hS hspec).continuous.comp_continuousOn (continuous_clampFamily hab F hF).continuousOn
  refine h1.congr fun t ht => ?_
  have hFt : ContinuousOn (F t) (Set.Icc 0 1) :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun s hs => ⟨ht, hs⟩)
  rw [← cfcIccCLM_apply hS hspec (F t) hFt]
  congr 1; ext s
  have hcl : max a (min b t) = t := by rw [min_eq_right ht.2, max_eq_right ht.1]
  exact congrArg (fun r => F r s.1) hcl.symm

/-- Commutation of Bochner `intervalIntegral` with real `cfc` on `spectrum ℝ S ⊆ [0, 1]`. -/
theorem intervalIntegral_cfc {S : ℌ →L[ℂ] ℌ} (hS : IsSelfAdjoint S)
    (hspec : spectrum ℝ S ⊆ Set.Icc 0 1) {a b : ℝ} (hab : a ≤ b)
    (F : ℝ → ℝ → ℝ)
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Set.Icc a b ×ˢ Set.Icc 0 1)) :
    (∫ t in a..b, cfc (F t) S) = cfc (fun s => ∫ t in a..b, F t s) S := by
  set G := clampFamily hab F hF
  have hG_int : IntervalIntegrable G volume a b := (continuous_clampFamily hab F hF).intervalIntegrable a b
  have hclamp : ∀ t ∈ Set.Icc a b, max a (min b t) = t := fun t ht => by
    rw [min_eq_right ht.2, max_eq_right ht.1]
  have hcongr_lhs : (∫ t in a..b, cfc (F t) S) = ∫ t in a..b, cfcIccCLM hS hspec (G t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hab] at ht
    have hFt_cont : ContinuousOn (F t) (Set.Icc 0 1) :=
      hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun s hs => ⟨ht, hs⟩)
    rw [← cfcIccCLM_apply hS hspec (F t) hFt_cont]
    congr 1; ext s; exact congrArg (fun r => F r s.1) (hclamp t ht).symm
  rw [hcongr_lhs, (cfcIccCLM hS hspec).intervalIntegral_comp_comm hG_int]
  set I_G : C(Set.Icc (0 : ℝ) 1, ℝ) := ∫ t in a..b, G t
  have hIG_apply : ∀ s : Set.Icc (0 : ℝ) 1, I_G s = ∫ t in a..b, F t s.1 := fun s => by
    let ev : C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] ℝ :=
      LinearMap.mkContinuous { toFun := fun g => g s, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        1 (fun g => by rw [one_mul]; exact ContinuousMap.norm_coe_le_norm g s)
    have h1 : ev I_G = ∫ t in a..b, ev (G t) := (ev.intervalIntegral_comp_comm hG_int).symm
    change ev I_G = _
    rw [h1]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hab] at ht
    exact congrArg (fun r => F r s.1) (hclamp t ht)
  rw [← cfcIccCLM_apply hS hspec (fun s => ∫ t in a..b, F t s) (continuousOn_intervalIntegral_Icc hab F hF)]
  congr 1; ext s; exact hIG_apply s

private lemma intervalIntegral_inner_re_cfc {S : ℌ →L[ℂ] ℌ} (hS : IsSelfAdjoint S)
    (hspec : spectrum ℝ S ⊆ Set.Icc 0 1) {a b : ℝ} (hab : a ≤ b)
    (F : ℝ → ℝ → ℝ)
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Set.Icc a b ×ˢ Set.Icc 0 1)) (u : ℌ) :
    (∫ t in a..b, (⟪u, cfc (F t) S u⟫_ℂ).re) = (⟪u, cfc (fun s => ∫ t in a..b, F t s) S u⟫_ℂ).re := by
  let L : (ℌ →L[ℂ] ℌ) →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun M => (⟪u, M u⟫_ℂ).re
        map_add' := fun M₁ M₂ => by simp [inner_add_right]
        map_smul' := fun c M => by
          change (⟪u, (c : ℂ) • M u⟫_ℂ).re = c * (⟪u, M u⟫_ℂ).re
          rw [inner_smul_right, Complex.re_ofReal_mul] }
      (‖u‖ ^ 2)
      (fun M => by
        rw [Real.norm_eq_abs]
        calc |(⟪u, M u⟫_ℂ).re| ≤ ‖⟪u, M u⟫_ℂ‖ := Complex.abs_re_le_norm _
          _ ≤ ‖u‖ * ‖M u‖ := norm_inner_le_norm _ _
          _ ≤ ‖u‖ * (‖M‖ * ‖u‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm M u) (norm_nonneg u)
          _ = ‖u‖ ^ 2 * ‖M‖ := by ring)
  have hint_op : IntervalIntegrable (fun t => cfc (F t) S) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (continuousOn_cfc_of_continuousOn hS hspec hab F hF).integrableOn_Icc
  change (∫ t in a..b, L (cfc (F t) S)) = L (cfc (fun s => ∫ t in a..b, F t s) S)
  rw [L.intervalIntegral_comp_comm hint_op, intervalIntegral_cfc hS hspec hab F hF]

/-! ### Section 3: Resolvent Representation & Three Elementary Integral Identities -/

/-- Exact `cfc` representation of `shiftedResolvent T (t ^ 2) = (T + t²)⁻¹` in terms of
`R₁ = (T + 1)⁻¹` for any `T ≥ 0` and `t > 0`. -/
theorem shiftedResolvent_sq_eq_cfc (T : SelfAdjointOperator ℌ) (hT0 : T.toPMap.IsSemiboundedBelow 0)
    {t : ℝ} (ht : 0 < t) :
    shiftedResolvent T.toPMap (t ^ 2) =
      cfc (fun s : ℝ => s / (1 + (t ^ 2 - 1) * s)) (resolvent T.toPMap ((-1 : ℝ) : ℂ)) := by
  set R₁ := resolvent T.toPMap ((-1 : ℝ) : ℂ)
  set Rt := shiftedResolvent T.toPMap (t ^ 2)
  have hres1 : ((-1 : ℝ) : ℂ) ∈ operatorResolventSet T.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint hT0 (by norm_num)).1
  have hrest : (-(t ^ 2 : ℝ) : ℂ) ∈ operatorResolventSet T.toPMap := by
    have hlt : -(t ^ 2) < 0 := neg_lt_zero.mpr (sq_pos_of_pos ht)
    simpa using (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint hT0 hlt).1
  have hR1_sa : IsSelfAdjoint R₁ := resolvent_real_isSelfAdjoint T.isSelfAdjoint hres1
  have hspec : spectrum ℝ R₁ ⊆ Set.Icc 0 1 := spectrum_resolvent_neg_one_subset_Icc hT0
  have hden_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < 1 + (t ^ 2 - 1) * s := fun s hs => by
    have h1 : 1 + (t ^ 2 - 1) * s = (1 - s) + t ^ 2 * s := by ring
    rw [h1]
    by_cases hs0 : s = 0
    · subst hs0; norm_num
    · linarith [sub_nonneg.mpr hs.2, mul_pos (sq_pos_of_pos ht) (lt_of_le_of_ne hs.1 (Ne.symm hs0))]
  have hcont_den : ContinuousOn (fun s : ℝ => 1 + (t ^ 2 - 1) * s) (spectrum ℝ R₁) := by fun_prop
  have hcont_inv : ContinuousOn (fun s : ℝ => (1 + (t ^ 2 - 1) * s)⁻¹) (spectrum ℝ R₁) :=
    ContinuousOn.inv₀ hcont_den fun s hs => (hden_pos s (hspec hs)).ne'
  -- First resolvent identity: `Rt * (1 + (t² - 1) R₁) = R₁`.
  have hres_id : Rt * (1 + ((t ^ 2 - 1 : ℝ) : ℂ) • R₁) = R₁ := by
    ext u
    have hu1 : R₁ u ∈ T.toPMap.domain := resolvent_mem_domain hres1 u
    have hTR1 : T.toPMap ⟨R₁ u, hu1⟩ + R₁ u = u := by
      have h1 := subScalar_resolvent_apply hres1 u
      change T.toPMap ⟨R₁ u, hu1⟩ - ((-1 : ℝ) : ℂ) • R₁ u = u at h1
      simpa [sub_neg_eq_add] using h1
    have harg : T.toPMap ⟨R₁ u, hu1⟩ - ((-(t ^ 2 : ℝ) : ℂ) • R₁ u) =
        u + ((t ^ 2 - 1 : ℝ) : ℂ) • R₁ u := by
      have hT : T.toPMap ⟨R₁ u, hu1⟩ = u - R₁ u := eq_sub_of_add_eq hTR1
      rw [hT, neg_smul, sub_neg_eq_add]
      push_cast; rw [sub_smul, one_smul]; abel
    have hRt_app := resolvent_subScalar_apply hrest ⟨R₁ u, hu1⟩
    rw [harg] at hRt_app
    change Rt (u + ((t ^ 2 - 1 : ℝ) : ℂ) • R₁ u) = R₁ u
    exact hRt_app
  have hlin : (1 : ℌ →L[ℂ] ℌ) + ((t ^ 2 - 1 : ℝ) : ℂ) • R₁ =
      cfc (fun s : ℝ => 1 + (t ^ 2 - 1) * s) R₁ := by
    rw [cfc_add R₁ (fun _ : ℝ => (1 : ℝ)) (fun s : ℝ => (t ^ 2 - 1) * s) continuousOn_const (by fun_prop),
      cfc_const_one ℝ R₁, cfc_const_mul (t ^ 2 - 1) (fun s : ℝ => s) R₁ continuousOn_id, cfc_id' ℝ R₁]
    rfl
  have hinv_mul : cfc (fun s : ℝ => 1 + (t ^ 2 - 1) * s) R₁ *
      cfc (fun s : ℝ => (1 + (t ^ 2 - 1) * s)⁻¹) R₁ = 1 := by
    rw [← cfc_mul _ _ R₁ hcont_den hcont_inv]
    calc cfc (fun s : ℝ => (1 + (t ^ 2 - 1) * s) * (1 + (t ^ 2 - 1) * s)⁻¹) R₁
        = cfc (fun _ : ℝ => (1 : ℝ)) R₁ := cfc_congr fun s hs => mul_inv_cancel₀ (hden_pos s (hspec hs)).ne'
      _ = 1 := cfc_const_one ℝ R₁
  have hR1_mul : R₁ * cfc (fun s : ℝ => (1 + (t ^ 2 - 1) * s)⁻¹) R₁ =
      cfc (fun s : ℝ => s / (1 + (t ^ 2 - 1) * s)) R₁ := by
    conv_lhs => arg 1; rw [← cfc_id' ℝ R₁]
    rw [← cfc_mul (fun s : ℝ => s) (fun s : ℝ => (1 + (t ^ 2 - 1) * s)⁻¹) R₁ continuousOn_id hcont_inv]
    exact cfc_congr fun s _ => (div_eq_mul_inv s _).symm
  calc Rt = Rt * 1 := (mul_one Rt).symm
    _ = Rt * (cfc (fun s : ℝ => 1 + (t ^ 2 - 1) * s) R₁ *
          cfc (fun s : ℝ => (1 + (t ^ 2 - 1) * s)⁻¹) R₁) := by rw [hinv_mul]
    _ = (Rt * (1 + ((t ^ 2 - 1 : ℝ) : ℂ) • R₁)) *
          cfc (fun s : ℝ => (1 + (t ^ 2 - 1) * s)⁻¹) R₁ := by rw [← hlin, mul_assoc]
    _ = R₁ * cfc (fun s : ℝ => (1 + (t ^ 2 - 1) * s)⁻¹) R₁ := by rw [hres_id]
    _ = cfc (fun s : ℝ => s / (1 + (t ^ 2 - 1) * s)) R₁ := hR1_mul

/-- Continuity of `t ↦ shiftedResolvent T (t ^ 2)` on `(0, ∞)`. -/
lemma continuousOn_shiftedResolvent_sq (T : SelfAdjointOperator ℌ)
    (hT0 : T.toPMap.IsSemiboundedBelow 0) :
    ContinuousOn (fun t : ℝ => shiftedResolvent T.toPMap (t ^ 2)) (Set.Ioi 0) := by
  set R₁ := resolvent T.toPMap ((-1 : ℝ) : ℂ)
  have hres1 : ((-1 : ℝ) : ℂ) ∈ operatorResolventSet T.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint hT0 (by norm_num)).1
  have hR1_sa : IsSelfAdjoint R₁ := resolvent_real_isSelfAdjoint T.isSelfAdjoint hres1
  have hspec : spectrum ℝ R₁ ⊆ Set.Icc 0 1 := spectrum_resolvent_neg_one_subset_Icc hT0
  intro t₀ ht₀
  have ht₀p : 0 < t₀ := Set.mem_Ioi.mp ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set c := min (t₀ / 2) 1
  have hc : 0 < c := lt_min (by linarith) zero_lt_one
  have hbound : ∀ t ∈ Set.Ioi (0 : ℝ), |t - t₀| < t₀ / 2 →
      ‖shiftedResolvent T.toPMap (t ^ 2) - shiftedResolvent T.toPMap (t₀ ^ 2)‖ ≤
        (t + t₀) / c ^ 4 * |t - t₀| := by
    intro t ht hdist
    have htp : 0 < t := Set.mem_Ioi.mp ht
    have ht_lo : t₀ / 2 < t := by linarith [(abs_lt.mp hdist).1]
    have ht0_lo : c ≤ t₀ := (min_le_left _ _).trans (by linarith)
    have ht_lo' : c ≤ t := (min_le_left _ _).trans ht_lo.le
    rw [shiftedResolvent_sq_eq_cfc T hT0 htp, shiftedResolvent_sq_eq_cfc T hT0 ht₀p]
    have hden : ∀ (r : ℝ), c ≤ r → ∀ s ∈ Set.Icc (0 : ℝ) 1, c ^ 2 ≤ 1 + (r ^ 2 - 1) * s := by
      intro r hr s hs
      have hc1 : c ^ 2 ≤ 1 := by nlinarith [min_le_right (t₀ / 2) 1]
      have hcr : c ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hc.le hr 2
      have h1 : 1 + (r ^ 2 - 1) * s = (1 - s) * 1 + s * r ^ 2 := by ring
      rw [h1]; nlinarith [hs.1, hs.2]
    have hct : ContinuousOn (fun s : ℝ => s / (1 + (t ^ 2 - 1) * s)) (spectrum ℝ R₁) :=
      continuousOn_id.div (by fun_prop) fun s hs => (lt_of_lt_of_le (sq_pos_of_pos hc) (hden t ht_lo' s (hspec hs))).ne'
    have hct0 : ContinuousOn (fun s : ℝ => s / (1 + (t₀ ^ 2 - 1) * s)) (spectrum ℝ R₁) :=
      continuousOn_id.div (by fun_prop) fun s hs => (lt_of_lt_of_le (sq_pos_of_pos hc) (hden t₀ ht0_lo s (hspec hs))).ne'
    rw [← cfc_sub (fun s : ℝ => s / (1 + (t ^ 2 - 1) * s)) (fun s : ℝ => s / (1 + (t₀ ^ 2 - 1) * s)) R₁ hct hct0]
    refine norm_cfc_le (by positivity) fun s hs => ?_
    have hsI := hspec hs
    have hd1 : c ^ 2 ≤ 1 + (t ^ 2 - 1) * s := hden t ht_lo' s hsI
    have hd2 : c ^ 2 ≤ 1 + (t₀ ^ 2 - 1) * s := hden t₀ ht0_lo s hsI
    have hd1p : 0 < 1 + (t ^ 2 - 1) * s := lt_of_lt_of_le (sq_pos_of_pos hc) hd1
    have hd2p : 0 < 1 + (t₀ ^ 2 - 1) * s := lt_of_lt_of_le (sq_pos_of_pos hc) hd2
    have hdiff : s / (1 + (t ^ 2 - 1) * s) - s / (1 + (t₀ ^ 2 - 1) * s) =
        -(s ^ 2 * (t + t₀) * (t - t₀)) / ((1 + (t ^ 2 - 1) * s) * (1 + (t₀ ^ 2 - 1) * s)) := by
      rw [div_sub_div _ _ hd1p.ne' hd2p.ne']; congr 1; ring
    rw [Real.norm_eq_abs, hdiff, abs_div, abs_neg, abs_mul, abs_mul,
      abs_of_nonneg (sq_nonneg s), abs_of_nonneg (by linarith),
      abs_of_pos (mul_pos hd1p hd2p)]
    have hnum : s ^ 2 * (t + t₀) * |t - t₀| ≤ (t + t₀) * |t - t₀| := by
      have hs2 : s ^ 2 ≤ 1 := by nlinarith [hsI.1, hsI.2]
      have hnn : 0 ≤ (t + t₀) * |t - t₀| := mul_nonneg (by linarith) (abs_nonneg _)
      nlinarith
    have hden_lo : c ^ 4 ≤ (1 + (t ^ 2 - 1) * s) * (1 + (t₀ ^ 2 - 1) * s) := by
      have : c ^ 4 = c ^ 2 * c ^ 2 := by ring
      rw [this]; exact mul_le_mul hd1 hd2 (sq_nonneg c) hd1p.le
    calc s ^ 2 * (t + t₀) * |t - t₀| / ((1 + (t ^ 2 - 1) * s) * (1 + (t₀ ^ 2 - 1) * s))
        ≤ (t + t₀) * |t - t₀| / c ^ 4 :=
          div_le_div₀ (by positivity) hnum (by positivity) hden_lo
      _ = (t + t₀) / c ^ 4 * |t - t₀| := by ring
  set M := (3 * t₀) / c ^ 4 + 1
  have hM : 0 < M := by positivity
  refine ⟨min (t₀ / 2) (ε / M), lt_min (by linarith) (by positivity), fun t ht hdist => ?_⟩
  rw [Real.dist_eq] at hdist
  have hd1 : |t - t₀| < t₀ / 2 := lt_of_lt_of_le hdist (min_le_left _ _)
  have hd2 : |t - t₀| < ε / M := lt_of_lt_of_le hdist (min_le_right _ _)
  have ht_hi : t + t₀ ≤ 3 * t₀ := by linarith [(abs_lt.mp hd1).2]
  rw [dist_eq_norm]
  calc ‖shiftedResolvent T.toPMap (t ^ 2) - shiftedResolvent T.toPMap (t₀ ^ 2)‖
      ≤ (t + t₀) / c ^ 4 * |t - t₀| := hbound t ht hd1
    _ ≤ M * |t - t₀| := by
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have h1 : (t + t₀) / c ^ 4 ≤ (3 * t₀) / c ^ 4 := div_le_div_of_nonneg_right ht_hi (by positivity)
        linarith
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hd2 hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

/-- Action of `sqrtOp T` on `R₁ u = (T + 1)⁻¹ u`. -/
lemma sqrtOp_apply_resolvent (T : SelfAdjointOperator ℌ) (hT0 : T.toPMap.IsSemiboundedBelow 0) (u : ℌ) :
    ∃ hmem : resolvent T.toPMap ((-1 : ℝ) : ℂ) u ∈ (sqrtOp T hT0).toPMap.domain,
      (sqrtOp T hT0).toPMap ⟨resolvent T.toPMap ((-1 : ℝ) : ℂ) u, hmem⟩ =
        cfc (fun s : ℝ => Real.sqrt (s * (1 - s))) (resolvent T.toPMap ((-1 : ℝ) : ℂ)) u := by
  set R₁ := resolvent T.toPMap ((-1 : ℝ) : ℂ)
  have hres1 : ((-1 : ℝ) : ℂ) ∈ operatorResolventSet T.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint hT0 (by norm_num)).1
  have hR1_sa : IsSelfAdjoint R₁ := resolvent_real_isSelfAdjoint T.isSelfAdjoint hres1
  have hR1_nn : 0 ≤ R₁ := resolvent_real_nonneg T.isSelfAdjoint hT0 (by norm_num)
  have hspec : spectrum ℝ R₁ ⊆ Set.Icc 0 1 := spectrum_resolvent_neg_one_subset_Icc hT0
  have hsq : CFC.sqrt R₁ * CFC.sqrt R₁ = R₁ := CFC.sqrt_mul_sqrt_self R₁ hR1_nn
  have hmem : R₁ u ∈ (sqrtOp T hT0).toPMap.domain := by
    rw [sqrtOp_domain_eq_range_sqrtResolvent]
    exact ⟨CFC.sqrt R₁ u, by change (CFC.sqrt R₁ * CFC.sqrt R₁) u = R₁ u; rw [hsq]⟩
  refine ⟨hmem, ?_⟩
  have heq : (⟨R₁ u, hmem⟩ : (sqrtOp T hT0).toPMap.domain) =
      ⟨CFC.sqrt R₁ (CFC.sqrt R₁ u), ⟨CFC.sqrt R₁ u, rfl⟩⟩ :=
    Subtype.ext (by change R₁ u = (CFC.sqrt R₁ * CFC.sqrt R₁) u; rw [hsq])
  rw [heq, sqrtOp_apply_sqrtResolvent T hT0 (CFC.sqrt R₁ u)]
  have hsqrt : CFC.sqrt R₁ = cfc Real.sqrt R₁ := cfcSqrt_eq_cfc hR1_nn hR1_sa fun r hr => (hspec hr).1
  rw [hsqrt, ← mul_apply_eq_comp,
    ← cfc_mul (fun r => Real.sqrt (1 - r)) Real.sqrt R₁ (by fun_prop) (by fun_prop)]
  congr 1
  refine cfc_congr fun s hs => ?_
  have hsI := hspec hs
  rw [← Real.sqrt_mul (sub_nonneg.mpr hsI.2), mul_comm]

/-- Exact `cfc` formula for `(sqrtOp T + 1)⁻¹` in terms of `R₁ = (T + 1)⁻¹`:
`(A + 1)⁻¹ = cfc (fun s => √s / (√s + √(1 - s))) R₁`. -/
lemma resolvent_sqrtOp_eq_cfc (T : SelfAdjointOperator ℌ) (hT0 : T.toPMap.IsSemiboundedBelow 0) :
    resolvent (sqrtOp T hT0).toPMap ((-1 : ℝ) : ℂ) =
      cfc (fun s : ℝ => Real.sqrt s / (Real.sqrt s + Real.sqrt (1 - s)))
        (resolvent T.toPMap ((-1 : ℝ) : ℂ)) := by
  set R₁ := resolvent T.toPMap ((-1 : ℝ) : ℂ)
  set A := sqrtOp T hT0
  have hA0 : A.toPMap.IsSemiboundedBelow 0 := sqrtOp_isSemiboundedBelow_zero T hT0
  have hres1 : ((-1 : ℝ) : ℂ) ∈ operatorResolventSet T.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint hT0 (by norm_num)).1
  have hresA : ((-1 : ℝ) : ℂ) ∈ operatorResolventSet A.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound A.isSelfAdjoint hA0 (by norm_num)).1
  have hR1_sa : IsSelfAdjoint R₁ := resolvent_real_isSelfAdjoint T.isSelfAdjoint hres1
  have hR1_nn : 0 ≤ R₁ := resolvent_real_nonneg T.isSelfAdjoint hT0 (by norm_num)
  have hspec : spectrum ℝ R₁ ⊆ Set.Icc 0 1 := spectrum_resolvent_neg_one_subset_Icc hT0
  have hden_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < Real.sqrt s + Real.sqrt (1 - s) := fun s hs => by
    by_cases hs0 : s = 0
    · subst hs0; norm_num
    · exact add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (lt_of_le_of_ne hs.1 (Ne.symm hs0))) (Real.sqrt_nonneg _)
  have hcont_den : ContinuousOn (fun s : ℝ => Real.sqrt s + Real.sqrt (1 - s)) (spectrum ℝ R₁) := by fun_prop
  have hcont_inv : ContinuousOn (fun s : ℝ => (Real.sqrt s + Real.sqrt (1 - s))⁻¹) (spectrum ℝ R₁) :=
    ContinuousOn.inv₀ hcont_den fun s hs => (hden_pos s (hspec hs)).ne'
  have hsqrt : CFC.sqrt R₁ = cfc Real.sqrt R₁ := cfcSqrt_eq_cfc hR1_nn hR1_sa fun r hr => (hspec hr).1
  set Q := cfc (fun s : ℝ => (Real.sqrt s + Real.sqrt (1 - s))⁻¹) R₁
  set H := cfc (fun s : ℝ => Real.sqrt s / (Real.sqrt s + Real.sqrt (1 - s))) R₁
  have hH_eq : H = CFC.sqrt R₁ * Q := by
    rw [hsqrt, ← cfc_mul Real.sqrt _ R₁ Real.continuous_sqrt.continuousOn hcont_inv]
    exact cfc_congr fun s _ => (div_eq_mul_inv _ _).symm
  ext u
  have hHu_mem : H u ∈ A.toPMap.domain := by
    rw [sqrtOp_domain_eq_range_sqrtResolvent]
    exact ⟨Q u, by change (CFC.sqrt R₁ * Q) u = H u; rw [hH_eq]⟩
  have hAH : A.toPMap ⟨H u, hHu_mem⟩ + H u = u := by
    have hsub : (⟨H u, hHu_mem⟩ : A.toPMap.domain) = ⟨CFC.sqrt R₁ (Q u), ⟨Q u, rfl⟩⟩ :=
      Subtype.ext (by change H u = (CFC.sqrt R₁ * Q) u; rw [hH_eq])
    rw [hsub, sqrtOp_apply_sqrtResolvent T hT0 (Q u), hH_eq, hsqrt]
    change (cfc (fun s : ℝ => Real.sqrt (1 - s)) R₁ * Q) u + (cfc Real.sqrt R₁ * Q) u = u
    rw [← add_apply, ← add_mul,
      ← cfc_add R₁ _ _ (by fun_prop) Real.continuous_sqrt.continuousOn,
      ← cfc_mul _ _ R₁ (by fun_prop) hcont_inv]
    have hone : cfc (fun s : ℝ => (Real.sqrt (1 - s) + Real.sqrt s) *
        (Real.sqrt s + Real.sqrt (1 - s))⁻¹) R₁ = 1 := by
      calc _ = cfc (fun _ : ℝ => (1 : ℝ)) R₁ := cfc_congr fun s hs => by
            rw [add_comm (Real.sqrt (1 - s)), mul_inv_cancel₀ (hden_pos s (hspec hs)).ne']
        _ = 1 := cfc_const_one ℝ R₁
    rw [hone]; rfl
  have h1 := resolvent_subScalar_apply hresA ⟨H u, hHu_mem⟩
  have harg : A.toPMap ⟨H u, hHu_mem⟩ - ((-1 : ℝ) : ℂ) • H u = u := by
    simpa [sub_neg_eq_add] using hAH
  rw [harg] at h1
  exact h1

/-- Dense range of `A^{1/2}` applied to `R₁(ℌ) = D(T)` when `T.kerSub = ⊥`. -/
theorem dense_range_sqrtOp_sqrtOp_resolvent (T : SelfAdjointOperator ℌ)
    (hT0 : T.toPMap.IsSemiboundedBelow 0) (hker : T.kerSub = ⊥) :
    let A := sqrtOp T hT0
    let B := sqrtOp A (sqrtOp_isSemiboundedBelow_zero T hT0)
    let R₁ := resolvent T.toPMap ((-1 : ℝ) : ℂ)
    ∃ hmem : ∀ u : ℌ, R₁ u ∈ B.toPMap.domain,
      (∀ u : ℌ, B.toPMap ⟨R₁ u, hmem u⟩ =
        cfc (fun s : ℝ => Real.sqrt (Real.sqrt (s ^ 3 * (1 - s)))) R₁ u) ∧
      Dense (Set.range (fun u : ℌ => B.toPMap ⟨R₁ u, hmem u⟩)) := by
  intro A B R₁
  have hA0 : A.toPMap.IsSemiboundedBelow 0 := sqrtOp_isSemiboundedBelow_zero T hT0
  have hres1 : ((-1 : ℝ) : ℂ) ∈ operatorResolventSet T.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint hT0 (by norm_num)).1
  have hresA : ((-1 : ℝ) : ℂ) ∈ operatorResolventSet A.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound A.isSelfAdjoint hA0 (by norm_num)).1
  have hR1_sa : IsSelfAdjoint R₁ := resolvent_real_isSelfAdjoint T.isSelfAdjoint hres1
  have hRA_sa : IsSelfAdjoint (resolvent A.toPMap ((-1 : ℝ) : ℂ)) :=
    resolvent_real_isSelfAdjoint A.isSelfAdjoint hresA
  have hRA_nn : 0 ≤ resolvent A.toPMap ((-1 : ℝ) : ℂ) :=
    resolvent_real_nonneg A.isSelfAdjoint hA0 (by norm_num)
  have hspec : spectrum ℝ R₁ ⊆ Set.Icc 0 1 := spectrum_resolvent_neg_one_subset_Icc hT0
  have hspecA : spectrum ℝ (resolvent A.toPMap ((-1 : ℝ) : ℂ)) ⊆ Set.Icc 0 1 :=
    spectrum_resolvent_neg_one_subset_Icc hA0
  have hden_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < Real.sqrt s + Real.sqrt (1 - s) := fun s hs => by
    by_cases hs0 : s = 0
    · subst hs0; norm_num
    · exact add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (lt_of_le_of_ne hs.1 (Ne.symm hs0))) (Real.sqrt_nonneg _)
  set h_res : ℝ → ℝ := fun s => Real.sqrt s / (Real.sqrt s + Real.sqrt (1 - s))
  have hh_cont : ContinuousOn h_res (spectrum ℝ R₁) :=
    Real.continuous_sqrt.continuousOn.div (by fun_prop) fun s hs => (hden_pos s (hspec hs)).ne'
  have hh_nn : ∀ s ∈ spectrum ℝ R₁, 0 ≤ h_res s := fun s hs =>
    div_nonneg (Real.sqrt_nonneg s) (hden_pos s (hspec hs)).le
  have hRA_eq : resolvent A.toPMap ((-1 : ℝ) : ℂ) = cfc h_res R₁ := resolvent_sqrtOp_eq_cfc T hT0
  have hSA_eq : CFC.sqrt (resolvent A.toPMap ((-1 : ℝ) : ℂ)) = cfc (fun s => Real.sqrt (h_res s)) R₁ := by
    rw [cfcSqrt_eq_cfc hRA_nn hRA_sa (fun r hr => (hspecA hr).1), hRA_eq,
      ← cfc_comp Real.sqrt h_res R₁ hR1_sa Real.continuous_sqrt.continuousOn hh_cont]
    rfl
  have hCA_eq : cfc (fun r : ℝ => Real.sqrt (1 - r)) (resolvent A.toPMap ((-1 : ℝ) : ℂ)) =
      cfc (fun s => Real.sqrt (1 - h_res s)) R₁ := by
    rw [hRA_eq, ← cfc_comp (fun r : ℝ => Real.sqrt (1 - r)) h_res R₁ hR1_sa (by fun_prop) hh_cont]
    rfl
  set w : ℝ → ℝ := fun s => Real.sqrt (s * Real.sqrt s * (Real.sqrt s + Real.sqrt (1 - s)))
  have hw_cont : ContinuousOn w (spectrum ℝ R₁) := by fun_prop
  have hprod_R1 : CFC.sqrt (resolvent A.toPMap ((-1 : ℝ) : ℂ)) * cfc w R₁ = R₁ := by
    rw [hSA_eq, ← cfc_mul (fun s => Real.sqrt (h_res s)) w R₁ (Real.continuous_sqrt.comp_continuousOn hh_cont) hw_cont]
    calc cfc (fun s => Real.sqrt (h_res s) * w s) R₁
        = cfc (fun s : ℝ => s) R₁ := cfc_congr fun s hs => by
            have hsI := hspec hs
            have hdp := hden_pos s hsI
            rw [← Real.sqrt_mul (hh_nn s hs)]
            have hsimp : h_res s * (s * Real.sqrt s * (Real.sqrt s + Real.sqrt (1 - s))) = s ^ 2 := by
              dsimp only [h_res]
              field_simp [hdp.ne']
              have hsq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hsI.1
              nlinarith
            rw [hsimp, Real.sqrt_sq hsI.1]
      _ = R₁ := cfc_id' ℝ R₁
  have hmem : ∀ u : ℌ, R₁ u ∈ B.toPMap.domain := fun u => by
    rw [sqrtOp_domain_eq_range_sqrtResolvent]
    exact ⟨cfc w R₁ u, by change (CFC.sqrt _ * cfc w R₁) u = R₁ u; rw [hprod_R1]⟩
  have happly : ∀ u : ℌ, B.toPMap ⟨R₁ u, hmem u⟩ =
      cfc (fun s : ℝ => Real.sqrt (Real.sqrt (s ^ 3 * (1 - s)))) R₁ u := fun u => by
    have hsub : (⟨R₁ u, hmem u⟩ : B.toPMap.domain) =
        ⟨CFC.sqrt (resolvent A.toPMap ((-1 : ℝ) : ℂ)) (cfc w R₁ u), ⟨cfc w R₁ u, rfl⟩⟩ :=
      Subtype.ext (by change R₁ u = (CFC.sqrt _ * cfc w R₁) u; rw [hprod_R1])
    rw [hsub, sqrtOp_apply_sqrtResolvent A hA0 (cfc w R₁ u), hCA_eq, ← mul_apply_eq_comp,
      ← cfc_mul (fun s => Real.sqrt (1 - h_res s)) w R₁
        (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub hh_cont)) hw_cont]
    congr 1
    refine cfc_congr fun s hs => ?_
    have hsI := hspec hs
    have hdp := hden_pos s hsI
    have h1h : 1 - h_res s = Real.sqrt (1 - s) / (Real.sqrt s + Real.sqrt (1 - s)) := by
      dsimp only [h_res]; field_simp [hdp.ne']; ring
    rw [h1h, ← Real.sqrt_mul (div_nonneg (Real.sqrt_nonneg _) hdp.le)]
    congr 1
    field_simp [hdp.ne']
    have hs3 : s ^ 3 * (1 - s) = (s ^ 2 * s) * (1 - s) := by ring
    rw [hs3, Real.sqrt_mul (mul_nonneg (sq_nonneg s) hsI.1), Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hsI.1]
    ring
  refine ⟨hmem, happly, ?_⟩
  set P := cfc (fun s : ℝ => Real.sqrt (Real.sqrt (s ^ 3 * (1 - s)))) R₁
  set Q := cfc (fun s : ℝ => Real.sqrt (Real.sqrt (s * (1 - s) ^ 3))) R₁
  have hP_sa : IsSelfAdjoint P := isSelfAdjoint_cfc_real _
  have hQP : Q * P = R₁ * (1 - R₁) := by
    rw [← cfc_mul _ _ R₁ (by fun_prop) (by fun_prop)]
    have h1 : cfc (fun s : ℝ => Real.sqrt (Real.sqrt (s * (1 - s) ^ 3)) *
        Real.sqrt (Real.sqrt (s ^ 3 * (1 - s)))) R₁ = cfc (fun s : ℝ => s * (1 - s)) R₁ := by
      refine cfc_congr fun s hs => ?_
      have hsI := hspec hs
      have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hsI.2
      rw [← Real.sqrt_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul (mul_nonneg hsI.1 (pow_nonneg h1s 3))]
      have hpow : s * (1 - s) ^ 3 * (s ^ 3 * (1 - s)) = ((s * (1 - s)) ^ 2) ^ 2 := by ring
      rw [hpow, Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq (mul_nonneg hsI.1 h1s)]
    rw [h1, cfc_mul (fun s : ℝ => s) (fun s : ℝ => 1 - s) R₁ continuousOn_id (by fun_prop),
      cfc_id' ℝ R₁, cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun s : ℝ => s) R₁ continuousOn_const continuousOn_id,
      cfc_const_one ℝ R₁, cfc_id' ℝ R₁]
  have hP_inj : ∀ z : ℌ, P z = 0 → z = 0 := fun z hz => by
    have h1 : R₁ ((1 - R₁) z) = 0 := by
      change (R₁ * (1 - R₁)) z = 0
      rw [← hQP, mul_apply_eq_comp, hz, map_zero]
    have h2 : (1 - R₁) z = 0 := resolvent_real_injective hres1 (h1.trans (map_zero _).symm)
    have hR1z : R₁ z = z := (sub_eq_zero.mp h2).symm
    have hz_dom : z ∈ T.toPMap.domain := hR1z ▸ resolvent_mem_domain hres1 z
    have hTz : T.toPMap ⟨z, hz_dom⟩ = 0 := by
      have hsub := subScalar_resolvent_apply hres1 z
      have hsub_arg : (⟨resolvent T.toPMap ((-1 : ℝ) : ℂ) z, resolvent_mem_domain hres1 z⟩ : T.toPMap.domain) =
          ⟨z, hz_dom⟩ := Subtype.ext hR1z
      rw [hsub_arg] at hsub
      have hR1z' : resolvent T.toPMap ((-1 : ℝ) : ℂ) z = z := hR1z
      rw [hR1z'] at hsub
      have h3 : T.toPMap ⟨z, hz_dom⟩ + z = z := by simpa [sub_neg_eq_add] using hsub
      exact add_right_cancel (h3.trans (zero_add z).symm)
    have hz_ker : z ∈ T.kerSub := ⟨hz_dom, hTz⟩
    rw [hker] at hz_ker; exact hz_ker
  have hrange_eq : Set.range (fun u : ℌ => B.toPMap ⟨R₁ u, hmem u⟩) = (LinearMap.range P.toLinearMap : Set ℌ) := by
    ext y; simp only [Set.mem_range, SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe, happly]
  rw [hrange_eq]
  exact dense_range_of_selfAdjoint_injective hP_sa hP_inj

/-- Key algebraic identities pairing `A^{1/2} u` with `R_T(t)` via `cfc` of `R₁ = (T + 1)⁻¹`. -/
lemma inner_and_norm_shiftedResolvent_sqrtOp (T : SelfAdjointOperator ℌ)
    (hT0 : T.toPMap.IsSemiboundedBelow 0)
    (u : (sqrtOp (sqrtOp T hT0) (sqrtOp_isSemiboundedBelow_zero T hT0)).toPMap.domain)
    {t : ℝ} (ht : 0 < t) :
    let A := sqrtOp T hT0
    let B := sqrtOp A (sqrtOp_isSemiboundedBelow_zero T hT0)
    let R₁ := resolvent T.toPMap ((-1 : ℝ) : ℂ)
    let Rt := shiftedResolvent T.toPMap (t ^ 2)
    (⟪B.toPMap u, Rt (B.toPMap u)⟫_ℂ).re =
      (⟪(u : ℌ), cfc (fun s : ℝ => Real.sqrt (s * (1 - s)) / (1 + (t ^ 2 - 1) * s)) R₁ (u : ℌ)⟫_ℂ).re ∧
    ‖Rt (B.toPMap u)‖ ^ 2 =
      (⟪(u : ℌ), cfc (fun s : ℝ => s * Real.sqrt (s * (1 - s)) / (1 + (t ^ 2 - 1) * s) ^ 2) R₁ (u : ℌ)⟫_ℂ).re := by
  intro A B R₁ Rt
  have hA0 : A.toPMap.IsSemiboundedBelow 0 := sqrtOp_isSemiboundedBelow_zero T hT0
  have hres1 : ((-1 : ℝ) : ℂ) ∈ operatorResolventSet T.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint hT0 (by norm_num)).1
  have hresA : ((-1 : ℝ) : ℂ) ∈ operatorResolventSet A.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound A.isSelfAdjoint hA0 (by norm_num)).1
  have hR1_sa : IsSelfAdjoint R₁ := resolvent_real_isSelfAdjoint T.isSelfAdjoint hres1
  have hRA_sa : IsSelfAdjoint (resolvent A.toPMap ((-1 : ℝ) : ℂ)) :=
    resolvent_real_isSelfAdjoint A.isSelfAdjoint hresA
  have hRA_nn : 0 ≤ resolvent A.toPMap ((-1 : ℝ) : ℂ) :=
    resolvent_real_nonneg A.isSelfAdjoint hA0 (by norm_num)
  have hspec : spectrum ℝ R₁ ⊆ Set.Icc 0 1 := spectrum_resolvent_neg_one_subset_Icc hT0
  have hspecA : spectrum ℝ (resolvent A.toPMap ((-1 : ℝ) : ℂ)) ⊆ Set.Icc 0 1 :=
    spectrum_resolvent_neg_one_subset_Icc hA0
  have hden_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < Real.sqrt s + Real.sqrt (1 - s) := fun s hs => by
    by_cases hs0 : s = 0
    · subst hs0; norm_num
    · exact add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (lt_of_le_of_ne hs.1 (Ne.symm hs0))) (Real.sqrt_nonneg _)
  have hden_t_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < 1 + (t ^ 2 - 1) * s := fun s hs => by
    have h1 : 1 + (t ^ 2 - 1) * s = (1 - s) + t ^ 2 * s := by ring
    rw [h1]
    by_cases hs0 : s = 0
    · subst hs0; norm_num
    · linarith [sub_nonneg.mpr hs.2, mul_pos (sq_pos_of_pos ht) (lt_of_le_of_ne hs.1 (Ne.symm hs0))]
  set h_res : ℝ → ℝ := fun s => Real.sqrt s / (Real.sqrt s + Real.sqrt (1 - s))
  have hh_cont : ContinuousOn h_res (spectrum ℝ R₁) :=
    Real.continuous_sqrt.continuousOn.div (by fun_prop) fun s hs => (hden_pos s (hspec hs)).ne'
  have hRA_eq : resolvent A.toPMap ((-1 : ℝ) : ℂ) = cfc h_res R₁ := resolvent_sqrtOp_eq_cfc T hT0
  have hSA_eq : CFC.sqrt (resolvent A.toPMap ((-1 : ℝ) : ℂ)) = cfc (fun s => Real.sqrt (h_res s)) R₁ := by
    rw [cfcSqrt_eq_cfc hRA_nn hRA_sa (fun r hr => (hspecA hr).1), hRA_eq,
      ← cfc_comp Real.sqrt h_res R₁ hR1_sa Real.continuous_sqrt.continuousOn hh_cont]; rfl
  have hCA_eq : cfc (fun r : ℝ => Real.sqrt (1 - r)) (resolvent A.toPMap ((-1 : ℝ) : ℂ)) =
      cfc (fun s => Real.sqrt (1 - h_res s)) R₁ := by
    rw [hRA_eq, ← cfc_comp (fun r : ℝ => Real.sqrt (1 - r)) h_res R₁ hR1_sa (by fun_prop) hh_cont]; rfl
  have hu_ran : (u : ℌ) ∈ LinearMap.range (CFC.sqrt (resolvent A.toPMap ((-1 : ℝ) : ℂ))).toLinearMap := u.2
  obtain ⟨w, hw⟩ := hu_ran
  have hu_eq : (u : ℌ) = cfc (fun s => Real.sqrt (h_res s)) R₁ w := by rw [← hSA_eq]; exact hw.symm
  have hBu_eq : B.toPMap u = cfc (fun s => Real.sqrt (1 - h_res s)) R₁ w := by
    have hsub : u = ⟨CFC.sqrt (resolvent A.toPMap ((-1 : ℝ) : ℂ)) w, ⟨w, rfl⟩⟩ := Subtype.ext hw.symm
    rw [hsub, sqrtOp_apply_sqrtResolvent A hA0 w, hCA_eq]
  have hRt_eq : Rt = cfc (fun s : ℝ => s / (1 + (t ^ 2 - 1) * s)) R₁ :=
    shiftedResolvent_sq_eq_cfc T hT0 ht
  have hrt_cont : ContinuousOn (fun s : ℝ => s / (1 + (t ^ 2 - 1) * s)) (spectrum ℝ R₁) :=
    continuousOn_id.div (by fun_prop) fun s hs => (hden_t_pos s (hspec hs)).ne'
  have h1h : ∀ s ∈ Set.Icc (0 : ℝ) 1, 1 - h_res s = Real.sqrt (1 - s) / (Real.sqrt s + Real.sqrt (1 - s)) := by
    intro s hs; dsimp only [h_res]; field_simp [(hden_pos s hs).ne']; ring
  have h1h_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ 1 - h_res s := fun s hs => by
    rw [h1h s hs]; exact div_nonneg (Real.sqrt_nonneg _) (hden_pos s hs).le
  have hh_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h_res s := fun s hs =>
    div_nonneg (Real.sqrt_nonneg _) (hden_pos s hs).le
  have hC_sa : IsSelfAdjoint (cfc (fun s => Real.sqrt (1 - h_res s)) R₁) := isSelfAdjoint_cfc_real _
  have hS_sa : IsSelfAdjoint (cfc (fun s => Real.sqrt (h_res s)) R₁) := isSelfAdjoint_cfc_real _
  have hRt_sa : IsSelfAdjoint Rt := by rw [hRt_eq]; exact isSelfAdjoint_cfc_real _
  have hf1 : ContinuousOn (fun s : ℝ => Real.sqrt (1 - h_res s)) (spectrum ℝ R₁) :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub hh_cont)
  have hf2 : ContinuousOn (fun s : ℝ => Real.sqrt (h_res s)) (spectrum ℝ R₁) :=
    Real.continuous_sqrt.comp_continuousOn hh_cont
  constructor
  · have hlhs : ⟪B.toPMap u, Rt (B.toPMap u)⟫_ℂ =
        ⟪w, (cfc (fun s => Real.sqrt (1 - h_res s)) R₁ * Rt *
          cfc (fun s => Real.sqrt (1 - h_res s)) R₁) w⟫_ℂ := by
      rw [hBu_eq, mul_apply_eq_comp, mul_apply_eq_comp, inner_selfAdjoint_left hC_sa]
    have hrhs : ⟪(u : ℌ), cfc (fun s : ℝ => Real.sqrt (s * (1 - s)) / (1 + (t ^ 2 - 1) * s)) R₁ (u : ℌ)⟫_ℂ =
        ⟪w, (cfc (fun s => Real.sqrt (h_res s)) R₁ *
          cfc (fun s : ℝ => Real.sqrt (s * (1 - s)) / (1 + (t ^ 2 - 1) * s)) R₁ *
          cfc (fun s => Real.sqrt (h_res s)) R₁) w⟫_ℂ := by
      rw [hu_eq, mul_apply_eq_comp, mul_apply_eq_comp, inner_selfAdjoint_left hS_sa]
    rw [hlhs, hrhs]
    congr 2; congr 1
    have hf3 : ContinuousOn (fun s : ℝ => Real.sqrt (s * (1 - s)) / (1 + (t ^ 2 - 1) * s)) (spectrum ℝ R₁) :=
      (by fun_prop : ContinuousOn (fun s : ℝ => Real.sqrt (s * (1 - s))) (spectrum ℝ R₁)).div
        (by fun_prop) fun s hs => (hden_t_pos s (hspec hs)).ne'
    rw [hRt_eq,
      ← cfc_mul (fun s => Real.sqrt (1 - h_res s)) (fun s => s / (1 + (t ^ 2 - 1) * s)) R₁ hf1 hrt_cont,
      ← cfc_mul (fun s => Real.sqrt (1 - h_res s) * (s / (1 + (t ^ 2 - 1) * s))) (fun s => Real.sqrt (1 - h_res s)) R₁
        (hf1.mul hrt_cont) hf1,
      ← cfc_mul (fun s => Real.sqrt (h_res s)) (fun s => Real.sqrt (s * (1 - s)) / (1 + (t ^ 2 - 1) * s)) R₁ hf2 hf3,
      ← cfc_mul (fun s => Real.sqrt (h_res s) * (Real.sqrt (s * (1 - s)) / (1 + (t ^ 2 - 1) * s)))
        (fun s => Real.sqrt (h_res s)) R₁ (hf2.mul hf3) hf2]
    refine cfc_congr fun s hs => ?_
    have hsI := hspec hs
    have hsq1 : Real.sqrt (1 - h_res s) * (s / (1 + (t ^ 2 - 1) * s)) * Real.sqrt (1 - h_res s) =
        (1 - h_res s) * (s / (1 + (t ^ 2 - 1) * s)) := by
      rw [mul_right_comm, Real.mul_self_sqrt (h1h_nn s hsI)]
    have hsq2 : Real.sqrt (h_res s) * (Real.sqrt (s * (1 - s)) / (1 + (t ^ 2 - 1) * s)) * Real.sqrt (h_res s) =
        h_res s * (Real.sqrt (s * (1 - s)) / (1 + (t ^ 2 - 1) * s)) := by
      rw [mul_right_comm, Real.mul_self_sqrt (hh_nn s hsI)]
    rw [hsq1, hsq2, h1h s hsI]
    dsimp only [h_res]
    rw [Real.sqrt_mul hsI.1]
    field_simp [(hden_pos s hsI).ne', (hden_t_pos s hsI).ne']
    rw [Real.sq_sqrt hsI.1]
    ring
  · rw [← inner_self_re_eq_norm_sq]
    have hlhs : ⟪Rt (B.toPMap u), Rt (B.toPMap u)⟫_ℂ =
        ⟪w, (cfc (fun s => Real.sqrt (1 - h_res s)) R₁ * (Rt * Rt) *
          cfc (fun s => Real.sqrt (1 - h_res s)) R₁) w⟫_ℂ := by
      rw [hBu_eq, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
        inner_selfAdjoint_left hRt_sa, inner_selfAdjoint_left hC_sa]
    have hrhs : ⟪(u : ℌ), cfc (fun s : ℝ => s * Real.sqrt (s * (1 - s)) / (1 + (t ^ 2 - 1) * s) ^ 2) R₁ (u : ℌ)⟫_ℂ =
        ⟪w, (cfc (fun s => Real.sqrt (h_res s)) R₁ *
          cfc (fun s : ℝ => s * Real.sqrt (s * (1 - s)) / (1 + (t ^ 2 - 1) * s) ^ 2) R₁ *
          cfc (fun s => Real.sqrt (h_res s)) R₁) w⟫_ℂ := by
      rw [hu_eq, mul_apply_eq_comp, mul_apply_eq_comp, inner_selfAdjoint_left hS_sa]
    rw [hlhs, hrhs]
    congr 2; congr 1
    have hf3 : ContinuousOn (fun s : ℝ => s * Real.sqrt (s * (1 - s)) / (1 + (t ^ 2 - 1) * s) ^ 2) (spectrum ℝ R₁) :=
      (continuousOn_id.mul (by fun_prop)).div
        ((by fun_prop : ContinuousOn (fun s : ℝ => 1 + (t ^ 2 - 1) * s) (spectrum ℝ R₁)).pow 2)
        fun s hs => pow_ne_zero 2 (hden_t_pos s (hspec hs)).ne'
    rw [hRt_eq,
      ← cfc_mul (fun s => s / (1 + (t ^ 2 - 1) * s)) (fun s => s / (1 + (t ^ 2 - 1) * s)) R₁ hrt_cont hrt_cont,
      ← cfc_mul (fun s => Real.sqrt (1 - h_res s))
        (fun s => (s / (1 + (t ^ 2 - 1) * s)) * (s / (1 + (t ^ 2 - 1) * s))) R₁ hf1 (hrt_cont.mul hrt_cont),
      ← cfc_mul (fun s => Real.sqrt (1 - h_res s) * ((s / (1 + (t ^ 2 - 1) * s)) * (s / (1 + (t ^ 2 - 1) * s))))
        (fun s => Real.sqrt (1 - h_res s)) R₁ (hf1.mul (hrt_cont.mul hrt_cont)) hf1,
      ← cfc_mul (fun s => Real.sqrt (h_res s)) (fun s => s * Real.sqrt (s * (1 - s)) / (1 + (t ^ 2 - 1) * s) ^ 2) R₁
        hf2 hf3,
      ← cfc_mul (fun s => Real.sqrt (h_res s) * (s * Real.sqrt (s * (1 - s)) / (1 + (t ^ 2 - 1) * s) ^ 2))
        (fun s => Real.sqrt (h_res s)) R₁ (hf2.mul hf3) hf2]
    refine cfc_congr fun s hs => ?_
    have hsI := hspec hs
    have hsq1 : Real.sqrt (1 - h_res s) * ((s / (1 + (t ^ 2 - 1) * s)) * (s / (1 + (t ^ 2 - 1) * s))) *
        Real.sqrt (1 - h_res s) =
        (1 - h_res s) * (s ^ 2 / (1 + (t ^ 2 - 1) * s) ^ 2) := by
      rw [mul_right_comm, Real.mul_self_sqrt (h1h_nn s hsI), ← sq, div_pow]
    have hsq2 : Real.sqrt (h_res s) * (s * Real.sqrt (s * (1 - s)) / (1 + (t ^ 2 - 1) * s) ^ 2) *
        Real.sqrt (h_res s) =
        h_res s * (s * Real.sqrt (s * (1 - s)) / (1 + (t ^ 2 - 1) * s) ^ 2) := by
      rw [mul_right_comm, Real.mul_self_sqrt (hh_nn s hsI)]
    rw [hsq1, hsq2, h1h s hsI]
    dsimp only [h_res]
    rw [Real.sqrt_mul hsI.1]
    field_simp [(hden_pos s hsI).ne', (hden_t_pos s hsI).ne']
    rw [Real.sq_sqrt hsI.1]
    ring

/-! #### Elementary 1D arctan bounds and improper integrals for `F, G, H` -/

private lemma arctan_le_self_of_nonneg {y : ℝ} (hy : 0 ≤ y) : Real.arctan y ≤ y := by
  have h : ∀ x ∈ interior (Set.Icc (0 : ℝ) y), 0 ≤ deriv (fun t => t - Real.arctan t) x := fun x _ => by
    have hd : HasDerivAt (fun t => t - Real.arctan t) (1 - 1 / (1 + x ^ 2)) x :=
      (hasDerivAt_id x).sub (Real.hasDerivAt_arctan x)
    rw [hd.deriv]
    have hinv : 1 / (1 + x ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
    linarith
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
    (continuous_id.sub Real.continuous_arctan).continuousOn
    (differentiable_id.sub Real.differentiable_arctan).differentiableOn h
  have h0 := hm (Set.left_mem_Icc.mpr hy) (Set.right_mem_Icc.mpr hy) hy
  simp only [Pi.sub_apply, id_eq, Real.arctan_zero, sub_zero] at h0
  linarith

private lemma pi_div_two_sub_arctan_le {y : ℝ} (hy : 0 < y) :
    Real.pi / 2 - Real.arctan y ≤ y⁻¹ := by
  rw [← Real.arctan_inv_of_pos hy]
  exact arctan_le_self_of_nonneg (inv_nonneg.mpr hy.le)

private lemma intervalIntegral_inv_add_sq {a b δ N : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t in δ..N, (a + b * t ^ 2)⁻¹) =
      (Real.sqrt (a * b))⁻¹ *
        (Real.arctan (N * Real.sqrt (b / a)) - Real.arctan (δ * Real.sqrt (b / a))) := by
  set c := Real.sqrt (a / b)
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos ha hb)
  have hc_sq : c ^ 2 = a / b := Real.sq_sqrt (div_nonneg ha.le hb.le)
  have h1 : ∀ t : ℝ, (a + b * t ^ 2)⁻¹ = b⁻¹ * (c ^ 2 + t ^ 2)⁻¹ := fun t => by
    rw [hc_sq]; field_simp [hb.ne']
  simp_rw [h1, intervalIntegral.integral_const_mul, integral_inv_sq_add_sq hc.ne']
  have hinv_c : c⁻¹ = Real.sqrt (b / a) := by
    dsimp only [c]; rw [← Real.sqrt_inv, inv_div]
  have hbc : b⁻¹ * c⁻¹ = (Real.sqrt (a * b))⁻¹ := by
    rw [hinv_c, Real.sqrt_div hb.le, Real.sqrt_mul ha.le]
    have hsb : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hb.le
    have hsb_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
    have hsa_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
    field_simp [hb.ne', hsb_pos.ne', hsa_pos.ne']; linarith
  have hdiv : ∀ t : ℝ, t / c = t * Real.sqrt (b / a) := fun t => by rw [div_eq_mul_inv, hinv_c]
  rw [← mul_assoc, hbc, hdiv N, hdiv δ]

private lemma intervalIntegral_sq_div_add_sq_sq {a b δ N : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t in δ..N, t ^ 2 / (a + b * t ^ 2) ^ 2) =
      (1 / (2 * b)) *
        ((Real.sqrt (a * b))⁻¹ *
            (Real.arctan (N * Real.sqrt (b / a)) - Real.arctan (δ * Real.sqrt (b / a))) -
          (N / (a + b * N ^ 2) - δ / (a + b * δ ^ 2))) := by
  set F : ℝ → ℝ := fun t =>
    (1 / (2 * b)) * ((Real.sqrt (a * b))⁻¹ * Real.arctan (t * Real.sqrt (b / a)) - t / (a + b * t ^ 2))
  have hderiv : ∀ t : ℝ, HasDerivAt F (t ^ 2 / (a + b * t ^ 2) ^ 2) t := fun t => by
    have hden_pos : 0 < a + b * t ^ 2 := by positivity
    have hd1 : HasDerivAt (fun x => x * Real.sqrt (b / a)) (Real.sqrt (b / a)) t := by
      simpa using (hasDerivAt_id t).mul_const (Real.sqrt (b / a))
    have hd_arc : HasDerivAt (fun x => Real.arctan (x * Real.sqrt (b / a)))
        (1 / (1 + (t * Real.sqrt (b / a)) ^ 2) * Real.sqrt (b / a)) t :=
      (Real.hasDerivAt_arctan _).comp t hd1
    have hd_den : HasDerivAt (fun x => a + b * x ^ 2) (0 + b * (2 * t)) t := by
      have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      exact (hasDerivAt_const t a).add (hpow.const_mul b)
    have hd_rat : HasDerivAt (fun x => x / (a + b * x ^ 2))
        ((1 * (a + b * t ^ 2) - t * (0 + b * (2 * t))) / (a + b * t ^ 2) ^ 2) t :=
      (hasDerivAt_id t).div hd_den hden_pos.ne'
    have hdF := ((hd_arc.const_mul (Real.sqrt (a * b))⁻¹).sub hd_rat).const_mul (1 / (2 * b))
    convert hdF using 1
    have hsq1 : (Real.sqrt (b / a)) ^ 2 = b / a := Real.sq_sqrt (div_nonneg hb.le ha.le)
    have hsq2 : Real.sqrt (b / a) / Real.sqrt (a * b) = 1 / a := by
      rw [Real.sqrt_div hb.le, Real.sqrt_mul ha.le]
      have hsa : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
      have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
      have hsa_p : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
      field_simp [ha.ne', hsb.ne', hsa_p.ne']; linarith
    have h1 : (Real.sqrt (a * b))⁻¹ * (1 / (1 + (t * Real.sqrt (b / a)) ^ 2) * Real.sqrt (b / a)) =
        (a + b * t ^ 2)⁻¹ := by
      have hl : (1 + (t * Real.sqrt (b / a)) ^ 2) = (a + b * t ^ 2) / a := by
        rw [mul_pow, hsq1]; field_simp [ha.ne']
      rw [hl, one_div, inv_div]
      calc (Real.sqrt (a * b))⁻¹ * (a / (a + b * t ^ 2) * Real.sqrt (b / a))
          = (Real.sqrt (b / a) / Real.sqrt (a * b)) * (a / (a + b * t ^ 2)) := by ring
        _ = (1 / a) * (a / (a + b * t ^ 2)) := by rw [hsq2]
        _ = (a + b * t ^ 2)⁻¹ := by field_simp [ha.ne', hden_pos.ne']
    rw [h1]; field_simp [hb.ne', hden_pos.ne']; ring
  have hcont : Continuous (fun t : ℝ => t ^ 2 / (a + b * t ^ 2) ^ 2) :=
    (continuous_pow 2).div ((continuous_const.add (continuous_const.mul (continuous_pow 2))).pow 2)
      (fun t => pow_ne_zero 2 (by positivity : (0 : ℝ) < a + b * t ^ 2).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) (hcont.intervalIntegrable δ N)]
  dsimp only [F]; ring

/-- **Resolvent Integral Identity 1**: for `y = (T + 1)⁻¹ u`,
`∫_δ^N (y - t² R_T(t) y) dt → (π / 2) • A y` in norm as `δ → 0⁺` and `N → ∞`. -/
theorem norm_integral_one_sub_sq_mul_shiftedResolvent_sub_le (T : SelfAdjointOperator ℌ)
    (hT0 : T.toPMap.IsSemiboundedBelow 0) (u : ℌ) {δ N : ℝ} (hδ : 0 < δ) (hδN : δ ≤ N) :
    let R₁ := resolvent T.toPMap ((-1 : ℝ) : ℂ)
    let A := sqrtOp T hT0
    ‖(∫ t in δ..N, (R₁ u - (t ^ 2 : ℂ) • shiftedResolvent T.toPMap (t ^ 2) (R₁ u))) -
        ((Real.pi / 2 : ℝ) : ℂ) • A.toPMap ⟨R₁ u, (sqrtOp_apply_resolvent T hT0 u).choose⟩‖ ≤
      (N⁻¹ + δ) * ‖u‖ := by
  intro R₁ A
  have hres1 : ((-1 : ℝ) : ℂ) ∈ operatorResolventSet T.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint hT0 (by norm_num)).1
  have hR1_sa : IsSelfAdjoint R₁ := resolvent_real_isSelfAdjoint T.isSelfAdjoint hres1
  have hspec : spectrum ℝ R₁ ⊆ Set.Icc 0 1 := spectrum_resolvent_neg_one_subset_Icc hT0
  have hden_pos : ∀ p : ℝ × ℝ, p ∈ Set.Icc δ N ×ˢ Set.Icc (0 : ℝ) 1 → 0 < 1 + (p.1 ^ 2 - 1) * p.2 := by
    rintro ⟨t, s⟩ ⟨ht, hs⟩
    have ht0 : 0 < t := lt_of_lt_of_le hδ ht.1
    have h1 : 1 + (t ^ 2 - 1) * s = (1 - s) + t ^ 2 * s := by ring
    rw [h1]
    by_cases hs0 : s = 0
    · subst hs0; norm_num
    · linarith [sub_nonneg.mpr hs.2, mul_pos (sq_pos_of_pos ht0) (lt_of_le_of_ne hs.1 (Ne.symm hs0))]
  set F : ℝ → ℝ → ℝ := fun t s => s * (1 - s) / (1 + (t ^ 2 - 1) * s)
  have hF_cont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Set.Icc δ N ×ˢ Set.Icc 0 1) :=
    ((continuous_snd.mul (continuous_const.sub continuous_snd)).continuousOn).div
      (by fun_prop) (fun p hp => (hden_pos p hp).ne')
  have hterm : ∀ t ∈ Set.Icc δ N,
      R₁ u - (t ^ 2 : ℂ) • shiftedResolvent T.toPMap (t ^ 2) (R₁ u) = cfc (F t) R₁ u := fun t ht => by
    have ht0 : 0 < t := lt_of_lt_of_le hδ ht.1
    rw [shiftedResolvent_sq_eq_cfc T hT0 ht0]
    have h1 : R₁ u - (t ^ 2 : ℂ) • cfc (fun s => s / (1 + (t ^ 2 - 1) * s)) R₁ (R₁ u) =
        (R₁ - (t ^ 2 : ℝ) • (cfc (fun s => s / (1 + (t ^ 2 - 1) * s)) R₁ * R₁)) u := by
      simp only [sub_apply, smul_apply, mul_apply_eq_comp]
      rw [← Complex.ofReal_pow, Complex.coe_smul]
    rw [h1]
    congr 1
    have hct : ContinuousOn (fun s => s / (1 + (t ^ 2 - 1) * s)) (spectrum ℝ R₁) :=
      continuousOn_id.div (by fun_prop) fun s hs => (hden_pos (t, s) ⟨ht, hspec hs⟩).ne'
    have hR1_id : R₁ = cfc (fun s : ℝ => s) R₁ := (cfc_id' ℝ R₁).symm
    conv_lhs => arg 1; rw [hR1_id]
    conv_lhs => arg 2; arg 2; arg 2; rw [hR1_id]
    rw [← cfc_mul (fun s => s / (1 + (t ^ 2 - 1) * s)) (fun s : ℝ => s) R₁ hct continuousOn_id,
      ← cfc_const_mul (t ^ 2) (fun s => (s / (1 + (t ^ 2 - 1) * s)) * s) R₁ (hct.mul continuousOn_id),
      ← cfc_sub (fun s : ℝ => s) (fun s => t ^ 2 * ((s / (1 + (t ^ 2 - 1) * s)) * s)) R₁
        continuousOn_id ((hct.mul continuousOn_id).const_mul (t ^ 2))]
    refine cfc_congr fun s hs => ?_
    have hdp : 1 + (t ^ 2 - 1) * s ≠ 0 := (hden_pos (t, s) ⟨ht, hspec hs⟩).ne'
    dsimp only [F]
    have hnum : s - t ^ 2 * (s / (1 + (t ^ 2 - 1) * s) * s) =
        (s * (1 + (t ^ 2 - 1) * s) - t ^ 2 * s ^ 2) / (1 + (t ^ 2 - 1) * s) := by
      rw [sub_div, mul_div_cancel_right₀ s hdp]; ring
    rw [hnum]; congr 1; ring
  have hint_eq : (∫ t in δ..N, (R₁ u - (t ^ 2 : ℂ) • shiftedResolvent T.toPMap (t ^ 2) (R₁ u))) =
      cfc (fun s => ∫ t in δ..N, F t s) R₁ u := by
    have h1 : (∫ t in δ..N, (R₁ u - (t ^ 2 : ℂ) • shiftedResolvent T.toPMap (t ^ 2) (R₁ u))) =
        ∫ t in δ..N, cfc (F t) R₁ u :=
      intervalIntegral.integral_congr fun t ht => hterm t (by rwa [Set.uIcc_of_le hδN] at ht)
    rw [h1]
    have hint_op : IntervalIntegrable (fun t => cfc (F t) R₁) volume δ N := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hδN]
      exact (continuousOn_cfc_of_continuousOn hR1_sa hspec hδN F hF_cont).integrableOn_Icc
    let evu : (ℌ →L[ℂ] ℌ) →L[ℝ] ℌ :=
      LinearMap.mkContinuous { toFun := fun L => L u, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        ‖u‖ (fun L => by rw [mul_comm]; exact ContinuousLinearMap.le_opNorm L u)
    change (∫ t in δ..N, evu (cfc (F t) R₁)) = evu (cfc (fun s => ∫ t in δ..N, F t s) R₁)
    rw [evu.intervalIntegral_comp_comm hint_op, intervalIntegral_cfc hR1_sa hspec hδN F hF_cont]
  rw [hint_eq, (sqrtOp_apply_resolvent T hT0 u).choose_spec]
  have hpi_smul : ((Real.pi / 2 : ℝ) : ℂ) • cfc (fun s : ℝ => Real.sqrt (s * (1 - s))) R₁ u =
      cfc (fun s : ℝ => (Real.pi / 2) * Real.sqrt (s * (1 - s))) R₁ u := by
    rw [cfc_const_mul (R := ℝ) (Real.pi / 2) (fun s => Real.sqrt (s * (1 - s))) R₁ (by fun_prop)]; rfl
  rw [hpi_smul]
  have hcont_I : ContinuousOn (fun s => ∫ t in δ..N, F t s) (spectrum ℝ R₁) :=
    (continuousOn_intervalIntegral_Icc hδN F hF_cont).mono hspec
  have hsub_app : cfc (fun s => ∫ t in δ..N, F t s) R₁ u -
      cfc (fun s => (Real.pi / 2) * Real.sqrt (s * (1 - s))) R₁ u =
      cfc (fun s => (∫ t in δ..N, F t s) - (Real.pi / 2) * Real.sqrt (s * (1 - s))) R₁ u := by
    rw [cfc_sub (fun s => ∫ t in δ..N, F t s) (fun s => (Real.pi / 2) * Real.sqrt (s * (1 - s))) R₁
      hcont_I (by fun_prop)]; rfl
  rw [hsub_app]
  refine (ContinuousLinearMap.le_opNorm _ u).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg u))
  have hN : 0 < N := lt_of_lt_of_le hδ hδN
  refine norm_cfc_le (by positivity) fun s hs => ?_
  have hsI := hspec hs
  rw [Real.norm_eq_abs]
  by_cases hs0 : s = 0
  · subst hs0
    have hF0 : ∀ t, F t 0 = 0 := fun t => by simp [F]
    simp [hF0]; positivity
  by_cases hs1 : s = 1
  · subst hs1
    have hF1 : ∀ t, F t 1 = 0 := fun t => by simp [F]
    simp [hF1]; positivity
  have hsp : 0 < s := lt_of_le_of_ne hsI.1 (Ne.symm hs0)
  have h1sp : 0 < 1 - s := sub_pos.mpr (lt_of_le_of_ne hsI.2 hs1)
  have hFeval : (∫ t in δ..N, F t s) =
      Real.sqrt (s * (1 - s)) *
        (Real.arctan (N * Real.sqrt (s / (1 - s))) - Real.arctan (δ * Real.sqrt (s / (1 - s)))) := by
    have hrew : ∀ t : ℝ, F t s = (s * (1 - s)) * ((1 - s) + s * t ^ 2)⁻¹ := fun t => by
      dsimp only [F]; rw [div_eq_mul_inv]; congr 2; ring
    simp_rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral_inv_add_sq h1sp hsp]
    rw [← mul_assoc, mul_comm (1 - s) s]
    congr 1
    have hsq : Real.sqrt (s * (1 - s)) * Real.sqrt (s * (1 - s)) = s * (1 - s) :=
      Real.mul_self_sqrt (mul_nonneg hsp.le h1sp.le)
    have hpos : 0 < Real.sqrt (s * (1 - s)) := Real.sqrt_pos.mpr (mul_pos hsp h1sp)
    field_simp [hpos.ne']; linarith
  rw [hFeval]
  have hdiff : Real.sqrt (s * (1 - s)) *
        (Real.arctan (N * Real.sqrt (s / (1 - s))) - Real.arctan (δ * Real.sqrt (s / (1 - s)))) -
      (Real.pi / 2) * Real.sqrt (s * (1 - s)) =
      -(Real.sqrt (s * (1 - s)) *
        ((Real.pi / 2 - Real.arctan (N * Real.sqrt (s / (1 - s)))) +
          Real.arctan (δ * Real.sqrt (s / (1 - s))))) := by ring
  rw [hdiff, abs_neg, abs_of_nonneg]
  · have h1 := pi_div_two_sub_arctan_le (mul_pos hN (Real.sqrt_pos.mpr (div_pos hsp h1sp)))
    have h2 := arctan_le_self_of_nonneg (mul_nonneg hδ.le (Real.sqrt_nonneg (s / (1 - s))))
    have hm1 : Real.sqrt (s * (1 - s)) * (N * Real.sqrt (s / (1 - s)))⁻¹ = N⁻¹ * (1 - s) := by
      rw [Real.sqrt_mul hsp.le, Real.sqrt_div hsp.le]
      have hp1 : 0 < Real.sqrt s := Real.sqrt_pos.mpr hsp
      have hp2 : 0 < Real.sqrt (1 - s) := Real.sqrt_pos.mpr h1sp
      field_simp [hN.ne', hp1.ne', hp2.ne']
      rw [Real.sq_sqrt h1sp.le]
    have hm2 : Real.sqrt (s * (1 - s)) * (δ * Real.sqrt (s / (1 - s))) = δ * s := by
      rw [Real.sqrt_mul hsp.le, Real.sqrt_div hsp.le]
      have hp2 : 0 < Real.sqrt (1 - s) := Real.sqrt_pos.mpr h1sp
      field_simp [hp2.ne']
      rw [Real.sq_sqrt hsp.le]
    calc Real.sqrt (s * (1 - s)) *
          ((Real.pi / 2 - Real.arctan (N * Real.sqrt (s / (1 - s)))) +
            Real.arctan (δ * Real.sqrt (s / (1 - s))))
        ≤ Real.sqrt (s * (1 - s)) * ((N * Real.sqrt (s / (1 - s)))⁻¹ + δ * Real.sqrt (s / (1 - s))) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (Real.sqrt_nonneg _)
      _ = N⁻¹ * (1 - s) + δ * s := by rw [mul_add, hm1, hm2]
      _ ≤ N⁻¹ + δ := by nlinarith [hsI.1, hsI.2, inv_nonneg.mpr hN.le]
  · refine mul_nonneg (Real.sqrt_nonneg _) (add_nonneg ?_ ?_)
    · exact sub_nonneg.mpr (Real.arctan_lt_pi_div_two _).le
    · rw [← Real.arctan_zero]
      exact Real.arctan_mono (mul_nonneg hδ.le (Real.sqrt_nonneg _))

/-- Helper: strong convergence of a uniformly bounded family of bounded operators on a dense
subspace implies strong convergence everywhere. -/
private lemma tendsto_of_dense_uniform_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ι : Type*} {l : Filter ι}
    (T : ι → (H →L[ℂ] H)) (L : H →L[ℂ] H) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ i, ‖T i‖ ≤ M)
    {D : Set H} (hD : Dense D)
    (hconv : ∀ x ∈ D, Tendsto (fun i => T i x) l (𝓝 (L x))) (x : H) :
    Tendsto (fun i => T i x) l (𝓝 (L x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set K := M + ‖L‖ + 1
  have hK : 0 < K := by positivity
  obtain ⟨y, hy_ball, hyD⟩ := Metric.dense_iff.mp hD x (ε / (3 * K)) (by positivity)
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hy_ball
  have hty := Metric.tendsto_nhds.mp (hconv y hyD) (ε / 3) (by positivity)
  refine hty.mono fun i hi => ?_
  rw [dist_eq_norm] at hi ⊢
  have hsplit : T i x - L x = T i (x - y) + (T i y - L y) + L (y - x) := by
    rw [map_sub, map_sub]; abel
  rw [hsplit]
  have h1 : ‖T i (x - y)‖ ≤ M * ‖x - y‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hbd i) (norm_nonneg _))
  have h2 : ‖L (y - x)‖ ≤ ‖L‖ * ‖x - y‖ := by
    rw [norm_sub_rev]; exact ContinuousLinearMap.le_opNorm L _
  calc ‖T i (x - y) + (T i y - L y) + L (y - x)‖
      ≤ ‖T i (x - y)‖ + ‖T i y - L y‖ + ‖L (y - x)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (M + ‖L‖) * ‖x - y‖ + ‖T i y - L y‖ := by linarith
    _ < K * (ε / (3 * K)) + ε / 3 := by
        have h3 : (M + ‖L‖) * ‖x - y‖ < K * (ε / (3 * K)) := by
          calc (M + ‖L‖) * ‖x - y‖ ≤ K * ‖x - y‖ :=
                mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) (norm_nonneg _)
            _ < K * (ε / (3 * K)) := mul_lt_mul_of_pos_left hy_ball hK
        linarith
    _ = 2 * ε / 3 := by field_simp [hK.ne']; ring
    _ < ε := by linarith

/-- Helper: if `f : ℝ → ℝ` is continuous and nonnegative on `(0, ∞)` and `∫_{1/(n+1)}^{n+1} f → L`,
then `IntegrableOn f (Ioi 0)` and `∫ t in Ioi 0, f t = L`. -/
private lemma integrableOn_and_integral_Ioi_of_tendsto_nat {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ioi 0)) (hf_nn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ f t)
    {L : ℝ}
    (hlim : Tendsto (fun n : ℕ => ∫ t in (((n : ℝ) + 1)⁻¹)..((n : ℝ) + 1), f t) atTop (𝓝 L)) :
    IntegrableOn f (Set.Ioi 0) ∧ (∫ t in Set.Ioi 0, f t) = L := by
  have ha_pos : ∀ n : ℕ, (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := fun n => by positivity
  have hab : ∀ n : ℕ, ((n : ℝ) + 1)⁻¹ ≤ (n : ℝ) + 1 := fun n => by
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    linarith
  have hIoc_eq : ∀ n : ℕ,
      (∫ t in Set.Ioc (((n : ℝ) + 1)⁻¹) ((n : ℝ) + 1), f t) =
        ∫ t in (((n : ℝ) + 1)⁻¹)..((n : ℝ) + 1), f t := fun n =>
    (intervalIntegral.integral_of_le (hab n)).symm
  have hsub : ∀ n : ℕ, Set.Icc (((n : ℝ) + 1)⁻¹) ((n : ℝ) + 1) ⊆ Set.Ioi (0 : ℝ) := fun n t ht =>
    lt_of_lt_of_le (ha_pos n) ht.1
  have hint_n : ∀ n : ℕ, IntegrableOn f (Set.Ioc (((n : ℝ) + 1)⁻¹) ((n : ℝ) + 1)) := fun n =>
    (hf_cont.mono (hsub n)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hset_mono : Monotone (fun n : ℕ => Set.Ioc (((n : ℝ) + 1)⁻¹) ((n : ℝ) + 1)) := by
    intro m n hmn t ht
    have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    exact ⟨lt_of_le_of_lt (inv_anti₀ (by positivity) hmn') ht.1, ht.2.trans hmn'⟩
  have hunion : (⋃ n : ℕ, Set.Ioc (((n : ℝ) + 1)⁻¹) ((n : ℝ) + 1)) = Set.Ioi (0 : ℝ) := by
    ext t; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro ⟨n, h1, _⟩; exact lt_trans (ha_pos n) h1
    · intro ht
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt t⁻¹
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt t
      refine ⟨max N₁ N₂, ?_, ?_⟩
      · have h1 : t⁻¹ < ((max N₁ N₂ : ℕ) : ℝ) + 1 :=
          lt_of_lt_of_le hN₁ (by exact_mod_cast (le_max_left N₁ N₂).trans (Nat.le_succ _))
        exact (inv_lt_comm₀ ht (by positivity)).mp h1
      · exact le_of_lt (lt_of_lt_of_le hN₂ (by exact_mod_cast (le_max_right N₁ N₂).trans (Nat.le_succ _)))
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)) :=
    hf_cont.aestronglyMeasurable measurableSet_Ioi
  have hlint_n : ∀ n : ℕ,
      (∫⁻ t in Set.Ioc (((n : ℝ) + 1)⁻¹) ((n : ℝ) + 1), ENNReal.ofReal (f t)) =
        ENNReal.ofReal (∫ t in (((n : ℝ) + 1)⁻¹)..((n : ℝ) + 1), f t) := fun n => by
    rw [← hIoc_eq n, ofReal_integral_eq_lintegral_ofReal (hint_n n)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => hf_nn t (lt_trans (ha_pos n) ht.1))]
  have hlint_eq : (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (f t)) = ENNReal.ofReal L := by
    have hsup := setLIntegral_iUnion_of_directed (μ := volume) (fun t => ENNReal.ofReal (f t)) hset_mono.directed_le
    rw [hunion] at hsup
    rw [hsup]
    have hmono_int : Monotone (fun n : ℕ => ∫ t in (((n : ℝ) + 1)⁻¹)..((n : ℝ) + 1), f t) := by
      intro m n hmn
      dsimp only
      rw [← hIoc_eq m, ← hIoc_eq n]
      exact setIntegral_mono_set (hint_n n)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => hf_nn t (lt_trans (ha_pos n) ht.1))
        (Eventually.of_forall (hset_mono hmn))
    have htend_enn : Tendsto (fun n : ℕ => ∫⁻ t in Set.Ioc (((n : ℝ) + 1)⁻¹) ((n : ℝ) + 1), ENNReal.ofReal (f t))
        atTop (𝓝 (ENNReal.ofReal L)) := by
      simp_rw [hlint_n]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
    have hmono_enn : Monotone (fun n : ℕ => ∫⁻ t in Set.Ioc (((n : ℝ) + 1)⁻¹) ((n : ℝ) + 1), ENNReal.ofReal (f t)) := by
      intro m n hmn; dsimp only; simp_rw [hlint_n]; exact ENNReal.ofReal_le_ofReal (hmono_int hmn)
    exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_enn) htend_enn
  have hint : IntegrableOn f (Set.Ioi 0) := by
    refine ⟨hf_meas, ?_⟩
    have hnorm_eq : (∫⁻ t in Set.Ioi (0 : ℝ), ‖f t‖ₑ) = ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (f t) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [Real.enorm_eq_ofReal (hf_nn t ht)]
    rw [hasFiniteIntegral_iff_enorm, hnorm_eq, hlint_eq]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hL_nn : 0 ≤ L := ge_of_tendsto hlim (Eventually.of_forall fun n => by
    rw [← hIoc_eq n]
    exact setIntegral_nonneg measurableSet_Ioc fun t ht => hf_nn t (lt_trans (ha_pos n) ht.1))
  have h1 := ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => hf_nn t ht)
  rw [hlint_eq] at h1
  have hint_nn : 0 ≤ ∫ t in Set.Ioi (0 : ℝ), f t :=
    setIntegral_nonneg measurableSet_Ioi fun t ht => hf_nn t ht
  exact (ENNReal.ofReal_eq_ofReal_iff hint_nn hL_nn).mp h1

private lemma sqrt_div_mul_prod_le_one {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    Real.sqrt (s / (1 - s)) * (s * (1 - s)) ≤ 1 ∧ (Real.sqrt (s / (1 - s)))⁻¹ * (s * (1 - s)) ≤ 1 := by
  have hsp := hs.1
  have h1sp : 0 < 1 - s := sub_pos.mpr hs.2
  have hs_le : Real.sqrt s ≤ 1 := Real.sqrt_le_one.mpr hs.2.le
  have h1s_le : Real.sqrt (1 - s) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  constructor
  · rw [Real.sqrt_div hsp.le]
    have hsimp : Real.sqrt s / Real.sqrt (1 - s) * (s * (1 - s)) = s * Real.sqrt s * Real.sqrt (1 - s) := by
      have hsq := Real.mul_self_sqrt h1sp.le
      field_simp [(Real.sqrt_pos.mpr h1sp).ne']; linarith
    rw [hsimp]
    calc s * Real.sqrt s * Real.sqrt (1 - s) ≤ 1 * 1 * 1 :=
          mul_le_mul (mul_le_mul hs.2.le hs_le (Real.sqrt_nonneg _) zero_le_one)
            h1s_le (Real.sqrt_nonneg _) (by norm_num)
      _ = 1 := by ring
  · rw [Real.sqrt_div hsp.le, inv_div]
    have hsimp : Real.sqrt (1 - s) / Real.sqrt s * (s * (1 - s)) = (1 - s) * Real.sqrt (1 - s) * Real.sqrt s := by
      have hsq := Real.mul_self_sqrt hsp.le
      field_simp [(Real.sqrt_pos.mpr hsp).ne']; linarith
    rw [hsimp]
    calc (1 - s) * Real.sqrt (1 - s) * Real.sqrt s ≤ 1 * 1 * 1 :=
          mul_le_mul (mul_le_mul (by linarith) h1s_le (Real.sqrt_nonneg _) zero_le_one)
            hs_le (Real.sqrt_nonneg _) (by norm_num)
      _ = 1 := by ring

private lemma resolvent_mul_one_sub_eq_cfc {R₁ : ℌ →L[ℂ] ℌ} (hR1_sa : IsSelfAdjoint R₁) :
    R₁ * (1 - R₁) = cfc (fun s : ℝ => s * (1 - s)) R₁ := by
  rw [cfc_mul (fun s : ℝ => s) (fun s : ℝ => 1 - s) R₁ continuousOn_id (by fun_prop),
    cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun s : ℝ => s) R₁ continuousOn_const continuousOn_id,
    cfc_const_one ℝ R₁, cfc_id' ℝ R₁]

private lemma cfc_sub_const_mul_resolvent {R₁ : ℌ →L[ℂ] ℌ} (hR1_sa : IsSelfAdjoint R₁)
    (g : ℝ → ℝ) (hg : ContinuousOn g (spectrum ℝ R₁)) (c : ℝ) (w : ℌ) :
    cfc g R₁ ((R₁ * (1 - R₁)) w) - (c • (1 : ℌ →L[ℂ] ℌ)) ((R₁ * (1 - R₁)) w) =
      cfc (fun s : ℝ => (g s - c) * (s * (1 - s))) R₁ w := by
  have h1 : (cfc g R₁ - c • (1 : ℌ →L[ℂ] ℌ)) * (R₁ * (1 - R₁)) =
      cfc (fun s : ℝ => (g s - c) * (s * (1 - s))) R₁ := by
    rw [resolvent_mul_one_sub_eq_cfc hR1_sa]
    have hc : c • (1 : ℌ →L[ℂ] ℌ) = cfc (fun _ : ℝ => c) R₁ := by
      rw [cfc_const (R := ℝ) c R₁]; rfl
    rw [hc, ← cfc_sub g (fun _ : ℝ => c) R₁ hg continuousOn_const,
      ← cfc_mul (fun s => g s - c) (fun s => s * (1 - s)) R₁ (hg.sub continuousOn_const) (by fun_prop)]
  rw [← h1]
  simp

/-- **Resolvent Integral Identity 2**: for `T ≥ 0` with `T.kerSub = ⊥`, `A := sqrtOp T`, and any
`u ∈ D(A^{1/2})`:
`∫_0^∞ Re ⟪A^{1/2} u, R_T(t) (A^{1/2} u)⟫ dt = (π / 2) ‖u‖²`. -/
theorem integrableOn_and_integral_inner_shiftedResolvent_sqrtOp (T : SelfAdjointOperator ℌ)
    (hT0 : T.toPMap.IsSemiboundedBelow 0) (hker : T.kerSub = ⊥)
    (u : (sqrtOp (sqrtOp T hT0) (sqrtOp_isSemiboundedBelow_zero T hT0)).toPMap.domain) :
    let B := sqrtOp (sqrtOp T hT0) (sqrtOp_isSemiboundedBelow_zero T hT0)
    IntegrableOn (fun t : ℝ => (⟪B.toPMap u, shiftedResolvent T.toPMap (t ^ 2) (B.toPMap u)⟫_ℂ).re) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0 : ℝ), (⟪B.toPMap u, shiftedResolvent T.toPMap (t ^ 2) (B.toPMap u)⟫_ℂ).re) =
      (Real.pi / 2) * ‖(u : ℌ)‖ ^ 2 := by
  intro B
  set R₁ := resolvent T.toPMap ((-1 : ℝ) : ℂ)
  have hres1 : ((-1 : ℝ) : ℂ) ∈ operatorResolventSet T.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint hT0 (by norm_num)).1
  have hR1_sa : IsSelfAdjoint R₁ := resolvent_real_isSelfAdjoint T.isSelfAdjoint hres1
  have hspec : spectrum ℝ R₁ ⊆ Set.Icc 0 1 := spectrum_resolvent_neg_one_subset_Icc hT0
  have hf_cont : ContinuousOn (fun t : ℝ => (⟪B.toPMap u, shiftedResolvent T.toPMap (t ^ 2) (B.toPMap u)⟫_ℂ).re) (Set.Ioi 0) :=
    Complex.continuous_re.comp_continuousOn
      (continuousOn_const.inner ((ContinuousLinearMap.apply ℂ ℌ (B.toPMap u)).continuous.comp_continuousOn
        (continuousOn_shiftedResolvent_sq T hT0)))
  have hf_nn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ (⟪B.toPMap u, shiftedResolvent T.toPMap (t ^ 2) (B.toPMap u)⟫_ℂ).re := fun t ht => by
    have hlt : -(t ^ 2) < 0 := neg_lt_zero.mpr (sq_pos_of_pos (Set.mem_Ioi.mp ht))
    have hnn := resolvent_real_nonneg T.isSelfAdjoint hT0 hlt
    exact inner_re_nonneg_of_nonneg (by simpa [shiftedResolvent] using hnn) (B.toPMap u)
  set a : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  set b : ℕ → ℝ := fun n => (n : ℝ) + 1
  have ha_pos : ∀ n, 0 < a n := fun n => by positivity
  have hab : ∀ n, a n ≤ b n := fun n => by
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    dsimp only [a, b]; linarith
  set K : ℝ → ℝ → ℝ := fun t s => Real.sqrt (s * (1 - s)) / (1 + (t ^ 2 - 1) * s)
  have hK_cont : ∀ n : ℕ, ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2) (Set.Icc (a n) (b n) ×ˢ Set.Icc 0 1) := fun n =>
    (by fun_prop : ContinuousOn (fun p : ℝ × ℝ => Real.sqrt (p.2 * (1 - p.2))) _).div (by fun_prop) fun ⟨t, s⟩ ⟨ht, hs⟩ => by
      have ht0 : 0 < t := lt_of_lt_of_le (ha_pos n) ht.1
      have h1 : 1 + (t ^ 2 - 1) * s = (1 - s) + t ^ 2 * s := by ring
      rw [h1]
      by_cases hs0 : s = 0
      · subst hs0; norm_num
      · exact (by linarith [sub_nonneg.mpr hs.2, mul_pos (sq_pos_of_pos ht0) (lt_of_le_of_ne hs.1 (Ne.symm hs0))] : (0 : ℝ) < _).ne'
  set Gn : ℕ → ℝ → ℝ := fun n s => ∫ t in a n..b n, K t s
  have hGn_eval : ∀ n s, s ∈ Set.Ioo (0 : ℝ) 1 →
      Gn n s = Real.arctan (b n * Real.sqrt (s / (1 - s))) - Real.arctan (a n * Real.sqrt (s / (1 - s))) := by
    intro n s hs
    have hsp : 0 < s := hs.1
    have h1sp : 0 < 1 - s := sub_pos.mpr hs.2
    have hrew : ∀ t : ℝ, K t s = Real.sqrt (s * (1 - s)) * ((1 - s) + s * t ^ 2)⁻¹ := fun t => by
      dsimp only [K]; rw [div_eq_mul_inv]; congr 2; ring
    dsimp only [Gn]
    simp_rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral_inv_add_sq h1sp hsp]
    rw [← mul_assoc, mul_comm (1 - s) s, mul_inv_cancel₀ (Real.sqrt_pos.mpr (mul_pos hsp h1sp)).ne', one_mul]
  have hGn_bd : ∀ n s, s ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ Gn n s ∧ Gn n s ≤ Real.pi / 2 := by
    intro n s hs
    by_cases hs0 : s = 0
    · subst hs0; simp [Gn, K]; positivity
    by_cases hs1 : s = 1
    · subst hs1; simp [Gn, K]; positivity
    have hsIoo : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hs1⟩
    rw [hGn_eval n s hsIoo]
    refine ⟨sub_nonneg.mpr (Real.arctan_mono (mul_le_mul_of_nonneg_right (hab n) (Real.sqrt_nonneg _))), ?_⟩
    have h1 := (Real.arctan_lt_pi_div_two (b n * Real.sqrt (s / (1 - s)))).le
    have h2 : 0 ≤ Real.arctan (a n * Real.sqrt (s / (1 - s))) := by
      rw [← Real.arctan_zero]; exact Real.arctan_mono (mul_nonneg (ha_pos n).le (Real.sqrt_nonneg _))
    linarith
  have hint_n_eq : ∀ n : ℕ,
      (∫ t in a n..b n, (⟪B.toPMap u, shiftedResolvent T.toPMap (t ^ 2) (B.toPMap u)⟫_ℂ).re) =
        (⟪(u : ℌ), cfc (Gn n) R₁ (u : ℌ)⟫_ℂ).re := fun n => by
    have hcongr : (∫ t in a n..b n, (⟪B.toPMap u, shiftedResolvent T.toPMap (t ^ 2) (B.toPMap u)⟫_ℂ).re) =
        ∫ t in a n..b n, (⟪(u : ℌ), cfc (K t) R₁ (u : ℌ)⟫_ℂ).re := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (hab n)] at ht
      exact (inner_and_norm_shiftedResolvent_sqrtOp T hT0 u (lt_of_lt_of_le (ha_pos n) ht.1)).1
    rw [hcongr]
    exact intervalIntegral_inner_re_cfc hR1_sa hspec (hab n) K (hK_cont n) (u : ℌ)
  have hstrong : Tendsto (fun n => cfc (Gn n) R₁ (u : ℌ)) atTop
      (𝓝 (((Real.pi / 2 : ℝ) • (1 : ℌ →L[ℂ] ℌ)) (u : ℌ))) := by
    have hpi_nn : (0 : ℝ) ≤ Real.pi / 2 := by positivity
    refine tendsto_of_dense_uniform_bound (fun n => cfc (Gn n) R₁) ((Real.pi / 2 : ℝ) • 1) hpi_nn
      (fun n => norm_cfc_le hpi_nn fun s hs => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hGn_bd n s (hspec hs)).1]; exact (hGn_bd n s (hspec hs)).2)
      (dense_range_resolvent_mul_one_sub hT0 hker) ?_ (u : ℌ)
    rintro _ ⟨w, rfl⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hprod_le : ∀ n : ℕ,
        ‖cfc (Gn n) R₁ ((R₁ * (1 - R₁)) w) - ((Real.pi / 2 : ℝ) • (1 : ℌ →L[ℂ] ℌ)) ((R₁ * (1 - R₁)) w)‖ ≤
          (2 / ((n : ℝ) + 1)) * ‖w‖ := fun n => by
      have hGn_cont : ContinuousOn (Gn n) (spectrum ℝ R₁) :=
        (continuousOn_intervalIntegral_Icc (hab n) K (hK_cont n)).mono hspec
      rw [cfc_sub_const_mul_resolvent hR1_sa (Gn n) hGn_cont (Real.pi / 2) w]
      refine (ContinuousLinearMap.le_opNorm _ w).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg w))
      refine norm_cfc_le (by positivity) fun s hs => ?_
      have hsI := hspec hs
      rw [Real.norm_eq_abs]
      by_cases hs0 : s = 0
      · subst hs0; simp; positivity
      by_cases hs1 : s = 1
      · subst hs1; simp; positivity
      have hsIoo : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hsI.1 (Ne.symm hs0), lt_of_le_of_ne hsI.2 hs1⟩
      have hsp := hsIoo.1
      have h1sp : 0 < 1 - s := sub_pos.mpr hsIoo.2
      rw [abs_mul, abs_of_nonneg (mul_nonneg hsI.1 h1sp.le), hGn_eval n s hsIoo]
      have hneg : Real.arctan (b n * Real.sqrt (s / (1 - s))) - Real.arctan (a n * Real.sqrt (s / (1 - s))) -
          Real.pi / 2 =
          -((Real.pi / 2 - Real.arctan (b n * Real.sqrt (s / (1 - s)))) +
            Real.arctan (a n * Real.sqrt (s / (1 - s)))) := by ring
      rw [hneg, abs_neg, abs_of_nonneg]
      · have h1 := pi_div_two_sub_arctan_le (mul_pos (by positivity : 0 < b n) (Real.sqrt_pos.mpr (div_pos hsp h1sp)))
        have h2 := arctan_le_self_of_nonneg (mul_nonneg (ha_pos n).le (Real.sqrt_nonneg (s / (1 - s))))
        obtain ⟨hsq_s, hinv_s⟩ := sqrt_div_mul_prod_le_one hsIoo
        calc ((Real.pi / 2 - Real.arctan (b n * Real.sqrt (s / (1 - s)))) +
              Real.arctan (a n * Real.sqrt (s / (1 - s)))) * (s * (1 - s))
            ≤ ((b n * Real.sqrt (s / (1 - s)))⁻¹ + a n * Real.sqrt (s / (1 - s))) * (s * (1 - s)) :=
              mul_le_mul_of_nonneg_right (add_le_add h1 h2) (mul_nonneg hsI.1 h1sp.le)
          _ = (b n)⁻¹ * ((Real.sqrt (s / (1 - s)))⁻¹ * (s * (1 - s))) +
              a n * (Real.sqrt (s / (1 - s)) * (s * (1 - s))) := by rw [mul_inv]; ring
          _ ≤ ((n : ℝ) + 1)⁻¹ * 1 + ((n : ℝ) + 1)⁻¹ * 1 :=
              add_le_add (mul_le_mul_of_nonneg_left hinv_s (by positivity))
                (mul_le_mul_of_nonneg_left hsq_s (by positivity))
          _ = 2 / ((n : ℝ) + 1) := by ring
      · exact add_nonneg (sub_nonneg.mpr (Real.arctan_lt_pi_div_two _).le)
          (by rw [← Real.arctan_zero]; exact Real.arctan_mono (mul_nonneg (ha_pos n).le (Real.sqrt_nonneg _)))
    have htend0 : Tendsto (fun n : ℕ => (2 / ((n : ℝ) + 1)) * ‖w‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [div_eq_mul_inv] using (h1.const_mul 2).mul_const ‖w‖
    refine (Metric.tendsto_nhds.mp htend0 ε hε).mono fun n hn => ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn
    rw [dist_eq_norm]
    exact (hprod_le n).trans_lt hn
  have hlim : Tendsto (fun n : ℕ => ∫ t in a n..b n,
      (⟪B.toPMap u, shiftedResolvent T.toPMap (t ^ 2) (B.toPMap u)⟫_ℂ).re) atTop
      (𝓝 ((Real.pi / 2) * ‖(u : ℌ)‖ ^ 2)) := by
    simp_rw [hint_n_eq]
    have h1 := (Complex.continuous_re.continuousAt.tendsto).comp
      ((tendsto_const_nhds (x := (u : ℌ))).inner hstrong)
    have heq : (⟪(u : ℌ), ((Real.pi / 2 : ℝ) • (1 : ℌ →L[ℂ] ℌ)) (u : ℌ)⟫_ℂ).re =
        (Real.pi / 2) * ‖(u : ℌ)‖ ^ 2 := by
      change (⟪(u : ℌ), ((Real.pi / 2 : ℝ) : ℂ) • (u : ℌ)⟫_ℂ).re = _
      rw [inner_smul_right, Complex.re_ofReal_mul, inner_self_re_eq_norm_sq]
    rwa [heq] at h1
  exact integrableOn_and_integral_Ioi_of_tendsto_nat hf_cont hf_nn hlim

private lemma arctan_sub_rat_nonneg {y : ℝ} (hy : 0 ≤ y) : y / (1 + y ^ 2) ≤ Real.arctan y := by
  have hderiv : ∀ x ∈ interior (Set.Icc (0 : ℝ) y),
      0 ≤ deriv (fun r => Real.arctan r - r / (1 + r ^ 2)) x := fun x _ => by
    have hd1 : HasDerivAt (fun r => Real.arctan r) (1 / (1 + x ^ 2)) x := Real.hasDerivAt_arctan x
    have hd_den : HasDerivAt (fun r : ℝ => 1 + r ^ 2) (0 + 2 * x) x := by
      have hpow : HasDerivAt (fun r : ℝ => r ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      exact (hasDerivAt_const x (1 : ℝ)).add hpow
    have hd2 : HasDerivAt (fun r => r / (1 + r ^ 2))
        ((1 * (1 + x ^ 2) - x * (0 + 2 * x)) / (1 + x ^ 2) ^ 2) x :=
      (hasDerivAt_id x).div hd_den (by positivity : (0 : ℝ) < 1 + x ^ 2).ne'
    have hsub : HasDerivAt (fun r => Real.arctan r - r / (1 + r ^ 2))
        (1 / (1 + x ^ 2) - (1 * (1 + x ^ 2) - x * (0 + 2 * x)) / (1 + x ^ 2) ^ 2) x :=
      hd1.sub hd2
    rw [hsub.deriv]
    have hsimp : 1 / (1 + x ^ 2) - (1 * (1 + x ^ 2) - x * (0 + 2 * x)) / (1 + x ^ 2) ^ 2 =
        2 * x ^ 2 / (1 + x ^ 2) ^ 2 := by field_simp [(by positivity : (0 : ℝ) < 1 + x ^ 2).ne']; ring
    rw [hsimp]; positivity
  have hcont : Continuous (fun r : ℝ => Real.arctan r - r / (1 + r ^ 2)) :=
    Real.continuous_arctan.sub (continuous_id.div (by fun_prop) fun r => (by positivity : (0 : ℝ) < 1 + r ^ 2).ne')
  have hdiff : Differentiable ℝ (fun r : ℝ => Real.arctan r - r / (1 + r ^ 2)) :=
    Real.differentiable_arctan.sub (differentiable_id.div (by fun_prop) fun r => (by positivity : (0 : ℝ) < 1 + r ^ 2).ne')
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 y) hcont.continuousOn hdiff.differentiableOn hderiv
  have h0 := hm (Set.left_mem_Icc.mpr hy) (Set.right_mem_Icc.mpr hy) hy
  dsimp only at h0
  rw [Real.arctan_zero, zero_div, sub_zero] at h0
  linarith

private lemma Hn_diff_bound (n : ℕ) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    let a : ℝ := ((n : ℝ) + 1)⁻¹
    let b : ℝ := (n : ℝ) + 1
    let val : ℝ := (1 / 2) *
      ((Real.arctan (b * Real.sqrt (s / (1 - s))) - Real.arctan (a * Real.sqrt (s / (1 - s)))) -
        Real.sqrt (s * (1 - s)) * (b / ((1 - s) + s * b ^ 2) - a / ((1 - s) + s * a ^ 2)))
    val ≤ Real.pi / 4 ∧ |val - Real.pi / 4| * (s * (1 - s)) ≤ 4 / ((n : ℝ) + 1) := by
  intro a b val
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have hsp := hs.1
  have h1sp : 0 < 1 - s := sub_pos.mpr hs.2
  have hrat : ∀ t : ℝ, Real.sqrt (s * (1 - s)) * (t / ((1 - s) + s * t ^ 2)) =
      (t * Real.sqrt (s / (1 - s))) / (1 + (t * Real.sqrt (s / (1 - s))) ^ 2) := fun t => by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hsp.le h1sp.le), Real.sqrt_mul hsp.le, Real.sqrt_div hsp.le]
    have h1sq : Real.sqrt (1 - s) ^ 2 = 1 - s := Real.sq_sqrt h1sp.le
    have hd1 : (0 : ℝ) < (1 - s) + s * t ^ 2 := by positivity
    have hd2 : (0 : ℝ) < 1 + t ^ 2 * (s / (1 - s)) := by positivity
    field_simp [h1sp.ne', (Real.sqrt_pos.mpr h1sp).ne', hd1.ne', hd2.ne']
    rw [h1sq]
  constructor
  · have ha_ge := arctan_sub_rat_nonneg (mul_nonneg ha_pos.le (Real.sqrt_nonneg (s / (1 - s))))
    rw [← hrat a] at ha_ge
    have hb_le : Real.arctan (b * Real.sqrt (s / (1 - s))) ≤ Real.pi / 2 :=
      (Real.arctan_lt_pi_div_two _).le
    have hb_nn : 0 ≤ Real.sqrt (s * (1 - s)) * (b / ((1 - s) + s * b ^ 2)) := by positivity
    dsimp only [val]
    have hexp : Real.sqrt (s * (1 - s)) * (b / ((1 - s) + s * b ^ 2) - a / ((1 - s) + s * a ^ 2)) =
        Real.sqrt (s * (1 - s)) * (b / ((1 - s) + s * b ^ 2)) -
        Real.sqrt (s * (1 - s)) * (a / ((1 - s) + s * a ^ 2)) := by ring
    rw [hexp]
    linarith
  · have h1 := pi_div_two_sub_arctan_le (mul_pos hb_pos (Real.sqrt_pos.mpr (div_pos hsp h1sp)))
    have h2 := arctan_le_self_of_nonneg (mul_nonneg ha_pos.le (Real.sqrt_nonneg (s / (1 - s))))
    obtain ⟨hsq_s, hinv_s⟩ := sqrt_div_mul_prod_le_one hs
    have hsqrt_le : Real.sqrt (s * (1 - s)) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [hs.1, hs.2])
    have hb_term : Real.sqrt (s * (1 - s)) * (b / ((1 - s) + s * b ^ 2)) * (s * (1 - s)) ≤ ((n : ℝ) + 1)⁻¹ := by
      have hden : s * b ^ 2 ≤ (1 - s) + s * b ^ 2 := le_add_of_nonneg_left h1sp.le
      calc Real.sqrt (s * (1 - s)) * (b / ((1 - s) + s * b ^ 2)) * (s * (1 - s))
          ≤ 1 * (b / (s * b ^ 2)) * (s * 1) := by
            have hdiv : b / ((1 - s) + s * b ^ 2) ≤ b / (s * b ^ 2) :=
              div_le_div_of_nonneg_left hb_pos.le (by positivity) hden
            exact mul_le_mul (mul_le_mul hsqrt_le hdiv (by positivity) zero_le_one)
              (mul_le_mul_of_nonneg_left (by linarith) hsp.le) (by positivity) (by positivity)
        _ = ((n : ℝ) + 1)⁻¹ := by dsimp only [b]; field_simp [hsp.ne', hb_pos.ne']
    have ha_term : Real.sqrt (s * (1 - s)) * (a / ((1 - s) + s * a ^ 2)) * (s * (1 - s)) ≤ ((n : ℝ) + 1)⁻¹ := by
      have hden : 1 - s ≤ (1 - s) + s * a ^ 2 := le_add_of_nonneg_right (by positivity)
      calc Real.sqrt (s * (1 - s)) * (a / ((1 - s) + s * a ^ 2)) * (s * (1 - s))
          ≤ 1 * (a / (1 - s)) * (1 * (1 - s)) := by
            have hdiv : a / ((1 - s) + s * a ^ 2) ≤ a / (1 - s) :=
              div_le_div_of_nonneg_left ha_pos.le h1sp hden
            exact mul_le_mul (mul_le_mul hsqrt_le hdiv (by positivity) zero_le_one)
              (mul_le_mul_of_nonneg_right hs.2.le h1sp.le) (by positivity) (by positivity)
        _ = ((n : ℝ) + 1)⁻¹ := by dsimp only [a]; field_simp [h1sp.ne']
    have htri : |val - Real.pi / 4| ≤
        (1 / 2) * ((Real.pi / 2 - Real.arctan (b * Real.sqrt (s / (1 - s)))) +
          Real.arctan (a * Real.sqrt (s / (1 - s))) +
          Real.sqrt (s * (1 - s)) * (b / ((1 - s) + s * b ^ 2)) +
          Real.sqrt (s * (1 - s)) * (a / ((1 - s) + s * a ^ 2))) := by
      have hrew : val - Real.pi / 4 =
          (1 / 2) * (-(Real.pi / 2 - Real.arctan (b * Real.sqrt (s / (1 - s)))) -
            Real.arctan (a * Real.sqrt (s / (1 - s))) -
            Real.sqrt (s * (1 - s)) * (b / ((1 - s) + s * b ^ 2)) +
            Real.sqrt (s * (1 - s)) * (a / ((1 - s) + s * a ^ 2))) := by dsimp only [val]; ring
      rw [hrew, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hp1 : 0 ≤ Real.pi / 2 - Real.arctan (b * Real.sqrt (s / (1 - s))) :=
        sub_nonneg.mpr (Real.arctan_lt_pi_div_two _).le
      have hp2 : 0 ≤ Real.arctan (a * Real.sqrt (s / (1 - s))) := by
        rw [← Real.arctan_zero]; exact Real.arctan_mono (mul_nonneg ha_pos.le (Real.sqrt_nonneg _))
      have hp3 : 0 ≤ Real.sqrt (s * (1 - s)) * (b / ((1 - s) + s * b ^ 2)) := by positivity
      have hp4 : 0 ≤ Real.sqrt (s * (1 - s)) * (a / ((1 - s) + s * a ^ 2)) := by positivity
      rw [abs_le]; constructor <;> linarith
    have hb1 : (Real.pi / 2 - Real.arctan (b * Real.sqrt (s / (1 - s)))) * (s * (1 - s)) ≤ ((n : ℝ) + 1)⁻¹ := by
      calc _ ≤ (b * Real.sqrt (s / (1 - s)))⁻¹ * (s * (1 - s)) :=
            mul_le_mul_of_nonneg_right h1 (mul_nonneg hsp.le h1sp.le)
        _ = b⁻¹ * ((Real.sqrt (s / (1 - s)))⁻¹ * (s * (1 - s))) := by rw [mul_inv]; ring
        _ ≤ ((n : ℝ) + 1)⁻¹ * 1 := mul_le_mul_of_nonneg_left hinv_s (by positivity)
        _ = ((n : ℝ) + 1)⁻¹ := mul_one _
    have ha1 : Real.arctan (a * Real.sqrt (s / (1 - s))) * (s * (1 - s)) ≤ ((n : ℝ) + 1)⁻¹ := by
      calc _ ≤ (a * Real.sqrt (s / (1 - s))) * (s * (1 - s)) :=
            mul_le_mul_of_nonneg_right h2 (mul_nonneg hsp.le h1sp.le)
        _ = a * (Real.sqrt (s / (1 - s)) * (s * (1 - s))) := by ring
        _ ≤ ((n : ℝ) + 1)⁻¹ * 1 := mul_le_mul_of_nonneg_left hsq_s (by positivity)
        _ = ((n : ℝ) + 1)⁻¹ := mul_one _
    have hmul := mul_le_mul_of_nonneg_right htri (mul_nonneg hsp.le h1sp.le)
    have hdist : (1 / 2) * ((Real.pi / 2 - Real.arctan (b * Real.sqrt (s / (1 - s)))) +
          Real.arctan (a * Real.sqrt (s / (1 - s))) +
          Real.sqrt (s * (1 - s)) * (b / ((1 - s) + s * b ^ 2)) +
          Real.sqrt (s * (1 - s)) * (a / ((1 - s) + s * a ^ 2))) * (s * (1 - s)) =
        (1 / 2) * ((Real.pi / 2 - Real.arctan (b * Real.sqrt (s / (1 - s)))) * (s * (1 - s)) +
          Real.arctan (a * Real.sqrt (s / (1 - s))) * (s * (1 - s)) +
          Real.sqrt (s * (1 - s)) * (b / ((1 - s) + s * b ^ 2)) * (s * (1 - s)) +
          Real.sqrt (s * (1 - s)) * (a / ((1 - s) + s * a ^ 2)) * (s * (1 - s))) := by ring
    rw [hdist] at hmul
    have hpos_inv : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    rw [show 4 / ((n : ℝ) + 1) = 4 * ((n : ℝ) + 1)⁻¹ from div_eq_mul_inv _ _]
    linarith

/-- **Resolvent Integral Identity 3**: for `T ≥ 0` with `T.kerSub = ⊥`, `A := sqrtOp T`, and any
`u ∈ D(A^{1/2})`:
`∫_0^∞ t² ‖R_T(t) (A^{1/2} u)‖² dt = (π / 4) ‖u‖²`. -/
theorem integrableOn_and_integral_sq_mul_norm_shiftedResolvent_sqrtOp_sq (T : SelfAdjointOperator ℌ)
    (hT0 : T.toPMap.IsSemiboundedBelow 0) (hker : T.kerSub = ⊥)
    (u : (sqrtOp (sqrtOp T hT0) (sqrtOp_isSemiboundedBelow_zero T hT0)).toPMap.domain) :
    let B := sqrtOp (sqrtOp T hT0) (sqrtOp_isSemiboundedBelow_zero T hT0)
    IntegrableOn (fun t : ℝ => t ^ 2 * ‖shiftedResolvent T.toPMap (t ^ 2) (B.toPMap u)‖ ^ 2) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0 : ℝ), t ^ 2 * ‖shiftedResolvent T.toPMap (t ^ 2) (B.toPMap u)‖ ^ 2) =
      (Real.pi / 4) * ‖(u : ℌ)‖ ^ 2 := by
  intro B
  set R₁ := resolvent T.toPMap ((-1 : ℝ) : ℂ)
  have hres1 : ((-1 : ℝ) : ℂ) ∈ operatorResolventSet T.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint hT0 (by norm_num)).1
  have hR1_sa : IsSelfAdjoint R₁ := resolvent_real_isSelfAdjoint T.isSelfAdjoint hres1
  have hspec : spectrum ℝ R₁ ⊆ Set.Icc 0 1 := spectrum_resolvent_neg_one_subset_Icc hT0
  have hf_cont : ContinuousOn (fun t : ℝ => t ^ 2 * ‖shiftedResolvent T.toPMap (t ^ 2) (B.toPMap u)‖ ^ 2) (Set.Ioi 0) :=
    (continuous_pow 2).continuousOn.mul
      ((((ContinuousLinearMap.apply ℂ ℌ (B.toPMap u)).continuous.comp_continuousOn
        (continuousOn_shiftedResolvent_sq T hT0)).norm).pow 2)
  have hf_nn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ t ^ 2 * ‖shiftedResolvent T.toPMap (t ^ 2) (B.toPMap u)‖ ^ 2 :=
    fun _ _ => by positivity
  set a : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  set b : ℕ → ℝ := fun n => (n : ℝ) + 1
  have ha_pos : ∀ n, 0 < a n := fun n => by positivity
  have hab : ∀ n, a n ≤ b n := fun n => by
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    dsimp only [a, b]; linarith
  set K : ℝ → ℝ → ℝ := fun t s => t ^ 2 * s * Real.sqrt (s * (1 - s)) / (1 + (t ^ 2 - 1) * s) ^ 2
  have hK_cont : ∀ n : ℕ, ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2) (Set.Icc (a n) (b n) ×ˢ Set.Icc 0 1) := fun n =>
    (((continuous_fst.pow 2).mul continuous_snd).mul (by fun_prop)).continuousOn.div
      ((by fun_prop : ContinuousOn (fun p : ℝ × ℝ => 1 + (p.1 ^ 2 - 1) * p.2) _).pow 2)
      fun ⟨t, s⟩ ⟨ht, hs⟩ => by
        have ht0 : 0 < t := lt_of_lt_of_le (ha_pos n) ht.1
        have h1 : 1 + (t ^ 2 - 1) * s = (1 - s) + t ^ 2 * s := by ring
        refine pow_ne_zero 2 ?_
        rw [h1]
        by_cases hs0 : s = 0
        · subst hs0; norm_num
        · exact (by linarith [sub_nonneg.mpr hs.2, mul_pos (sq_pos_of_pos ht0) (lt_of_le_of_ne hs.1 (Ne.symm hs0))] : (0 : ℝ) < _).ne'
  set Hn : ℕ → ℝ → ℝ := fun n s => ∫ t in a n..b n, K t s
  have hHn_eval : ∀ n s, s ∈ Set.Ioo (0 : ℝ) 1 →
      Hn n s = (1 / 2) *
        ((Real.arctan (b n * Real.sqrt (s / (1 - s))) - Real.arctan (a n * Real.sqrt (s / (1 - s)))) -
          Real.sqrt (s * (1 - s)) *
            (b n / ((1 - s) + s * (b n) ^ 2) - a n / ((1 - s) + s * (a n) ^ 2))) := by
    intro n s hs
    have hsp : 0 < s := hs.1
    have h1sp : 0 < 1 - s := sub_pos.mpr hs.2
    have hrew : ∀ t : ℝ, K t s = (s * Real.sqrt (s * (1 - s))) * (t ^ 2 / ((1 - s) + s * t ^ 2) ^ 2) := fun t => by
      dsimp only [K]
      have hden : 1 + (t ^ 2 - 1) * s = (1 - s) + s * t ^ 2 := by ring
      rw [hden]; ring
    dsimp only [Hn]
    simp_rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral_sq_div_add_sq_sq h1sp hsp]
    have hsqrt_pos : 0 < Real.sqrt (s * (1 - s)) := Real.sqrt_pos.mpr (mul_pos hsp h1sp)
    rw [mul_comm (1 - s) s]
    field_simp [hsp.ne', hsqrt_pos.ne']
  have hHn_bd : ∀ n s, s ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ Hn n s ∧ Hn n s ≤ Real.pi / 4 := by
    intro n s hs
    by_cases hs0 : s = 0
    · subst hs0; simp [Hn, K]; positivity
    by_cases hs1 : s = 1
    · subst hs1; simp [Hn, K]; positivity
    have hsIoo : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hs1⟩
    refine ⟨intervalIntegral.integral_nonneg (hab n) fun t _ => by
      dsimp only [K]
      exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg t) hsIoo.1.le) (Real.sqrt_nonneg _)) (sq_nonneg _), ?_⟩
    rw [hHn_eval n s hsIoo]
    exact (Hn_diff_bound n hsIoo).1
  have hint_n_eq : ∀ n : ℕ,
      (∫ t in a n..b n, t ^ 2 * ‖shiftedResolvent T.toPMap (t ^ 2) (B.toPMap u)‖ ^ 2) =
        (⟪(u : ℌ), cfc (Hn n) R₁ (u : ℌ)⟫_ℂ).re := fun n => by
    have hcongr : (∫ t in a n..b n, t ^ 2 * ‖shiftedResolvent T.toPMap (t ^ 2) (B.toPMap u)‖ ^ 2) =
        ∫ t in a n..b n, (⟪(u : ℌ), cfc (K t) R₁ (u : ℌ)⟫_ℂ).re := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (hab n)] at ht
      have ht0 := lt_of_lt_of_le (ha_pos n) ht.1
      rw [(inner_and_norm_shiftedResolvent_sqrtOp T hT0 u ht0).2]
      have hkt_cont : ContinuousOn (fun s : ℝ => s * Real.sqrt (s * (1 - s)) / (1 + (t ^ 2 - 1) * s) ^ 2) (spectrum ℝ R₁) :=
        (continuousOn_id.mul (by fun_prop)).div
          ((by fun_prop : ContinuousOn (fun s : ℝ => 1 + (t ^ 2 - 1) * s) (spectrum ℝ R₁)).pow 2)
          fun s hs => by
            have hsI := hspec hs
            refine pow_ne_zero 2 ?_
            have h1 : 1 + (t ^ 2 - 1) * s = (1 - s) + t ^ 2 * s := by ring
            rw [h1]
            by_cases hs0 : s = 0
            · subst hs0; norm_num
            · exact (by linarith [sub_nonneg.mpr hsI.2, mul_pos (sq_pos_of_pos ht0) (lt_of_le_of_ne hsI.1 (Ne.symm hs0))] : (0 : ℝ) < _).ne'
      have hkt : cfc (K t) R₁ = (t ^ 2 : ℝ) •
          cfc (fun s : ℝ => s * Real.sqrt (s * (1 - s)) / (1 + (t ^ 2 - 1) * s) ^ 2) R₁ := by
        rw [← cfc_const_mul (t ^ 2) (fun s : ℝ => s * Real.sqrt (s * (1 - s)) / (1 + (t ^ 2 - 1) * s) ^ 2) R₁ hkt_cont]
        exact cfc_congr fun s _ => by dsimp only [K]; ring
      rw [hkt]
      change t ^ 2 * (⟪(u : ℌ), cfc _ R₁ (u : ℌ)⟫_ℂ).re = (⟪(u : ℌ), ((t ^ 2 : ℝ) : ℂ) • cfc _ R₁ (u : ℌ)⟫_ℂ).re
      rw [inner_smul_right, Complex.re_ofReal_mul]
    rw [hcongr]
    exact intervalIntegral_inner_re_cfc hR1_sa hspec (hab n) K (hK_cont n) (u : ℌ)
  have hstrong : Tendsto (fun n => cfc (Hn n) R₁ (u : ℌ)) atTop
      (𝓝 (((Real.pi / 4 : ℝ) • (1 : ℌ →L[ℂ] ℌ)) (u : ℌ))) := by
    have hpi_nn : (0 : ℝ) ≤ Real.pi / 4 := by positivity
    refine tendsto_of_dense_uniform_bound (fun n => cfc (Hn n) R₁) ((Real.pi / 4 : ℝ) • 1) hpi_nn
      (fun n => norm_cfc_le hpi_nn fun s hs => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hHn_bd n s (hspec hs)).1]; exact (hHn_bd n s (hspec hs)).2)
      (dense_range_resolvent_mul_one_sub hT0 hker) ?_ (u : ℌ)
    rintro _ ⟨w, rfl⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hprod_le : ∀ n : ℕ,
        ‖cfc (Hn n) R₁ ((R₁ * (1 - R₁)) w) - ((Real.pi / 4 : ℝ) • (1 : ℌ →L[ℂ] ℌ)) ((R₁ * (1 - R₁)) w)‖ ≤
          (4 / ((n : ℝ) + 1)) * ‖w‖ := fun n => by
      have hHn_cont : ContinuousOn (Hn n) (spectrum ℝ R₁) :=
        (continuousOn_intervalIntegral_Icc (hab n) K (hK_cont n)).mono hspec
      rw [cfc_sub_const_mul_resolvent hR1_sa (Hn n) hHn_cont (Real.pi / 4) w]
      refine (ContinuousLinearMap.le_opNorm _ w).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg w))
      refine norm_cfc_le (by positivity) fun s hs => ?_
      have hsI := hspec hs
      rw [Real.norm_eq_abs]
      by_cases hs0 : s = 0
      · subst hs0; simp; positivity
      by_cases hs1 : s = 1
      · subst hs1; simp; positivity
      have hsIoo : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hsI.1 (Ne.symm hs0), lt_of_le_of_ne hsI.2 hs1⟩
      rw [abs_mul, abs_of_nonneg (mul_nonneg hsI.1 (sub_nonneg.mpr hsI.2)), hHn_eval n s hsIoo]
      exact (Hn_diff_bound n hsIoo).2
    have htend0 : Tendsto (fun n : ℕ => (4 / ((n : ℝ) + 1)) * ‖w‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [div_eq_mul_inv] using (h1.const_mul 4).mul_const ‖w‖
    refine (Metric.tendsto_nhds.mp htend0 ε hε).mono fun n hn => ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn
    rw [dist_eq_norm]
    exact (hprod_le n).trans_lt hn
  have hlim : Tendsto (fun n : ℕ => ∫ t in a n..b n,
      t ^ 2 * ‖shiftedResolvent T.toPMap (t ^ 2) (B.toPMap u)‖ ^ 2) atTop
      (𝓝 ((Real.pi / 4) * ‖(u : ℌ)‖ ^ 2)) := by
    simp_rw [hint_n_eq]
    have h1 := (Complex.continuous_re.continuousAt.tendsto).comp
      ((tendsto_const_nhds (x := (u : ℌ))).inner hstrong)
    have heq : (⟪(u : ℌ), ((Real.pi / 4 : ℝ) • (1 : ℌ →L[ℂ] ℌ)) (u : ℌ)⟫_ℂ).re =
        (Real.pi / 4) * ‖(u : ℌ)‖ ^ 2 := by
      change (⟪(u : ℌ), ((Real.pi / 4 : ℝ) : ℂ) • (u : ℌ)⟫_ℂ).re = _
      rw [inner_smul_right, Complex.re_ofReal_mul, inner_self_re_eq_norm_sq]
    rwa [heq] at h1
  exact integrableOn_and_integral_Ioi_of_tendsto_nat hf_cont hf_nn hlim

/-! ### Section 4: Yosida Approximants and Fock-Space Yosida Form-Domain Criterion -/

/-- Bounded Yosida approximant `A_ε := A (1 + ε A)⁻¹ = cfc (s ↦ (1 - s) / (s + ε (1 - s))) (A + 1)⁻¹`
for a nonnegative self-adjoint operator `A ≥ 0` and `ε > 0`. -/
noncomputable def yosidaOp (A : SelfAdjointOperator ℌ) (_hA0 : A.toPMap.IsSemiboundedBelow 0)
    (ε : ℝ) : ℌ →L[ℂ] ℌ :=
  cfc (fun s : ℝ => (1 - s) / (s + ε * (1 - s))) (resolvent A.toPMap ((-1 : ℝ) : ℂ))

/-- Bounded contraction `B_ε := (1 + ε A)^{-1/2} = cfc (s ↦ √(s / (s + ε (1 - s)))) (A + 1)⁻¹`
satisfying `CFC.sqrt (yosidaOp A ε) x = B_ε (A^{1/2} x)` on `D(A^{1/2})`. -/
noncomputable def yosidaContraction (A : SelfAdjointOperator ℌ) (_hA0 : A.toPMap.IsSemiboundedBelow 0)
    (ε : ℝ) : ℌ →L[ℂ] ℌ :=
  cfc (fun s : ℝ => Real.sqrt (s / (s + ε * (1 - s)))) (resolvent A.toPMap ((-1 : ℝ) : ℂ))

private lemma yosida_den_pos {ε s : ℝ} (hε : 0 < ε) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    0 < s + ε * (1 - s) := by
  by_cases hs0 : s = 0
  · subst hs0; simpa using hε
  · linarith [lt_of_le_of_ne hs.1 (Ne.symm hs0), mul_nonneg hε.le (sub_nonneg.mpr hs.2)]

lemma yosidaOp_isSelfAdjoint (A : SelfAdjointOperator ℌ) (hA0 : A.toPMap.IsSemiboundedBelow 0) (ε : ℝ) :
    IsSelfAdjoint (yosidaOp A hA0 ε) :=
  isSelfAdjoint_cfc_real _

lemma yosidaOp_nonneg (A : SelfAdjointOperator ℌ) (hA0 : A.toPMap.IsSemiboundedBelow 0)
    {ε : ℝ} (hε : 0 < ε) : 0 ≤ yosidaOp A hA0 ε := by
  have hspec := spectrum_resolvent_neg_one_subset_Icc hA0
  exact cfc_nonneg fun s hs => div_nonneg (sub_nonneg.mpr (hspec hs).2) (yosida_den_pos hε (hspec hs)).le

lemma yosidaOp_inner_nonneg (A : SelfAdjointOperator ℌ) (hA0 : A.toPMap.IsSemiboundedBelow 0)
    {ε : ℝ} (hε : 0 < ε) (x : ℌ) : 0 ≤ (⟪x, yosidaOp A hA0 ε x⟫_ℂ).re :=
  inner_re_nonneg_of_nonneg (yosidaOp_nonneg A hA0 hε) x

lemma yosidaOp_commutes (J : Conjugation ℌ) {A : SelfAdjointOperator ℌ}
    (hA0 : A.toPMap.IsSemiboundedBelow 0) (hJA : J.CommutesPMap A.toPMap) {ε : ℝ} (hε : 0 < ε) :
    J.Commutes (yosidaOp A hA0 ε) := by
  have hres : ((-1 : ℝ) : ℂ) ∈ operatorResolventSet A.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound A.isSelfAdjoint hA0 (by norm_num)).1
  have hspec := spectrum_resolvent_neg_one_subset_Icc hA0
  have hcont : ContinuousOn (fun s : ℝ => (1 - s) / (s + ε * (1 - s))) (spectrum ℝ (resolvent A.toPMap ((-1 : ℝ) : ℂ))) :=
    (continuousOn_const.sub continuousOn_id).div (by fun_prop) fun s hs => (yosida_den_pos hε (hspec hs)).ne'
  exact J.commutes_cfc _ (resolvent_real_isSelfAdjoint A.isSelfAdjoint hres)
    (J.commutes_resolvent_real hJA hres) hcont

lemma yosidaContraction_isSelfAdjoint (A : SelfAdjointOperator ℌ) (hA0 : A.toPMap.IsSemiboundedBelow 0) (ε : ℝ) :
    IsSelfAdjoint (yosidaContraction A hA0 ε) :=
  isSelfAdjoint_cfc_real _

lemma yosidaContraction_commutes (J : Conjugation ℌ) {A : SelfAdjointOperator ℌ}
    (hA0 : A.toPMap.IsSemiboundedBelow 0) (hJA : J.CommutesPMap A.toPMap) {ε : ℝ} (hε : 0 < ε) :
    J.Commutes (yosidaContraction A hA0 ε) := by
  have hres : ((-1 : ℝ) : ℂ) ∈ operatorResolventSet A.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound A.isSelfAdjoint hA0 (by norm_num)).1
  have hspec := spectrum_resolvent_neg_one_subset_Icc hA0
  have hcont : ContinuousOn (fun s : ℝ => Real.sqrt (s / (s + ε * (1 - s))))
      (spectrum ℝ (resolvent A.toPMap ((-1 : ℝ) : ℂ))) :=
    Real.continuous_sqrt.comp_continuousOn
      (continuousOn_id.div (by fun_prop) fun s hs => (yosida_den_pos hε (hspec hs)).ne')
  exact J.commutes_cfc _ (resolvent_real_isSelfAdjoint A.isSelfAdjoint hres)
    (J.commutes_resolvent_real hJA hres) hcont

lemma norm_yosidaContraction_le_one (A : SelfAdjointOperator ℌ) (hA0 : A.toPMap.IsSemiboundedBelow 0)
    {ε : ℝ} (hε : 0 < ε) : ‖yosidaContraction A hA0 ε‖ ≤ 1 := by
  have hspec := spectrum_resolvent_neg_one_subset_Icc hA0
  refine norm_cfc_le zero_le_one fun s hs => ?_
  have hsI := hspec hs
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_one.mpr ((div_le_one (yosida_den_pos hε hsI)).mpr
    (le_add_of_nonneg_right (mul_nonneg hε.le (sub_nonneg.mpr hsI.2))))

/-- `CFC.sqrt (yosidaOp A ε) x = yosidaContraction A ε (A^{1/2} x)` for all `x ∈ D(A^{1/2})`. -/
lemma cfcSqrt_yosidaOp_apply_sqrtOp (A : SelfAdjointOperator ℌ) (hA0 : A.toPMap.IsSemiboundedBelow 0)
    {ε : ℝ} (hε : 0 < ε) (x : (sqrtOp A hA0).toPMap.domain) :
    CFC.sqrt (yosidaOp A hA0 ε) (x : ℌ) = yosidaContraction A hA0 ε ((sqrtOp A hA0).toPMap x) := by
  set R := resolvent A.toPMap ((-1 : ℝ) : ℂ)
  have hres : ((-1 : ℝ) : ℂ) ∈ operatorResolventSet A.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound A.isSelfAdjoint hA0 (by norm_num)).1
  have hR_sa : IsSelfAdjoint R := resolvent_real_isSelfAdjoint A.isSelfAdjoint hres
  have hR_nn : 0 ≤ R := resolvent_real_nonneg A.isSelfAdjoint hA0 (by norm_num)
  have hspec : spectrum ℝ R ⊆ Set.Icc 0 1 := spectrum_resolvent_neg_one_subset_Icc hA0
  obtain ⟨u, hu⟩ := (x.2 : (x : ℌ) ∈ LinearMap.range (CFC.sqrt R).toLinearMap)
  have hx_eq : x = ⟨CFC.sqrt R u, ⟨u, rfl⟩⟩ := Subtype.ext hu.symm
  rw [hx_eq, sqrtOp_apply_sqrtResolvent A hA0 u]
  have hS : CFC.sqrt R = cfc Real.sqrt R := cfcSqrt_eq_cfc hR_nn hR_sa fun r hr => (hspec hr).1
  have hf_cont : ContinuousOn (fun s : ℝ => (1 - s) / (s + ε * (1 - s))) (spectrum ℝ R) :=
    (continuousOn_const.sub continuousOn_id).div (by fun_prop) fun s hs => (yosida_den_pos hε (hspec hs)).ne'
  have hYsqrt : CFC.sqrt (yosidaOp A hA0 ε) =
      cfc (fun s : ℝ => Real.sqrt ((1 - s) / (s + ε * (1 - s)))) R := by
    have hnn : 0 ≤ cfc (fun s : ℝ => Real.sqrt ((1 - s) / (s + ε * (1 - s)))) R :=
      cfc_nonneg fun s _ => Real.sqrt_nonneg _
    apply CFC.sqrt_unique (hb := hnn)
    rw [← cfc_mul (fun s : ℝ => Real.sqrt ((1 - s) / (s + ε * (1 - s))))
        (fun s : ℝ => Real.sqrt ((1 - s) / (s + ε * (1 - s)))) R
        (Real.continuous_sqrt.comp_continuousOn hf_cont)
        (Real.continuous_sqrt.comp_continuousOn hf_cont)]
    exact cfc_congr fun s hs => Real.mul_self_sqrt (div_nonneg (sub_nonneg.mpr (hspec hs).2) (yosida_den_pos hε (hspec hs)).le)
  have hBcont : ContinuousOn (fun s : ℝ => Real.sqrt (s / (s + ε * (1 - s)))) (spectrum ℝ R) :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_id.div (by fun_prop) fun s hs => (yosida_den_pos hε (hspec hs)).ne')
  change (CFC.sqrt (yosidaOp A hA0 ε) * CFC.sqrt R) u =
    (yosidaContraction A hA0 ε * cfc (fun s => Real.sqrt (1 - s)) R) u
  congr 1
  rw [hYsqrt, hS, yosidaContraction]
  change cfc (fun s : ℝ => Real.sqrt ((1 - s) / (s + ε * (1 - s)))) R * cfc Real.sqrt R =
    cfc (fun s : ℝ => Real.sqrt (s / (s + ε * (1 - s)))) R * cfc (fun s => Real.sqrt (1 - s)) R
  rw [← cfc_mul (fun s : ℝ => Real.sqrt ((1 - s) / (s + ε * (1 - s)))) Real.sqrt R
      (Real.continuous_sqrt.comp_continuousOn hf_cont) Real.continuous_sqrt.continuousOn,
    ← cfc_mul (fun s : ℝ => Real.sqrt (s / (s + ε * (1 - s)))) (fun s : ℝ => Real.sqrt (1 - s)) R
      hBcont (by fun_prop)]
  refine cfc_congr fun s hs => ?_
  have hsI := hspec hs
  have hdp := yosida_den_pos hε hsI
  rw [← Real.sqrt_mul (div_nonneg (sub_nonneg.mpr hsI.2) hdp.le),
    ← Real.sqrt_mul (div_nonneg hsI.1 hdp.le)]
  congr 1; ring

/-- `yosidaContraction A ε → 1` strongly as `ε → 0⁺`. -/
lemma tendsto_yosidaContraction_apply (A : SelfAdjointOperator ℌ) (hA0 : A.toPMap.IsSemiboundedBelow 0)
    (x : ℌ) : Tendsto (fun ε : ℝ => yosidaContraction A hA0 ε x) (𝓝[>] 0) (𝓝 x) := by
  set R := resolvent A.toPMap ((-1 : ℝ) : ℂ)
  have hres : ((-1 : ℝ) : ℂ) ∈ operatorResolventSet A.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound A.isSelfAdjoint hA0 (by norm_num)).1
  have hR_sa : IsSelfAdjoint R := resolvent_real_isSelfAdjoint A.isSelfAdjoint hres
  have hspec : spectrum ℝ R ⊆ Set.Icc 0 1 := spectrum_resolvent_neg_one_subset_Icc hA0
  have hD_dense : Dense (A.toPMap.domain : Set ℌ) := A.isSelfAdjoint.dense_domain
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨y, hy_ball, hyD⟩ := Metric.dense_iff.mp hD_dense x (δ / 4) (by positivity)
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hy_ball
  set w := A.toPMap ⟨y, hyD⟩ + y
  have hy_eq : y = R w := by
    have h1 := resolvent_subScalar_apply hres ⟨y, hyD⟩
    have harg : A.toPMap ⟨y, hyD⟩ - ((-1 : ℝ) : ℂ) • y = w := by simp [w, sub_neg_eq_add]
    rw [harg] at h1; exact h1.symm
  have hy_bd : ∀ ε : ℝ, 0 < ε → ‖yosidaContraction A hA0 ε y - y‖ ≤ Real.sqrt ε * ‖w‖ := fun ε hε => by
    have hBcont : ContinuousOn (fun s : ℝ => Real.sqrt (s / (s + ε * (1 - s)))) (spectrum ℝ R) :=
      Real.continuous_sqrt.comp_continuousOn (continuousOn_id.div (by fun_prop) fun s hs => (yosida_den_pos hε (hspec hs)).ne')
    have hop : (yosidaContraction A hA0 ε - 1) * R =
        cfc (fun s : ℝ => (Real.sqrt (s / (s + ε * (1 - s))) - 1) * s) R := by
      have h1 : (1 : ℌ →L[ℂ] ℌ) = cfc (fun _ : ℝ => (1 : ℝ)) R := (cfc_const_one ℝ R).symm
      have h2 : R = cfc (fun s : ℝ => s) R := (cfc_id' ℝ R).symm
      rw [yosidaContraction]
      change (cfc (fun s : ℝ => Real.sqrt (s / (s + ε * (1 - s)))) R - 1) * R = _
      conv_lhs => arg 1; arg 2; rw [h1]
      conv_lhs => arg 2; rw [h2]
      rw [← cfc_sub (fun s : ℝ => Real.sqrt (s / (s + ε * (1 - s)))) (fun _ : ℝ => (1 : ℝ)) R hBcont continuousOn_const,
        ← cfc_mul (fun s : ℝ => Real.sqrt (s / (s + ε * (1 - s))) - 1) (fun s : ℝ => s) R
          (hBcont.sub continuousOn_const) continuousOn_id]
    have heq : yosidaContraction A hA0 ε y - y = ((yosidaContraction A hA0 ε - 1) * R) w := by
      rw [hy_eq]; simp
    rw [heq, hop]
    refine (ContinuousLinearMap.le_opNorm _ w).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg w))
    refine norm_cfc_le (Real.sqrt_nonneg ε) fun s hs => ?_
    have hsI := hspec hs
    have hdp := yosida_den_pos hε hsI
    have hle1 : Real.sqrt (s / (s + ε * (1 - s))) ≤ 1 :=
      Real.sqrt_le_one.mpr ((div_le_one hdp).mpr (le_add_of_nonneg_right (mul_nonneg hε.le (sub_nonneg.mpr hsI.2))))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hsI.1, abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub]
    set q := s / (s + ε * (1 - s))
    have hq0 : 0 ≤ q := div_nonneg hsI.1 hdp.le
    have hq1 : q ≤ 1 := (div_le_one hdp).mpr (le_add_of_nonneg_right (mul_nonneg hε.le (sub_nonneg.mpr hsI.2)))
    have h1_sub : 1 - Real.sqrt q ≤ Real.sqrt (1 - q) := by
      have hsq : (1 - Real.sqrt q) ^ 2 ≤ 1 - q := by
        have hqsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0
        have hqge : q ≤ Real.sqrt q := by
          have : q ^ 2 ≤ q := by nlinarith
          nlinarith [Real.sqrt_nonneg q, hqsq]
        nlinarith
      calc 1 - Real.sqrt q = Real.sqrt ((1 - Real.sqrt q) ^ 2) := (Real.sqrt_sq (sub_nonneg.mpr (Real.sqrt_le_one.mpr hq1))).symm
        _ ≤ Real.sqrt (1 - q) := Real.sqrt_le_sqrt hsq
    have h1q : 1 - q = ε * (1 - s) / (s + ε * (1 - s)) := by dsimp only [q]; field_simp [hdp.ne']; ring
    have hmul : Real.sqrt (1 - q) * s ≤ Real.sqrt ε := by
      rw [h1q]
      conv_lhs => arg 2; rw [← Real.sqrt_sq hsI.1]
      rw [← Real.sqrt_mul (div_nonneg (mul_nonneg hε.le (sub_nonneg.mpr hsI.2)) hdp.le)]
      refine Real.sqrt_le_sqrt ?_
      have hss : s ^ 2 ≤ s + ε * (1 - s) := by
        have : s ^ 2 ≤ s := by nlinarith [hsI.1, hsI.2]
        linarith [mul_nonneg hε.le (sub_nonneg.mpr hsI.2)]
      calc ε * (1 - s) / (s + ε * (1 - s)) * s ^ 2
          = ε * (1 - s) * (s ^ 2 / (s + ε * (1 - s))) := by ring
        _ ≤ ε * 1 * 1 := by
            have hdiv : s ^ 2 / (s + ε * (1 - s)) ≤ 1 := (div_le_one hdp).mpr hss
            exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [hsI.1]) hε.le) hdiv (by positivity) (by positivity)
        _ = ε := by ring
    exact (mul_le_mul_of_nonneg_right h1_sub hsI.1).trans hmul
  set r := (δ / (2 * (‖w‖ + 1))) ^ 2
  have hr : 0 < r := by positivity
  refine Filter.mem_of_superset (Ioo_mem_nhdsGT hr) fun ε hε => ?_
  change dist (yosidaContraction A hA0 ε x) x < δ
  rw [dist_eq_norm]
  have hsplit : yosidaContraction A hA0 ε x - x =
      yosidaContraction A hA0 ε (x - y) + (yosidaContraction A hA0 ε y - y) + (y - x) := by
    rw [map_sub]; abel
  rw [hsplit]
  have h1 : ‖yosidaContraction A hA0 ε (x - y)‖ ≤ ‖x - y‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_right (norm_yosidaContraction_le_one A hA0 hε.1) (norm_nonneg _)).trans (by rw [one_mul]))
  have h2 : ‖yosidaContraction A hA0 ε y - y‖ < δ / 2 := by
    have hsq : Real.sqrt ε < δ / (2 * (‖w‖ + 1)) := by
      calc Real.sqrt ε < Real.sqrt r := Real.sqrt_lt_sqrt hε.1.le hε.2
        _ = δ / (2 * (‖w‖ + 1)) := Real.sqrt_sq (by positivity)
    calc ‖yosidaContraction A hA0 ε y - y‖ ≤ Real.sqrt ε * ‖w‖ := hy_bd ε hε.1
      _ ≤ Real.sqrt ε * (‖w‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
      _ < (δ / (2 * (‖w‖ + 1))) * (‖w‖ + 1) := mul_lt_mul_of_pos_right hsq (by positivity)
      _ = δ / 2 := by field_simp [(by positivity : (0 : ℝ) < ‖w‖ + 1).ne']
  have h3 : ‖y - x‖ = ‖x - y‖ := norm_sub_rev y x
  calc ‖yosidaContraction A hA0 ε (x - y) + (yosidaContraction A hA0 ε y - y) + (y - x)‖
      ≤ ‖yosidaContraction A hA0 ε (x - y)‖ + ‖yosidaContraction A hA0 ε y - y‖ + ‖y - x‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < δ / 4 + δ / 2 + δ / 4 := by linarith
    _ = δ := by ring

/-- `yosidaContraction` applied to the right factor of any Hilbert–Schmidt kernel converges to
the kernel in HS norm as `ε → 0⁺`. -/
lemma tendsto_lTensor_yosidaContraction (A : SelfAdjointOperator ℌ)
    (hA0 : A.toPMap.IsSemiboundedBelow 0) (K : HilbertTensor ℌ ℌ) :
    Tendsto (fun ε : ℝ => HilbertTensor.lTensor ℌ (yosidaContraction A hA0 ε) K) (𝓝[>] 0) (𝓝 K) := by
  have hbd : ∀ ε : ℝ, 0 < ε → ‖HilbertTensor.lTensor ℌ (yosidaContraction A hA0 ε)‖ ≤ 1 := fun ε hε => by
    dsimp only [HilbertTensor.lTensor]
    calc _ ≤ ‖ContinuousLinearMap.id ℂ ℌ‖ * ‖yosidaContraction A hA0 ε‖ := HilbertTensor.norm_mapCLM_le _ _
      _ ≤ 1 * 1 := mul_le_mul ContinuousLinearMap.norm_id_le (norm_yosidaContraction_le_one A hA0 hε)
            (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have htmul : ∀ a b : ℌ,
      Tendsto (fun ε : ℝ => HilbertTensor.lTensor ℌ (yosidaContraction A hA0 ε) (tmulHilbert a b))
        (𝓝[>] 0) (𝓝 (tmulHilbert a b)) := fun a b => by
    simp_rw [HilbertTensor.lTensor_tmulHilbert]
    let emb : ℌ →L[ℂ] HilbertTensor ℌ ℌ :=
      LinearMap.mkContinuous
        { toFun := fun y => tmulHilbert a y
          map_add' := fun y₁ y₂ => by
            change ((a ⊗ₜ[ℂ] (y₁ + y₂) : TensorProduct ℂ ℌ ℌ) : HilbertTensor ℌ ℌ) =
              ((a ⊗ₜ[ℂ] y₁ : TensorProduct ℂ ℌ ℌ) : HilbertTensor ℌ ℌ) +
              ((a ⊗ₜ[ℂ] y₂ : TensorProduct ℂ ℌ ℌ) : HilbertTensor ℌ ℌ)
            rw [TensorProduct.tmul_add, Completion.coe_add]
          map_smul' := fun c y => by
            change ((a ⊗ₜ[ℂ] (c • y) : TensorProduct ℂ ℌ ℌ) : HilbertTensor ℌ ℌ) =
              c • ((a ⊗ₜ[ℂ] y : TensorProduct ℂ ℌ ℌ) : HilbertTensor ℌ ℌ)
            rw [TensorProduct.tmul_smul, Completion.coe_smul] }
        ‖a‖ (fun y => by change ‖tmulHilbert a y‖ ≤ ‖a‖ * ‖y‖; rw [norm_tmulHilbert])
    exact (emb.continuous.continuousAt.tendsto).comp (tendsto_yosidaContraction_apply A hA0 b)
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hdense : Dense (Set.range ((↑) : TensorProduct ℂ ℌ ℌ → HilbertTensor ℌ ℌ)) :=
    UniformSpace.Completion.denseRange_coe
  obtain ⟨w, hw_ball, ⟨u, rfl⟩⟩ := Metric.dense_iff.mp hdense K (δ / 3) (by positivity)
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hw_ball
  have hu_tend : ∀ v : TensorProduct ℂ ℌ ℌ,
      Tendsto (fun ε : ℝ => HilbertTensor.lTensor ℌ (yosidaContraction A hA0 ε) (v : HilbertTensor ℌ ℌ))
        (𝓝[>] 0) (𝓝 (v : HilbertTensor ℌ ℌ)) := fun v => by
    induction v using TensorProduct.inductionOn with
    | tmul a b => exact htmul a b
    | add u₁ u₂ hu₁ hu₂ =>
      simp only [Completion.coe_add, map_add]
      exact hu₁.add hu₂
  have hu_ev := Metric.tendsto_nhds.mp (hu_tend u) (δ / 3) (by positivity)
  refine Filter.mem_of_superset (Filter.inter_mem hu_ev self_mem_nhdsWithin) fun ε ⟨hε1, hε0⟩ => ?_
  change dist (HilbertTensor.lTensor ℌ (yosidaContraction A hA0 ε) K) K < δ
  change dist (HilbertTensor.lTensor ℌ (yosidaContraction A hA0 ε) (u : HilbertTensor ℌ ℌ)) (u : HilbertTensor ℌ ℌ) < δ / 3 at hε1
  rw [dist_eq_norm] at hε1 ⊢
  set L := HilbertTensor.lTensor ℌ (yosidaContraction A hA0 ε)
  have hsplit : L K - K = L (K - (u : HilbertTensor ℌ ℌ)) + (L (u : HilbertTensor ℌ ℌ) - (u : HilbertTensor ℌ ℌ)) +
      ((u : HilbertTensor ℌ ℌ) - K) := by rw [map_sub]; abel
  rw [hsplit]
  have h1 : ‖L (K - (u : HilbertTensor ℌ ℌ))‖ ≤ ‖K - (u : HilbertTensor ℌ ℌ)‖ :=
    (ContinuousLinearMap.le_opNorm L _).trans
      ((mul_le_mul_of_nonneg_right (hbd ε hε0) (norm_nonneg _)).trans (by rw [one_mul]))
  have h3 : ‖(u : HilbertTensor ℌ ℌ) - K‖ = ‖K - (u : HilbertTensor ℌ ℌ)‖ := norm_sub_rev _ _
  calc ‖L (K - (u : HilbertTensor ℌ ℌ)) + (L (u : HilbertTensor ℌ ℌ) - (u : HilbertTensor ℌ ℌ)) +
        ((u : HilbertTensor ℌ ℌ) - K)‖
      ≤ ‖L (K - (u : HilbertTensor ℌ ℌ))‖ + ‖L (u : HilbertTensor ℌ ℌ) - (u : HilbertTensor ℌ ℌ)‖ +
        ‖(u : HilbertTensor ℌ ℌ) - K‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < δ / 3 + δ / 3 + δ / 3 := by linarith
    _ = δ := by ring

/-- On `D(A)`, `Re ⟪x, A_ε x⟫ ≤ Re ⟪x, A x⟫` and `A_ε x → A x` in norm as `ε → 0⁺`. -/
lemma yosidaOp_le_inner_and_tendsto (A : SelfAdjointOperator ℌ) (hA0 : A.toPMap.IsSemiboundedBelow 0)
    (x : A.toPMap.domain) :
    (∀ ε : ℝ, 0 < ε → (⟪(x : ℌ), yosidaOp A hA0 ε (x : ℌ)⟫_ℂ).re ≤ (⟪(x : ℌ), A.toPMap x⟫_ℂ).re) ∧
    Tendsto (fun ε : ℝ => yosidaOp A hA0 ε (x : ℌ)) (𝓝[>] 0) (𝓝 (A.toPMap x)) := by
  set R := resolvent A.toPMap ((-1 : ℝ) : ℂ)
  have hres : ((-1 : ℝ) : ℂ) ∈ operatorResolventSet A.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound A.isSelfAdjoint hA0 (by norm_num)).1
  have hR_sa : IsSelfAdjoint R := resolvent_real_isSelfAdjoint A.isSelfAdjoint hres
  have hspec : spectrum ℝ R ⊆ Set.Icc 0 1 := spectrum_resolvent_neg_one_subset_Icc hA0
  set w := A.toPMap x + (x : ℌ)
  have hx_eq : (x : ℌ) = R w := by
    have h1 := resolvent_subScalar_apply hres x
    have harg : A.toPMap x - ((-1 : ℝ) : ℂ) • (x : ℌ) = w := by simp [w, sub_neg_eq_add]
    rw [harg] at h1; exact h1.symm
  have hAx_eq : A.toPMap x = (1 - R) w := by
    change A.toPMap x = w - R w
    rw [← hx_eq]; dsimp only [w]; abel
  constructor
  · intro ε hε
    have hf_cont : ContinuousOn (fun s : ℝ => (1 - s) / (s + ε * (1 - s))) (spectrum ℝ R) :=
      (continuousOn_const.sub continuousOn_id).div (by fun_prop) fun s hs => (yosida_den_pos hε (hspec hs)).ne'
    have hlhs : ⟪(x : ℌ), yosidaOp A hA0 ε (x : ℌ)⟫_ℂ =
        ⟪w, cfc (fun s : ℝ => s ^ 2 * (1 - s) / (s + ε * (1 - s))) R w⟫_ℂ := by
      rw [hx_eq, inner_selfAdjoint_left hR_sa, ← mul_apply_eq_comp, ← mul_apply_eq_comp]
      congr 2
      rw [yosidaOp]
      change R * cfc (fun s : ℝ => (1 - s) / (s + ε * (1 - s))) R * R = _
      have hR_id : R = cfc (fun s : ℝ => s) R := (cfc_id' ℝ R).symm
      conv_lhs => arg 1; arg 1; rw [hR_id]
      conv_lhs => arg 2; rw [hR_id]
      rw [← cfc_mul (fun s : ℝ => s) (fun s : ℝ => (1 - s) / (s + ε * (1 - s))) R continuousOn_id hf_cont,
        ← cfc_mul (fun s : ℝ => s * ((1 - s) / (s + ε * (1 - s)))) (fun s : ℝ => s) R
          (continuousOn_id.mul hf_cont) continuousOn_id]
      exact cfc_congr fun s _ => by ring
    have hrhs : ⟪(x : ℌ), A.toPMap x⟫_ℂ = ⟪w, cfc (fun s : ℝ => s * (1 - s)) R w⟫_ℂ := by
      rw [hx_eq, hAx_eq, inner_selfAdjoint_left hR_sa, ← mul_apply_eq_comp]
      congr 2
      exact resolvent_mul_one_sub_eq_cfc hR_sa
    rw [hlhs, hrhs]
    have hcont_lhs : ContinuousOn (fun s : ℝ => s ^ 2 * (1 - s) / (s + ε * (1 - s))) (spectrum ℝ R) :=
      ((continuousOn_id.pow 2).mul (continuousOn_const.sub continuousOn_id)).div (by fun_prop)
        fun s hs => (yosida_den_pos hε (hspec hs)).ne'
    have hcont_rhs : ContinuousOn (fun s : ℝ => s * (1 - s)) (spectrum ℝ R) :=
      continuousOn_id.mul (continuousOn_const.sub continuousOn_id)
    have hle : cfc (fun s : ℝ => s ^ 2 * (1 - s) / (s + ε * (1 - s))) R ≤
        cfc (fun s : ℝ => s * (1 - s)) R := by
      refine cfc_mono (hf := hcont_lhs) (hg := hcont_rhs) (fun s hs => ?_)
      have hsI := hspec hs
      have hdp := yosida_den_pos hε hsI
      rw [div_le_iff₀ hdp]
      have : 0 ≤ ε * s * (1 - s) ^ 2 := mul_nonneg (mul_nonneg hε.le hsI.1) (sq_nonneg _)
      nlinarith
    have hnn := inner_re_nonneg_of_nonneg (sub_nonneg.mpr hle) w
    rw [sub_apply, inner_sub_right, Complex.sub_re] at hnn
    linarith
  · have heq : ∀ ε : ℝ, 0 < ε →
        yosidaOp A hA0 ε (x : ℌ) = yosidaContraction A hA0 ε (yosidaContraction A hA0 ε (A.toPMap x)) := by
      intro ε hε
      have hf_cont : ContinuousOn (fun s : ℝ => (1 - s) / (s + ε * (1 - s))) (spectrum ℝ R) :=
        (continuousOn_const.sub continuousOn_id).div (by fun_prop) fun s hs => (yosida_den_pos hε (hspec hs)).ne'
      have hBcont : ContinuousOn (fun s : ℝ => Real.sqrt (s / (s + ε * (1 - s)))) (spectrum ℝ R) :=
        Real.continuous_sqrt.comp_continuousOn (continuousOn_id.div (by fun_prop) fun s hs => (yosida_den_pos hε (hspec hs)).ne')
      rw [hx_eq, hAx_eq, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← mul_apply_eq_comp]
      congr 1
      have h1R : 1 - R = cfc (fun s : ℝ => 1 - s) R := by
        rw [cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun s : ℝ => s) R continuousOn_const continuousOn_id,
          cfc_const_one ℝ R, cfc_id' ℝ R]
      have hR : R = cfc (fun s : ℝ => s) R := (cfc_id' ℝ R).symm
      rw [yosidaOp, yosidaContraction, h1R]
      change cfc (fun s : ℝ => (1 - s) / (s + ε * (1 - s))) R * R =
        cfc (fun s : ℝ => Real.sqrt (s / (s + ε * (1 - s)))) R *
        cfc (fun s : ℝ => Real.sqrt (s / (s + ε * (1 - s)))) R * cfc (fun s : ℝ => 1 - s) R
      conv_lhs => arg 2; rw [hR]
      rw [← cfc_mul (fun s : ℝ => (1 - s) / (s + ε * (1 - s))) (fun s : ℝ => s) R hf_cont continuousOn_id,
        ← cfc_mul (fun s : ℝ => Real.sqrt (s / (s + ε * (1 - s))))
          (fun s : ℝ => Real.sqrt (s / (s + ε * (1 - s)))) R hBcont hBcont,
        ← cfc_mul (fun s : ℝ => Real.sqrt (s / (s + ε * (1 - s))) * Real.sqrt (s / (s + ε * (1 - s))))
          (fun s : ℝ => 1 - s) R (hBcont.mul hBcont) (by fun_prop)]
      refine cfc_congr fun s hs => ?_
      have hsI := hspec hs
      have hdp := yosida_den_pos hε hsI
      rw [Real.mul_self_sqrt (div_nonneg hsI.1 hdp.le)]
      ring
    have ht1 := tendsto_yosidaContraction_apply A hA0 (A.toPMap x)
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have h1 := Metric.tendsto_nhds.mp ht1 (δ / 2) (by positivity)
    refine Filter.mem_of_superset (Filter.inter_mem h1 self_mem_nhdsWithin) fun ε ⟨hε1, hε0⟩ => ?_
    change dist (yosidaOp A hA0 ε (x : ℌ)) (A.toPMap x) < δ
    change dist (yosidaContraction A hA0 ε (A.toPMap x)) (A.toPMap x) < δ / 2 at hε1
    rw [dist_eq_norm] at hε1 ⊢
    rw [heq ε hε0]
    have hsplit : yosidaContraction A hA0 ε (yosidaContraction A hA0 ε (A.toPMap x)) - A.toPMap x =
        yosidaContraction A hA0 ε (yosidaContraction A hA0 ε (A.toPMap x) - A.toPMap x) +
        (yosidaContraction A hA0 ε (A.toPMap x) - A.toPMap x) := by rw [map_sub]; abel
    rw [hsplit]
    have hb : ‖yosidaContraction A hA0 ε (yosidaContraction A hA0 ε (A.toPMap x) - A.toPMap x)‖ ≤
        ‖yosidaContraction A hA0 ε (A.toPMap x) - A.toPMap x‖ :=
      (ContinuousLinearMap.le_opNorm (yosidaContraction A hA0 ε) _).trans
        ((mul_le_mul_of_nonneg_right (norm_yosidaContraction_le_one A hA0 hε0) (norm_nonneg _)).trans (by rw [one_mul]))
    calc ‖yosidaContraction A hA0 ε (yosidaContraction A hA0 ε (A.toPMap x) - A.toPMap x) +
          (yosidaContraction A hA0 ε (A.toPMap x) - A.toPMap x)‖
        ≤ ‖yosidaContraction A hA0 ε (yosidaContraction A hA0 ε (A.toPMap x) - A.toPMap x)‖ +
          ‖yosidaContraction A hA0 ε (A.toPMap x) - A.toPMap x‖ := norm_add_le _ _
      _ < δ / 2 + δ / 2 := by linarith
      _ = δ := add_halves δ

/-- Form monotonicity for Yosida approximants: `Q(dΓ(A)) ≤ Q(dΓ(A_ε))` and `q_{dΓ(A_ε)}[ψ] ≤ q_{dΓ(A)}[ψ]`. -/
lemma dGamma_yosidaOp_form_le (A : SelfAdjointOperator ℌ) (hA0 : A.toPMap.IsSemiboundedBelow 0)
    {ε : ℝ} (hε : 0 < ε) :
    let Tε := SelfAdjointOperator.ofCLM (yosidaOp A hA0 ε) (yosidaOp_isSelfAdjoint A hA0 ε)
    have hTε0 : Tε.toPMap.IsSemiboundedBelow 0 :=
      ⟨Tε.isSymmetric, fun x => by rw [zero_mul]; exact yosidaOp_inner_nonneg A hA0 hε x.1⟩
    ∃ hdom : ((dGamma A).form (dGamma_bddBelow_of_nonneg A hA0)).domain ≤
        ((dGamma Tε).form (dGamma_bddBelow_of_nonneg Tε hTε0)).domain,
      ∀ ψ : ((dGamma A).form (dGamma_bddBelow_of_nonneg A hA0)).domain,
        ((dGamma Tε).form (dGamma_bddBelow_of_nonneg Tε hTε0)).eval ⟨ψ.1, hdom ψ.2⟩ ≤
          ((dGamma A).form (dGamma_bddBelow_of_nonneg A hA0)).eval ψ := by
  intro Tε hTε0
  exact dGamma_form_mono hTε0 hA0 (fun _ _ => trivial) fun x => (yosidaOp_le_inner_and_tendsto A hA0 x).1 ε hε

/-- Any operator core `D` of a lower-bounded self-adjoint operator `T` is a form core of `T.form`. -/
theorem selfAdjoint_form_hasFormCore_of_hasCore {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : SelfAdjointOperator H) (hB : T.toPMap.BddBelow)
    {D : Submodule ℂ H} (hcore : T.toPMap.HasCore D) :
    (T.form hB).HasFormCore D := by
  set q := T.form hB
  have hdom_core : q.HasFormCore T.toPMap.domain := T.form_hasFormCore_domain hB
  have hD_le : D ≤ T.toPMap.domain := hcore.le_domain
  have hD_le_q : D ≤ q.domain := hD_le.trans hdom_core.le_domain
  obtain ⟨γ, hγ⟩ := q.exists_coerciveShift
  rw [SemiboundedForm.hasFormCore_iff_of_shift hγ]
  refine ⟨hD_le_q, ?_⟩
  have hS_dense : Dense {x : SemiboundedForm.FormSpace q γ hγ | x.val.1 ∈ T.toPMap.domain} :=
    hdom_core.2 γ hγ
  rw [dense_iff_closure_eq]
  apply Set.Subset.antisymm (Set.subset_univ _)
  rw [← hS_dense.closure_eq]
  refine closure_minimal ?_ isClosed_closure
  intro x hx
  have hx_dom : x.val.1 ∈ T.toPMap.domain := hx
  have hx_cl : (x.val.1, T.toPMap ⟨x.val.1, hx_dom⟩) ∈
      (T.toPMap.domRestrict D).graph.topologicalClosure := by
    have hmem : (x.val.1, T.toPMap ⟨x.val.1, hx_dom⟩) ∈ (T.toPMap.domRestrict D).closure.graph := by
      rw [hcore.2]; exact LinearPMap.mem_graph T.toPMap ⟨x.val.1, hx_dom⟩
    have hcl : (T.toPMap.domRestrict D).IsClosable :=
      T.isClosed.isClosable.leIsClosable LinearPMap.domRestrict_le
    rwa [← hcl.graph_closure_eq_closure_graph] at hmem
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, mem_closure_iff_seq_limit] at hx_cl
  obtain ⟨p, hp_mem, hp_lim⟩ := hx_cl
  have hp_D : ∀ n, (p n).1 ∈ D := fun n => by
    have hpm := hp_mem n
    rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hpm
    rcases hpm with ⟨w, hw1, _⟩
    exact hw1 ▸ w.2.1
  have hp_T : ∀ n, (p n).2 = T.toPMap ⟨(p n).1, hD_le (hp_D n)⟩ := fun n => by
    have hpm := hp_mem n
    rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hpm
    rcases hpm with ⟨w, hw1, hw2⟩
    rw [← hw2]
    change T.toPMap ⟨w.1, hD_le w.2.1⟩ = T.toPMap ⟨(p n).1, hD_le (hp_D n)⟩
    congr 1; exact Subtype.ext hw1
  let u : ℕ → SemiboundedForm.FormSpace q γ hγ := fun n => ⟨⟨(p n).1, hD_le_q (hp_D n)⟩⟩
  have hu_mem : ∀ n, u n ∈ {y : SemiboundedForm.FormSpace q γ hγ | y.val.1 ∈ D} := fun n => hp_D n
  have hu_lim : Tendsto u atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_eq : ∀ n, ‖u n - x‖ ^ 2 =
        (⟪(p n).1 - x.val.1, (p n).2 - T.toPMap ⟨x.val.1, hx_dom⟩⟫_ℂ).re +
          γ * ‖(p n).1 - x.val.1‖ ^ 2 := fun n => by
      rw [SemiboundedForm.FormSpace.norm_sq_eq]
      have hdiff_dom : (p n).1 - x.val.1 ∈ T.toPMap.domain :=
        T.toPMap.domain.sub_mem (hD_le (hp_D n)) hx_dom
      have hev := T.form_eval_domain hB ⟨(p n).1 - x.val.1, hdiff_dom⟩
      have hTsub : T.toPMap ⟨(p n).1 - x.val.1, hdiff_dom⟩ = (p n).2 - T.toPMap ⟨x.val.1, hx_dom⟩ := by
        rw [hp_T n]
        exact LinearPMap.map_sub T.toPMap ⟨(p n).1, hD_le (hp_D n)⟩ ⟨x.val.1, hx_dom⟩
      rw [hTsub] at hev
      change q.eval ⟨(p n).1 - x.val.1, _⟩ + γ * ‖(p n).1 - x.val.1‖ ^ 2 = _
      rw [hev]
    have h1 : Tendsto (fun n => (p n).1 - x.val.1) atTop (𝓝 0) := by
      simpa using ((continuous_fst.continuousAt.tendsto).comp hp_lim).sub (tendsto_const_nhds (x := x.val.1))
    have h2 : Tendsto (fun n => (p n).2 - T.toPMap ⟨x.val.1, hx_dom⟩) atTop (𝓝 0) := by
      simpa using ((continuous_snd.continuousAt.tendsto).comp hp_lim).sub
        (tendsto_const_nhds (x := T.toPMap ⟨x.val.1, hx_dom⟩))
    have hsq_lim : Tendsto (fun n => ‖u n - x‖ ^ 2) atTop (𝓝 0) := by
      simp_rw [hsq_eq]
      have h3 := (Complex.continuous_re.continuousAt.tendsto).comp (h1.inner h2)
      have h4 := (h1.norm.pow 2).const_mul γ
      simpa using h3.add h4
    have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto).comp hsq_lim
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  exact mem_closure_of_tendsto hu_lim (Eventually.of_forall hu_mem)

private lemma orth_eq_zero_of_hasCore {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : SelfAdjointOperator H) (hT0 : T.toPMap.IsSemiboundedBelow 0)
    {D : Submodule ℂ H} (hcore : T.toPMap.HasCore D) {w : H}
    (horth : ∀ ξ : D, ⟪w, T.toPMap ⟨ξ.1, hcore.le_domain ξ.2⟩ + ξ.1⟫_ℂ = 0) :
    w = 0 := by
  have hres : ((-1 : ℝ) : ℂ) ∈ operatorResolventSet T.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint hT0 (by norm_num)).1
  have hzero_all : ∀ y : H, ⟪w, y⟫_ℂ = 0 := fun y => by
    set z := resolvent T.toPMap ((-1 : ℝ) : ℂ) y
    have hz_dom : z ∈ T.toPMap.domain := resolvent_mem_domain hres y
    have hy_eq : T.toPMap ⟨z, hz_dom⟩ + z = y := by
      have hsub := subScalar_resolvent_apply hres y
      simpa [z, sub_neg_eq_add] using hsub
    have hz_cl : (z, T.toPMap ⟨z, hz_dom⟩) ∈ (T.toPMap.domRestrict D).graph.topologicalClosure := by
      have hmem : (z, T.toPMap ⟨z, hz_dom⟩) ∈ (T.toPMap.domRestrict D).closure.graph := by
        rw [hcore.2]; exact LinearPMap.mem_graph T.toPMap ⟨z, hz_dom⟩
      have hcl : (T.toPMap.domRestrict D).IsClosable :=
        T.isClosed.isClosable.leIsClosable LinearPMap.domRestrict_le
      rwa [← hcl.graph_closure_eq_closure_graph] at hmem
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, mem_closure_iff_seq_limit] at hz_cl
    obtain ⟨p, hp_mem, hp_lim⟩ := hz_cl
    have htend_y : Tendsto (fun n => (p n).2 + (p n).1) atTop (𝓝 y) := by
      rw [← hy_eq]
      exact ((continuous_snd.continuousAt.tendsto).comp hp_lim).add
        ((continuous_fst.continuousAt.tendsto).comp hp_lim)
    have htend_ip := Filter.Tendsto.inner (𝕜 := ℂ) (tendsto_const_nhds (x := w)) htend_y
    have h0 : ∀ n, ⟪w, (p n).2 + (p n).1⟫_ℂ = 0 := fun n => by
      have hpm := hp_mem n
      rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hpm
      rcases hpm with ⟨u, hu1, hu2⟩
      rw [← hu2, ← hu1]
      exact horth ⟨u.1, u.2.1⟩
    exact tendsto_nhds_unique htend_ip (by simpa only [h0] using (tendsto_const_nhds (x := (0 : ℂ))))
  have := hzero_all w
  rw [inner_self_eq_zero (𝕜 := ℂ)] at this
  exact this

private lemma dGamma_yosida_tendsto_on_expVec_span (A : SelfAdjointOperator ℌ)
    (hA0 : A.toPMap.IsSemiboundedBelow 0) :
    let D : Submodule ℂ (FockSpace ℌ) :=
      Submodule.span ℂ {ψ : FockSpace ℌ | ∃ h : A.toPMap.domain, ψ = expVec (h : ℌ)}
    have hD_le : D ≤ (dGamma A).toPMap.domain := (dGamma_hasCore_expVec A).le_domain
    have hD_le_ε : ∀ ε : ℝ, D ≤ (dGamma (SelfAdjointOperator.ofCLM (yosidaOp A hA0 ε)
        (yosidaOp_isSelfAdjoint A hA0 ε))).toPMap.domain := fun ε =>
      Submodule.span_le.mpr (by
        rintro _ ⟨h, rfl⟩
        exact expVec_mem_dGamma (SelfAdjointOperator.ofCLM (yosidaOp A hA0 ε)
          (yosidaOp_isSelfAdjoint A hA0 ε)) ⟨h.1, trivial⟩)
    ∀ ξ : D, Tendsto (fun ε : ℝ =>
        (dGamma (SelfAdjointOperator.ofCLM (yosidaOp A hA0 ε) (yosidaOp_isSelfAdjoint A hA0 ε))).toPMap
          ⟨ξ.1, hD_le_ε ε ξ.2⟩)
        (𝓝[>] 0) (𝓝 ((dGamma A).toPMap ⟨ξ.1, hD_le ξ.2⟩)) := by
  intro D hD_le hD_le_ε ⟨ξ, hξ⟩
  induction hξ using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨h, rfl⟩
    have heq_A : (dGamma A).toPMap ⟨expVec (h : ℌ), hD_le (Submodule.subset_span ⟨h, rfl⟩)⟩ =
        create (A.toPMap h) ⟨expVec (h : ℌ), expVec_mem_createDomain _ _⟩ :=
      dGamma_expVec A h
    have heq_ε : ∀ ε : ℝ,
        (dGamma (SelfAdjointOperator.ofCLM (yosidaOp A hA0 ε) (yosidaOp_isSelfAdjoint A hA0 ε))).toPMap
          ⟨expVec (h : ℌ), hD_le_ε ε (Submodule.subset_span ⟨h, rfl⟩)⟩ =
        create (yosidaOp A hA0 ε (h : ℌ)) ⟨expVec (h : ℌ), expVec_mem_createDomain _ _⟩ := fun ε =>
      dGamma_expVec (SelfAdjointOperator.ofCLM (yosidaOp A hA0 ε) (yosidaOp_isSelfAdjoint A hA0 ε)) ⟨h.1, trivial⟩
    simp_rw [heq_ε, heq_A]
    have hsub_cre : ∀ g₁ g₂ : ℌ,
        ‖create g₁ ⟨expVec (h : ℌ), expVec_mem_createDomain _ _⟩ -
          create g₂ ⟨expVec (h : ℌ), expVec_mem_createDomain _ _⟩‖ ≤
          ‖g₁ - g₂‖ * (‖totalAnnihilate ⟨expVec (h : ℌ), mem_totDom (expVec_mem_numFormDomain h.1)⟩‖ +
            ‖expVec (h : ℌ)‖) := fun g₁ g₂ => by
      have hdiff : create g₁ ⟨expVec (h : ℌ), expVec_mem_createDomain _ _⟩ -
          create g₂ ⟨expVec (h : ℌ), expVec_mem_createDomain _ _⟩ =
          create (g₁ - g₂) ⟨expVec (h : ℌ), expVec_mem_createDomain _ _⟩ := by
        ext n; cases n with
        | zero => simp only [lp.coeFn_sub, Pi.sub_apply, create_apply_zero, sub_self]
        | succ n =>
          simp only [lp.coeFn_sub, Pi.sub_apply, create_apply_succ]
          have hadd : createSector n (g₁ - g₂) + createSector n g₂ = createSector n g₁ := by
            rw [← createSector_add, sub_add_cancel]
          have happ := congrArg (fun L => L (expVec (h : ℌ) n)) hadd
          exact sub_eq_of_eq_add happ.symm
      rw [hdiff]
      have hsq := norm_create_sq_num (g₁ - g₂) ⟨expVec (h : ℌ), expVec_mem_numFormDomain h.1⟩
      have h1 : ‖annihilate (g₁ - g₂) ⟨expVec (h : ℌ), mem_annDom _ (expVec_mem_numFormDomain h.1)⟩‖ ≤
          ‖g₁ - g₂‖ * ‖totalAnnihilate ⟨expVec (h : ℌ), mem_totDom (expVec_mem_numFormDomain h.1)⟩‖ := by
        rw [← contractLeft_totAnn (g₁ - g₂) ⟨expVec (h : ℌ), expVec_mem_numFormDomain h.1⟩]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (norm_contractLeft_le (g₁ - g₂)) (norm_nonneg _))
      have hsq' : ‖create (g₁ - g₂) ⟨expVec (h : ℌ), expVec_mem_createDomain _ _⟩‖ ^ 2 ≤
          (‖g₁ - g₂‖ * (‖totalAnnihilate ⟨expVec (h : ℌ), mem_totDom (expVec_mem_numFormDomain h.1)⟩‖ +
            ‖expVec (h : ℌ)‖)) ^ 2 := by
        have h1sq := pow_le_pow_left₀ (norm_nonneg _) h1 2
        rw [hsq]
        nlinarith [mul_nonneg (norm_nonneg (totalAnnihilate ⟨expVec (h : ℌ), mem_totDom (expVec_mem_numFormDomain h.1)⟩))
          (norm_nonneg (expVec (h : ℌ))), sq_nonneg ‖g₁ - g₂‖]
      by_contra hlt; push Not at hlt
      have := pow_lt_pow_left₀ hlt (by positivity) two_ne_zero; linarith
    rw [Metric.tendsto_nhds]
    intro δ hδ
    set M := ‖totalAnnihilate ⟨expVec (h : ℌ), mem_totDom (expVec_mem_numFormDomain h.1)⟩‖ +
      ‖expVec (h : ℌ)‖ + 1
    have hM : 0 < M := by positivity
    have ht := Metric.tendsto_nhds.mp (yosidaOp_le_inner_and_tendsto A hA0 h).2 (δ / M) (by positivity)
    refine ht.mono fun ε hε => ?_
    rw [dist_eq_norm] at hε ⊢
    calc ‖create (yosidaOp A hA0 ε (h : ℌ)) ⟨expVec (h : ℌ), expVec_mem_createDomain _ _⟩ -
          create (A.toPMap h) ⟨expVec (h : ℌ), expVec_mem_createDomain _ _⟩‖
        ≤ ‖yosidaOp A hA0 ε (h : ℌ) - A.toPMap h‖ *
            (‖totalAnnihilate ⟨expVec (h : ℌ), mem_totDom (expVec_mem_numFormDomain h.1)⟩‖ +
              ‖expVec (h : ℌ)‖) := hsub_cre _ _
      _ ≤ ‖yosidaOp A hA0 ε (h : ℌ) - A.toPMap h‖ * M :=
          mul_le_mul_of_nonneg_left (by dsimp only [M]; linarith) (norm_nonneg _)
      _ < (δ / M) * M := mul_lt_mul_of_pos_right hε hM
      _ = δ := div_mul_cancel₀ δ hM.ne'
  | zero =>
    have h0_A : (dGamma A).toPMap ⟨0, hD_le (Submodule.zero_mem D)⟩ = 0 :=
      (dGamma A).toPMap.map_zero
    have h0_ε : ∀ ε : ℝ,
        (dGamma (SelfAdjointOperator.ofCLM (yosidaOp A hA0 ε) (yosidaOp_isSelfAdjoint A hA0 ε))).toPMap
          ⟨0, hD_le_ε ε (Submodule.zero_mem D)⟩ = 0 := fun ε =>
      (dGamma (SelfAdjointOperator.ofCLM (yosidaOp A hA0 ε) (yosidaOp_isSelfAdjoint A hA0 ε))).toPMap.map_zero
    simp_rw [h0_A, h0_ε]
    exact tendsto_const_nhds
  | add x y hx hy ihx ihy =>
    have h1 : ∀ ε : ℝ,
        (dGamma (SelfAdjointOperator.ofCLM (yosidaOp A hA0 ε) (yosidaOp_isSelfAdjoint A hA0 ε))).toPMap
          ⟨x + y, hD_le_ε ε (Submodule.add_mem _ hx hy)⟩ =
        (dGamma (SelfAdjointOperator.ofCLM (yosidaOp A hA0 ε) (yosidaOp_isSelfAdjoint A hA0 ε))).toPMap
          ⟨x, hD_le_ε ε hx⟩ +
        (dGamma (SelfAdjointOperator.ofCLM (yosidaOp A hA0 ε) (yosidaOp_isSelfAdjoint A hA0 ε))).toPMap
          ⟨y, hD_le_ε ε hy⟩ := fun ε =>
      LinearPMap.map_add _ ⟨x, hD_le_ε ε hx⟩ ⟨y, hD_le_ε ε hy⟩
    have h2 : (dGamma A).toPMap ⟨x + y, hD_le (Submodule.add_mem _ hx hy)⟩ =
        (dGamma A).toPMap ⟨x, hD_le hx⟩ + (dGamma A).toPMap ⟨y, hD_le hy⟩ :=
      LinearPMap.map_add _ ⟨x, hD_le hx⟩ ⟨y, hD_le hy⟩
    simp_rw [h1, h2]; exact ihx.add ihy
  | smul c x hx ihx =>
    have h1 : ∀ ε : ℝ,
        (dGamma (SelfAdjointOperator.ofCLM (yosidaOp A hA0 ε) (yosidaOp_isSelfAdjoint A hA0 ε))).toPMap
          ⟨c • x, hD_le_ε ε (Submodule.smul_mem _ c hx)⟩ =
        c • (dGamma (SelfAdjointOperator.ofCLM (yosidaOp A hA0 ε) (yosidaOp_isSelfAdjoint A hA0 ε))).toPMap
          ⟨x, hD_le_ε ε hx⟩ := fun ε =>
      LinearPMap.map_smul _ c ⟨x, hD_le_ε ε hx⟩
    have h2 : (dGamma A).toPMap ⟨c • x, hD_le (Submodule.smul_mem _ c hx)⟩ =
        c • (dGamma A).toPMap ⟨x, hD_le hx⟩ :=
      LinearPMap.map_smul _ c ⟨x, hD_le hx⟩
    simp_rw [h1, h2]; exact ihx.const_smul c

/-- **Yosida Form-Domain Criterion for `dΓ(A)` (No Mass Gap Required)**:
If `φ ∈ numFormDomain ℌ` and `q_{dΓ(A_ε)}[φ] → L` as `ε → 0⁺`, then `φ ∈ Q(dΓ(A))` and
`q_{dΓ(A)}[φ] = L`. -/
theorem mem_dGamma_form_and_eval_eq_of_yosida_tendsto (A : SelfAdjointOperator ℌ)
    (hA0 : A.toPMap.IsSemiboundedBelow 0) (φ : numFormDomain ℌ) {L : ℝ}
    (hlim : Tendsto (fun ε : ℝ =>
        if hε : 0 < ε then
          let Tε := SelfAdjointOperator.ofCLM (yosidaOp A hA0 ε) (yosidaOp_isSelfAdjoint A hA0 ε)
          have hTε0 : Tε.toPMap.IsSemiboundedBelow 0 :=
            ⟨Tε.isSymmetric, fun x => by rw [zero_mul]; exact yosidaOp_inner_nonneg A hA0 hε x.1⟩
          ((dGamma Tε).form (dGamma_bddBelow_of_nonneg Tε hTε0)).eval
            ⟨φ.1, (dGamma_ofCLM_form_eq_norm_rTensor (yosidaOp A hA0 ε)
              (yosidaOp_isSelfAdjoint A hA0 ε) (yosidaOp_inner_nonneg A hA0 hε)).choose φ.2⟩
        else 0) (𝓝[>] 0) (𝓝 L)) :
    ∃ hmem : φ.1 ∈ ((dGamma A).form (dGamma_bddBelow_of_nonneg A hA0)).domain,
      ((dGamma A).form (dGamma_bddBelow_of_nonneg A hA0)).eval ⟨φ.1, hmem⟩ = L := by
  set qA := (dGamma A).form (dGamma_bddBelow_of_nonneg A hA0)
  have hγA : qA.IsCoerciveShift 1 := fun x => by
    have hnn := (dGamma A).form_eval_nonneg (dGamma_isSemiboundedBelow_zero A hA0) x
    linarith
  have : CompleteSpace (SemiboundedForm.FormSpace qA 1 hγA) :=
    ((dGamma A).form_isClosed (dGamma_bddBelow_of_nonneg A hA0)).completeSpace hγA
  set D : Submodule ℂ (FockSpace ℌ) :=
    Submodule.span ℂ {ψ : FockSpace ℌ | ∃ h : A.toPMap.domain, ψ = expVec (h : ℌ)}
  have hcore := dGamma_hasCore_expVec A
  have hD_le : D ≤ (dGamma A).toPMap.domain := hcore.le_domain
  have hD_le_qA : D ≤ qA.domain := hD_le.trans ((dGamma A).form_hasFormCore_domain _).le_domain
  have hD_le_ε : ∀ ε : ℝ, D ≤ (dGamma (SelfAdjointOperator.ofCLM (yosidaOp A hA0 ε)
      (yosidaOp_isSelfAdjoint A hA0 ε))).toPMap.domain := fun ε =>
    Submodule.span_le.mpr (by
      rintro _ ⟨h, rfl⟩
      exact expVec_mem_dGamma (SelfAdjointOperator.ofCLM (yosidaOp A hA0 ε)
        (yosidaOp_isSelfAdjoint A hA0 ε)) ⟨h.1, trivial⟩)
  have hD_tend := dGamma_yosida_tendsto_on_expVec_span A hA0
  have hL_nn : 0 ≤ L := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [hε, ↓reduceDIte]
    set Tε := SelfAdjointOperator.ofCLM (yosidaOp A hA0 ε) (yosidaOp_isSelfAdjoint A hA0 ε)
    have hTε0 : Tε.toPMap.IsSemiboundedBelow 0 :=
      ⟨Tε.isSymmetric, fun x => by rw [zero_mul]; exact yosidaOp_inner_nonneg A hA0 hε x.1⟩
    have := (dGamma Tε).form_eval_nonneg (dGamma_isSemiboundedBelow_zero Tε hTε0)
      ⟨φ.1, (dGamma_ofCLM_form_eq_norm_rTensor (yosidaOp A hA0 ε)
        (yosidaOp_isSelfAdjoint A hA0 ε) (yosidaOp_inner_nonneg A hA0 hε)).choose φ.2⟩
    simpa using this
  have hD_bd : ∀ ξ : D,
      ‖⟪(dGamma A).toPMap ⟨ξ.1, hD_le ξ.2⟩ + ξ.1, φ.1⟫_ℂ‖ ≤
        Real.sqrt (L + ‖φ.1‖ ^ 2) *
          ‖(⟨⟨ξ.1, hD_le_qA ξ.2⟩⟩ : SemiboundedForm.FormSpace qA 1 hγA)‖ := by
    intro ξ
    have ht_lhs : Tendsto (fun ε : ℝ =>
        ‖⟪(dGamma (SelfAdjointOperator.ofCLM (yosidaOp A hA0 ε) (yosidaOp_isSelfAdjoint A hA0 ε))).toPMap
            ⟨ξ.1, hD_le_ε ε ξ.2⟩ + ξ.1, φ.1⟫_ℂ‖)
        (𝓝[>] 0) (𝓝 ‖⟪(dGamma A).toPMap ⟨ξ.1, hD_le ξ.2⟩ + ξ.1, φ.1⟫_ℂ‖) :=
      (((hD_tend ξ).add tendsto_const_nhds).inner tendsto_const_nhds).norm
    have ht_rhs : Tendsto (fun ε : ℝ =>
        Real.sqrt ((if hε : 0 < ε then
            let Tε := SelfAdjointOperator.ofCLM (yosidaOp A hA0 ε) (yosidaOp_isSelfAdjoint A hA0 ε)
            have hTε0 : Tε.toPMap.IsSemiboundedBelow 0 :=
              ⟨Tε.isSymmetric, fun x => by rw [zero_mul]; exact yosidaOp_inner_nonneg A hA0 hε x.1⟩
            ((dGamma Tε).form (dGamma_bddBelow_of_nonneg Tε hTε0)).eval
              ⟨φ.1, (dGamma_ofCLM_form_eq_norm_rTensor (yosidaOp A hA0 ε)
                (yosidaOp_isSelfAdjoint A hA0 ε) (yosidaOp_inner_nonneg A hA0 hε)).choose φ.2⟩
          else 0) + ‖φ.1‖ ^ 2) *
        ‖(⟨⟨ξ.1, hD_le_qA ξ.2⟩⟩ : SemiboundedForm.FormSpace qA 1 hγA)‖)
        (𝓝[>] 0)
        (𝓝 (Real.sqrt (L + ‖φ.1‖ ^ 2) *
          ‖(⟨⟨ξ.1, hD_le_qA ξ.2⟩⟩ : SemiboundedForm.FormSpace qA 1 hγA)‖)) :=
      ((Real.continuous_sqrt.continuousAt.tendsto).comp (hlim.add tendsto_const_nhds)).mul_const _
    refine le_of_tendsto_of_tendsto ht_lhs ht_rhs ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [hε, ↓reduceDIte]
    set Tε := SelfAdjointOperator.ofCLM (yosidaOp A hA0 ε) (yosidaOp_isSelfAdjoint A hA0 ε)
    have hTε0 : Tε.toPMap.IsSemiboundedBelow 0 :=
      ⟨Tε.isSymmetric, fun x => by rw [zero_mul]; exact yosidaOp_inner_nonneg A hA0 hε x.1⟩
    set qε := (dGamma Tε).form (dGamma_bddBelow_of_nonneg Tε hTε0)
    have hγε : qε.IsCoerciveShift 1 := fun z => by
      have := (dGamma Tε).form_eval_nonneg (dGamma_isSemiboundedBelow_zero Tε hTε0) z; linarith
    have hξ_dε : ξ.1 ∈ (dGamma Tε).toPMap.domain := hD_le_ε ε ξ.2
    have hξ_qε : ξ.1 ∈ qε.domain := ((dGamma Tε).form_hasFormCore_domain _).le_domain hξ_dε
    have hφ_qε : φ.1 ∈ qε.domain :=
      (dGamma_ofCLM_form_eq_norm_rTensor (yosidaOp A hA0 ε)
        (yosidaOp_isSelfAdjoint A hA0 ε) (yosidaOp_inner_nonneg A hA0 hε)).choose φ.2
    have hform_ip : ⟪(dGamma Tε).toPMap ⟨ξ.1, hξ_dε⟩ + ξ.1, φ.1⟫_ℂ =
        ⟪(⟨⟨ξ.1, hξ_qε⟩⟩ : SemiboundedForm.FormSpace qε 1 hγε), ⟨⟨φ.1, hφ_qε⟩⟩⟫_ℂ := by
      have h1 := (dGamma Tε).form_toSelfAdjointOperator (dGamma_bddBelow_of_nonneg Tε hTε0)
      have hdom_eq : (dGamma Tε).toPMap.domain = qε.associatedDomain :=
        (congrArg (fun S : SelfAdjointOperator _ => S.toPMap.domain) h1).symm
      have hξ_assoc : ξ.1 ∈ qε.associatedDomain := hdom_eq ▸ hξ_dε
      have hval : qε.associatedPMap ((dGamma Tε).form_dense_domain _) ⟨ξ.1, hξ_assoc⟩ =
          (dGamma Tε).toPMap ⟨ξ.1, hξ_dε⟩ := selfAdjoint_apply_eq_of_eq h1 hξ_assoc hξ_dε
      have hinner := SemiboundedForm.associatedPMap_inner qε ((dGamma Tε).form_dense_domain _)
        ⟨ξ.1, hξ_assoc⟩ ⟨φ.1, hφ_qε⟩
      rw [hval] at hinner
      have hconj := congrArg (starRingEnd ℂ) hinner
      rw [inner_conj_symm, qε.isHermitian] at hconj
      change ⟪(dGamma Tε).toPMap ⟨ξ.1, hξ_dε⟩ + ξ.1, φ.1⟫_ℂ =
        qε.toSesq ⟨ξ.1, hξ_qε⟩ ⟨φ.1, hφ_qε⟩ + ((1 : ℝ) : ℂ) * ⟪ξ.1, φ.1⟫_ℂ
      rw [inner_add_left, hconj, Complex.ofReal_one, one_mul]
    rw [hform_ip]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (⟨⟨ξ.1, hξ_qε⟩⟩ : SemiboundedForm.FormSpace qε 1 hγε) ⟨⟨φ.1, hφ_qε⟩⟩
    have hφ_norm : ‖(⟨⟨φ.1, hφ_qε⟩⟩ : SemiboundedForm.FormSpace qε 1 hγε)‖ =
        Real.sqrt (qε.eval ⟨φ.1, hφ_qε⟩ + ‖φ.1‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), SemiboundedForm.FormSpace.norm_sq_eq, one_mul]
    have hξ_norm_le : ‖(⟨⟨ξ.1, hξ_qε⟩⟩ : SemiboundedForm.FormSpace qε 1 hγε)‖ ≤
        ‖(⟨⟨ξ.1, hD_le_qA ξ.2⟩⟩ : SemiboundedForm.FormSpace qA 1 hγA)‖ := by
      have hmono := (dGamma_yosidaOp_form_le A hA0 hε).2 ⟨ξ.1, hD_le_qA ξ.2⟩
      have hsq : ‖(⟨⟨ξ.1, hξ_qε⟩⟩ : SemiboundedForm.FormSpace qε 1 hγε)‖ ^ 2 ≤
          ‖(⟨⟨ξ.1, hD_le_qA ξ.2⟩⟩ : SemiboundedForm.FormSpace qA 1 hγA)‖ ^ 2 := by
        rw [SemiboundedForm.FormSpace.norm_sq_eq, SemiboundedForm.FormSpace.norm_sq_eq, one_mul]
        linarith
      by_contra hlt; push Not at hlt
      have := pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero; linarith
    calc ‖⟪(⟨⟨ξ.1, hξ_qε⟩⟩ : SemiboundedForm.FormSpace qε 1 hγε), ⟨⟨φ.1, hφ_qε⟩⟩⟫_ℂ‖
        ≤ ‖(⟨⟨ξ.1, hξ_qε⟩⟩ : SemiboundedForm.FormSpace qε 1 hγε)‖ *
          ‖(⟨⟨φ.1, hφ_qε⟩⟩ : SemiboundedForm.FormSpace qε 1 hγε)‖ := hcs
      _ = Real.sqrt (qε.eval ⟨φ.1, hφ_qε⟩ + ‖φ.1‖ ^ 2) *
          ‖(⟨⟨ξ.1, hξ_qε⟩⟩ : SemiboundedForm.FormSpace qε 1 hγε)‖ := by rw [hφ_norm, mul_comm]
      _ ≤ Real.sqrt (qε.eval ⟨φ.1, hφ_qε⟩ + ‖φ.1‖ ^ 2) *
          ‖(⟨⟨ξ.1, hD_le_qA ξ.2⟩⟩ : SemiboundedForm.FormSpace qA 1 hγA)‖ :=
        mul_le_mul_of_nonneg_left hξ_norm_le (Real.sqrt_nonneg _)
  set H₁ := SemiboundedForm.FormSpace qA 1 hγA
  set D₁ : Submodule ℂ H₁ :=
    { carrier := {x : H₁ | x.val.1 ∈ D}
      add_mem' := fun hx hy => D.add_mem hx hy
      zero_mem' := D.zero_mem
      smul_mem' := fun c _ hx => D.smul_mem c hx }
  have hD₁_dense : Dense (D₁ : Set H₁) :=
    (selfAdjoint_form_hasFormCore_of_hasCore (dGamma A) (dGamma_bddBelow_of_nonneg A hA0) hcore).2 1 hγA
  let ℓ₀ : D₁ →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun x => ⟪φ.1, (dGamma A).toPMap ⟨x.1.val.1, hD_le x.2⟩ + x.1.val.1⟫_ℂ
        map_add' := fun x y => by
          have hadd : (dGamma A).toPMap ⟨(x + y).1.val.1, hD_le (x + y).2⟩ =
              (dGamma A).toPMap ⟨x.1.val.1, hD_le x.2⟩ + (dGamma A).toPMap ⟨y.1.val.1, hD_le y.2⟩ :=
            LinearPMap.map_add _ ⟨x.1.val.1, hD_le x.2⟩ ⟨y.1.val.1, hD_le y.2⟩
          rw [hadd]
          change ⟪φ.1, _ + _ + (x.1.val.1 + y.1.val.1)⟫_ℂ = _
          rw [show (dGamma A).toPMap ⟨x.1.val.1, hD_le x.2⟩ + (dGamma A).toPMap ⟨y.1.val.1, hD_le y.2⟩ +
              (x.1.val.1 + y.1.val.1) =
              ((dGamma A).toPMap ⟨x.1.val.1, hD_le x.2⟩ + x.1.val.1) +
              ((dGamma A).toPMap ⟨y.1.val.1, hD_le y.2⟩ + y.1.val.1) by abel, inner_add_right]
        map_smul' := fun c x => by
          have hsm : (dGamma A).toPMap ⟨(c • x).1.val.1, hD_le (c • x).2⟩ =
              c • (dGamma A).toPMap ⟨x.1.val.1, hD_le x.2⟩ :=
            LinearPMap.map_smul _ c ⟨x.1.val.1, hD_le x.2⟩
          rw [hsm]
          change ⟪φ.1, c • _ + c • x.1.val.1⟫_ℂ = c * _
          rw [← smul_add, inner_smul_right] }
      (Real.sqrt (L + ‖φ.1‖ ^ 2))
      (fun x => by
        change ‖⟪φ.1, (dGamma A).toPMap ⟨x.1.val.1, hD_le x.2⟩ + x.1.val.1⟫_ℂ‖ ≤ _
        rw [← Complex.norm_conj, inner_conj_symm]
        exact hD_bd ⟨x.1.val.1, x.2⟩)
  have hD₁_dr : DenseRange (D₁.subtypeL : D₁ →L[ℂ] H₁) := by
    simpa [DenseRange, Submodule.coe_subtypeL, Subtype.range_coe] using hD₁_dense
  have hD₁_ui : IsUniformInducing (D₁.subtypeL : D₁ →L[ℂ] H₁) :=
    isUniformEmbedding_subtype_val.isUniformInducing
  let ℓ : H₁ →L[ℂ] ℂ := ℓ₀.extend D₁.subtypeL
  have hℓ_eq : ∀ x : D₁, ℓ (x : H₁) = ℓ₀ x := fun x => ℓ₀.extend_eq hD₁_dr hD₁_ui x
  have hℓ_norm : ‖ℓ‖ ≤ Real.sqrt (L + ‖φ.1‖ ^ 2) := by
    have h1 : ‖ℓ‖ ≤ (1 : ℝ≥0) * ‖ℓ₀‖ := ℓ₀.opNorm_extend_le (N := 1) hD₁_dr (fun x => by simp)
    rw [NNReal.coe_one, one_mul] at h1
    exact h1.trans (LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _)
  let η : H₁ := (InnerProductSpace.toDual ℂ H₁).symm ℓ
  have hη_ip : ∀ x : H₁, ⟪η, x⟫_ℂ = ℓ x := fun x => InnerProductSpace.toDual_symm_apply
  have hη_norm : ‖η‖ ≤ Real.sqrt (L + ‖φ.1‖ ^ 2) := by
    have : ‖η‖ = ‖ℓ‖ := LinearIsometryEquiv.norm_map _ ℓ
    linarith
  have horth : ∀ ξ : D, ⟪η.val.1 - φ.1, (dGamma A).toPMap ⟨ξ.1, hD_le ξ.2⟩ + ξ.1⟫_ℂ = 0 := by
    intro ξ
    have h1 := hη_ip ⟨⟨ξ.1, hD_le_qA ξ.2⟩⟩
    have h2 := hℓ_eq ⟨⟨⟨ξ.1, hD_le_qA ξ.2⟩⟩, ξ.2⟩
    have hform_ip : ⟪η, (⟨⟨ξ.1, hD_le_qA ξ.2⟩⟩ : H₁)⟫_ℂ =
        ⟪η.val.1, (dGamma A).toPMap ⟨ξ.1, hD_le ξ.2⟩ + ξ.1⟫_ℂ := by
      have hf := (dGamma A).form_toSelfAdjointOperator (dGamma_bddBelow_of_nonneg A hA0)
      have hdom_eq : (dGamma A).toPMap.domain = qA.associatedDomain :=
        (congrArg (fun S : SelfAdjointOperator _ => S.toPMap.domain) hf).symm
      have hξ_assoc : ξ.1 ∈ qA.associatedDomain := hdom_eq ▸ hD_le ξ.2
      have hval : qA.associatedPMap ((dGamma A).form_dense_domain _) ⟨ξ.1, hξ_assoc⟩ =
          (dGamma A).toPMap ⟨ξ.1, hD_le ξ.2⟩ := selfAdjoint_apply_eq_of_eq hf hξ_assoc (hD_le ξ.2)
      have hinner := SemiboundedForm.associatedPMap_inner qA ((dGamma A).form_dense_domain _)
        ⟨ξ.1, hξ_assoc⟩ η.val
      rw [hval] at hinner
      change qA.toSesq η.val ⟨ξ.1, hD_le_qA ξ.2⟩ + ((1 : ℝ) : ℂ) * ⟪η.val.1, ξ.1⟫_ℂ = _
      rw [← hinner, Complex.ofReal_one, one_mul, inner_add_right]
    rw [inner_sub_left, ← hform_ip, h1, h2]
    exact sub_self _
  have hη_eq_φ : η.val.1 = φ.1 :=
    sub_eq_zero.mp (orth_eq_zero_of_hasCore (dGamma A) (dGamma_isSemiboundedBelow_zero A hA0) hcore horth)
  have hmem : φ.1 ∈ qA.domain := hη_eq_φ ▸ η.val.2
  refine ⟨hmem, le_antisymm ?_ ?_⟩
  · have hsq := pow_le_pow_left₀ (norm_nonneg η) hη_norm 2
    rw [Real.sq_sqrt (by positivity), SemiboundedForm.FormSpace.norm_sq_eq, one_mul] at hsq
    have hsub : η.val = ⟨φ.1, hmem⟩ := Subtype.ext hη_eq_φ
    rw [hsub] at hsq
    linarith
  · refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [hε, ↓reduceDIte]
    exact (dGamma_yosidaOp_form_le A hA0 hε).2 ⟨φ.1, hmem⟩

/-- Polarized Yosida form-pairing limit: if `φ₁, φ₂ ∈ numFormDomain ℌ` satisfy `φ₁, φ₂ ∈ Q(dΓ(A))`,
`q_{dΓ(A_ε)}[ψ] → q_{dΓ(A)}[ψ]` on their linear combinations `φ₁ ± φ₂, φ₁ ± i φ₂`, and
`q_{dΓ(A_ε)}(φ₁, φ₂) → z` as `ε → 0⁺`, then `q_{dΓ(A)}(φ₁, φ₂) = z`. -/
theorem dGamma_form_toSesq_eq_of_yosida_tendsto (A : SelfAdjointOperator ℌ)
    (hA0 : A.toPMap.IsSemiboundedBelow 0) (φ₁ φ₂ : numFormDomain ℌ)
    (h₁ : φ₁.1 ∈ ((dGamma A).form (dGamma_bddBelow_of_nonneg A hA0)).domain)
    (h₂ : φ₂.1 ∈ ((dGamma A).form (dGamma_bddBelow_of_nonneg A hA0)).domain)
    {z : ℂ}
    (hlim : Tendsto (fun ε : ℝ =>
        if hε : 0 < ε then
          let Tε := SelfAdjointOperator.ofCLM (yosidaOp A hA0 ε) (yosidaOp_isSelfAdjoint A hA0 ε)
          have hTε0 : Tε.toPMap.IsSemiboundedBelow 0 :=
            ⟨Tε.isSymmetric, fun x => by rw [zero_mul]; exact yosidaOp_inner_nonneg A hA0 hε x.1⟩
          let hdom := (dGamma_ofCLM_form_eq_norm_rTensor (yosidaOp A hA0 ε)
            (yosidaOp_isSelfAdjoint A hA0 ε) (yosidaOp_inner_nonneg A hA0 hε)).choose
          ((dGamma Tε).form (dGamma_bddBelow_of_nonneg Tε hTε0)).toSesq
            ⟨φ₁.1, hdom φ₁.2⟩ ⟨φ₂.1, hdom φ₂.2⟩
        else 0) (𝓝[>] 0) (𝓝 z))
    (hdiag : ∀ (ψ : numFormDomain ℌ)
        (hψ : ψ.1 ∈ ((dGamma A).form (dGamma_bddBelow_of_nonneg A hA0)).domain),
        Tendsto (fun ε : ℝ =>
          if hε : 0 < ε then
            let Tε := SelfAdjointOperator.ofCLM (yosidaOp A hA0 ε) (yosidaOp_isSelfAdjoint A hA0 ε)
            have hTε0 : Tε.toPMap.IsSemiboundedBelow 0 :=
              ⟨Tε.isSymmetric, fun x => by rw [zero_mul]; exact yosidaOp_inner_nonneg A hA0 hε x.1⟩
            ((dGamma Tε).form (dGamma_bddBelow_of_nonneg Tε hTε0)).eval
              ⟨ψ.1, (dGamma_ofCLM_form_eq_norm_rTensor (yosidaOp A hA0 ε)
                (yosidaOp_isSelfAdjoint A hA0 ε) (yosidaOp_inner_nonneg A hA0 hε)).choose ψ.2⟩
          else 0) (𝓝[>] 0)
          (𝓝 (((dGamma A).form (dGamma_bddBelow_of_nonneg A hA0)).eval ⟨ψ.1, hψ⟩))) :
    ((dGamma A).form (dGamma_bddBelow_of_nonneg A hA0)).toSesq ⟨φ₁.1, h₁⟩ ⟨φ₂.1, h₂⟩ = z := by
  set qA := (dGamma A).form (dGamma_bddBelow_of_nonneg A hA0)
  have hdiag_C : ∀ (ψ : numFormDomain ℌ) (hψ : ψ.1 ∈ qA.domain),
      Tendsto (fun ε : ℝ =>
        if hε : 0 < ε then
          let Tε := SelfAdjointOperator.ofCLM (yosidaOp A hA0 ε) (yosidaOp_isSelfAdjoint A hA0 ε)
          have hTε0 : Tε.toPMap.IsSemiboundedBelow 0 :=
            ⟨Tε.isSymmetric, fun x => by rw [zero_mul]; exact yosidaOp_inner_nonneg A hA0 hε x.1⟩
          let hdom := (dGamma_ofCLM_form_eq_norm_rTensor (yosidaOp A hA0 ε)
            (yosidaOp_isSelfAdjoint A hA0 ε) (yosidaOp_inner_nonneg A hA0 hε)).choose
          (((dGamma Tε).form (dGamma_bddBelow_of_nonneg Tε hTε0)).eval ⟨ψ.1, hdom ψ.2⟩ : ℂ)
        else 0) (𝓝[>] 0) (𝓝 (qA.eval ⟨ψ.1, hψ⟩ : ℂ)) := fun ψ hψ => by
    have h1 := (Complex.continuous_ofReal.continuousAt.tendsto).comp (hdiag ψ hψ)
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [Function.comp_apply, hε, ↓reduceDIte]
  have h1 := hdiag_C (φ₁ + φ₂) (qA.domain.add_mem h₁ h₂)
  have h2 := hdiag_C (φ₁ - φ₂) (qA.domain.sub_mem h₁ h₂)
  have h3 := hdiag_C (φ₁ + Complex.I • φ₂) (qA.domain.add_mem h₁ (qA.domain.smul_mem Complex.I h₂))
  have h4 := hdiag_C (φ₁ - Complex.I • φ₂) (qA.domain.sub_mem h₁ (qA.domain.smul_mem Complex.I h₂))
  have hcomb := (h1.sub h2).sub ((h3.sub h4).const_mul Complex.I)
  have hlim4 : Tendsto (fun ε : ℝ =>
      (4 : ℂ) * (if hε : 0 < ε then
        let Tε := SelfAdjointOperator.ofCLM (yosidaOp A hA0 ε) (yosidaOp_isSelfAdjoint A hA0 ε)
        have hTε0 : Tε.toPMap.IsSemiboundedBelow 0 :=
          ⟨Tε.isSymmetric, fun x => by rw [zero_mul]; exact yosidaOp_inner_nonneg A hA0 hε x.1⟩
        let hdom := (dGamma_ofCLM_form_eq_norm_rTensor (yosidaOp A hA0 ε)
          (yosidaOp_isSelfAdjoint A hA0 ε) (yosidaOp_inner_nonneg A hA0 hε)).choose
        ((dGamma Tε).form (dGamma_bddBelow_of_nonneg Tε hTε0)).toSesq
          ⟨φ₁.1, hdom φ₁.2⟩ ⟨φ₂.1, hdom φ₂.2⟩
      else 0)) (𝓝[>] 0) (𝓝 ((4 : ℂ) * qA.toSesq ⟨φ₁.1, h₁⟩ ⟨φ₂.1, h₂⟩)) := by
    rw [qA.polarization ⟨φ₁.1, h₁⟩ ⟨φ₂.1, h₂⟩]
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [hε, ↓reduceDIte]
    set Tε := SelfAdjointOperator.ofCLM (yosidaOp A hA0 ε) (yosidaOp_isSelfAdjoint A hA0 ε)
    have hTε0 : Tε.toPMap.IsSemiboundedBelow 0 :=
      ⟨Tε.isSymmetric, fun x => by rw [zero_mul]; exact yosidaOp_inner_nonneg A hA0 hε x.1⟩
    set qε := (dGamma Tε).form (dGamma_bddBelow_of_nonneg Tε hTε0)
    let hdom := (dGamma_ofCLM_form_eq_norm_rTensor (yosidaOp A hA0 ε)
      (yosidaOp_isSelfAdjoint A hA0 ε) (yosidaOp_inner_nonneg A hA0 hε)).choose
    exact (qε.polarization ⟨φ₁.1, hdom φ₁.2⟩ ⟨φ₂.1, hdom φ₂.2⟩).symm
  have h4eq := tendsto_nhds_unique hlim4 (hlim.const_mul (4 : ℂ))
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h4eq

end PauliFierzUV.Foundations.Fock
