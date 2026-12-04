import PauliFierzUV.Foundations.Fock.Bogoliubov.Basic

/-!
# Shared Quadratic Form & Bounded `dΓ` Bogoliubov Pairing Tools

This module provides operator/form infrastructure used by the finite-dimensional oscillator
normal form (`Oscillator.lean`) and the resolvent tools (`ResolventTools.lean`):

1. Real scalar shifts of self-adjoint operators (`addRealSelfAdjoint`,
   `infSpectrum_addRealSelfAdjoint`, `infSpectrum_dGamma_of_nonneg`).
2. Positive relatively form-bounded perturbations (`addPosRelBoundedForm`, closed for arbitrary
   `a ≥ 0, b ≥ 0` without a smallness assumption `a < 1`).
3. Unitary conjugation of closed semibounded forms (`conjUnitaryForm`,
   `conjUnitaryForm_isClosed`, `conjUnitaryForm_toSelfAdjointOperator`).
4. Exact `totalAnnihilate` representation of `dΓ(A)` for bounded `A ≥ 0`
   (`dGamma_ofCLM_form_eq_norm_rTensor`, `dGamma_ofCLM_toSesq_eq_inner_rTensor`).
5. Exact Bogoliubov `dΓ(A)` pairing on exponential vectors (`bogoliubovUnitary_dGamma_ofCLM_expVec`)
   and field-operator pairing on exponential vectors (`inner_fieldOp_expVec`).
-/

noncomputable section

open scoped InnerProductSpace ComplexConjugate CStarAlgebra BigOperators TensorProduct ENNReal
open Filter Topology UniformSpace

namespace PauliFierzUV.Foundations.Fock

open PauliFierzUV.Foundations.Operators

universe u v w

section QuadraticTools

lemma inner_self_re_eq_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : H) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) x

lemma selfAdjoint_apply_eq_of_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {S T : SelfAdjointOperator H} (h : S = T) {x : H}
    (hxS : x ∈ S.toPMap.domain) (hxT : x ∈ T.toPMap.domain) :
    S.toPMap ⟨x, hxS⟩ = T.toPMap ⟨x, hxT⟩ := by
  subst h; rfl

private lemma symm_mem_of_mem_map {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] (U : H₁ ≃ₗᵢ[ℂ] H₂)
    {D : Submodule ℂ H₁} {x : H₂} (hx : x ∈ D.map U.toLinearMap) : U.symm x ∈ D := by
  rcases Submodule.mem_map.mp hx with ⟨a, ha, haeq⟩
  have h : U.symm x = a := by rw [← haeq]; exact U.symm_apply_apply a
  exact h ▸ ha

/-! #### Real scalar shifts of self-adjoint operators -/

/-- Shift a self-adjoint operator `T` by a real constant `c`: `(T + cI) x = T x + c • x`. -/
def addRealSelfAdjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : SelfAdjointOperator H) (c : ℝ) : SelfAdjointOperator H where
  toPMap := T.toPMap.subScalar (-(c : ℂ))
  isSelfAdjoint := by
    have hsym : (T.toPMap.subScalar (-(c : ℂ))).IsSymmetric := fun x y => by
      change ⟪T.toPMap x - (-(c : ℂ)) • (x : H), (y : H)⟫_ℂ =
        ⟪(x : H), T.toPMap y - (-(c : ℂ)) • (y : H)⟫_ℂ
      simp only [neg_smul, sub_neg_eq_add, inner_add_left, inner_add_right,
        inner_smul_left, inner_smul_right, Complex.conj_ofReal, T.isSymmetric x y]
    refine isSelfAdjoint_of_range_subScalar_pm_I hsym (μ := 1) one_ne_zero ?_ ?_
    · rw [Submodule.eq_top_iff']
      intro y
      have hres : (((-c : ℝ) : ℂ) + Complex.I) ∈ operatorResolventSet T.toPMap :=
        (mem_operatorResolventSet_of_im_ne_zero T.isSelfAdjoint (by simp)).1
      refine ⟨⟨resolvent T.toPMap (((-c : ℝ) : ℂ) + Complex.I) y, resolvent_mem_domain hres y⟩, ?_⟩
      change (T.toPMap ⟨resolvent T.toPMap _ y, resolvent_mem_domain hres y⟩ -
          (-(c : ℂ)) • resolvent T.toPMap _ y) - ((1 : ℝ) * Complex.I) • resolvent T.toPMap _ y = y
      have hsub := subScalar_resolvent_apply hres y
      conv_rhs => rw [← hsub]
      simp only [Complex.ofReal_neg, Complex.ofReal_one, one_mul, add_smul, neg_smul]
      abel
    · rw [Submodule.eq_top_iff']
      intro y
      have hres : (((-c : ℝ) : ℂ) - Complex.I) ∈ operatorResolventSet T.toPMap :=
        (mem_operatorResolventSet_of_im_ne_zero T.isSelfAdjoint (by simp)).1
      refine ⟨⟨resolvent T.toPMap (((-c : ℝ) : ℂ) - Complex.I) y, resolvent_mem_domain hres y⟩, ?_⟩
      change (T.toPMap ⟨resolvent T.toPMap _ y, resolvent_mem_domain hres y⟩ -
          (-(c : ℂ)) • resolvent T.toPMap _ y) - (-((1 : ℝ) * Complex.I)) • resolvent T.toPMap _ y = y
      have hsub := subScalar_resolvent_apply hres y
      conv_rhs => rw [← hsub]
      simp only [Complex.ofReal_neg, Complex.ofReal_one, one_mul, sub_smul, neg_smul]
      abel

lemma addRealSelfAdjoint_domain {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : SelfAdjointOperator H) (c : ℝ) :
    (addRealSelfAdjoint T c).toPMap.domain = T.toPMap.domain := rfl

lemma addRealSelfAdjoint_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : SelfAdjointOperator H) (c : ℝ) (x : T.toPMap.domain) :
    (addRealSelfAdjoint T c).toPMap x = T.toPMap x + (c : ℂ) • (x : H) := by
  change T.toPMap x - (-(c : ℂ)) • (x : H) = T.toPMap x + (c : ℂ) • (x : H)
  rw [neg_smul, sub_neg_eq_add]

lemma addRealSelfAdjoint_isSemiboundedBelow {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : SelfAdjointOperator H) {m : ℝ}
    (hm : T.toPMap.IsSemiboundedBelow m) (c : ℝ) :
    (addRealSelfAdjoint T c).toPMap.IsSemiboundedBelow (m + c) := by
  refine ⟨(addRealSelfAdjoint T c).isSymmetric, fun x => ?_⟩
  rw [addRealSelfAdjoint_apply T c x, inner_add_right, inner_smul_right, Complex.add_re,
    Complex.re_ofReal_mul, inner_self_re_eq_norm_sq, add_mul]
  linarith [hm.2 x]

lemma addRealSelfAdjoint_bddBelow {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : SelfAdjointOperator H) (hB : T.toPMap.BddBelow) (c : ℝ) :
    (addRealSelfAdjoint T c).toPMap.BddBelow := by
  rcases hB with ⟨m, hm⟩
  exact ⟨m + c, addRealSelfAdjoint_isSemiboundedBelow T hm c⟩

lemma infSpectrum_addRealSelfAdjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] (T : SelfAdjointOperator H) (hB : T.toPMap.BddBelow) (c : ℝ) :
    infSpectrum (addRealSelfAdjoint T c).toPMap = infSpectrum T.toPMap + c := by
  rw [infSpectrum_eq_rayleighInf (addRealSelfAdjoint T c).isSelfAdjoint
        (addRealSelfAdjoint_bddBelow T hB c),
      infSpectrum_eq_rayleighInf T.isSelfAdjoint hB]
  unfold rayleighInf
  have hset : {r : ℝ | ∃ x : (addRealSelfAdjoint T c).toPMap.domain,
        ‖(x : H)‖ = 1 ∧ r = (⟪(x : H), (addRealSelfAdjoint T c).toPMap x⟫_ℂ).re} =
      (fun r => r + c) '' {r : ℝ | ∃ x : T.toPMap.domain, ‖(x : H)‖ = 1 ∧ r = (⟪(x : H), T.toPMap x⟫_ℂ).re} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨x, hx1, rfl⟩
      refine ⟨(⟪(x : H), T.toPMap x⟫_ℂ).re, ⟨x, hx1, rfl⟩, ?_⟩
      rw [addRealSelfAdjoint_apply T c x, inner_add_right, inner_smul_right, Complex.add_re,
        Complex.re_ofReal_mul, inner_self_re_eq_norm_sq, hx1, one_pow, mul_one]
    · rintro ⟨_, ⟨x, hx1, rfl⟩, rfl⟩
      refine ⟨x, hx1, ?_⟩
      rw [addRealSelfAdjoint_apply T c x, inner_add_right, inner_smul_right, Complex.add_re,
        Complex.re_ofReal_mul, inner_self_re_eq_norm_sq, hx1, one_pow, mul_one]
  rw [hset]
  obtain ⟨m, hm⟩ := hB
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hD := T.dense_domain
  obtain ⟨u, hu_dist, hu_mem⟩ := Metric.dense_iff.mp hD v (‖v‖ / 2) (by positivity)
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, Metric.mem_ball, dist_zero_left] at hu_dist
    linarith [norm_pos_iff.mpr hv]
  let u₁ : T.toPMap.domain := ⟨(‖u‖ : ℂ)⁻¹ • u, T.toPMap.domain.smul_mem _ hu_mem⟩
  have hu₁ : ‖(u₁ : H)‖ = 1 := by
    change ‖(‖u‖ : ℂ)⁻¹ • u‖ = 1
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg u),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu_ne)]
  have hne : ({r : ℝ | ∃ x : T.toPMap.domain, ‖(x : H)‖ = 1 ∧ r = (⟪(x : H), T.toPMap x⟫_ℂ).re}).Nonempty :=
    ⟨(⟪(u₁ : H), T.toPMap u₁⟫_ℂ).re, u₁, hu₁, rfl⟩
  have hbdd : BddBelow {r : ℝ | ∃ x : T.toPMap.domain, ‖(x : H)‖ = 1 ∧ r = (⟪(x : H), T.toPMap x⟫_ℂ).re} := by
    refine ⟨m, ?_⟩
    rintro _ ⟨x, hx1, rfl⟩
    have := hm.2 x
    rw [hx1, one_pow, mul_one] at this
    exact this
  have hbdd' : BddBelow ((fun r => r + c) ''
      {r : ℝ | ∃ x : T.toPMap.domain, ‖(x : H)‖ = 1 ∧ r = (⟪(x : H), T.toPMap x⟫_ℂ).re}) := by
    refine ⟨m + c, ?_⟩
    rintro _ ⟨r, ⟨x, hx1, rfl⟩, rfl⟩
    have := hm.2 x
    rw [hx1, one_pow, mul_one] at this
    linarith
  refine le_antisymm ?_ ?_
  · rw [← sub_le_iff_le_add]
    refine le_csInf hne fun r hr => ?_
    rw [sub_le_iff_le_add]
    exact csInf_le hbdd' ⟨r, hr, rfl⟩
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨r, hr, rfl⟩
    linarith [csInf_le hbdd hr]

/-- Bottom of the spectrum of `dΓ(T)` for any nonnegative self-adjoint `T`: `inf σ(dΓ(T)) = 0`,
attained at the Fock vacuum `Ω`. -/
theorem infSpectrum_dGamma_of_nonneg {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (T : SelfAdjointOperator ℌ) (hT0 : T.toPMap.IsSemiboundedBelow 0) :
    infSpectrum (dGamma T).toPMap = 0 := by
  have : Nontrivial (FockSpace ℌ) := ⟨⟨vacuum ℌ, 0, fun h => by
    have := congrArg norm h; rw [norm_vacuum, norm_zero] at this; norm_num at this⟩⟩
  rw [infSpectrum_eq_rayleighInf (dGamma T).isSelfAdjoint (dGamma_bddBelow_of_nonneg T hT0)]
  have hge : 0 ≤ rayleighInf (dGamma T).toPMap := by
    have hvac_mem : vacuum ℌ ∈ (dGamma T).toPMap.domain := by
      rw [← expVec_zero]
      exact expVec_mem_dGamma T ⟨0, T.toPMap.domain.zero_mem⟩
    refine le_csInf ⟨(⟪vacuum ℌ, (dGamma T).toPMap ⟨vacuum ℌ, hvac_mem⟩⟫_ℂ).re,
        ⟨vacuum ℌ, hvac_mem⟩, norm_vacuum, rfl⟩ ?_
    rintro _ ⟨x, hx1, rfl⟩
    have := (dGamma_isSemiboundedBelow_zero T hT0).2 x
    rw [zero_mul] at this
    exact this
  have hle : rayleighInf (dGamma T).toPMap ≤ 0 := by
    have hvac_mem : vacuum ℌ ∈ (dGamma T).toPMap.domain := by
      rw [← expVec_zero]
      exact expVec_mem_dGamma T ⟨0, T.toPMap.domain.zero_mem⟩
    have hvac0 : (dGamma T).toPMap ⟨vacuum ℌ, hvac_mem⟩ = 0 := by
      have hmk : (⟨vacuum ℌ, hvac_mem⟩ : (dGamma T).toPMap.domain) =
          ⟨expVec (0 : ℌ), expVec_mem_dGamma T ⟨0, T.toPMap.domain.zero_mem⟩⟩ :=
        Subtype.ext expVec_zero.symm
      rw [hmk, dGamma_expVec T ⟨0, T.toPMap.domain.zero_mem⟩]
      have hT0_zero : T.toPMap ⟨0, T.toPMap.domain.zero_mem⟩ = 0 := LinearPMap.map_zero T.toPMap
      have hcr := create_arg_eq hT0_zero ⟨expVec (0 : ℌ), expVec_mem_numFormDomain 0⟩
      change create (T.toPMap ⟨0, T.toPMap.domain.zero_mem⟩)
          ⟨expVec (0 : ℌ), numFormDomain_le_createDomain _ (expVec_mem_numFormDomain 0)⟩ = 0
      rw [hcr, show (0 : ℌ) = (0 : ℂ) • (0 : ℌ) from (zero_smul ℂ (0 : ℌ)).symm,
        create_smul_arg, zero_smul]
    have hbdd : BddBelow {r : ℝ | ∃ x : (dGamma T).toPMap.domain, ‖(x : FockSpace ℌ)‖ = 1 ∧
        r = (⟪(x : FockSpace ℌ), (dGamma T).toPMap x⟫_ℂ).re} := by
      refine ⟨0, ?_⟩
      rintro _ ⟨x, _, rfl⟩
      have := (dGamma_isSemiboundedBelow_zero T hT0).2 x
      rw [zero_mul] at this; exact this
    refine csInf_le hbdd ⟨⟨vacuum ℌ, hvac_mem⟩, norm_vacuum, ?_⟩
    rw [hvac0, inner_zero_right, Complex.zero_re]
  exact le_antisymm hle hge

/-! #### Positive relatively form-bounded perturbations & unitary conjugation of closed forms -/

/-- Add a nonnegative Hermitian form `v` on `q.domain` satisfying `0 ≤ Re v(x, x) ≤ a q[x] + b ‖x‖²`
(for arbitrary `a ≥ 0, b ≥ 0`, no smallness condition `a < 1` required) to a nonnegative form `q`. -/
def addPosRelBoundedForm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (q : SemiboundedForm H) (hq0 : ∀ x : q.domain, 0 ≤ q.eval x)
    (v : q.domain →ₗ⋆[ℂ] q.domain →ₗ[ℂ] ℂ)
    (hv_herm : ∀ x y : q.domain, starRingEnd ℂ (v x y) = v y x)
    (hv0 : ∀ x : q.domain, 0 ≤ (v x x).re) : SemiboundedForm H where
  domain := q.domain
  toSesq := q.toSesq + v
  isHermitian := fun x y => by
    simp only [LinearMap.add_apply, map_add, q.isHermitian, hv_herm]
  bddBelow := ⟨0, fun x => by
    change 0 * ‖(x : H)‖ ^ 2 ≤ (q.toSesq x x + v x x).re
    rw [zero_mul, Complex.add_re]
    exact add_nonneg (hq0 x) (hv0 x)⟩

lemma addPosRelBoundedForm_domain {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (q : SemiboundedForm H) (hq0 : ∀ x : q.domain, 0 ≤ q.eval x)
    (v : q.domain →ₗ⋆[ℂ] q.domain →ₗ[ℂ] ℂ)
    (hv_herm : ∀ x y : q.domain, starRingEnd ℂ (v x y) = v y x)
    (hv0 : ∀ x : q.domain, 0 ≤ (v x x).re) :
    (addPosRelBoundedForm q hq0 v hv_herm hv0).domain = q.domain := rfl

lemma addPosRelBoundedForm_eval {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (q : SemiboundedForm H) (hq0 : ∀ x : q.domain, 0 ≤ q.eval x)
    (v : q.domain →ₗ⋆[ℂ] q.domain →ₗ[ℂ] ℂ)
    (hv_herm : ∀ x y : q.domain, starRingEnd ℂ (v x y) = v y x)
    (hv0 : ∀ x : q.domain, 0 ≤ (v x x).re) (x : q.domain) :
    (addPosRelBoundedForm q hq0 v hv_herm hv0).eval x = q.eval x + (v x x).re := rfl

lemma addPosRelBoundedForm_isClosed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {q : SemiboundedForm H} (hq : q.IsClosed) (hq0 : ∀ x : q.domain, 0 ≤ q.eval x)
    (v : q.domain →ₗ⋆[ℂ] q.domain →ₗ[ℂ] ℂ)
    (hv_herm : ∀ x y : q.domain, starRingEnd ℂ (v x y) = v y x)
    (hv0 : ∀ x : q.domain, 0 ≤ (v x x).re)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbd : ∀ x : q.domain, (v x x).re ≤ a * q.eval x + b * ‖(x : H)‖ ^ 2) :
    (addPosRelBoundedForm q hq0 v hv_herm hv0).IsClosed := by
  set qv := addPosRelBoundedForm q hq0 v hv_herm hv0
  have hγ₁ : q.IsCoerciveShift 1 := fun x => by linarith [hq0 x]
  have hγ₂ : qv.IsCoerciveShift 1 := fun x => by
    change ‖(x : H)‖ ^ 2 ≤ q.eval x + (v x x).re + 1 * ‖(x : H)‖ ^ 2
    linarith [hq0 x, hv0 x]
  have : CompleteSpace (SemiboundedForm.FormSpace q 1 hγ₁) := hq.completeSpace hγ₁
  have hC : 0 ≤ 1 + a + b := by linarith
  let fwd : SemiboundedForm.FormSpace q 1 hγ₁ →L[ℂ] SemiboundedForm.FormSpace qv 1 hγ₂ :=
    LinearMap.mkContinuous
      { toFun := fun x => ⟨x.val⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (Real.sqrt (1 + a + b))
      fun x => by
        change ‖(⟨x.val⟩ : SemiboundedForm.FormSpace qv 1 hγ₂)‖ ≤ Real.sqrt (1 + a + b) * ‖x‖
        have hsq : ‖(⟨x.val⟩ : SemiboundedForm.FormSpace qv 1 hγ₂)‖ ^ 2 ≤
            (Real.sqrt (1 + a + b) * ‖x‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hC, SemiboundedForm.FormSpace.norm_sq_eq,
            SemiboundedForm.FormSpace.norm_sq_eq]
          change q.eval x.val + (v x.val x.val).re + 1 * ‖(x.val : H)‖ ^ 2 ≤
            (1 + a + b) * (q.eval x.val + 1 * ‖(x.val : H)‖ ^ 2)
          have := hbd x.val
          nlinarith [hq0 x.val, sq_nonneg ‖(x.val : H)‖]
        nlinarith [norm_nonneg (⟨x.val⟩ : SemiboundedForm.FormSpace qv 1 hγ₂),
          mul_nonneg (Real.sqrt_nonneg (1 + a + b)) (norm_nonneg x)]
  let bwd : SemiboundedForm.FormSpace qv 1 hγ₂ →L[ℂ] SemiboundedForm.FormSpace q 1 hγ₁ :=
    LinearMap.mkContinuous
      { toFun := fun x => ⟨x.val⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1
      fun x => by
        rw [one_mul]
        change ‖(⟨x.val⟩ : SemiboundedForm.FormSpace q 1 hγ₁)‖ ≤ ‖x‖
        have hsq : ‖(⟨x.val⟩ : SemiboundedForm.FormSpace q 1 hγ₁)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
          rw [SemiboundedForm.FormSpace.norm_sq_eq, SemiboundedForm.FormSpace.norm_sq_eq]
          change q.eval x.val + 1 * ‖(x.val : H)‖ ^ 2 ≤
            q.eval x.val + (v x.val x.val).re + 1 * ‖(x.val : H)‖ ^ 2
          linarith [hv0 x.val]
        nlinarith [norm_nonneg (⟨x.val⟩ : SemiboundedForm.FormSpace q 1 hγ₁), norm_nonneg x]
  let equiv : SemiboundedForm.FormSpace q 1 hγ₁ ≃L[ℂ] SemiboundedForm.FormSpace qv 1 hγ₂ :=
    ContinuousLinearEquiv.equivOfInverse fwd bwd (fun _ => rfl) (fun _ => rfl)
  refine ⟨1, hγ₂, Metric.complete_of_cauchySeq_tendsto fun u hu => ?_⟩
  have hc' : CauchySeq (fun n => equiv.symm (u n)) :=
    equiv.symm.toContinuousLinearMap.uniformContinuous.comp_cauchySeq hu
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc'
  refine ⟨equiv z, ?_⟩
  simpa [Function.comp_def, equiv.apply_symm_apply] using equiv.continuous.tendsto z |>.comp hz

/-- Unitary conjugation of a `SemiboundedForm`: `(conjUnitaryForm U q)[ψ] = q[U* ψ]`. -/
def conjUnitaryForm {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (q : SemiboundedForm H₁) : SemiboundedForm H₂ where
  domain := q.domain.map U.toLinearMap
  toSesq :=
    { toFun := fun x =>
        { toFun := fun y =>
            q.toSesq
              ⟨U.symm x.1, symm_mem_of_mem_map U x.2⟩
              ⟨U.symm y.1, symm_mem_of_mem_map U y.2⟩
          map_add' := fun y₁ y₂ => by
            have h : (⟨U.symm (y₁ + y₂).1, symm_mem_of_mem_map U (y₁ + y₂).2⟩ : q.domain) =
              ⟨U.symm y₁.1, symm_mem_of_mem_map U y₁.2⟩ +
              ⟨U.symm y₂.1, symm_mem_of_mem_map U y₂.2⟩ :=
              Subtype.ext (map_add U.symm y₁.1 y₂.1)
            rw [h, map_add]
          map_smul' := fun c y => by
            have h : (⟨U.symm (c • y).1, symm_mem_of_mem_map U (c • y).2⟩ : q.domain) =
              c • ⟨U.symm y.1, symm_mem_of_mem_map U y.2⟩ :=
              Subtype.ext (map_smul U.symm c y.1)
            rw [h, map_smul]; rfl }
      map_add' := fun x₁ x₂ => by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        have h : (⟨U.symm (x₁ + x₂).1, symm_mem_of_mem_map U (x₁ + x₂).2⟩ : q.domain) =
          ⟨U.symm x₁.1, symm_mem_of_mem_map U x₁.2⟩ +
          ⟨U.symm x₂.1, symm_mem_of_mem_map U x₂.2⟩ :=
          Subtype.ext (map_add U.symm x₁.1 x₂.1)
        rw [h, map_add, LinearMap.add_apply]
      map_smul' := fun c x => by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul]
        have h : (⟨U.symm (c • x).1, symm_mem_of_mem_map U (c • x).2⟩ : q.domain) =
          c • ⟨U.symm x.1, symm_mem_of_mem_map U x.2⟩ :=
          Subtype.ext (map_smul U.symm c x.1)
        rw [h, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul] }
  isHermitian := fun x y => q.isHermitian _ _
  bddBelow := by
    obtain ⟨m, hm⟩ := q.bddBelow
    refine ⟨m, fun x => ?_⟩
    have hx := hm ⟨U.symm x.1, symm_mem_of_mem_map U x.2⟩
    simpa [U.symm.norm_map] using hx

lemma conjUnitaryForm_eval {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (q : SemiboundedForm H₁) (x : (conjUnitaryForm U q).domain) :
    (conjUnitaryForm U q).eval x =
      q.eval ⟨U.symm x.1, symm_mem_of_mem_map U x.2⟩ := rfl

lemma conjUnitaryForm_isClosed {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) {q : SemiboundedForm H₁} (hq : q.IsClosed) :
    (conjUnitaryForm U q).IsClosed := by
  obtain ⟨γ, hγ⟩ := q.exists_coerciveShift
  have : CompleteSpace (SemiboundedForm.FormSpace q γ hγ) := hq.completeSpace hγ
  have hγ' : (conjUnitaryForm U q).IsCoerciveShift γ := fun x => by
    rw [conjUnitaryForm_eval]
    have hx := hγ ⟨U.symm x.1, symm_mem_of_mem_map U x.2⟩
    simpa [U.symm.norm_map] using hx
  refine ⟨γ, hγ', Metric.complete_of_cauchySeq_tendsto fun u hu => ?_⟩
  let u₁ : ℕ → SemiboundedForm.FormSpace q γ hγ := fun n =>
    ⟨⟨U.symm (u n).val.1, symm_mem_of_mem_map U (u n).val.2⟩⟩
  have hnorm_eq : ∀ x y : SemiboundedForm.FormSpace (conjUnitaryForm U q) γ hγ',
      ‖(⟨⟨U.symm x.val.1, symm_mem_of_mem_map U x.val.2⟩⟩ :
          SemiboundedForm.FormSpace q γ hγ) -
        ⟨⟨U.symm y.val.1, symm_mem_of_mem_map U y.val.2⟩⟩‖ =
      ‖x - y‖ := fun x y => by
    have hsq : ‖(⟨⟨U.symm x.val.1, symm_mem_of_mem_map U x.val.2⟩⟩ :
          SemiboundedForm.FormSpace q γ hγ) -
        ⟨⟨U.symm y.val.1, symm_mem_of_mem_map U y.val.2⟩⟩‖ ^ 2 =
      ‖x - y‖ ^ 2 := by
      rw [SemiboundedForm.FormSpace.norm_sq_eq, SemiboundedForm.FormSpace.norm_sq_eq,
        conjUnitaryForm_eval]
      have hsub : (⟨U.symm (x - y).val.1, symm_mem_of_mem_map U (x - y).val.2⟩ : q.domain) =
        ⟨U.symm x.val.1, symm_mem_of_mem_map U x.val.2⟩ -
        ⟨U.symm y.val.1, symm_mem_of_mem_map U y.val.2⟩ :=
        Subtype.ext (map_sub U.symm x.val.1 y.val.1)
      have hn : ‖U.symm x.val.1 - U.symm y.val.1‖ = ‖(x - y).val.1‖ := by
        rw [← map_sub, U.symm.norm_map]; rfl
      rw [hsub]
      change q.eval (⟨U.symm x.val.1, symm_mem_of_mem_map U x.val.2⟩ -
          ⟨U.symm y.val.1, symm_mem_of_mem_map U y.val.2⟩) + γ * ‖U.symm x.val.1 - U.symm y.val.1‖ ^ 2 = _
      rw [hn]
    nlinarith [norm_nonneg (x - y), norm_nonneg
      ((⟨⟨U.symm x.val.1, symm_mem_of_mem_map U x.val.2⟩⟩ :
          SemiboundedForm.FormSpace q γ hγ) -
        ⟨⟨U.symm y.val.1, symm_mem_of_mem_map U y.val.2⟩⟩)]
  have hu₁ : CauchySeq u₁ := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε; obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm, hnorm_eq, ← dist_eq_norm]
    exact hN m hm n hn
  obtain ⟨z₁, hz₁⟩ := cauchySeq_tendsto_of_complete hu₁
  let z : SemiboundedForm.FormSpace (conjUnitaryForm U q) γ hγ' :=
    ⟨⟨U z₁.val.1, Submodule.mem_map.mpr ⟨z₁.val.1, z₁.val.2, rfl⟩⟩⟩
  refine ⟨z, ?_⟩
  rw [Metric.tendsto_nhds] at hz₁ ⊢
  intro ε hε
  filter_upwards [hz₁ ε hε] with n hn
  rw [dist_eq_norm] at hn ⊢
  rw [← hnorm_eq (u n) z]
  have hz_eq : (⟨⟨U.symm z.val.1, symm_mem_of_mem_map U z.val.2⟩⟩ :
      SemiboundedForm.FormSpace q γ hγ) = z₁ :=
    SemiboundedForm.FormSpace.ext (Subtype.ext (U.symm_apply_apply z₁.val.1))
  rw [hz_eq]
  exact hn

lemma conjUnitaryForm_toSelfAdjointOperator {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) {q : SemiboundedForm H₁} (hq : q.IsClosed)
    (hD : Dense (q.domain : Set H₁)) :
    let hD' : Dense ((conjUnitaryForm U q).domain : Set H₂) := by
      have himg : ((conjUnitaryForm U q).domain : Set H₂) = U '' (q.domain : Set H₁) := by
        ext y; simp [conjUnitaryForm, SetLike.mem_coe]
      rw [himg]
      exact U.toHomeomorph.surjective.denseRange.dense_image U.continuous hD
    (conjUnitaryForm U q).toSelfAdjointOperator (conjUnitaryForm_isClosed U hq) hD' =
      (q.toSelfAdjointOperator hq hD).conjUnitary U := by
  intro hD'
  symm
  refine SemiboundedForm.eq_toSelfAdjointOperator_of_inner_eq (conjUnitaryForm_isClosed U hq) hD'
    (fun y hy => by
      rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact Submodule.mem_map.mpr ⟨x, q.associatedDomain_le hx, rfl⟩)
    fun x y => ?_
  rcases Submodule.mem_map.mp x.2 with ⟨x₀, hx₀, hx₀eq⟩
  have hx₀' : U x₀ = x.1 := hx₀eq
  have hx_sub : x = ⟨U x₀, conjUnitary_mem U _ hx₀⟩ := Subtype.ext hx₀'.symm
  have hx_apply : (SelfAdjointOperator.conjUnitary U (q.toSelfAdjointOperator hq hD)).toPMap x =
      U (q.associatedPMap hD ⟨x₀, hx₀⟩) := by
    rw [hx_sub]
    change (q.toSelfAdjointOperator hq hD).toPMap.conjUnitary U ⟨U x₀, conjUnitary_mem U _ hx₀⟩ =
      U (q.associatedPMap hD ⟨x₀, hx₀⟩)
    rw [conjUnitary_apply U (q.toSelfAdjointOperator hq hD).toPMap ⟨x₀, hx₀⟩]; rfl
  rw [hx_apply]
  have hy_mem : U.symm y.1 ∈ q.domain := symm_mem_of_mem_map U y.2
  have h1 := SemiboundedForm.associatedPMap_inner q hD ⟨x₀, hx₀⟩ ⟨U.symm y.1, hy_mem⟩
  have hx_dom : x.1 ∈ (conjUnitaryForm U q).domain :=
    Submodule.mem_map.mpr ⟨x₀, q.associatedDomain_le hx₀, hx₀'⟩
  have hux : (⟨U.symm x.1, symm_mem_of_mem_map U hx_dom⟩ : q.domain) =
      ⟨x₀, q.associatedDomain_le hx₀⟩ :=
    Subtype.ext (by change U.symm x.1 = x₀; rw [← hx₀']; exact U.symm_apply_apply x₀)
  change q.toSesq ⟨U.symm y.1, hy_mem⟩ ⟨U.symm x.1, symm_mem_of_mem_map U hx_dom⟩ =
    ⟪y.1, U (q.associatedPMap hD ⟨x₀, hx₀⟩)⟫_ℂ
  rw [hux, ← h1, ← U.inner_map_map, LinearIsometryEquiv.apply_symm_apply]

/-! #### Exact `totalAnnihilate` representation of `dΓ(A)` for bounded `A ≥ 0` and Bogoliubov pairing -/

lemma rTensor_pairLeftCreate {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (J : Conjugation ℌ) (S : ℌ →L[ℂ] ℌ) (K : HilbertTensor ℌ ℌ)
    (ψ : numFormDomain ℌ) :
    HilbertTensor.rTensor (FockSpace ℌ) S (pairLeftCreate J K ψ) =
      pairLeftCreate J (HilbertTensor.lTensor ℌ S K) ψ := by
  change HilbertTensor.rTensor (FockSpace ℌ) S (pairLeftCreateCLM J ψ K) =
    pairLeftCreateCLM J ψ (HilbertTensor.lTensor ℌ S K)
  induction K using Completion.induction_on with
  | hp =>
    exact isClosed_eq
      ((HilbertTensor.rTensor (FockSpace ℌ) S).continuous.comp (pairLeftCreateCLM J ψ).continuous)
      ((pairLeftCreateCLM J ψ).continuous.comp (HilbertTensor.lTensor ℌ S).continuous)
  | ih w =>
    induction w using TensorProduct.inductionOn with
    | tmul a b =>
      change HilbertTensor.rTensor (FockSpace ℌ) S (pairLeftCreateCLM J ψ (tmulHilbert a b)) =
        pairLeftCreateCLM J ψ (HilbertTensor.lTensor ℌ S (tmulHilbert a b))
      rw [HilbertTensor.lTensor_tmulHilbert, pairLeftCreateCLM_tmulHilbert,
        pairLeftCreateCLM_tmulHilbert, HilbertTensor.rTensor_tmulHilbert]
    | add u v hu hv =>
      rw [Completion.coe_add, map_add, map_add, map_add, map_add, hu, hv]

lemma hsOp_lTensor_commutes {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (J : Conjugation ℌ) {S : ℌ →L[ℂ] ℌ} (hS_sa : IsSelfAdjoint S)
    (hS_comm : J.Commutes S) (K : HilbertTensor ℌ ℌ) :
    hsOp J (HilbertTensor.lTensor ℌ S K) = hsOp J K * S := by
  ext x
  apply ext_inner_left ℂ; intro y
  rw [inner_hsOp_right, mul_apply_eq_comp, inner_hsOp_right]
  have h1 : ⟪tmulHilbert y (J.toEquiv x), HilbertTensor.lTensor ℌ S K⟫_ℂ =
      ⟪HilbertTensor.lTensor ℌ S.adjoint (tmulHilbert y (J.toEquiv x)), K⟫_ℂ := by
    have hadj : (HilbertTensor.lTensor ℌ S).adjoint = HilbertTensor.lTensor ℌ S.adjoint := by
      ext a
      apply ext_inner_left ℂ; intro b
      rw [ContinuousLinearMap.adjoint_inner_right]
      induction a using Completion.induction_on with
      | hp =>
        exact isClosed_eq
          (continuous_const.inner continuous_id)
          (continuous_const.inner (HilbertTensor.lTensor ℌ S.adjoint).continuous)
      | ih u =>
        induction b using Completion.induction_on with
        | hp =>
          exact isClosed_eq
            ((HilbertTensor.lTensor ℌ S).continuous.inner continuous_const)
            (continuous_id.inner continuous_const)
        | ih v =>
          induction u using TensorProduct.inductionOn with
          | tmul a₁ a₂ =>
            induction v using TensorProduct.inductionOn with
            | tmul b₁ b₂ =>
              change ⟪HilbertTensor.lTensor ℌ S (tmulHilbert b₁ b₂), tmulHilbert a₁ a₂⟫_ℂ =
                ⟪tmulHilbert b₁ b₂, HilbertTensor.lTensor ℌ S.adjoint (tmulHilbert a₁ a₂)⟫_ℂ
              rw [HilbertTensor.lTensor_tmulHilbert, HilbertTensor.lTensor_tmulHilbert,
                inner_tmulHilbert, inner_tmulHilbert, ContinuousLinearMap.adjoint_inner_right]
            | add v₁ v₂ hv₁ hv₂ =>
              rw [Completion.coe_add, map_add, inner_add_left, inner_add_left, hv₁, hv₂]
          | add u₁ u₂ hu₁ hu₂ =>
            rw [Completion.coe_add, map_add, inner_add_right, inner_add_right, hu₁, hu₂]
    rw [← ContinuousLinearMap.adjoint_inner_left, hadj]
  rw [h1, show S.adjoint = S from hS_sa, HilbertTensor.lTensor_tmulHilbert, hS_comm x]

/-- Polarized norm identity for `pairLeftCreate`:
`⟪pairLeftCreate J K ψ₁, pairLeftCreate J K ψ₂⟫ = ⟪(T* ⊗ 1) 𝔟 ψ₁, (T* ⊗ 1) 𝔟 ψ₂⟫ + ‖K‖² ⟪ψ₁, ψ₂⟫`. -/
lemma inner_pairLeftCreate {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (J : Conjugation ℌ) (K : HilbertTensor ℌ ℌ)
    (ψ₁ ψ₂ : numFormDomain ℌ) :
    ⟪pairLeftCreate J K ψ₁, pairLeftCreate J K ψ₂⟫_ℂ =
      ⟪HilbertTensor.rTensor (FockSpace ℌ) (hsOp J K).adjoint
          (totalAnnihilate ⟨ψ₁.1, mem_totDom ψ₁.2⟩),
        HilbertTensor.rTensor (FockSpace ℌ) (hsOp J K).adjoint
          (totalAnnihilate ⟨ψ₂.1, mem_totDom ψ₂.2⟩)⟫_ℂ +
      ((‖K‖ ^ 2 : ℝ) : ℂ) * ⟪ψ₁.1, ψ₂.1⟫_ℂ := by
  have hpl_add : ∀ a b : numFormDomain ℌ,
      pairLeftCreate J K (a + b) = pairLeftCreate J K a + pairLeftCreate J K b := fun a b => by
    refine eq_of_contractLeft_eq fun g => ?_
    rw [map_add, pairLeftCreate, pairLeftCreate, pairLeftCreate,
      contractLeft_pairLeftCreateCLM, contractLeft_pairLeftCreateCLM, contractLeft_pairLeftCreateCLM]
    have hdom : (⟨(a + b).1, mem_creDom _ (a + b).2⟩ : (create (hsOp J K (J.toEquiv g))).domain) =
        ⟨a.1, mem_creDom _ a.2⟩ + ⟨b.1, mem_creDom _ b.2⟩ := Subtype.ext rfl
    exact (congrArg (create (hsOp J K (J.toEquiv g))) hdom).trans (LinearPMap.map_add _ _ _)
  have hpl_sub : ∀ a b : numFormDomain ℌ,
      pairLeftCreate J K (a - b) = pairLeftCreate J K a - pairLeftCreate J K b := fun a b => by
    refine eq_of_contractLeft_eq fun g => ?_
    rw [map_sub, pairLeftCreate, pairLeftCreate, pairLeftCreate,
      contractLeft_pairLeftCreateCLM, contractLeft_pairLeftCreateCLM, contractLeft_pairLeftCreateCLM]
    have hdom : (⟨(a - b).1, mem_creDom _ (a - b).2⟩ : (create (hsOp J K (J.toEquiv g))).domain) =
        ⟨a.1, mem_creDom _ a.2⟩ - ⟨b.1, mem_creDom _ b.2⟩ := Subtype.ext rfl
    exact (congrArg (create (hsOp J K (J.toEquiv g))) hdom).trans (LinearPMap.map_sub _ _ _)
  have hpl_smul : ∀ (c : ℂ) (a : numFormDomain ℌ),
      pairLeftCreate J K (c • a) = c • pairLeftCreate J K a := fun c a => by
    refine eq_of_contractLeft_eq fun g => ?_
    rw [map_smul, pairLeftCreate, pairLeftCreate,
      contractLeft_pairLeftCreateCLM, contractLeft_pairLeftCreateCLM]
    have hdom : (⟨(c • a).1, mem_creDom _ (c • a).2⟩ : (create (hsOp J K (J.toEquiv g))).domain) =
        c • ⟨a.1, mem_creDom _ a.2⟩ := Subtype.ext rfl
    exact (congrArg (create (hsOp J K (J.toEquiv g))) hdom).trans (LinearPMap.map_smul _ _ _)
  let L : numFormDomain ℌ → HilbertTensor ℌ (FockSpace ℌ) := fun χ =>
    HilbertTensor.rTensor (FockSpace ℌ) (hsOp J K).adjoint
      (totalAnnihilate ⟨χ.1, mem_totDom χ.2⟩)
  have hL_add : ∀ a b, L (a + b) = L a + L b := fun a b => by
    dsimp only [L]
    have hdom : (⟨(a + b).1, mem_totDom (a + b).2⟩ : totalAnnihilate.domain) =
        ⟨a.1, mem_totDom a.2⟩ + ⟨b.1, mem_totDom b.2⟩ := Subtype.ext rfl
    rw [hdom, LinearPMap.map_add, map_add]
  have hL_sub : ∀ a b, L (a - b) = L a - L b := fun a b => by
    dsimp only [L]
    have hdom : (⟨(a - b).1, mem_totDom (a - b).2⟩ : totalAnnihilate.domain) =
        ⟨a.1, mem_totDom a.2⟩ - ⟨b.1, mem_totDom b.2⟩ := Subtype.ext rfl
    rw [hdom, LinearPMap.map_sub, map_sub]
  have hL_smul : ∀ (c : ℂ) (a : numFormDomain ℌ), L (c • a) = c • L a := fun c a => by
    dsimp only [L]
    have hdom : (⟨(c • a).1, mem_totDom (c • a).2⟩ : totalAnnihilate.domain) =
        c • ⟨a.1, mem_totDom a.2⟩ := Subtype.ext rfl
    rw [hdom, LinearPMap.map_smul, map_smul]
  have hnorm : ∀ χ : numFormDomain ℌ,
      ‖pairLeftCreate J K χ‖ ^ 2 = ‖L χ‖ ^ 2 + ‖K‖ ^ 2 * ‖χ.1‖ ^ 2 := fun χ =>
    norm_pairLeftCreateCLM_sq J χ K
  have h4 : (4 : ℂ) * ⟪pairLeftCreate J K ψ₁, pairLeftCreate J K ψ₂⟫_ℂ =
      (4 : ℂ) * (⟪L ψ₁, L ψ₂⟫_ℂ + ((‖K‖ ^ 2 : ℝ) : ℂ) * ⟪ψ₁.1, ψ₂.1⟫_ℂ) := by
    have hp1 := complex_polarization (pairLeftCreate J K ψ₁) (pairLeftCreate J K ψ₂)
    have hp2 := complex_polarization (L ψ₁) (L ψ₂)
    have hp3 := complex_polarization ψ₁.1 ψ₂.1
    rw [hp1, ← hpl_add, ← hpl_sub, ← hpl_smul, ← hpl_add, ← hpl_sub,
      hnorm, hnorm, hnorm, hnorm, hL_add, hL_sub, hL_add, hL_sub, hL_smul]
    have hc1 : (ψ₁ + ψ₂).1 = ψ₁.1 + ψ₂.1 := rfl
    have hc2 : (ψ₁ - ψ₂).1 = ψ₁.1 - ψ₂.1 := rfl
    have hc3 : (ψ₁ + Complex.I • ψ₂).1 = ψ₁.1 + Complex.I • ψ₂.1 := rfl
    have hc4 : (ψ₁ - Complex.I • ψ₂).1 = ψ₁.1 - Complex.I • ψ₂.1 := rfl
    rw [hc1, hc2, hc3, hc4]
    push_cast at hp2 hp3 ⊢
    linear_combination -hp2 - ((‖K‖ : ℂ) ^ 2) * hp3
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h4

/-- For any bounded nonnegative self-adjoint `A : ℌ →L[ℂ] ℌ` with `S := CFC.sqrt A`,
`numFormDomain ℌ ≤ Q(dΓ(A))` and `q_{dΓ(A)}[ψ] = ‖(S ⊗ 1) 𝔟 ψ‖²` on all of `numFormDomain ℌ`. -/
lemma dGamma_ofCLM_form_eq_norm_rTensor {ℌ : Type u} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ] (A : ℌ →L[ℂ] ℌ) (hA : IsSelfAdjoint A)
    (hA0 : ∀ x : ℌ, 0 ≤ (⟪x, A x⟫_ℂ).re) :
    let T := SelfAdjointOperator.ofCLM A hA
    have hT0 : T.toPMap.IsSemiboundedBelow 0 :=
      ⟨T.isSymmetric, fun x => by rw [zero_mul]; exact hA0 x.1⟩
    ∃ hdom : numFormDomain ℌ ≤ ((dGamma T).form (dGamma_bddBelow_of_nonneg T hT0)).domain,
      ∀ ψ : numFormDomain ℌ,
        ((dGamma T).form (dGamma_bddBelow_of_nonneg T hT0)).eval ⟨ψ.1, hdom ψ.2⟩ =
          ‖HilbertTensor.rTensor (FockSpace ℌ) (CFC.sqrt A)
            (totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩)‖ ^ 2 := by
  intro T hT0
  have hAnn : 0 ≤ A :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr
      ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA, fun x => by
        change 0 ≤ (⟪A x, x⟫_ℂ).re
        rw [← inner_conj_symm, Complex.conj_re]
        exact hA0 x⟩
  set S : ℌ →L[ℂ] ℌ := CFC.sqrt A
  have hS_sq : S * S = A := CFC.sqrt_mul_sqrt_self A hAnn
  have hS_sa : IsSelfAdjoint S :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg A)).1
  let qT := (dGamma T).form (dGamma_bddBelow_of_nonneg T hT0)
  have hsp_qT : ∀ φ ∈ Submodule.span ℂ (Set.range (expVec (ℌ := ℌ))), φ ∈ qT.domain :=
    fun φ hφ => Submodule.span_le.mpr (by
      rintro _ ⟨g, rfl⟩
      exact ((dGamma T).form_hasFormCore_domain _).le_domain (expVec_mem_dGamma T ⟨g, trivial⟩)) hφ
  have hsp_num : ∀ φ ∈ Submodule.span ℂ (Set.range (expVec (ℌ := ℌ))), φ ∈ numFormDomain ℌ :=
    fun φ hφ => Submodule.span_le.mpr (by rintro _ ⟨f, rfl⟩; exact expVec_mem_numFormDomain f) hφ
  have hspan_sesq : ∀ (φ₁ φ₂ : FockSpace ℌ)
      (hφ₁ : φ₁ ∈ Submodule.span ℂ (Set.range (expVec (ℌ := ℌ))))
      (hφ₂ : φ₂ ∈ Submodule.span ℂ (Set.range (expVec (ℌ := ℌ)))),
      qT.toSesq ⟨φ₁, hsp_qT φ₁ hφ₁⟩ ⟨φ₂, hsp_qT φ₂ hφ₂⟩ =
        ⟪HilbertTensor.rTensor (FockSpace ℌ) S
            (totalAnnihilate ⟨φ₁, mem_totDom (hsp_num φ₁ hφ₁)⟩),
          HilbertTensor.rTensor (FockSpace ℌ) S
            (totalAnnihilate ⟨φ₂, mem_totDom (hsp_num φ₂ hφ₂)⟩)⟫_ℂ := by
    intro φ₁ φ₂ hφ₁ hφ₂
    induction hφ₁ using Submodule.span_induction with
    | mem x₁ hx₁ =>
      rcases hx₁ with ⟨g₁, rfl⟩
      induction hφ₂ using Submodule.span_induction with
      | mem x₂ hx₂ =>
        rcases hx₂ with ⟨g₂, rfl⟩
        have hg₂_dom : expVec g₂ ∈ (dGamma T).toPMap.domain := expVec_mem_dGamma T ⟨g₂, trivial⟩
        have hfor := (dGamma T).form_toSelfAdjointOperator (dGamma_bddBelow_of_nonneg T hT0)
        have hdom_eq : qT.associatedDomain = (dGamma T).toPMap.domain :=
          congrArg (fun Op : SelfAdjointOperator (FockSpace ℌ) => Op.toPMap.domain) hfor
        have hg₂_assoc : expVec g₂ ∈ qT.associatedDomain := hdom_eq.symm ▸ hg₂_dom
        have h1 := SemiboundedForm.associatedPMap_inner qT
          ((dGamma T).form_dense_domain (dGamma_bddBelow_of_nonneg T hT0)) ⟨expVec g₂, hg₂_assoc⟩
          ⟨expVec g₁, hsp_qT _ (Submodule.subset_span ⟨g₁, rfl⟩)⟩
        have hval : qT.associatedPMap
            ((dGamma T).form_dense_domain (dGamma_bddBelow_of_nonneg T hT0)) ⟨expVec g₂, hg₂_assoc⟩ =
            (dGamma T).toPMap ⟨expVec g₂, hg₂_dom⟩ := selfAdjoint_apply_eq_of_eq hfor hg₂_assoc hg₂_dom
        have hsub : (⟨expVec g₂, qT.associatedDomain_le hg₂_assoc⟩ : qT.domain) =
            ⟨expVec g₂, hsp_qT _ (Submodule.subset_span ⟨g₂, rfl⟩)⟩ := Subtype.ext rfl
        rw [← hsub, ← h1, hval, dGamma_expVec T ⟨g₂, trivial⟩]
        have hcr : ⟪expVec g₁, create (T.toPMap ⟨g₂, trivial⟩) ⟨expVec g₂, expVec_mem_createDomain _ g₂⟩⟫_ℂ =
            ⟪annihilate (A g₂) ⟨expVec g₁, expVec_mem_createDomain _ g₁⟩, expVec g₂⟫_ℂ := by
          have h := inner_create_eq_inner_annihilate (A g₂)
            ⟨expVec g₂, expVec_mem_createDomain _ g₂⟩ ⟨expVec g₁, expVec_mem_createDomain _ g₁⟩
          simpa [T, SelfAdjointOperator.ofCLM, inner_conj_symm] using congrArg (starRingEnd ℂ) h
        rw [hcr, annihilate_expVec, inner_smul_left, inner_conj_symm,
          totalAnnihilate_expVec g₁, totalAnnihilate_expVec g₂,
          HilbertTensor.rTensor_tmulHilbert, HilbertTensor.rTensor_tmulHilbert, inner_tmulHilbert,
          ← ContinuousLinearMap.adjoint_inner_right, show S.adjoint = S from hS_sa]
        have hSA : (S * S) g₂ = A g₂ := congrArg (fun L : ℌ →L[ℂ] ℌ => L g₂) hS_sq
        change ⟪g₁, A g₂⟫_ℂ * ⟪expVec g₁, expVec g₂⟫_ℂ = ⟪g₁, (S * S) g₂⟫_ℂ * ⟪expVec g₁, expVec g₂⟫_ℂ
        rw [hSA]
      | zero =>
        have h0 : (⟨0, hsp_qT 0 (Submodule.zero_mem _)⟩ : qT.domain) = 0 := Subtype.ext rfl
        have h0t : (⟨0, mem_totDom (hsp_num 0 (Submodule.zero_mem _))⟩ : totalAnnihilate.domain) = 0 := Subtype.ext rfl
        rw [h0, map_zero, h0t, LinearPMap.map_zero, map_zero, inner_zero_right]
      | add y₁ y₂ hy₁ hy₂ ihy₁ ihy₂ =>
        have hadd : (⟨y₁ + y₂, hsp_qT _ (Submodule.add_mem _ hy₁ hy₂)⟩ : qT.domain) =
            ⟨y₁, hsp_qT y₁ hy₁⟩ + ⟨y₂, hsp_qT y₂ hy₂⟩ := Subtype.ext rfl
        have haddt : (⟨y₁ + y₂, mem_totDom (hsp_num _ (Submodule.add_mem _ hy₁ hy₂))⟩ :
            totalAnnihilate.domain) =
            ⟨y₁, mem_totDom (hsp_num y₁ hy₁)⟩ + ⟨y₂, mem_totDom (hsp_num y₂ hy₂)⟩ := Subtype.ext rfl
        rw [hadd, map_add, haddt, LinearPMap.map_add, map_add, inner_add_right, ihy₁, ihy₂]
      | smul r y hy ihy =>
        have hsm : (⟨r • y, hsp_qT _ (Submodule.smul_mem _ r hy)⟩ : qT.domain) =
            r • ⟨y, hsp_qT y hy⟩ := Subtype.ext rfl
        have hsmt : (⟨r • y, mem_totDom (hsp_num _ (Submodule.smul_mem _ r hy))⟩ :
            totalAnnihilate.domain) = r • ⟨y, mem_totDom (hsp_num y hy)⟩ := Subtype.ext rfl
        rw [hsm, map_smul, smul_eq_mul, hsmt, LinearPMap.map_smul, map_smul, inner_smul_right, ihy]
    | zero =>
      have h0 : (⟨0, hsp_qT 0 (Submodule.zero_mem _)⟩ : qT.domain) = 0 := Subtype.ext rfl
      have h0t : (⟨0, mem_totDom (hsp_num 0 (Submodule.zero_mem _))⟩ : totalAnnihilate.domain) = 0 := Subtype.ext rfl
      rw [h0, map_zero, LinearMap.zero_apply, h0t, LinearPMap.map_zero, map_zero, inner_zero_left]
    | add x₁ x₂ hx₁ hx₂ ihx₁ ihx₂ =>
      have hadd : (⟨x₁ + x₂, hsp_qT _ (Submodule.add_mem _ hx₁ hx₂)⟩ : qT.domain) =
          ⟨x₁, hsp_qT x₁ hx₁⟩ + ⟨x₂, hsp_qT x₂ hx₂⟩ := Subtype.ext rfl
      have haddt : (⟨x₁ + x₂, mem_totDom (hsp_num _ (Submodule.add_mem _ hx₁ hx₂))⟩ :
          totalAnnihilate.domain) =
          ⟨x₁, mem_totDom (hsp_num x₁ hx₁)⟩ + ⟨x₂, mem_totDom (hsp_num x₂ hx₂)⟩ := Subtype.ext rfl
      rw [hadd, map_add, LinearMap.add_apply, haddt, LinearPMap.map_add, map_add, inner_add_left,
        ihx₁, ihx₂]
    | smul r x hx ihx =>
      have hsm : (⟨r • x, hsp_qT _ (Submodule.smul_mem _ r hx)⟩ : qT.domain) =
          r • ⟨x, hsp_qT x hx⟩ := Subtype.ext rfl
      have hsmt : (⟨r • x, mem_totDom (hsp_num _ (Submodule.smul_mem _ r hx))⟩ :
          totalAnnihilate.domain) = r • ⟨x, mem_totDom (hsp_num x hx)⟩ := Subtype.ext rfl
      rw [hsm, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, hsmt, LinearPMap.map_smul, map_smul,
        inner_smul_left, ihx]
  have hmain : ∀ ψ : numFormDomain ℌ, ∃ hmem : ψ.1 ∈ qT.domain,
      qT.eval ⟨ψ.1, hmem⟩ =
        ‖HilbertTensor.rTensor (FockSpace ℌ) S (totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩)‖ ^ 2 := by
    intro ψ
    have hex : ∀ n : ℕ, ∃ (φ : FockSpace ℌ) (hφ : φ ∈ Submodule.span ℂ (Set.range (expVec (ℌ := ℌ)))),
        ‖ψ.1 - φ‖ < ((n : ℝ) + 1)⁻¹ ∧
        ‖totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩ -
          totalAnnihilate ⟨φ, mem_totDom (hsp_num φ hφ)⟩‖ < ((n : ℝ) + 1)⁻¹ :=
      fun n => dense_expVec_graphTotalAnnihilate ψ ((n : ℝ) + 1)⁻¹ (inv_pos.mpr (by positivity))
    choose φ_seq hφ_seq hφ_dist hφ_ann_dist using hex
    have hγT : qT.IsCoerciveShift 1 := fun x => by
      have := (dGamma T).form_eval_nonneg (dGamma_isSemiboundedBelow_zero T hT0) x
      linarith
    have : CompleteSpace (SemiboundedForm.FormSpace qT 1 hγT) :=
      ((dGamma T).form_isClosed _).completeSpace hγT
    let u : ℕ → SemiboundedForm.FormSpace qT 1 hγT := fun n =>
      ⟨⟨φ_seq n, hsp_qT (φ_seq n) (hφ_seq n)⟩⟩
    have hnorm_S : ‖HilbertTensor.rTensor (FockSpace ℌ) S‖ ≤ ‖S‖ := by
      dsimp only [HilbertTensor.rTensor]
      calc _ ≤ ‖S‖ * ‖ContinuousLinearMap.id ℂ (FockSpace ℌ)‖ := HilbertTensor.norm_mapCLM_le _ _
        _ ≤ ‖S‖ * 1 := mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)
        _ = ‖S‖ := mul_one _
    have hu_cauchy : CauchySeq u := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      set M : ℝ := ‖S‖ + 1
      have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        ((Metric.tendsto_nhds.mp hinv) (ε / (4 * M)) (div_pos hε (by positivity)))
      refine ⟨N, fun m hm n hn => ?_⟩
      have hdm : ((m : ℝ) + 1)⁻¹ < ε / (4 * M) := by
        have := hN m hm; rw [dist_eq_norm, sub_zero, Real.norm_of_nonneg (by positivity)] at this; exact this
      have hdn : ((n : ℝ) + 1)⁻¹ < ε / (4 * M) := by
        have := hN n hn; rw [dist_eq_norm, sub_zero, Real.norm_of_nonneg (by positivity)] at this; exact this
      rw [dist_eq_norm]
      have hdiff_mem : φ_seq m - φ_seq n ∈ Submodule.span ℂ (Set.range (expVec (ℌ := ℌ))) :=
        Submodule.sub_mem _ (hφ_seq m) (hφ_seq n)
      have hsq : ‖u m - u n‖ ^ 2 =
          ‖HilbertTensor.rTensor (FockSpace ℌ) S
              (totalAnnihilate ⟨φ_seq m, mem_totDom (hsp_num _ (hφ_seq m))⟩ -
                totalAnnihilate ⟨φ_seq n, mem_totDom (hsp_num _ (hφ_seq n))⟩)‖ ^ 2 +
            ‖φ_seq m - φ_seq n‖ ^ 2 := by
        rw [SemiboundedForm.FormSpace.norm_sq_eq, one_mul]
        have hev : qT.eval (u m - u n).val =
            ‖HilbertTensor.rTensor (FockSpace ℌ) S
              (totalAnnihilate ⟨φ_seq m - φ_seq n, mem_totDom (hsp_num _ hdiff_mem)⟩)‖ ^ 2 := by
          have h1 := congrArg Complex.re (hspan_sesq (φ_seq m - φ_seq n) (φ_seq m - φ_seq n)
            hdiff_mem hdiff_mem)
          rw [inner_self_re_eq_norm_sq] at h1
          exact h1
        have hsub_t : totalAnnihilate ⟨φ_seq m - φ_seq n, mem_totDom (hsp_num _ hdiff_mem)⟩ =
            totalAnnihilate ⟨φ_seq m, mem_totDom (hsp_num _ (hφ_seq m))⟩ -
            totalAnnihilate ⟨φ_seq n, mem_totDom (hsp_num _ (hφ_seq n))⟩ := by
          have hmk : (⟨φ_seq m - φ_seq n, mem_totDom (hsp_num _ hdiff_mem)⟩ : totalAnnihilate.domain) =
              ⟨φ_seq m, mem_totDom (hsp_num _ (hφ_seq m))⟩ -
              ⟨φ_seq n, mem_totDom (hsp_num _ (hφ_seq n))⟩ := Subtype.ext rfl
          rw [hmk, LinearPMap.map_sub]
        rw [hev, hsub_t]; rfl
      have h1 : ‖φ_seq m - φ_seq n‖ < 2 * (ε / (4 * M)) := by
        calc ‖φ_seq m - φ_seq n‖
            = ‖(ψ.1 - φ_seq n) - (ψ.1 - φ_seq m)‖ := by congr 1; abel
          _ ≤ ‖ψ.1 - φ_seq n‖ + ‖ψ.1 - φ_seq m‖ := norm_sub_le _ _
          _ < ((n : ℝ) + 1)⁻¹ + ((m : ℝ) + 1)⁻¹ := add_lt_add (hφ_dist n) (hφ_dist m)
          _ < ε / (4 * M) + ε / (4 * M) := add_lt_add hdn hdm
          _ = 2 * (ε / (4 * M)) := by ring
      have h2 : ‖totalAnnihilate ⟨φ_seq m, mem_totDom (hsp_num _ (hφ_seq m))⟩ -
            totalAnnihilate ⟨φ_seq n, mem_totDom (hsp_num _ (hφ_seq n))⟩‖ < 2 * (ε / (4 * M)) := by
        calc _ = ‖(totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩ - totalAnnihilate ⟨φ_seq n, mem_totDom (hsp_num _ (hφ_seq n))⟩) -
                  (totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩ - totalAnnihilate ⟨φ_seq m, mem_totDom (hsp_num _ (hφ_seq m))⟩)‖ := by
                congr 1; abel
          _ ≤ _ + _ := norm_sub_le _ _
          _ < ((n : ℝ) + 1)⁻¹ + ((m : ℝ) + 1)⁻¹ := add_lt_add (hφ_ann_dist n) (hφ_ann_dist m)
          _ < ε / (4 * M) + ε / (4 * M) := add_lt_add hdn hdm
          _ = 2 * (ε / (4 * M)) := by ring
      have h3 : ‖HilbertTensor.rTensor (FockSpace ℌ) S
            (totalAnnihilate ⟨φ_seq m, mem_totDom (hsp_num _ (hφ_seq m))⟩ -
              totalAnnihilate ⟨φ_seq n, mem_totDom (hsp_num _ (hφ_seq n))⟩)‖ ≤
          ‖S‖ * (2 * (ε / (4 * M))) := by
        calc _ ≤ ‖HilbertTensor.rTensor (FockSpace ℌ) S‖ *
                ‖totalAnnihilate ⟨φ_seq m, mem_totDom (hsp_num _ (hφ_seq m))⟩ -
                  totalAnnihilate ⟨φ_seq n, mem_totDom (hsp_num _ (hφ_seq n))⟩‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖S‖ * (2 * (ε / (4 * M))) :=
              mul_le_mul hnorm_S h2.le (norm_nonneg _) (norm_nonneg S)
      set w_mn := HilbertTensor.rTensor (FockSpace ℌ) S
          (totalAnnihilate ⟨φ_seq m, mem_totDom (hsp_num _ (hφ_seq m))⟩ -
            totalAnnihilate ⟨φ_seq n, mem_totDom (hsp_num _ (hφ_seq n))⟩)
      have hle_sum : ‖u m - u n‖ ≤ ‖w_mn‖ + ‖φ_seq m - φ_seq n‖ := by
        have hsq_le : ‖u m - u n‖ ^ 2 ≤ (‖w_mn‖ + ‖φ_seq m - φ_seq n‖) ^ 2 := by
          rw [hsq]; nlinarith [norm_nonneg (φ_seq m - φ_seq n), norm_nonneg w_mn]
        nlinarith [norm_nonneg (u m - u n), norm_nonneg (φ_seq m - φ_seq n), norm_nonneg w_mn]
      calc ‖u m - u n‖
          < ‖S‖ * (2 * (ε / (4 * M))) + 2 * (ε / (4 * M)) := by linarith
        _ = 2 * M * (ε / (4 * M)) := by dsimp only [M]; ring
        _ = ε / 2 := by field_simp [show (M : ℝ) ≠ 0 by positivity]; ring
        _ < ε := by linarith
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hu_cauchy
    have htend_inv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have htend_φ : Tendsto φ_seq atTop (𝓝 ψ.1) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [(Metric.tendsto_nhds.mp htend_inv) ε hε] with n hn
      rw [dist_eq_norm, sub_zero, Real.norm_of_nonneg (by positivity)] at hn
      rw [dist_eq_norm, norm_sub_rev]
      exact (hφ_dist n).trans hn
    have htend_z : Tendsto φ_seq atTop (𝓝 z.val.1) :=
      (SemiboundedForm.FormSpace.toHilbert qT 1 hγT).continuous.continuousAt.tendsto.comp hz
    have hz_eq : z.val.1 = ψ.1 := tendsto_nhds_unique htend_z htend_φ
    have hmem : ψ.1 ∈ qT.domain := hz_eq ▸ z.val.2
    refine ⟨hmem, ?_⟩
    have htend_lhs : Tendsto (fun n => qT.eval (u n).val) atTop (𝓝 (qT.eval ⟨ψ.1, hmem⟩)) := by
      have h1 := (hz.norm.pow 2).sub (htend_φ.norm.pow 2)
      have heq_n : ∀ n, ‖u n‖ ^ 2 - ‖φ_seq n‖ ^ 2 = qT.eval (u n).val := fun n => by
        rw [SemiboundedForm.FormSpace.norm_sq_eq, one_mul]; ring
      have heq_z : ‖z‖ ^ 2 - ‖ψ.1‖ ^ 2 = qT.eval ⟨ψ.1, hmem⟩ := by
        have hmk : z.val = ⟨ψ.1, hmem⟩ := Subtype.ext hz_eq
        rw [SemiboundedForm.FormSpace.norm_sq_eq, one_mul, hmk]; ring
      simpa [heq_n, heq_z] using h1
    have htend_ann : Tendsto (fun n => totalAnnihilate ⟨φ_seq n, mem_totDom (hsp_num _ (hφ_seq n))⟩)
        atTop (𝓝 (totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩)) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [(Metric.tendsto_nhds.mp htend_inv) ε hε] with n hn
      rw [dist_eq_norm, sub_zero, Real.norm_of_nonneg (by positivity)] at hn
      rw [dist_eq_norm, norm_sub_rev]
      exact (hφ_ann_dist n).trans hn
    have htend_rhs : Tendsto (fun n => qT.eval (u n).val) atTop
        (𝓝 (‖HilbertTensor.rTensor (FockSpace ℌ) S (totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩)‖ ^ 2)) := by
      have h1 := ((HilbertTensor.rTensor (FockSpace ℌ) S).continuous.continuousAt.tendsto.comp htend_ann).norm.pow 2
      refine h1.congr fun n => ?_
      have hs := congrArg Complex.re (hspan_sesq (φ_seq n) (φ_seq n) (hφ_seq n) (hφ_seq n))
      rw [inner_self_re_eq_norm_sq] at hs
      exact hs.symm
    exact tendsto_nhds_unique htend_lhs htend_rhs
  exact ⟨fun ψ hψ => (hmain ⟨ψ, hψ⟩).1, fun ψ => (hmain ψ).2⟩

/-- Polarized sesquilinear version of `dGamma_ofCLM_form_eq_norm_rTensor`. -/
lemma dGamma_ofCLM_toSesq_eq_inner_rTensor {ℌ : Type u} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ] (A : ℌ →L[ℂ] ℌ) (hA : IsSelfAdjoint A)
    (hA0 : ∀ x : ℌ, 0 ≤ (⟪x, A x⟫_ℂ).re) :
    let T := SelfAdjointOperator.ofCLM A hA
    have hT0 : T.toPMap.IsSemiboundedBelow 0 :=
      ⟨T.isSymmetric, fun x => by rw [zero_mul]; exact hA0 x.1⟩
    let hdom := (dGamma_ofCLM_form_eq_norm_rTensor A hA hA0).choose
    ∀ ψ₁ ψ₂ : numFormDomain ℌ,
      ((dGamma T).form (dGamma_bddBelow_of_nonneg T hT0)).toSesq
          ⟨ψ₁.1, hdom ψ₁.2⟩ ⟨ψ₂.1, hdom ψ₂.2⟩ =
        ⟪HilbertTensor.rTensor (FockSpace ℌ) (CFC.sqrt A)
            (totalAnnihilate ⟨ψ₁.1, mem_totDom ψ₁.2⟩),
          HilbertTensor.rTensor (FockSpace ℌ) (CFC.sqrt A)
            (totalAnnihilate ⟨ψ₂.1, mem_totDom ψ₂.2⟩)⟫_ℂ := by
  intro T hT0 hdom ψ₁ ψ₂
  have heval := (dGamma_ofCLM_form_eq_norm_rTensor A hA hA0).choose_spec
  let qT := (dGamma T).form (dGamma_bddBelow_of_nonneg T hT0)
  let L : numFormDomain ℌ → HilbertTensor ℌ (FockSpace ℌ) := fun χ =>
    HilbertTensor.rTensor (FockSpace ℌ) (CFC.sqrt A) (totalAnnihilate ⟨χ.1, mem_totDom χ.2⟩)
  have hL_add : ∀ a b, L (a + b) = L a + L b := fun a b => by
    dsimp only [L]
    have hmk : (⟨(a + b).1, mem_totDom (a + b).2⟩ : totalAnnihilate.domain) =
        ⟨a.1, mem_totDom a.2⟩ + ⟨b.1, mem_totDom b.2⟩ := Subtype.ext rfl
    rw [hmk, LinearPMap.map_add, map_add]
  have hL_sub : ∀ a b, L (a - b) = L a - L b := fun a b => by
    dsimp only [L]
    have hmk : (⟨(a - b).1, mem_totDom (a - b).2⟩ : totalAnnihilate.domain) =
        ⟨a.1, mem_totDom a.2⟩ - ⟨b.1, mem_totDom b.2⟩ := Subtype.ext rfl
    rw [hmk, LinearPMap.map_sub, map_sub]
  have hL_smul : ∀ (c : ℂ) a, L (c • a) = c • L a := fun c a => by
    dsimp only [L]
    have hmk : (⟨(c • a).1, mem_totDom (c • a).2⟩ : totalAnnihilate.domain) =
        c • ⟨a.1, mem_totDom a.2⟩ := Subtype.ext rfl
    rw [hmk, LinearPMap.map_smul, map_smul]
  have h4 : (4 : ℂ) * qT.toSesq ⟨ψ₁.1, hdom ψ₁.2⟩ ⟨ψ₂.1, hdom ψ₂.2⟩ =
      (4 : ℂ) * ⟪L ψ₁, L ψ₂⟫_ℂ := by
    rw [qT.polarization, complex_polarization (L ψ₁) (L ψ₂)]
    have h1 : qT.eval (⟨ψ₁.1, hdom ψ₁.2⟩ + ⟨ψ₂.1, hdom ψ₂.2⟩) = ‖L ψ₁ + L ψ₂‖ ^ 2 := by
      rw [← hL_add]; exact heval (ψ₁ + ψ₂)
    have h2 : qT.eval (⟨ψ₁.1, hdom ψ₁.2⟩ - ⟨ψ₂.1, hdom ψ₂.2⟩) = ‖L ψ₁ - L ψ₂‖ ^ 2 := by
      rw [← hL_sub]; exact heval (ψ₁ - ψ₂)
    have h3 : qT.eval (⟨ψ₁.1, hdom ψ₁.2⟩ + Complex.I • ⟨ψ₂.1, hdom ψ₂.2⟩) =
        ‖L ψ₁ + Complex.I • L ψ₂‖ ^ 2 := by
      rw [← hL_smul, ← hL_add]; exact heval (ψ₁ + Complex.I • ψ₂)
    have h4' : qT.eval (⟨ψ₁.1, hdom ψ₁.2⟩ - Complex.I • ⟨ψ₂.1, hdom ψ₂.2⟩) =
        ‖L ψ₁ - Complex.I • L ψ₂‖ ^ 2 := by
      rw [← hL_smul, ← hL_sub]; exact heval (ψ₁ - Complex.I • ψ₂)
    rw [h1, h2, h3, h4']
    ring
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h4

/-- **Exact Bogoliubov `dΓ(A)` Pairing on Exponential Vectors** for any bounded, nonnegative,
`J`-real self-adjoint operator `A : ℌ →L[ℂ] ℌ`:
`q_{dΓ(A)}(𝒰* Exp(g₁), 𝒰* Exp(g₂)) = (⟪g₁, (U₁ A U₁* + V₁ A V₁*) g₂⟫ + ⟪g₁, V₁ A U₁* (J g₁)⟫ + ⟪V₁ A U₁* (J g₂), g₂⟫ + ‖(1 ⊗ A^{1/2}) K_V‖²) ⟪Exp(g₁), Exp(g₂)⟫`. -/
theorem bogoliubovUnitary_dGamma_ofCLM_expVec {ℌ : Type u} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ] {J : Conjugation ℌ} (B : BogoliubovData J)
    (A : ℌ →L[ℂ] ℌ) (hA : IsSelfAdjoint A) (hA0 : ∀ x : ℌ, 0 ≤ (⟪x, A x⟫_ℂ).re)
    (hA_comm : J.Commutes A) (g₁ g₂ : ℌ) :
    let T := SelfAdjointOperator.ofCLM A hA
    have hT0 : T.toPMap.IsSemiboundedBelow 0 :=
      ⟨T.isSymmetric, fun x => by rw [zero_mul]; exact hA0 x.1⟩
    let hdom := (dGamma_ofCLM_form_eq_norm_rTensor A hA hA0).choose
    ((dGamma T).form (dGamma_bddBelow_of_nonneg T hT0)).toSesq
        ⟨(bogoliubovUnitary B).symm (expVec g₁),
          hdom (bogoliubovUnitary_symm_mem_numFormDomain B (expVec_mem_numFormDomain g₁))⟩
        ⟨(bogoliubovUnitary B).symm (expVec g₂),
          hdom (bogoliubovUnitary_symm_mem_numFormDomain B (expVec_mem_numFormDomain g₂))⟩ =
      (⟪g₁, (B.U₁ * A * B.U₁.adjoint + B.V₁ * A * B.V₁.adjoint) g₂⟫_ℂ +
        ⟪g₁, (B.V₁ * A * B.U₁.adjoint) (J.toEquiv g₁)⟫_ℂ +
        ⟪(B.V₁ * A * B.U₁.adjoint) (J.toEquiv g₂), g₂⟫_ℂ +
        ((‖HilbertTensor.lTensor ℌ (CFC.sqrt A) B.K_V‖ ^ 2 : ℝ) : ℂ)) *
        ⟪expVec g₁, expVec g₂⟫_ℂ := by
  intro T hT0 hdom
  have hAnn : 0 ≤ A :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr
      ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA, fun x => by
        change 0 ≤ (⟪A x, x⟫_ℂ).re
        rw [← inner_conj_symm, Complex.conj_re]
        exact hA0 x⟩
  set S : ℌ →L[ℂ] ℌ := CFC.sqrt A
  have hS_sq : S * S = A := CFC.sqrt_mul_sqrt_self A hAnn
  have hS_sa : IsSelfAdjoint S :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg A)).1
  have hS_comm : J.Commutes S := J.commutes_cfcSqrt hAnn hA_comm
  rw [dGamma_ofCLM_toSesq_eq_inner_rTensor A hA hA0
    ⟨(bogoliubovUnitary B).symm (expVec g₁),
      bogoliubovUnitary_symm_mem_numFormDomain B (expVec_mem_numFormDomain g₁)⟩
    ⟨(bogoliubovUnitary B).symm (expVec g₂),
      bogoliubovUnitary_symm_mem_numFormDomain B (expVec_mem_numFormDomain g₂)⟩]
  have hexpand : ∀ g : ℌ,
      HilbertTensor.rTensor (FockSpace ℌ) S
        (totalAnnihilate ⟨(bogoliubovUnitary B).symm (expVec g),
          mem_totDom (bogoliubovUnitary_symm_mem_numFormDomain B (expVec_mem_numFormDomain g))⟩) =
      HilbertTensor.lTensor ℌ ((bogoliubovUnitary B).symm.toLinearIsometry.toContinuousLinearMap)
        (tmulHilbert (S (B.U₁.adjoint g)) (expVec g) +
          pairLeftCreate J (HilbertTensor.lTensor ℌ S B.K_V) ⟨expVec g, expVec_mem_numFormDomain g⟩) := by
    intro g
    rcases bogoliubovUnitary_symm_mem_numFormDomain_and_totalAnnihilate B
        ⟨expVec g, expVec_mem_numFormDomain g⟩ with ⟨hmem, heq⟩
    have heq' : totalAnnihilate ⟨(bogoliubovUnitary B).symm (expVec g), mem_totDom hmem⟩ =
        HilbertTensor.mapCLM B.U₁.adjoint
          ((bogoliubovUnitary B).symm.toLinearIsometry.toContinuousLinearMap)
          (tmulHilbert g (expVec g)) +
        HilbertTensor.lTensor ℌ
          ((bogoliubovUnitary B).symm.toLinearIsometry.toContinuousLinearMap)
          (pairLeftCreate J B.K_V ⟨expVec g, expVec_mem_numFormDomain g⟩) := by
      have heq1 : totalAnnihilate ⟨(bogoliubovUnitary B).symm (expVec g), mem_totDom hmem⟩ = _ := heq
      rw [heq1]
      congr 1; congr 1
      exact totalAnnihilate_expVec g
    rw [heq', map_add, map_add, HilbertTensor.mapCLM_tmulHilbert,
      HilbertTensor.rTensor_tmulHilbert, HilbertTensor.lTensor_tmulHilbert]
    congr 1
    have hcomm_rl : ∀ Z : HilbertTensor ℌ (FockSpace ℌ),
        HilbertTensor.rTensor (FockSpace ℌ) S
          (HilbertTensor.lTensor ℌ ((bogoliubovUnitary B).symm.toLinearIsometry.toContinuousLinearMap) Z) =
        HilbertTensor.lTensor ℌ ((bogoliubovUnitary B).symm.toLinearIsometry.toContinuousLinearMap)
          (HilbertTensor.rTensor (FockSpace ℌ) S Z) := fun Z => by
      induction Z using Completion.induction_on with
      | hp =>
        exact isClosed_eq
          ((HilbertTensor.rTensor (FockSpace ℌ) S).continuous.comp (HilbertTensor.lTensor ℌ _).continuous)
          ((HilbertTensor.lTensor ℌ _).continuous.comp (HilbertTensor.rTensor (FockSpace ℌ) S).continuous)
      | ih w =>
        induction w using TensorProduct.inductionOn with
        | tmul x φ =>
          change HilbertTensor.rTensor (FockSpace ℌ) S (HilbertTensor.lTensor ℌ _ (tmulHilbert x φ)) =
            HilbertTensor.lTensor ℌ _ (HilbertTensor.rTensor (FockSpace ℌ) S (tmulHilbert x φ))
          rw [HilbertTensor.lTensor_tmulHilbert, HilbertTensor.rTensor_tmulHilbert,
            HilbertTensor.rTensor_tmulHilbert, HilbertTensor.lTensor_tmulHilbert]
        | add u v hu hv =>
          rw [Completion.coe_add, map_add, map_add, map_add, map_add, hu, hv]
    rw [hcomm_rl, rTensor_pairLeftCreate]
  rw [hexpand g₁, hexpand g₂]
  have hl_inner : ∀ Z₁ Z₂ : HilbertTensor ℌ (FockSpace ℌ),
      ⟪HilbertTensor.lTensor ℌ ((bogoliubovUnitary B).symm.toLinearIsometry.toContinuousLinearMap) Z₁,
        HilbertTensor.lTensor ℌ ((bogoliubovUnitary B).symm.toLinearIsometry.toContinuousLinearMap) Z₂⟫_ℂ =
      ⟪Z₁, Z₂⟫_ℂ := fun Z₁ Z₂ => by
    change ⟪HilbertTensor.mapIsometry (LinearIsometry.id (R := ℂ) (E := ℌ))
          (bogoliubovUnitary B).symm.toLinearIsometry Z₁,
        HilbertTensor.mapIsometry (LinearIsometry.id (R := ℂ) (E := ℌ))
          (bogoliubovUnitary B).symm.toLinearIsometry Z₂⟫_ℂ = ⟪Z₁, Z₂⟫_ℂ
    exact (HilbertTensor.mapIsometry (LinearIsometry.id (R := ℂ) (E := ℌ))
      (bogoliubovUnitary B).symm.toLinearIsometry).inner_map_map Z₁ Z₂
  rw [hl_inner, inner_add_left, inner_add_right, inner_add_right]
  set K_VS : HilbertTensor ℌ ℌ := HilbertTensor.lTensor ℌ S B.K_V
  have hhs_VS : hsOp J K_VS = B.V₁ * S := by
    rw [hsOp_lTensor_commutes J hS_sa hS_comm B.K_V, ← B.V₁_eq]
  have ht11 : ⟪tmulHilbert (S (B.U₁.adjoint g₁)) (expVec g₁),
      tmulHilbert (S (B.U₁.adjoint g₂)) (expVec g₂)⟫_ℂ =
      ⟪g₁, (B.U₁ * A * B.U₁.adjoint) g₂⟫_ℂ * ⟪expVec g₁, expVec g₂⟫_ℂ := by
    rw [inner_tmulHilbert]
    congr 1
    rw [← ContinuousLinearMap.adjoint_inner_right, show S.adjoint = S from hS_sa,
      ContinuousLinearMap.adjoint_inner_left B.U₁]
    have hSA : S (S (B.U₁.adjoint g₂)) = A (B.U₁.adjoint g₂) :=
      congrArg (fun L : ℌ →L[ℂ] ℌ => L (B.U₁.adjoint g₂)) hS_sq
    rw [hSA]; rfl
  have ht12 : ⟪tmulHilbert (S (B.U₁.adjoint g₁)) (expVec g₁),
      pairLeftCreate J K_VS ⟨expVec g₂, expVec_mem_numFormDomain g₂⟩⟫_ℂ =
      ⟪g₁, (B.V₁ * A * B.U₁.adjoint) (J.toEquiv g₁)⟫_ℂ * ⟪expVec g₁, expVec g₂⟫_ℂ := by
    rw [inner_tmulHilbert_eq_inner_contractLeft, pairLeftCreate, contractLeft_pairLeftCreateCLM]
    have h1 := inner_create_num (hsOp J K_VS (J.toEquiv (S (B.U₁.adjoint g₁))))
      ⟨expVec g₂, expVec_mem_numFormDomain g₂⟩ ⟨expVec g₁, expVec_mem_numFormDomain g₁⟩
    have h2 : ⟪expVec g₁, create (hsOp J K_VS (J.toEquiv (S (B.U₁.adjoint g₁))))
          ⟨expVec g₂, numFormDomain_le_createDomain _ (expVec_mem_numFormDomain g₂)⟩⟫_ℂ =
        ⟪annihilate (hsOp J K_VS (J.toEquiv (S (B.U₁.adjoint g₁))))
          ⟨expVec g₁, numFormDomain_le_createDomain _ (expVec_mem_numFormDomain g₁)⟩, expVec g₂⟫_ℂ := by
      simpa [inner_conj_symm] using congrArg (starRingEnd ℂ) h1
    rw [h2, annihilate_expVec, inner_smul_left, inner_conj_symm, hhs_VS, mul_apply_eq_comp,
      hS_comm, J.commutes_adjoint B.comm_U₁]
    have hSA : S (S (B.U₁.adjoint (J.toEquiv g₁))) = A (B.U₁.adjoint (J.toEquiv g₁)) :=
      congrArg (fun L : ℌ →L[ℂ] ℌ => L (B.U₁.adjoint (J.toEquiv g₁))) hS_sq
    rw [hSA]; rfl
  have ht21 : ⟪pairLeftCreate J K_VS ⟨expVec g₁, expVec_mem_numFormDomain g₁⟩,
      tmulHilbert (S (B.U₁.adjoint g₂)) (expVec g₂)⟫_ℂ =
      ⟪(B.V₁ * A * B.U₁.adjoint) (J.toEquiv g₂), g₂⟫_ℂ * ⟪expVec g₁, expVec g₂⟫_ℂ := by
    rw [← inner_conj_symm, inner_tmulHilbert_eq_inner_contractLeft, pairLeftCreate,
      contractLeft_pairLeftCreateCLM]
    have h1 := inner_create_num (hsOp J K_VS (J.toEquiv (S (B.U₁.adjoint g₂))))
      ⟨expVec g₁, expVec_mem_numFormDomain g₁⟩ ⟨expVec g₂, expVec_mem_numFormDomain g₂⟩
    have h2 : ⟪expVec g₂, create (hsOp J K_VS (J.toEquiv (S (B.U₁.adjoint g₂))))
          ⟨expVec g₁, numFormDomain_le_createDomain _ (expVec_mem_numFormDomain g₁)⟩⟫_ℂ =
        ⟪annihilate (hsOp J K_VS (J.toEquiv (S (B.U₁.adjoint g₂))))
          ⟨expVec g₂, numFormDomain_le_createDomain _ (expVec_mem_numFormDomain g₂)⟩, expVec g₁⟫_ℂ := by
      simpa [inner_conj_symm] using congrArg (starRingEnd ℂ) h1
    rw [h2, annihilate_expVec, inner_smul_left, inner_conj_symm, map_mul, inner_conj_symm,
      inner_conj_symm, hhs_VS, mul_apply_eq_comp, hS_comm, J.commutes_adjoint B.comm_U₁]
    have hSA : S (S (B.U₁.adjoint (J.toEquiv g₂))) = A (B.U₁.adjoint (J.toEquiv g₂)) :=
      congrArg (fun L : ℌ →L[ℂ] ℌ => L (B.U₁.adjoint (J.toEquiv g₂))) hS_sq
    rw [hSA]; rfl
  have ht22 : ⟪pairLeftCreate J K_VS ⟨expVec g₁, expVec_mem_numFormDomain g₁⟩,
      pairLeftCreate J K_VS ⟨expVec g₂, expVec_mem_numFormDomain g₂⟩⟫_ℂ =
      (⟪g₁, (B.V₁ * A * B.V₁.adjoint) g₂⟫_ℂ + ((‖K_VS‖ ^ 2 : ℝ) : ℂ)) * ⟪expVec g₁, expVec g₂⟫_ℂ := by
    have hadj_mul : (B.V₁ * S).adjoint = S.adjoint * B.V₁.adjoint := star_mul B.V₁ S
    rw [inner_pairLeftCreate, totalAnnihilate_expVec g₁, totalAnnihilate_expVec g₂,
      HilbertTensor.rTensor_tmulHilbert, HilbertTensor.rTensor_tmulHilbert, inner_tmulHilbert,
      hhs_VS, ContinuousLinearMap.adjoint_inner_left (B.V₁ * S),
      hadj_mul, show S.adjoint = S from hS_sa]
    have hSA : (B.V₁ * S) ((S * B.V₁.adjoint) g₂) = (B.V₁ * A * B.V₁.adjoint) g₂ := by
      have hmul : (B.V₁ * S) * (S * B.V₁.adjoint) = B.V₁ * A * B.V₁.adjoint := by
        calc (B.V₁ * S) * (S * B.V₁.adjoint) = B.V₁ * (S * S) * B.V₁.adjoint := by
              simp only [mul_assoc]
          _ = B.V₁ * A * B.V₁.adjoint := by rw [hS_sq]
      exact congrArg (fun L : ℌ →L[ℂ] ℌ => L g₂) hmul
    change ⟪g₁, (B.V₁ * S) ((S * B.V₁.adjoint) g₂)⟫_ℂ * ⟪expVec g₁, expVec g₂⟫_ℂ +
        ((‖K_VS‖ ^ 2 : ℝ) : ℂ) * ⟪expVec g₁, expVec g₂⟫_ℂ = _
    rw [hSA]; ring
  rw [ht11, ht12, ht21, ht22, add_apply, inner_add_right]
  ring

/-- Exact complex pairing of the field operator `Φ(w) = a*(w) + a(w)` on exponential vectors:
`⟪Φ(w) Exp(g₁), Φ(w) Exp(g₂)⟫ = (2 ⟪g₁, w⟫ ⟪w, g₂⟫ + ⟪w, g₂⟫² + ⟪g₁, w⟫² + ‖w‖²) ⟪Exp(g₁), Exp(g₂)⟫`. -/
theorem inner_fieldOp_expVec {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (w g₁ g₂ : ℌ) :
    ⟪fieldOp w ⟨expVec g₁, numFormDomain_le_createDomain w (expVec_mem_numFormDomain g₁)⟩,
        fieldOp w ⟨expVec g₂, numFormDomain_le_createDomain w (expVec_mem_numFormDomain g₂)⟩⟫_ℂ =
      ((2 : ℂ) * ⟪g₁, w⟫_ℂ * ⟪w, g₂⟫_ℂ + ⟪w, g₂⟫_ℂ ^ 2 + ⟪g₁, w⟫_ℂ ^ 2 + ((‖w‖ ^ 2 : ℝ) : ℂ)) *
        ⟪expVec g₁, expVec g₂⟫_ℂ := by
  rw [fieldOp_num_apply w ⟨expVec g₁, expVec_mem_numFormDomain g₁⟩,
    fieldOp_num_apply w ⟨expVec g₂, expVec_mem_numFormDomain g₂⟩,
    annihilate_expVec w g₁, annihilate_expVec w g₂,
    inner_add_left, inner_add_right, inner_add_right]
  have hc1 : ⟪create w ⟨expVec g₁, numFormDomain_le_createDomain w (expVec_mem_numFormDomain g₁)⟩,
        create w ⟨expVec g₂, numFormDomain_le_createDomain w (expVec_mem_numFormDomain g₂)⟩⟫_ℂ =
      (⟪g₁, w⟫_ℂ * ⟪w, g₂⟫_ℂ + ((‖w‖ ^ 2 : ℝ) : ℂ)) * ⟪expVec g₁, expVec g₂⟫_ℂ := by
    have h4 : (4 : ℂ) * ⟪create w ⟨expVec g₁, numFormDomain_le_createDomain w (expVec_mem_numFormDomain g₁)⟩,
          create w ⟨expVec g₂, numFormDomain_le_createDomain w (expVec_mem_numFormDomain g₂)⟩⟫_ℂ =
        (4 : ℂ) * (⟪annihilate w ⟨expVec g₁, numFormDomain_le_createDomain w (expVec_mem_numFormDomain g₁)⟩,
            annihilate w ⟨expVec g₂, numFormDomain_le_createDomain w (expVec_mem_numFormDomain g₂)⟩⟫_ℂ +
          ((‖w‖ ^ 2 : ℝ) : ℂ) * ⟪expVec g₁, expVec g₂⟫_ℂ) := by
      let ψ₁ : numFormDomain ℌ := ⟨expVec g₁, expVec_mem_numFormDomain g₁⟩
      let ψ₂ : numFormDomain ℌ := ⟨expVec g₂, expVec_mem_numFormDomain g₂⟩
      have hpc := complex_polarization
        (create w ⟨ψ₁.1, numFormDomain_le_createDomain w ψ₁.2⟩)
        (create w ⟨ψ₂.1, numFormDomain_le_createDomain w ψ₂.2⟩)
      have hpa := complex_polarization
        (annihilate w ⟨ψ₁.1, numFormDomain_le_createDomain w ψ₁.2⟩)
        (annihilate w ⟨ψ₂.1, numFormDomain_le_createDomain w ψ₂.2⟩)
      have hpv := complex_polarization ψ₁.1 ψ₂.1
      have hc_add : create w ⟨ψ₁.1, mem_creDom w ψ₁.2⟩ + create w ⟨ψ₂.1, mem_creDom w ψ₂.2⟩ =
          create w ⟨(ψ₁ + ψ₂).1, mem_creDom w (ψ₁ + ψ₂).2⟩ :=
        (LinearPMap.map_add (create w) ⟨ψ₁.1, mem_creDom w ψ₁.2⟩ ⟨ψ₂.1, mem_creDom w ψ₂.2⟩).symm
      have hc_sub : create w ⟨ψ₁.1, mem_creDom w ψ₁.2⟩ - create w ⟨ψ₂.1, mem_creDom w ψ₂.2⟩ =
          create w ⟨(ψ₁ - ψ₂).1, mem_creDom w (ψ₁ - ψ₂).2⟩ :=
        (LinearPMap.map_sub (create w) ⟨ψ₁.1, mem_creDom w ψ₁.2⟩ ⟨ψ₂.1, mem_creDom w ψ₂.2⟩).symm
      have hc_iadd : create w ⟨ψ₁.1, mem_creDom w ψ₁.2⟩ + Complex.I • create w ⟨ψ₂.1, mem_creDom w ψ₂.2⟩ =
          create w ⟨(ψ₁ + Complex.I • ψ₂).1, mem_creDom w (ψ₁ + Complex.I • ψ₂).2⟩ := by
        rw [← LinearPMap.map_smul (create w), ← LinearPMap.map_add (create w)]; rfl
      have hc_isub : create w ⟨ψ₁.1, mem_creDom w ψ₁.2⟩ - Complex.I • create w ⟨ψ₂.1, mem_creDom w ψ₂.2⟩ =
          create w ⟨(ψ₁ - Complex.I • ψ₂).1, mem_creDom w (ψ₁ - Complex.I • ψ₂).2⟩ := by
        rw [← LinearPMap.map_smul (create w), ← LinearPMap.map_sub (create w)]; rfl
      have ha_add : annihilate w ⟨(ψ₁ + ψ₂).1, mem_annDom w (ψ₁ + ψ₂).2⟩ =
          annihilate w ⟨ψ₁.1, mem_annDom w ψ₁.2⟩ + annihilate w ⟨ψ₂.1, mem_annDom w ψ₂.2⟩ :=
        LinearPMap.map_add (annihilate w) ⟨ψ₁.1, mem_annDom w ψ₁.2⟩ ⟨ψ₂.1, mem_annDom w ψ₂.2⟩
      have ha_sub : annihilate w ⟨(ψ₁ - ψ₂).1, mem_annDom w (ψ₁ - ψ₂).2⟩ =
          annihilate w ⟨ψ₁.1, mem_annDom w ψ₁.2⟩ - annihilate w ⟨ψ₂.1, mem_annDom w ψ₂.2⟩ :=
        LinearPMap.map_sub (annihilate w) ⟨ψ₁.1, mem_annDom w ψ₁.2⟩ ⟨ψ₂.1, mem_annDom w ψ₂.2⟩
      have ha_iadd : annihilate w ⟨(ψ₁ + Complex.I • ψ₂).1, mem_annDom w (ψ₁ + Complex.I • ψ₂).2⟩ =
          annihilate w ⟨ψ₁.1, mem_annDom w ψ₁.2⟩ + Complex.I • annihilate w ⟨ψ₂.1, mem_annDom w ψ₂.2⟩ := by
        have hmk : (⟨(ψ₁ + Complex.I • ψ₂).1, mem_annDom w (ψ₁ + Complex.I • ψ₂).2⟩ : (annihilate w).domain) =
            ⟨ψ₁.1, mem_annDom w ψ₁.2⟩ + Complex.I • ⟨ψ₂.1, mem_annDom w ψ₂.2⟩ := Subtype.ext rfl
        rw [hmk, LinearPMap.map_add, LinearPMap.map_smul]
      have ha_isub : annihilate w ⟨(ψ₁ - Complex.I • ψ₂).1, mem_annDom w (ψ₁ - Complex.I • ψ₂).2⟩ =
          annihilate w ⟨ψ₁.1, mem_annDom w ψ₁.2⟩ - Complex.I • annihilate w ⟨ψ₂.1, mem_annDom w ψ₂.2⟩ := by
        have hmk : (⟨(ψ₁ - Complex.I • ψ₂).1, mem_annDom w (ψ₁ - Complex.I • ψ₂).2⟩ : (annihilate w).domain) =
            ⟨ψ₁.1, mem_annDom w ψ₁.2⟩ - Complex.I • ⟨ψ₂.1, mem_annDom w ψ₂.2⟩ := Subtype.ext rfl
        rw [hmk, LinearPMap.map_sub, LinearPMap.map_smul]
      change (4 : ℂ) * ⟪create w ⟨ψ₁.1, mem_creDom w ψ₁.2⟩, create w ⟨ψ₂.1, mem_creDom w ψ₂.2⟩⟫_ℂ =
        (4 : ℂ) * (⟪annihilate w ⟨ψ₁.1, mem_annDom w ψ₁.2⟩, annihilate w ⟨ψ₂.1, mem_annDom w ψ₂.2⟩⟫_ℂ +
          ((‖w‖ ^ 2 : ℝ) : ℂ) * ⟪ψ₁.1, ψ₂.1⟫_ℂ)
      have hpc' : (4 : ℂ) * ⟪create w ⟨ψ₁.1, mem_creDom w ψ₁.2⟩, create w ⟨ψ₂.1, mem_creDom w ψ₂.2⟩⟫_ℂ = _ := hpc
      have hpa' : (4 : ℂ) * ⟪annihilate w ⟨ψ₁.1, mem_annDom w ψ₁.2⟩, annihilate w ⟨ψ₂.1, mem_annDom w ψ₂.2⟩⟫_ℂ = _ := hpa
      rw [hpc', hc_add, hc_sub, hc_iadd, hc_isub,
        norm_create_sq_num w (ψ₁ + ψ₂), norm_create_sq_num w (ψ₁ - ψ₂),
        norm_create_sq_num w (ψ₁ + Complex.I • ψ₂), norm_create_sq_num w (ψ₁ - Complex.I • ψ₂)]
      change (((‖annihilate w ⟨(ψ₁ + ψ₂).1, mem_annDom w (ψ₁ + ψ₂).2⟩‖ ^ 2 + ‖w‖ ^ 2 * ‖ψ₁.1 + ψ₂.1‖ ^ 2 : ℝ) : ℂ) -
        ((‖annihilate w ⟨(ψ₁ - ψ₂).1, mem_annDom w (ψ₁ - ψ₂).2⟩‖ ^ 2 + ‖w‖ ^ 2 * ‖ψ₁.1 - ψ₂.1‖ ^ 2 : ℝ) : ℂ) -
        Complex.I * ((‖annihilate w ⟨(ψ₁ + Complex.I • ψ₂).1, mem_annDom w (ψ₁ + Complex.I • ψ₂).2⟩‖ ^ 2 +
          ‖w‖ ^ 2 * ‖ψ₁.1 + Complex.I • ψ₂.1‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((‖annihilate w ⟨(ψ₁ - Complex.I • ψ₂).1, mem_annDom w (ψ₁ - Complex.I • ψ₂).2⟩‖ ^ 2 +
          ‖w‖ ^ 2 * ‖ψ₁.1 - Complex.I • ψ₂.1‖ ^ 2 : ℝ) : ℂ)) = _
      rw [ha_add, ha_sub, ha_iadd, ha_isub]
      push_cast at hpa' hpv ⊢
      linear_combination -hpa' - ((‖w‖ : ℂ) ^ 2) * hpv
    have hcr := mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h4
    rw [hcr, annihilate_expVec w g₁, annihilate_expVec w g₂, inner_smul_left, inner_smul_right,
      inner_conj_symm]
    ring
  have hc2 : ⟪create w ⟨expVec g₁, numFormDomain_le_createDomain w (expVec_mem_numFormDomain g₁)⟩,
        ⟪w, g₂⟫_ℂ • expVec g₂⟫_ℂ = ⟪w, g₂⟫_ℂ ^ 2 * ⟪expVec g₁, expVec g₂⟫_ℂ := by
    rw [inner_smul_right, inner_create_num w ⟨expVec g₁, expVec_mem_numFormDomain g₁⟩
      ⟨expVec g₂, expVec_mem_numFormDomain g₂⟩, annihilate_expVec w g₂, inner_smul_right]
    ring
  have hc3 : ⟪⟪w, g₁⟫_ℂ • expVec g₁,
        create w ⟨expVec g₂, numFormDomain_le_createDomain w (expVec_mem_numFormDomain g₂)⟩⟫_ℂ =
      ⟪g₁, w⟫_ℂ ^ 2 * ⟪expVec g₁, expVec g₂⟫_ℂ := by
    rw [inner_smul_left, inner_conj_symm]
    have h1 := inner_create_num w ⟨expVec g₂, expVec_mem_numFormDomain g₂⟩
      ⟨expVec g₁, expVec_mem_numFormDomain g₁⟩
    have h2 : ⟪expVec g₁, create w ⟨expVec g₂, numFormDomain_le_createDomain w (expVec_mem_numFormDomain g₂)⟩⟫_ℂ =
        ⟪annihilate w ⟨expVec g₁, numFormDomain_le_createDomain w (expVec_mem_numFormDomain g₁)⟩, expVec g₂⟫_ℂ := by
      simpa [inner_conj_symm] using congrArg (starRingEnd ℂ) h1
    rw [h2, annihilate_expVec w g₁, inner_smul_left, inner_conj_symm]
    ring
  have hc4 : ⟪⟪w, g₁⟫_ℂ • expVec g₁, ⟪w, g₂⟫_ℂ • expVec g₂⟫_ℂ =
      ⟪g₁, w⟫_ℂ * ⟪w, g₂⟫_ℂ * ⟪expVec g₁, expVec g₂⟫_ℂ := by
    rw [inner_smul_left, inner_smul_right, inner_conj_symm]; ring
  rw [hc1, hc2, hc3, hc4]
  ring

/-- Forward preservation of `numFormDomain` under any Hilbert–Schmidt Bogoliubov unitary
`bogoliubovUnitary B`. -/
theorem bogoliubovUnitary_mem_numFormDomain {ℌ : Type u} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ] {J : Conjugation ℌ} (B : BogoliubovData J)
    {φ : FockSpace ℌ} (hφ : φ ∈ numFormDomain ℌ) :
    bogoliubovUnitary B φ ∈ numFormDomain ℌ := by
  have hBsym : (bogoliubovUnitary B.symm).symm φ ∈ numFormDomain ℌ :=
    bogoliubovUnitary_symm_mem_numFormDomain B.symm hφ
  have hcomm_weyl : ∀ g : ℌ, ∀ χ : FockSpace ℌ,
      (bogoliubovUnitary B).symm ((bogoliubovUnitary B.symm).symm (weylOp g χ)) =
        weylOp g ((bogoliubovUnitary B).symm ((bogoliubovUnitary B.symm).symm χ)) := fun g χ => by
    rw [bogoliubovUnitary_symm_weylOp B.symm g χ, bogoliubovUnitary_symm_weylOp B]
    have harg : B.sympInv (B.symm.sympInv g) = g := by
      rw [B.symm_sympInv g, B.sympInv_sympFwd g]
    exact congrArg (fun h => weylOp h _) harg
  have hS_vac_inner : ∀ g : ℌ,
      ⟪(bogoliubovUnitary B).symm ((bogoliubovUnitary B.symm).symm (vacuum ℌ)),
        weylOp g ((bogoliubovUnitary B).symm ((bogoliubovUnitary B.symm).symm (vacuum ℌ)))⟫_ℂ =
      Complex.exp (-((‖g‖ : ℂ) ^ 2 / 2)) := fun g => by
    rw [← hcomm_weyl g (vacuum ℌ), (bogoliubovUnitary B).symm.inner_map_map,
      (bogoliubovUnitary B.symm).symm.inner_map_map,
      ← expVec_zero, weylOp_apply_expVec, inner_smul_right, inner_zero_right, sub_zero, zero_add,
      inner_expVec, inner_zero_left, Complex.exp_zero, mul_one]
  rcases eq_smul_vacuum_of_inner_weylOp
      (by rw [(bogoliubovUnitary B).symm.norm_map, (bogoliubovUnitary B.symm).symm.norm_map, norm_vacuum])
      hS_vac_inner with ⟨c, hc_norm, hvac⟩
  have hc_ne : c ≠ 0 := by intro h0; rw [h0, norm_zero] at hc_norm; norm_num at hc_norm
  have hcomp_eq : ∀ χ : FockSpace ℌ,
      (bogoliubovUnitary B).symm ((bogoliubovUnitary B.symm).symm χ) = c • χ := fun χ => by
    have hclm : (bogoliubovUnitary B).symm.toLinearIsometry.toContinuousLinearMap.comp
        (bogoliubovUnitary B.symm).symm.toLinearIsometry.toContinuousLinearMap =
        c • ContinuousLinearMap.id ℂ _ := by
      refine ext_expVec fun g => ?_
      have hexp : expVec g = Complex.exp ((‖g‖ : ℂ) ^ 2 / 2) • coherentState g := by
        rw [coherentState_eq, smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]
      rw [hexp]
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, smul_apply, ContinuousLinearMap.id_apply, map_smul]
      congr 1
      change (bogoliubovUnitary B).symm ((bogoliubovUnitary B.symm).symm (weylOp g (vacuum ℌ))) =
        c • weylOp g (vacuum ℌ)
      rw [hcomm_weyl, hvac, map_smul]
    exact congrArg (fun T => T χ) hclm
  have hUφ : bogoliubovUnitary B φ = c⁻¹ • (bogoliubovUnitary B.symm).symm φ := by
    apply (bogoliubovUnitary B).symm.injective
    rw [LinearIsometryEquiv.symm_apply_apply, map_smul, hcomp_eq φ, smul_smul,
      inv_mul_cancel₀ hc_ne, one_smul]
  rw [hUφ]
  exact (numFormDomain ℌ).smul_mem c⁻¹ hBsym

end QuadraticTools

end PauliFierzUV.Foundations.Fock
