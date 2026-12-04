import PauliFierzUV.Foundations.Operators.ResolventSpectrum
import PauliFierzUV.Foundations.Operators.QuadraticForm
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# First Representation Theorem, Friedrichs Extension, Spectral Bottom Coincidence, and KLMN Theorem

This file establishes:
- **First Representation Theorem**: Every closed densely defined semibounded form `q` determines a
  unique self-adjoint operator `toSelfAdjointOperator q hq hD` whose domain is a form core of `q`,
  constructed via `InnerProductSpace.toDual ℂ (FormSpace q γ hγ)` and the real-shift
  self-adjointness criterion.
- **Friedrichs Extension (`friedrichs`)**: Associated to the closure of any closable densely
  defined semibounded form `q`.
- **Spectral Bottom Form-Infimum Theorem (`infSpectrum_friedrichs_eq_formInf`)**:
  `infSpectrum (friedrichs q hc hD).toPMap = q.closure.formInf ∧ q.closure.formInf = q.formInf`.
- **Canonical Closed Form (`SelfAdjointOperator.form`)** and **Realization Coincidence
  (`friedrichs_eq_of_formCore`)**.
- **KLMN Theorem (`klmn`)** and **Form Sums (`formSum`)** for relatively form-bounded
  perturbations with bound `a < 1`.
-/

noncomputable section

open scoped InnerProductSpace ComplexConjugate LinearPMap
open Filter Topology

namespace PauliFierzUV.Foundations.Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace SemiboundedForm

/-! ### First Representation Theorem -/

/-- Domain of the operator associated to a closed densely defined semibounded form `q`:
vectors `x ∈ q.domain` for which `y ↦ q(y, x)` is represented by some `w ∈ H`. -/
def associatedDomain (q : SemiboundedForm H) : Submodule ℂ H where
  carrier := {x : H | ∃ hx : x ∈ q.domain, ∃ w : H, ∀ y : q.domain,
    q.toSesq y ⟨x, hx⟩ = ⟪(y : H), w⟫_ℂ}
  zero_mem' := ⟨q.domain.zero_mem, 0, fun y => by
    change q.toSesq y 0 = ⟪(y : H), 0⟫_ℂ
    simp⟩
  add_mem' := by
    rintro x₁ x₂ ⟨hx₁, w₁, hw₁⟩ ⟨hx₂, w₂, hw₂⟩
    refine ⟨q.domain.add_mem hx₁ hx₂, w₁ + w₂, fun y => ?_⟩
    have hmk : (⟨x₁ + x₂, q.domain.add_mem hx₁ hx₂⟩ : q.domain) = ⟨x₁, hx₁⟩ + ⟨x₂, hx₂⟩ := rfl
    rw [hmk, map_add, inner_add_right, hw₁ y, hw₂ y]
  smul_mem' := by
    rintro c x ⟨hx, w, hw⟩
    refine ⟨q.domain.smul_mem c hx, c • w, fun y => ?_⟩
    have hmk : (⟨c • x, q.domain.smul_mem c hx⟩ : q.domain) = c • ⟨x, hx⟩ := rfl
    rw [hmk, map_smul, smul_eq_mul, inner_smul_right, hw y]

omit [CompleteSpace H] in
theorem associatedDomain_le (q : SemiboundedForm H) : q.associatedDomain ≤ q.domain :=
  fun _ hx => hx.1

omit [CompleteSpace H] in
/-- Uniqueness of the representing vector `w` when `q.domain` is dense. -/
theorem associated_val_unique {q : SemiboundedForm H} (hD : Dense (q.domain : Set H))
    {x : q.domain} {w₁ w₂ : H}
    (h1 : ∀ y : q.domain, q.toSesq y x = ⟪(y : H), w₁⟫_ℂ)
    (h2 : ∀ y : q.domain, q.toSesq y x = ⟪(y : H), w₂⟫_ℂ) : w₁ = w₂ :=
  hD.eq_of_inner_right ℂ fun y hy => (h1 ⟨y, hy⟩).symm.trans (h2 ⟨y, hy⟩)

/-- The linear operator `T : H →ₗ.[ℂ] H` associated to a densely defined semibounded form `q`. -/
def associatedPMap (q : SemiboundedForm H) (hD : Dense (q.domain : Set H)) : H →ₗ.[ℂ] H where
  domain := q.associatedDomain
  toFun :=
    { toFun := fun x => x.2.2.choose
      map_add' := fun x₁ x₂ => by
        apply associated_val_unique hD (x := ⟨(x₁ : H) + (x₂ : H), q.domain.add_mem x₁.2.1 x₂.2.1⟩)
        · exact (x₁ + x₂).2.2.choose_spec
        · intro y
          have hmk : (⟨(x₁ : H) + (x₂ : H), q.domain.add_mem x₁.2.1 x₂.2.1⟩ : q.domain) =
              ⟨x₁.1, x₁.2.1⟩ + ⟨x₂.1, x₂.2.1⟩ := rfl
          rw [hmk, map_add, inner_add_right, x₁.2.2.choose_spec y, x₂.2.2.choose_spec y]
      map_smul' := fun c x => by
        apply associated_val_unique hD (x := ⟨c • (x : H), q.domain.smul_mem c x.2.1⟩)
        · exact (c • x).2.2.choose_spec
        · intro y
          have hmk : (⟨c • (x : H), q.domain.smul_mem c x.2.1⟩ : q.domain) =
              c • ⟨x.1, x.2.1⟩ := rfl
          rw [hmk, map_smul, smul_eq_mul, RingHom.id_apply, inner_smul_right, x.2.2.choose_spec y] }

omit [CompleteSpace H] in
theorem associatedPMap_inner (q : SemiboundedForm H) (hD : Dense (q.domain : Set H))
    (x : (q.associatedPMap hD).domain) (y : q.domain) :
    ⟪(y : H), q.associatedPMap hD x⟫_ℂ = q.toSesq y ⟨x.1, x.2.1⟩ :=
  (x.2.2.choose_spec y).symm

omit [CompleteSpace H] in
theorem associatedPMap_eq_of_inner {q : SemiboundedForm H} (hD : Dense (q.domain : Set H))
    (x : (q.associatedPMap hD).domain) {w : H}
    (hw : ∀ y : q.domain, q.toSesq y ⟨x.1, x.2.1⟩ = ⟪(y : H), w⟫_ℂ) :
    q.associatedPMap hD x = w :=
  associated_val_unique hD x.2.2.choose_spec hw

omit [CompleteSpace H] in
theorem associatedPMap_isSymmetric (q : SemiboundedForm H) (hD : Dense (q.domain : Set H)) :
    (q.associatedPMap hD).IsSymmetric := fun x y => by
  have h1 : ⟪(y : H), q.associatedPMap hD x⟫_ℂ = q.toSesq ⟨y.1, y.2.1⟩ ⟨x.1, x.2.1⟩ :=
    associatedPMap_inner q hD x ⟨y.1, y.2.1⟩
  have h2 : ⟪(x : H), q.associatedPMap hD y⟫_ℂ = q.toSesq ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩ :=
    associatedPMap_inner q hD y ⟨x.1, x.2.1⟩
  rw [← inner_conj_symm, h1, q.isHermitian, h2]

omit [CompleteSpace H] in
theorem associatedPMap_isSemiboundedBelow {q : SemiboundedForm H} (hD : Dense (q.domain : Set H))
    {m : ℝ} (hm : ∀ x : q.domain, m * ‖(x : H)‖ ^ 2 ≤ q.eval x) :
    (q.associatedPMap hD).IsSemiboundedBelow m :=
  ⟨associatedPMap_isSymmetric q hD, fun x => by
    have h1 : ⟪(x : H), q.associatedPMap hD x⟫_ℂ = q.toSesq ⟨x.1, x.2.1⟩ ⟨x.1, x.2.1⟩ :=
      associatedPMap_inner q hD x ⟨x.1, x.2.1⟩
    rw [h1]
    exact hm ⟨x.1, x.2.1⟩⟩

omit [CompleteSpace H] in
theorem associatedPMap_bddBelow (q : SemiboundedForm H) (hD : Dense (q.domain : Set H)) :
    (q.associatedPMap hD).BddBelow := by
  obtain ⟨m, hm⟩ := q.bddBelow
  exact ⟨m, associatedPMap_isSemiboundedBelow hD hm⟩

/-- **First Representation Theorem (self-adjointness)**: if `q` is closed and densely defined,
then `q.associatedPMap hD` is self-adjoint (via Riesz representation `InnerProductSpace.toDual` on
`FormSpace q γ hγ` and the real-shift self-adjointness criterion). -/
theorem associatedPMap_isSelfAdjoint {q : SemiboundedForm H} (hq : q.IsClosed)
    (hD : Dense (q.domain : Set H)) :
    IsSelfAdjoint (q.associatedPMap hD) := by
  obtain ⟨γ, hγ⟩ := q.exists_coerciveShift
  have : CompleteSpace (FormSpace q γ hγ) := hq.completeSpace hγ
  refine isSelfAdjoint_of_range_subReal_eq_top (associatedPMap_isSymmetric q hD) (-γ) ?_
  rw [Submodule.eq_top_iff']
  intro f
  let ℓ : StrongDual ℂ (FormSpace q γ hγ) :=
    (innerSL ℂ f).comp (FormSpace.toHilbert q γ hγ)
  let u : FormSpace q γ hγ := (InnerProductSpace.toDual ℂ (FormSpace q γ hγ)).symm ℓ
  have hu_riesz : ∀ y : FormSpace q γ hγ, ⟪u, y⟫_ℂ = ⟪f, (y.val : H)⟫_ℂ := fun _ =>
    InnerProductSpace.toDual_symm_apply
  have hu_mem : (u.val : H) ∈ q.associatedDomain := by
    refine ⟨u.val.2, f - (γ : ℂ) • (u.val : H), fun y => ?_⟩
    have hconj := congrArg (starRingEnd ℂ) (hu_riesz ⟨y⟩)
    rw [inner_conj_symm, inner_conj_symm, FormSpace.inner_def] at hconj
    rw [inner_sub_right, inner_smul_right]
    exact eq_sub_of_add_eq hconj
  refine ⟨⟨u.val.1, hu_mem⟩, ?_⟩
  have hTu : q.associatedPMap hD ⟨u.val.1, hu_mem⟩ = f - (γ : ℂ) • (u.val : H) :=
    associatedPMap_eq_of_inner hD ⟨u.val.1, hu_mem⟩ fun y => by
      have hconj := congrArg (starRingEnd ℂ) (hu_riesz ⟨y⟩)
      rw [inner_conj_symm, inner_conj_symm, FormSpace.inner_def] at hconj
      rw [inner_sub_right, inner_smul_right]
      exact eq_sub_of_add_eq hconj
  change q.associatedPMap hD ⟨u.val.1, hu_mem⟩ - ((-γ : ℝ) : ℂ) • (u.val : H) = f
  rw [hTu, Complex.ofReal_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- The bundled `SelfAdjointOperator` associated to a closed densely defined semibounded form. -/
def toSelfAdjointOperator (q : SemiboundedForm H) (hq : q.IsClosed)
    (hD : Dense (q.domain : Set H)) : SelfAdjointOperator H where
  toPMap := q.associatedPMap hD
  isSelfAdjoint := associatedPMap_isSelfAdjoint hq hD

omit [CompleteSpace H] in
/-- The operator domain `q.associatedDomain` is a form core of `q`. -/
theorem hasFormCore_associatedDomain {q : SemiboundedForm H} (hq : q.IsClosed)
    (_hD : Dense (q.domain : Set H)) :
    q.HasFormCore q.associatedDomain := by
  obtain ⟨γ, hγ⟩ := q.exists_coerciveShift
  have : CompleteSpace (FormSpace q γ hγ) := hq.completeSpace hγ
  rw [hasFormCore_iff_of_shift hγ]
  refine ⟨q.associatedDomain_le, ?_⟩
  let S : Submodule ℂ (FormSpace q γ hγ) :=
    { carrier := {x : FormSpace q γ hγ | (x.val : H) ∈ q.associatedDomain}
      zero_mem' := q.associatedDomain.zero_mem
      add_mem' := fun hx hy => q.associatedDomain.add_mem hx hy
      smul_mem' := fun c _ hx => q.associatedDomain.smul_mem c hx }
  change Dense (S : Set (FormSpace q γ hγ))
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe]
  suffices htop : S.topologicalClosure = ⊤ by rw [htop]; rfl
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro z hz
  have hzH : (z.val : H) = 0 := by
    apply ext_inner_left ℂ
    intro f
    let ℓ : StrongDual ℂ (FormSpace q γ hγ) :=
      (innerSL ℂ f).comp (FormSpace.toHilbert q γ hγ)
    let u : FormSpace q γ hγ := (InnerProductSpace.toDual ℂ (FormSpace q γ hγ)).symm ℓ
    have hu_riesz : ∀ y : FormSpace q γ hγ, ⟪u, y⟫_ℂ = ⟪f, (y.val : H)⟫_ℂ := fun _ =>
      InnerProductSpace.toDual_symm_apply
    have hu_mem : u ∈ S := by
      refine ⟨u.val.2, f - (γ : ℂ) • (u.val : H), fun y => ?_⟩
      have hconj := congrArg (starRingEnd ℂ) (hu_riesz ⟨y⟩)
      rw [inner_conj_symm, inner_conj_symm, FormSpace.inner_def] at hconj
      rw [inner_sub_right, inner_smul_right]
      exact eq_sub_of_add_eq hconj
    have h0 : ⟪u, z⟫_ℂ = 0 := by
      rw [← inner_conj_symm, (Submodule.mem_orthogonal' S z).mp hz u hu_mem, map_zero]
    rw [hu_riesz z] at h0
    rw [h0, inner_zero_right]
  exact FormSpace.ext (Subtype.ext hzH)

/-- **First Representation Theorem (uniqueness via sesquilinear pairing)**: if `S` is self-adjoint
with `S.domain ≤ q.domain` and `q(y, x) = ⟪y, S x⟫` for all `x ∈ S.domain` and `y ∈ q.domain`,
then `S = q.toSelfAdjointOperator hq hD`. -/
theorem eq_toSelfAdjointOperator_of_inner_eq {q : SemiboundedForm H} (hq : q.IsClosed)
    (hD : Dense (q.domain : Set H)) {S : SelfAdjointOperator H}
    (hdom : S.toPMap.domain ≤ q.domain)
    (hinner : ∀ (x : S.toPMap.domain) (y : q.domain),
      q.toSesq y ⟨x.1, hdom x.2⟩ = ⟪(y : H), S.toPMap x⟫_ℂ) :
    S = q.toSelfAdjointOperator hq hD := by
  ext1
  refine isSelfAdjoint_eq_of_isSelfAdjoint_of_le S.isSelfAdjoint
    (q.toSelfAdjointOperator hq hD).isSelfAdjoint ?_
  refine ⟨fun x hx => ⟨hdom hx, S.toPMap ⟨x, hx⟩, fun y => hinner ⟨x, hx⟩ y⟩, fun x y hxy => ?_⟩
  have hy_eq : (⟨y.1, y.2.1⟩ : q.domain) = ⟨x.1, hdom x.2⟩ := Subtype.ext hxy.symm
  symm
  refine associatedPMap_eq_of_inner hD y fun z => ?_
  rw [hy_eq]
  exact hinner x z

/-- **First Representation Theorem (uniqueness via form core)**: if `S` is self-adjoint,
`S.domain` is a form core of `q`, and `q[x] = Re ⟪x, S x⟫` on `S.domain`, then
`S = q.toSelfAdjointOperator hq hD`. -/
theorem eq_toSelfAdjointOperator_of_hasFormCore {q : SemiboundedForm H} (hq : q.IsClosed)
    (hD : Dense (q.domain : Set H)) {S : SelfAdjointOperator H}
    (hcore : q.HasFormCore S.toPMap.domain)
    (heval : ∀ x : S.toPMap.domain,
      q.eval ⟨x.1, hcore.le_domain x.2⟩ = (⟪(x : H), S.toPMap x⟫_ℂ).re) :
    S = q.toSelfAdjointOperator hq hD := by
  have hSsym : S.toPMap.IsSymmetric := S.isSymmetric
  have hB : S.toPMap.BddBelow := by
    obtain ⟨m, hm⟩ := q.bddBelow
    exact ⟨m, hSsym, fun x => by rw [← heval x]; exact hm ⟨x.1, hcore.le_domain x.2⟩⟩
  let qS := ofSymmetricOperator S.toPMap hB
  have hsesq_S : ∀ x y : S.toPMap.domain,
      q.toSesq ⟨y.1, hcore.le_domain y.2⟩ ⟨x.1, hcore.le_domain x.2⟩ = ⟪(y : H), S.toPMap x⟫_ℂ := by
    intro x y
    let x' : qS.domain := ⟨x.1, x.2⟩
    let y' : qS.domain := ⟨y.1, y.2⟩
    have h4 : (4 : ℂ) * q.toSesq ⟨y.1, hcore.le_domain y.2⟩ ⟨x.1, hcore.le_domain x.2⟩ =
        (4 : ℂ) * qS.toSesq y' x' := by
      rw [q.polarization, qS.polarization]
      congr 1
      · congr 1
        · exact congrArg ((↑) : ℝ → ℂ) (heval (y + x))
        · exact congrArg ((↑) : ℝ → ℂ) (heval (y - x))
      · congr 1
        congr 1
        · exact congrArg ((↑) : ℝ → ℂ) (heval (y + Complex.I • x))
        · exact congrArg ((↑) : ℝ → ℂ) (heval (y - Complex.I • x))
    exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h4
  refine eq_toSelfAdjointOperator_of_inner_eq hq hD hcore.le_domain fun x y => ?_
  obtain ⟨γ, hγ⟩ := q.exists_coerciveShift
  have hcl : (⟨y⟩ : FormSpace q γ hγ) ∈
      _root_.closure {z : FormSpace q γ hγ | (z.val : H) ∈ S.toPMap.domain} :=
    hcore.2 γ hγ ⟨y⟩
  rw [mem_closure_iff_seq_limit] at hcl
  obtain ⟨u, huS, hulim⟩ := hcl
  -- Both `z ↦ ⟪z, x⟫_q` and `z ↦ ⟪z, S x + γ x⟫_H` are continuous on `FormSpace q γ hγ`.
  have hlhs : Tendsto (fun n => ⟪u n, (⟨⟨x.1, hcore.le_domain x.2⟩⟩ : FormSpace q γ hγ)⟫_ℂ)
      atTop (𝓝 ⟪(⟨y⟩ : FormSpace q γ hγ), ⟨⟨x.1, hcore.le_domain x.2⟩⟩⟫_ℂ) :=
    (continuous_id.inner continuous_const).tendsto (⟨y⟩ : FormSpace q γ hγ) |>.comp hulim
  have hrhs : Tendsto (fun n => ⟪((u n).val : H), S.toPMap x + (γ : ℂ) • (x : H)⟫_ℂ)
      atTop (𝓝 ⟪(y : H), S.toPMap x + (γ : ℂ) • (x : H)⟫_ℂ) :=
    ((continuous_id.inner continuous_const).comp (FormSpace.toHilbert q γ hγ).continuous).tendsto
      (⟨y⟩ : FormSpace q γ hγ) |>.comp hulim
  have heq_n : ∀ n, ⟪u n, (⟨⟨x.1, hcore.le_domain x.2⟩⟩ : FormSpace q γ hγ)⟫_ℂ =
      ⟪((u n).val : H), S.toPMap x + (γ : ℂ) • (x : H)⟫_ℂ := fun n => by
    rw [FormSpace.inner_def, inner_add_right, inner_smul_right]
    congr 1
    exact hsesq_S x ⟨(u n).val.1, huS n⟩
  simp_rw [heq_n] at hlhs
  have hlim_eq := tendsto_nhds_unique hlhs hrhs
  rw [FormSpace.inner_def, inner_add_right, inner_smul_right] at hlim_eq
  exact add_right_cancel hlim_eq

end SemiboundedForm

/-! ### Friedrichs Extension, Spectral Bottom Coincidence, and Canonical Form -/

/-- **Friedrichs extension**: self-adjoint operator associated to the closure of a closable,
densely defined semibounded form `q`. -/
def friedrichs (q : SemiboundedForm H) (hc : q.IsClosable)
    (hD : Dense (q.domain : Set H)) : SelfAdjointOperator H :=
  q.closure.toSelfAdjointOperator (SemiboundedForm.closure_isClosed hc)
    (hD.mono (SemiboundedForm.le_closure_domain hc))

theorem friedrichs_bddBelow (q : SemiboundedForm H) (hc : q.IsClosable)
    (hD : Dense (q.domain : Set H)) : (friedrichs q hc hD).toPMap.BddBelow :=
  SemiboundedForm.associatedPMap_bddBelow q.closure (hD.mono (SemiboundedForm.le_closure_domain hc))

theorem friedrichs_isSemiboundedBelow {q : SemiboundedForm H} (hc : q.IsClosable)
    (hD : Dense (q.domain : Set H)) {m : ℝ}
    (hm : ∀ x : q.closure.domain, m * ‖(x : H)‖ ^ 2 ≤ q.closure.eval x) :
    (friedrichs q hc hD).toPMap.IsSemiboundedBelow m :=
  SemiboundedForm.associatedPMap_isSemiboundedBelow
    (hD.mono (SemiboundedForm.le_closure_domain hc)) hm

/-- **Spectral Bottom Form-Infimum Theorem**: for any closable, densely defined semibounded form `q`
on a nontrivial Hilbert space `H`, the bottom of the spectrum of its Friedrichs extension equals
the form infimum of `q.closure` and of `q`:
`infSpectrum (friedrichs q hc hD).toPMap = q.closure.formInf ∧ q.closure.formInf = q.formInf`. -/
theorem infSpectrum_friedrichs_eq_formInf [Nontrivial H] (q : SemiboundedForm H)
    (hc : q.IsClosable) (hD : Dense (q.domain : Set H)) :
    infSpectrum (friedrichs q hc hD).toPMap = q.closure.formInf ∧
    q.closure.formInf = q.formInf := by
  have hDcl : Dense (q.closure.domain : Set H) := hD.mono (SemiboundedForm.le_closure_domain hc)
  have hcl : q.closure.IsClosed := SemiboundedForm.closure_isClosed hc
  have h1 : infSpectrum (friedrichs q hc hD).toPMap = rayleighInf (friedrichs q hc hD).toPMap :=
    infSpectrum_eq_rayleighInf (friedrichs q hc hD).isSelfAdjoint (friedrichs_bddBelow q hc hD)
  have h2 : q.closure.formInf = (q.closure.domRestrict q.closure.associatedDomain).formInf :=
    SemiboundedForm.formInf_eq_of_hasFormCore
      (SemiboundedForm.hasFormCore_associatedDomain hcl hDcl)
      (friedrichs q hc hD).dense_domain
  have h3 : rayleighInf (friedrichs q hc hD).toPMap =
      (q.closure.domRestrict q.closure.associatedDomain).formInf := by
    unfold rayleighInf SemiboundedForm.formInf
    congr 1
    ext r
    constructor
    · rintro ⟨x, hx1, rfl⟩
      refine ⟨⟨x.1, x.2, q.closure.associatedDomain_le x.2⟩, hx1, ?_⟩
      rw [SemiboundedForm.domRestrict_eval]
      have hinner : ⟪(x : H), q.closure.associatedPMap hDcl x⟫_ℂ =
          q.closure.toSesq ⟨x.1, q.closure.associatedDomain_le x.2⟩
            ⟨x.1, q.closure.associatedDomain_le x.2⟩ :=
        SemiboundedForm.associatedPMap_inner q.closure hDcl x ⟨x.1, q.closure.associatedDomain_le x.2⟩
      change (⟪(x : H), q.closure.associatedPMap hDcl x⟫_ℂ).re =
        q.closure.eval ⟨x.1, q.closure.associatedDomain_le x.2⟩
      rw [hinner]
      rfl
    · rintro ⟨x, hx1, rfl⟩
      refine ⟨⟨x.1, x.2.1⟩, hx1, ?_⟩
      rw [SemiboundedForm.domRestrict_eval]
      have hinner : ⟪(x : H), q.closure.associatedPMap hDcl ⟨x.1, x.2.1⟩⟫_ℂ =
          q.closure.toSesq ⟨x.1, x.2.2⟩ ⟨x.1, x.2.2⟩ :=
        SemiboundedForm.associatedPMap_inner q.closure hDcl ⟨x.1, x.2.1⟩ ⟨x.1, x.2.2⟩
      change q.closure.eval ⟨x.1, x.2.2⟩ =
        (⟪(x : H), q.closure.associatedPMap hDcl ⟨x.1, x.2.1⟩⟫_ℂ).re
      rw [hinner]
      rfl
  exact ⟨h1.trans (h3.trans h2.symm), SemiboundedForm.closure_formInf_eq hc hD⟩

/-- The canonical closed semibounded quadratic form associated to a semibounded self-adjoint
operator `T`. -/
def SelfAdjointOperator.form (T : SelfAdjointOperator H) (hB : T.toPMap.BddBelow) :
    SemiboundedForm H :=
  (SemiboundedForm.ofSymmetricOperator T.toPMap hB).closure

theorem SelfAdjointOperator.form_isClosed (T : SelfAdjointOperator H) (hB : T.toPMap.BddBelow) :
    (T.form hB).IsClosed :=
  SemiboundedForm.closure_isClosed (SemiboundedForm.ofSymmetricOperator_isClosable T.toPMap hB)

theorem SelfAdjointOperator.form_hasFormCore_domain (T : SelfAdjointOperator H)
    (hB : T.toPMap.BddBelow) :
    (T.form hB).HasFormCore T.toPMap.domain :=
  SemiboundedForm.closure_hasFormCore (SemiboundedForm.ofSymmetricOperator_isClosable T.toPMap hB)

theorem SelfAdjointOperator.form_eval_domain (T : SelfAdjointOperator H)
    (hB : T.toPMap.BddBelow) (x : T.toPMap.domain) :
    (T.form hB).eval ⟨x.1, (T.form_hasFormCore_domain hB).le_domain x.2⟩ =
      (⟪(x : H), T.toPMap x⟫_ℂ).re :=
  SemiboundedForm.closure_eval_eq (SemiboundedForm.ofSymmetricOperator_isClosable T.toPMap hB) x

theorem SelfAdjointOperator.form_dense_domain (T : SelfAdjointOperator H)
    (hB : T.toPMap.BddBelow) :
    Dense ((T.form hB).domain : Set H) :=
  T.dense_domain.mono (T.form_hasFormCore_domain hB).le_domain

theorem SelfAdjointOperator.form_toSelfAdjointOperator (T : SelfAdjointOperator H)
    (hB : T.toPMap.BddBelow) :
    (T.form hB).toSelfAdjointOperator (T.form_isClosed hB) (T.form_dense_domain hB) = T :=
  (SemiboundedForm.eq_toSelfAdjointOperator_of_hasFormCore (T.form_isClosed hB)
    (T.form_dense_domain hB) (T.form_hasFormCore_domain hB) (T.form_eval_domain hB)).symm

theorem SelfAdjointOperator.form_friedrichs_eq (q : SemiboundedForm H) (hc : q.IsClosable)
    (hD : Dense (q.domain : Set H)) :
    (friedrichs q hc hD).form (friedrichs_bddBelow q hc hD) = q.closure := by
  have hDcl : Dense (q.closure.domain : Set H) := hD.mono (SemiboundedForm.le_closure_domain hc)
  have hcl : q.closure.IsClosed := SemiboundedForm.closure_isClosed hc
  refine SemiboundedForm.eq_of_hasFormCore_eq
    ((friedrichs q hc hD).form_isClosed _) hcl
    ((friedrichs q hc hD).form_hasFormCore_domain _)
    (SemiboundedForm.hasFormCore_associatedDomain hcl hDcl) fun x => ?_
  have h1 : ⟪(x : H), q.closure.associatedPMap hDcl ⟨x.1, x.2⟩⟫_ℂ =
      q.closure.toSesq ⟨x.1, x.2.1⟩ ⟨x.1, x.2.1⟩ :=
    SemiboundedForm.associatedPMap_inner q.closure hDcl ⟨x.1, x.2⟩ ⟨x.1, x.2.1⟩
  rw [(friedrichs q hc hD).form_eval_domain]
  change (⟪(x : H), q.closure.associatedPMap hDcl ⟨x.1, x.2⟩⟫_ℂ).re = q.closure.eval ⟨x.1, x.2.1⟩
  rw [h1]
  rfl

private theorem toSelfAdjointOperator_congr {q₁ q₂ : SemiboundedForm H}
    (hq₁ : q₁.IsClosed) (hq₂ : q₂.IsClosed)
    (hD₁ : Dense (q₁.domain : Set H)) (hD₂ : Dense (q₂.domain : Set H))
    (heq : q₁ = q₂) :
    q₁.toSelfAdjointOperator hq₁ hD₁ = q₂.toSelfAdjointOperator hq₂ hD₂ := by
  subst heq
  rfl

/-- **Realization Coincidence Theorem**: if `S` is a semibounded self-adjoint operator whose
canonical form has `q₀.domain` as a form core and agrees with `q₀` there, then `S` equals the
Friedrichs extension of `q₀`. -/
theorem friedrichs_eq_of_formCore {S : SelfAdjointOperator H} (hB : S.toPMap.BddBelow)
    {q₀ : SemiboundedForm H} (hc : q₀.IsClosable) (hD : Dense (q₀.domain : Set H))
    (hcore : (S.form hB).HasFormCore q₀.domain)
    (heq : ∀ x : q₀.domain, (S.form hB).eval ⟨x.1, hcore.le_domain x.2⟩ = q₀.eval x) :
    S = friedrichs q₀ hc hD := by
  have hform_eq : S.form hB = q₀.closure :=
    SemiboundedForm.eq_of_hasFormCore_eq (S.form_isClosed hB) (SemiboundedForm.closure_isClosed hc)
      hcore (SemiboundedForm.closure_hasFormCore hc) fun x =>
        (heq x).trans (SemiboundedForm.closure_eval_eq hc x).symm
  rw [← S.form_toSelfAdjointOperator hB]
  exact toSelfAdjointOperator_congr _ _ _ _ hform_eq

/-- For any semibounded self-adjoint operator `T` on a nontrivial Hilbert space,
`infSpectrum T.toPMap = (T.form hB).formInf`. -/
theorem SelfAdjointOperator.infSpectrum_eq_formInf [Nontrivial H] (T : SelfAdjointOperator H)
    (hB : T.toPMap.BddBelow) :
    infSpectrum T.toPMap = (T.form hB).formInf := by
  have h1 := (infSpectrum_friedrichs_eq_formInf (T.form hB) (T.form_isClosed hB).isClosable
    (T.form_dense_domain hB)).2
  have h2 := (infSpectrum_friedrichs_eq_formInf (T.form hB) (T.form_isClosed hB).isClosable
    (T.form_dense_domain hB)).1
  have hcl : (T.form hB).closure = T.form hB :=
    SemiboundedForm.closure_eq_self (T.form_isClosed hB)
  have hfr : friedrichs (T.form hB) (T.form_isClosed hB).isClosable (T.form_dense_domain hB) = T :=
    (toSelfAdjointOperator_congr _ _ _ _ hcl).trans (T.form_toSelfAdjointOperator hB)
  calc infSpectrum T.toPMap
      = infSpectrum (friedrichs (T.form hB) (T.form_isClosed hB).isClosable
          (T.form_dense_domain hB)).toPMap := by rw [hfr]
    _ = (T.form hB).closure.formInf := h2
    _ = (T.form hB).formInf := h1

/-! ### KLMN Theorem and Form Sums -/

/-- **KLMN Theorem**: if `q` is a closed semibounded form (`q ≥ m`) and `v` is a Hermitian
sesquilinear form on `q.domain` satisfying `|Re v(x, x)| ≤ a (q[x] - m ‖x‖²) + b ‖x‖²` with
`0 ≤ a < 1` and `0 ≤ b`, then `q + v` is a closed semibounded form on `q.domain` with equivalent
form norm and the same form cores as `q`. -/
def SemiboundedForm.addFormBounded (q : SemiboundedForm H) {m a b : ℝ}
    (hm : ∀ x : q.domain, m * ‖(x : H)‖ ^ 2 ≤ q.eval x)
    (v : q.domain →ₗ⋆[ℂ] q.domain →ₗ[ℂ] ℂ)
    (hv_herm : ∀ x y : q.domain, starRingEnd ℂ (v x y) = v y x)
    (_ha0 : 0 ≤ a) (ha1 : a < 1) (_hb0 : 0 ≤ b)
    (hbd : ∀ x : q.domain, |(v x x).re| ≤ a * (q.eval x - m * ‖(x : H)‖ ^ 2) + b * ‖(x : H)‖ ^ 2) :
    SemiboundedForm H where
  domain := q.domain
  toSesq := q.toSesq + v
  isHermitian := fun x y => by
    simp only [LinearMap.add_apply, map_add, q.isHermitian, hv_herm]
  bddBelow := by
    refine ⟨m - b, fun x => ?_⟩
    change (m - b) * ‖(x : H)‖ ^ 2 ≤ (q.toSesq x x + v x x).re
    rw [Complex.add_re]
    have h1 := hbd x
    have hneg : -(a * (q.eval x - m * ‖(x : H)‖ ^ 2) + b * ‖(x : H)‖ ^ 2) ≤ (v x x).re :=
      neg_le_of_abs_le h1
    have hq_nn : 0 ≤ q.eval x - m * ‖(x : H)‖ ^ 2 := sub_nonneg.mpr (hm x)
    have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha1.le
    change (m - b) * ‖(x : H)‖ ^ 2 ≤ q.eval x + (v x x).re
    nlinarith

omit [CompleteSpace H] in
theorem SemiboundedForm.addFormBounded_isClosed (q : SemiboundedForm H) (hq : q.IsClosed)
    {m a b : ℝ} (hm : ∀ x : q.domain, m * ‖(x : H)‖ ^ 2 ≤ q.eval x)
    (v : q.domain →ₗ⋆[ℂ] q.domain →ₗ[ℂ] ℂ)
    (hv_herm : ∀ x y : q.domain, starRingEnd ℂ (v x y) = v y x)
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b)
    (hbd : ∀ x : q.domain, |(v x x).re| ≤ a * (q.eval x - m * ‖(x : H)‖ ^ 2) + b * ‖(x : H)‖ ^ 2) :
    (q.addFormBounded hm v hv_herm ha0 ha1 hb0 hbd).IsClosed := by
  set qv := q.addFormBounded hm v hv_herm ha0 ha1 hb0 hbd
  let γ₁ : ℝ := 1 - m
  have hγ₁ : q.IsCoerciveShift γ₁ := fun x => by
    have := hm x; dsimp [γ₁]; nlinarith
  let γ₂ : ℝ := 1 - m + b
  have hγ₂ : qv.IsCoerciveShift γ₂ := fun x => by
    change ‖(x : H)‖ ^ 2 ≤ q.eval x + (v x x).re + γ₂ * ‖(x : H)‖ ^ 2
    have hneg : -(a * (q.eval x - m * ‖(x : H)‖ ^ 2) + b * ‖(x : H)‖ ^ 2) ≤ (v x x).re :=
      neg_le_of_abs_le (hbd x)
    have hq_nn : 0 ≤ q.eval x - m * ‖(x : H)‖ ^ 2 := sub_nonneg.mpr (hm x)
    dsimp [γ₂]
    nlinarith
  have : CompleteSpace (FormSpace q γ₁ hγ₁) := hq.completeSpace hγ₁
  -- Build a `ContinuousLinearEquiv` between `FormSpace q γ₁ hγ₁` and `FormSpace qv γ₂ hγ₂`.
  have hupper : ∀ x : q.domain,
      qv.eval x + γ₂ * ‖(x : H)‖ ^ 2 ≤ (1 + a + 2 * b) * (q.eval x + γ₁ * ‖(x : H)‖ ^ 2) := fun x => by
    change q.eval x + (v x x).re + γ₂ * ‖(x : H)‖ ^ 2 ≤ _
    have hpos : (v x x).re ≤ a * (q.eval x - m * ‖(x : H)‖ ^ 2) + b * ‖(x : H)‖ ^ 2 :=
      le_of_abs_le (hbd x)
    have hq_nn : 0 ≤ q.eval x - m * ‖(x : H)‖ ^ 2 := sub_nonneg.mpr (hm x)
    dsimp [γ₁, γ₂]
    nlinarith [sq_nonneg ‖(x : H)‖]
  have hlower : ∀ x : q.domain,
      (1 - a) * (q.eval x + γ₁ * ‖(x : H)‖ ^ 2) ≤ qv.eval x + γ₂ * ‖(x : H)‖ ^ 2 := fun x => by
    change _ ≤ q.eval x + (v x x).re + γ₂ * ‖(x : H)‖ ^ 2
    have hneg : -(a * (q.eval x - m * ‖(x : H)‖ ^ 2) + b * ‖(x : H)‖ ^ 2) ≤ (v x x).re :=
      neg_le_of_abs_le (hbd x)
    dsimp [γ₁, γ₂]
    nlinarith [sq_nonneg ‖(x : H)‖]
  have hC1 : 0 ≤ 1 + a + 2 * b := by linarith
  have hC2 : 0 < 1 - a := sub_pos.mpr ha1
  let fwd : FormSpace q γ₁ hγ₁ →L[ℂ] FormSpace qv γ₂ hγ₂ :=
    LinearMap.mkContinuous
      { toFun := fun x => ⟨x.val⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (Real.sqrt (1 + a + 2 * b))
      (fun x => by
        change ‖(⟨x.val⟩ : FormSpace qv γ₂ hγ₂)‖ ≤ Real.sqrt (1 + a + 2 * b) * ‖x‖
        have hsq : ‖(⟨x.val⟩ : FormSpace qv γ₂ hγ₂)‖ ^ 2 ≤
            (Real.sqrt (1 + a + 2 * b) * ‖x‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hC1, FormSpace.norm_sq_eq, FormSpace.norm_sq_eq]
          exact hupper x.val
        nlinarith [norm_nonneg (⟨x.val⟩ : FormSpace qv γ₂ hγ₂),
          mul_nonneg (Real.sqrt_nonneg (1 + a + 2 * b)) (norm_nonneg x)])
  let bwd : FormSpace qv γ₂ hγ₂ →L[ℂ] FormSpace q γ₁ hγ₁ :=
    LinearMap.mkContinuous
      { toFun := fun x => ⟨x.val⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (Real.sqrt (1 - a)⁻¹)
      (fun x => by
        change ‖(⟨x.val⟩ : FormSpace q γ₁ hγ₁)‖ ≤ Real.sqrt (1 - a)⁻¹ * ‖x‖
        have hsq : ‖(⟨x.val⟩ : FormSpace q γ₁ hγ₁)‖ ^ 2 ≤
            (Real.sqrt (1 - a)⁻¹ * ‖x‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hC2.le), FormSpace.norm_sq_eq,
            FormSpace.norm_sq_eq, inv_mul_eq_div, le_div_iff₀' hC2]
          exact hlower x.val
        nlinarith [norm_nonneg (⟨x.val⟩ : FormSpace q γ₁ hγ₁),
          mul_nonneg (Real.sqrt_nonneg (1 - a)⁻¹) (norm_nonneg x)])
  let equiv : FormSpace q γ₁ hγ₁ ≃L[ℂ] FormSpace qv γ₂ hγ₂ :=
    ContinuousLinearEquiv.equivOfInverse fwd bwd (fun _ => rfl) (fun _ => rfl)
  refine ⟨γ₂, hγ₂, Metric.complete_of_cauchySeq_tendsto fun u hu => ?_⟩
  have hc' : CauchySeq (fun n => equiv.symm (u n)) :=
    equiv.symm.toContinuousLinearMap.uniformContinuous.comp_cauchySeq hu
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc'
  refine ⟨equiv z, ?_⟩
  simpa [Function.comp_def, equiv.apply_symm_apply] using equiv.continuous.tendsto z |>.comp hz

/-- **KLMN Form Sum**: self-adjoint operator `T ∔ v` for a relatively form-bounded Hermitian
perturbation `v` with relative bound `a < 1`. -/
def formSum (T : SelfAdjointOperator H) (hB : T.toPMap.BddBelow)
    {m a b : ℝ} (hm : ∀ x : (T.form hB).domain, m * ‖(x : H)‖ ^ 2 ≤ (T.form hB).eval x)
    (v : (T.form hB).domain →ₗ⋆[ℂ] (T.form hB).domain →ₗ[ℂ] ℂ)
    (hv_herm : ∀ x y : (T.form hB).domain, starRingEnd ℂ (v x y) = v y x)
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b)
    (hbd : ∀ x : (T.form hB).domain,
      |(v x x).re| ≤ a * ((T.form hB).eval x - m * ‖(x : H)‖ ^ 2) + b * ‖(x : H)‖ ^ 2) :
    SelfAdjointOperator H :=
  ((T.form hB).addFormBounded hm v hv_herm ha0 ha1 hb0 hbd).toSelfAdjointOperator
    ((T.form hB).addFormBounded_isClosed (T.form_isClosed hB) hm v hv_herm ha0 ha1 hb0 hbd)
    (T.form_dense_domain hB)

end PauliFierzUV.Foundations.Operators
