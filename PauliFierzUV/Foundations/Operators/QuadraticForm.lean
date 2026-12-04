import PauliFierzUV.Foundations.Operators.Unbounded
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# Semibounded Quadratic Forms, Form Spaces, and Form Closures

This file builds the theory of densely defined (and general) symmetric semibounded quadratic forms
on a complex Hilbert space `H`:
- `SemiboundedForm H`: Hermitian sesquilinear form (conjugate-linear in 1st arg, linear in 2nd arg)
  with `bddBelow : Prop` for clean extensionality and polarization.
- `SemiboundedForm.eval`, `SemiboundedForm.formInf`, `Add`, `PartialOrder`, `domRestrict`.
- `FormSpace q γ hγ`: the Hilbert/pre-Hilbert space `(q.domain, q(x, y) + γ ⟪x, y⟫_H)`, with
  norm equivalence across coercive shifts `γ`.
- `SemiboundedForm.IsClosed`, `SemiboundedForm.IsClosable`, `SemiboundedForm.closure` (via
  `UniformSpace.Completion` and injectivity of the extended embedding into `H`), and
  `SemiboundedForm.HasFormCore`.
- Closability constructors from symmetric semibounded operators (`ofSymmetricOperator`), closable
  linear maps `S : H →ₗ.[ℂ] K` (`ofClosableMap`), and sums (`IsClosable.add`, `IsClosed.add`).
-/

noncomputable section

open scoped InnerProductSpace ComplexConjugate LinearPMap
open Filter Topology UniformSpace

namespace PauliFierzUV.Foundations.Operators

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-! ### `SemiboundedForm` definition, polarization, algebra, and order -/

/-- A symmetric (Hermitian) semibounded sesquilinear form on a complex Hilbert space `H`,
conjugate-linear in the first argument and linear in the second (matching Mathlib's `inner`). -/
structure SemiboundedForm (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  domain : Submodule ℂ H
  toSesq : domain →ₗ⋆[ℂ] domain →ₗ[ℂ] ℂ
  isHermitian : ∀ x y : domain, starRingEnd ℂ (toSesq x y) = toSesq y x
  bddBelow : ∃ m : ℝ, ∀ x : domain, m * ‖(x : H)‖ ^ 2 ≤ (toSesq x x).re

namespace SemiboundedForm

/-- Real quadratic form value `q[x] := Re (q(x, x))`. -/
def eval (q : SemiboundedForm H) (x : q.domain) : ℝ :=
  (q.toSesq x x).re

/-- Form infimum `inf { q[x] | x ∈ q.domain, ‖x‖ = 1 }`. -/
def formInf (q : SemiboundedForm H) : ℝ :=
  sInf {r : ℝ | ∃ x : q.domain, ‖(x : H)‖ = 1 ∧ r = q.eval x}

theorem toSesq_self_im_eq_zero (q : SemiboundedForm H) (x : q.domain) :
    (q.toSesq x x).im = 0 :=
  Complex.conj_eq_iff_im.mp (q.isHermitian x x)

theorem toSesq_self_eq_eval (q : SemiboundedForm H) (x : q.domain) :
    q.toSesq x x = (q.eval x : ℂ) :=
  (Complex.conj_eq_iff_re.mp (q.isHermitian x x)).symm

@[simp]
theorem eval_zero (q : SemiboundedForm H) : q.eval 0 = 0 := by
  simp [eval]

theorem eval_smul (q : SemiboundedForm H) (c : ℂ) (x : q.domain) :
    q.eval (c • x) = ‖c‖ ^ 2 * q.eval x := by
  unfold eval
  have hcc : conj c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.conj_mul]; norm_cast
  rw [map_smulₛₗ q.toSesq, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, hcc, Complex.re_ofReal_mul]

theorem eval_add (q : SemiboundedForm H) (x y : q.domain) :
    q.eval (x + y) = q.eval x + 2 * (q.toSesq x y).re + q.eval y := by
  unfold eval
  rw [map_add q.toSesq, LinearMap.add_apply, map_add, map_add]
  have hsym : (q.toSesq y x).re = (q.toSesq x y).re := by
    rw [← q.isHermitian x y, Complex.conj_re]
  simp only [Complex.add_re, hsym]
  ring

theorem eval_sub (q : SemiboundedForm H) (x y : q.domain) :
    q.eval (x - y) = q.eval x - 2 * (q.toSesq x y).re + q.eval y := by
  unfold eval
  rw [map_sub q.toSesq, LinearMap.sub_apply, map_sub, map_sub]
  have hsym : (q.toSesq y x).re = (q.toSesq x y).re := by
    rw [← q.isHermitian x y, Complex.conj_re]
  simp only [Complex.sub_re, hsym]
  ring

/-- Complex polarization identity for sesquilinear forms conjugate-linear in the 1st argument:
`4 * q(x, y) = q[x + y] - q[x - y] - I * (q[x + I • y] - q[x - I • y])`. -/
theorem polarization (q : SemiboundedForm H) (x y : q.domain) :
    (4 : ℂ) * q.toSesq x y =
      (q.eval (x + y) : ℂ) - (q.eval (x - y) : ℂ) -
        Complex.I * ((q.eval (x + Complex.I • y) : ℂ) - (q.eval (x - Complex.I • y) : ℂ)) := by
  simp only [← q.toSesq_self_eq_eval, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
    map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq]
  ring

@[ext]
theorem ext {q₁ q₂ : SemiboundedForm H} (hdom : q₁.domain = q₂.domain)
    (hsesq : ∀ (x y : H) (hx₁ : x ∈ q₁.domain) (hx₂ : x ∈ q₂.domain)
      (hy₁ : y ∈ q₁.domain) (hy₂ : y ∈ q₂.domain),
      q₁.toSesq ⟨x, hx₁⟩ ⟨y, hy₁⟩ = q₂.toSesq ⟨x, hx₂⟩ ⟨y, hy₂⟩) : q₁ = q₂ := by
  rcases q₁ with ⟨d₁, s₁, h₁, b₁⟩
  rcases q₂ with ⟨d₂, s₂, h₂, b₂⟩
  subst hdom
  congr 1
  ext x y
  exact hsesq x.1 y.1 x.2 x.2 y.2 y.2

theorem ext_eval {q₁ q₂ : SemiboundedForm H} (hdom : q₁.domain = q₂.domain)
    (heval : ∀ (x : H) (hx₁ : x ∈ q₁.domain) (hx₂ : x ∈ q₂.domain),
      q₁.eval ⟨x, hx₁⟩ = q₂.eval ⟨x, hx₂⟩) : q₁ = q₂ := by
  apply ext hdom
  intro x y hx₁ hx₂ hy₁ hy₂
  have h1 := q₁.polarization ⟨x, hx₁⟩ ⟨y, hy₁⟩
  have h2 := q₂.polarization ⟨x, hx₂⟩ ⟨y, hy₂⟩
  have h4 : (4 : ℂ) * q₁.toSesq ⟨x, hx₁⟩ ⟨y, hy₁⟩ = (4 : ℂ) * q₂.toSesq ⟨x, hx₂⟩ ⟨y, hy₂⟩ := by
    rw [h1, h2]
    congr 1
    · congr 1
      · exact congrArg ((↑) : ℝ → ℂ) (heval (x + y) _ _)
      · exact congrArg ((↑) : ℝ → ℂ) (heval (x - y) _ _)
    · congr 1
      congr 1
      · exact congrArg ((↑) : ℝ → ℂ) (heval (x + Complex.I • y) _ _)
      · exact congrArg ((↑) : ℝ → ℂ) (heval (x - Complex.I • y) _ _)
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h4

/-- Restrict a `SemiboundedForm` to a submodule `S` (intersected with `q.domain`). -/
def domRestrict (q : SemiboundedForm H) (S : Submodule ℂ H) : SemiboundedForm H where
  domain := S ⊓ q.domain
  toSesq :=
    { toFun := fun x =>
        (q.toSesq (Submodule.inclusion inf_le_right x)).comp (Submodule.inclusion inf_le_right)
      map_add' := fun x y => by ext z; simp
      map_smul' := fun c x => by ext z; simp }
  isHermitian := fun x y => q.isHermitian _ _
  bddBelow := by
    obtain ⟨m, hm⟩ := q.bddBelow
    exact ⟨m, fun x => hm ⟨x.1, x.2.2⟩⟩

@[simp]
theorem domRestrict_domain (q : SemiboundedForm H) (S : Submodule ℂ H) :
    (q.domRestrict S).domain = S ⊓ q.domain := rfl

theorem domRestrict_eval (q : SemiboundedForm H) (S : Submodule ℂ H) (x : (q.domRestrict S).domain) :
    (q.domRestrict S).eval x = q.eval ⟨x.1, x.2.2⟩ := rfl

/-- Sum of two semibounded forms on the intersection of their domains. -/
instance : Add (SemiboundedForm H) where
  add q₁ q₂ :=
    { domain := q₁.domain ⊓ q₂.domain
      toSesq :=
        { toFun := fun x =>
            (q₁.toSesq (Submodule.inclusion inf_le_left x)).comp (Submodule.inclusion inf_le_left) +
            (q₂.toSesq (Submodule.inclusion inf_le_right x)).comp (Submodule.inclusion inf_le_right)
          map_add' := fun x y => by ext z; simp; abel
          map_smul' := fun c x => by ext z; simp [smul_add] }
      isHermitian := fun x y => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, LinearMap.comp_apply,
          map_add, q₁.isHermitian, q₂.isHermitian]
      bddBelow := by
        obtain ⟨m₁, hm₁⟩ := q₁.bddBelow
        obtain ⟨m₂, hm₂⟩ := q₂.bddBelow
        refine ⟨m₁ + m₂, fun x => ?_⟩
        change (m₁ + m₂) * ‖(x : H)‖ ^ 2 ≤ (q₁.toSesq ⟨x.1, x.2.1⟩ ⟨x.1, x.2.1⟩ +
          q₂.toSesq ⟨x.1, x.2.2⟩ ⟨x.1, x.2.2⟩).re
        rw [Complex.add_re, add_mul]
        exact add_le_add (hm₁ ⟨x.1, x.2.1⟩) (hm₂ ⟨x.1, x.2.2⟩) }

@[simp]
theorem add_domain (q₁ q₂ : SemiboundedForm H) :
    (q₁ + q₂).domain = q₁.domain ⊓ q₂.domain := rfl

@[simp]
theorem add_eval (q₁ q₂ : SemiboundedForm H) (x : (q₁ + q₂).domain) :
    (q₁ + q₂).eval x = q₁.eval ⟨x.1, x.2.1⟩ + q₂.eval ⟨x.1, x.2.2⟩ := by
  change (q₁.toSesq ⟨x.1, x.2.1⟩ ⟨x.1, x.2.1⟩ + q₂.toSesq ⟨x.1, x.2.2⟩ ⟨x.1, x.2.2⟩).re = _
  rw [Complex.add_re]; rfl

/-- Nonnegative scalar multiple `c • q` (`c ≥ 0`) of a semibounded form. -/
def smulNonneg (c : ℝ) (hc : 0 ≤ c) (q : SemiboundedForm H) : SemiboundedForm H where
  domain := q.domain
  toSesq :=
    { toFun := fun x => (c : ℂ) • q.toSesq x
      map_add' := fun x y => by ext z; simp
      map_smul' := fun a x => by ext z; simp [mul_left_comm] }
  isHermitian := fun x y => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
      map_mul, Complex.conj_ofReal, q.isHermitian]
  bddBelow := by
    obtain ⟨m, hm⟩ := q.bddBelow
    refine ⟨c * m, fun x => ?_⟩
    change (c * m) * ‖(x : H)‖ ^ 2 ≤ ((c : ℂ) * q.toSesq x x).re
    rw [Complex.re_ofReal_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hm x) hc

@[simp]
theorem smulNonneg_eval (c : ℝ) (hc : 0 ≤ c) (q : SemiboundedForm H) (x : q.domain) :
    (q.smulNonneg c hc).eval x = c * q.eval x := by
  change ((c : ℂ) * q.toSesq x x).re = c * (q.toSesq x x).re
  exact Complex.re_ofReal_mul c _

/-- Form ordering `q₁ ≤ q₂`: `q₂.domain ≤ q₁.domain` and `q₁[x] ≤ q₂[x]` on `q₂.domain`. -/
instance : PartialOrder (SemiboundedForm H) where
  le q₁ q₂ := ∃ h : q₂.domain ≤ q₁.domain, ∀ x : q₂.domain, q₁.eval ⟨x.1, h x.2⟩ ≤ q₂.eval x
  le_refl q := ⟨le_rfl, fun _ => le_rfl⟩
  le_trans _ _ _ h12 h23 :=
    ⟨h23.1.trans h12.1, fun x => (h12.2 ⟨x.1, h23.1 x.2⟩).trans (h23.2 x)⟩
  le_antisymm _ _ h12 h21 :=
    ext_eval (le_antisymm h21.1 h12.1) fun x hx1 hx2 =>
      le_antisymm (h12.2 ⟨x, hx2⟩) (h21.2 ⟨x, hx1⟩)

theorem formInf_le_formInf_of_le [Nontrivial H] {q₁ q₂ : SemiboundedForm H}
    (hle : q₁ ≤ q₂) (hD₂ : Dense (q₂.domain : Set H)) :
    q₁.formInf ≤ q₂.formInf := by
  obtain ⟨hdom, hval⟩ := hle
  obtain ⟨m₁, hm₁⟩ := q₁.bddBelow
  have hbdd₁ : BddBelow {r : ℝ | ∃ x : q₁.domain, ‖(x : H)‖ = 1 ∧ r = q₁.eval x} :=
    ⟨m₁, by rintro r ⟨x, hx1, rfl⟩; simpa [eval, hx1] using hm₁ x⟩
  have hne₂ : {r : ℝ | ∃ x : q₂.domain, ‖(x : H)‖ = 1 ∧ r = q₂.eval x}.Nonempty := by
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have hmem := hD₂ v
    rw [Metric.mem_closure_iff] at hmem
    obtain ⟨u, hu, huv⟩ := hmem ‖v‖ (norm_pos_iff.mpr hv)
    have hu0 : u ≠ 0 := fun h0 => lt_irrefl ‖v‖ (by simp [h0] at huv)
    let x : q₂.domain := ⟨((‖u‖⁻¹ : ℝ) : ℂ) • u, q₂.domain.smul_mem _ hu⟩
    have hx1 : ‖(x : H)‖ = 1 := by
      change ‖((‖u‖⁻¹ : ℝ) : ℂ) • u‖ = 1
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)]
    exact ⟨q₂.eval x, x, hx1, rfl⟩
  refine le_csInf hne₂ ?_
  rintro r ⟨x, hx1, rfl⟩
  exact (csInf_le hbdd₁ ⟨⟨x.1, hdom x.2⟩, hx1, rfl⟩).trans (hval x)

/-! ### Form Hilbert space `FormSpace q γ hγ` -/

/-- A shift `γ : ℝ` is coercive for `q` if `‖x‖² ≤ q[x] + γ ‖x‖²` for all `x ∈ q.domain`. -/
def IsCoerciveShift (q : SemiboundedForm H) (γ : ℝ) : Prop :=
  ∀ x : q.domain, ‖(x : H)‖ ^ 2 ≤ q.eval x + γ * ‖(x : H)‖ ^ 2

theorem exists_coerciveShift (q : SemiboundedForm H) : ∃ γ : ℝ, q.IsCoerciveShift γ := by
  obtain ⟨m, hm⟩ := q.bddBelow
  refine ⟨1 - m, fun x => ?_⟩
  have hmx : m * ‖(x : H)‖ ^ 2 ≤ q.eval x := hm x
  nlinarith

/-- Type synonym for `q.domain` equipped with the shifted form inner product
`⟪x, y⟫_{q, γ} = q(x, y) + γ ⟪x, y⟫_H`. -/
structure FormSpace (q : SemiboundedForm H) (γ : ℝ) (hγ : q.IsCoerciveShift γ) where
  val : q.domain

namespace FormSpace

variable {q : SemiboundedForm H} {γ : ℝ} {hγ : q.IsCoerciveShift γ}

@[ext]
theorem ext {x y : FormSpace q γ hγ} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance : Zero (FormSpace q γ hγ) := ⟨⟨0⟩⟩
instance : Add (FormSpace q γ hγ) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Neg (FormSpace q γ hγ) := ⟨fun x => ⟨-x.val⟩⟩
instance : Sub (FormSpace q γ hγ) := ⟨fun x y => ⟨x.val - y.val⟩⟩
instance : SMul ℂ (FormSpace q γ hγ) := ⟨fun c x => ⟨c • x.val⟩⟩

instance : AddCommGroup (FormSpace q γ hγ) where
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)

instance : Module ℂ (FormSpace q γ hγ) where
  one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _)

/-- Inner-product core on `FormSpace q γ hγ`. -/
@[instance_reducible]
def innerCore (q : SemiboundedForm H) (γ : ℝ) (hγ : q.IsCoerciveShift γ) :
    InnerProductSpace.Core ℂ (FormSpace q γ hγ) where
  inner x y := q.toSesq x.val y.val + (γ : ℂ) * ⟪(x.val : H), (y.val : H)⟫_ℂ
  conj_inner_symm x y := by
    simp only [map_add, map_mul, Complex.conj_ofReal, q.isHermitian, inner_conj_symm]
  re_inner_nonneg x := by
    change 0 ≤ (q.toSesq x.val x.val + (γ : ℂ) * ⟪(x.val : H), (x.val : H)⟫_ℂ).re
    have hnorm : (⟪(x.val : H), (x.val : H)⟫_ℂ).re = ‖(x.val : H)‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) (x.val : H)
    rw [Complex.add_re, Complex.re_ofReal_mul, hnorm]
    exact le_trans (sq_nonneg ‖(x.val : H)‖) (hγ x.val)
  definite x hx := by
    have hre : (q.toSesq x.val x.val + (γ : ℂ) * ⟪(x.val : H), (x.val : H)⟫_ℂ).re = 0 := by
      rw [hx]; rfl
    have hnorm : (⟪(x.val : H), (x.val : H)⟫_ℂ).re = ‖(x.val : H)‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) (x.val : H)
    rw [Complex.add_re, Complex.re_ofReal_mul, hnorm] at hre
    have hsq : ‖(x.val : H)‖ ^ 2 ≤ 0 := (hγ x.val).trans hre.le
    have h0 : ‖(x.val : H)‖ = 0 := by nlinarith [norm_nonneg (x.val : H)]
    exact ext (Subtype.ext (norm_eq_zero.mp h0))
  add_left x y z := by
    change q.toSesq (x.val + y.val) z.val + (γ : ℂ) * ⟪(x.val : H) + (y.val : H), (z.val : H)⟫_ℂ = _
    rw [map_add q.toSesq, LinearMap.add_apply, inner_add_left]
    ring
  smul_left x y c := by
    change q.toSesq (c • x.val) y.val + (γ : ℂ) * ⟪c • (x.val : H), (y.val : H)⟫_ℂ = _
    rw [map_smulₛₗ q.toSesq, LinearMap.smul_apply, smul_eq_mul, inner_smul_left]
    ring

instance instNormedAddCommGroup : NormedAddCommGroup (FormSpace q γ hγ) :=
  (innerCore q γ hγ).toNormedAddCommGroup

instance instInnerProductSpace : InnerProductSpace ℂ (FormSpace q γ hγ) :=
  InnerProductSpace.ofCore (innerCore q γ hγ).toCore

@[simp]
theorem inner_def (x y : FormSpace q γ hγ) :
    ⟪x, y⟫_ℂ = q.toSesq x.val y.val + (γ : ℂ) * ⟪(x.val : H), (y.val : H)⟫_ℂ := rfl

theorem norm_sq_eq (x : FormSpace q γ hγ) :
    ‖x‖ ^ 2 = q.eval x.val + γ * ‖(x.val : H)‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_def]
  change (q.toSesq x.val x.val + (γ : ℂ) * ⟪(x.val : H), (x.val : H)⟫_ℂ).re = _
  have hnorm : (⟪(x.val : H), (x.val : H)⟫_ℂ).re = ‖(x.val : H)‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) (x.val : H)
  rw [Complex.add_re, Complex.re_ofReal_mul, hnorm]
  rfl

theorem norm_coe_le (x : FormSpace q γ hγ) :
    ‖(x.val : H)‖ ≤ ‖x‖ := by
  have hsq : ‖(x.val : H)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq]; exact hγ x.val
  nlinarith [norm_nonneg (x.val : H), norm_nonneg x]

/-- Contractive continuous linear embedding `FormSpace q γ hγ →L[ℂ] H`. -/
def toHilbert (q : SemiboundedForm H) (γ : ℝ) (hγ : q.IsCoerciveShift γ) :
    FormSpace q γ hγ →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x => (x.val : H)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun x => by simpa using norm_coe_le x)

@[simp]
theorem toHilbert_apply (x : FormSpace q γ hγ) :
    toHilbert q γ hγ x = (x.val : H) := rfl

theorem toHilbert_injective : Function.Injective (toHilbert q γ hγ) := fun _ _ h =>
  ext (Subtype.ext h)

theorem norm_toHilbert_le : ‖toHilbert q γ hγ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simpa using norm_coe_le x

/-- Equivalence of form norms across any two coercive shifts `γ₁, γ₂`. -/
def shiftEquiv {γ₁ γ₂ : ℝ} (hγ₁ : q.IsCoerciveShift γ₁) (hγ₂ : q.IsCoerciveShift γ₂) :
    FormSpace q γ₁ hγ₁ ≃L[ℂ] FormSpace q γ₂ hγ₂ := by
  let fwd : FormSpace q γ₁ hγ₁ →L[ℂ] FormSpace q γ₂ hγ₂ :=
    LinearMap.mkContinuous
      { toFun := fun x => ⟨x.val⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (Real.sqrt (1 + |γ₂ - γ₁|))
      (fun x => by
        change ‖(⟨x.val⟩ : FormSpace q γ₂ hγ₂)‖ ≤ Real.sqrt (1 + |γ₂ - γ₁|) * ‖x‖
        have hsq : ‖(⟨x.val⟩ : FormSpace q γ₂ hγ₂)‖ ^ 2 ≤ (1 + |γ₂ - γ₁|) * ‖x‖ ^ 2 := by
          rw [norm_sq_eq, norm_sq_eq]
          have h1 : q.eval x.val + γ₂ * ‖(x.val : H)‖ ^ 2 =
              (q.eval x.val + γ₁ * ‖(x.val : H)‖ ^ 2) + (γ₂ - γ₁) * ‖(x.val : H)‖ ^ 2 := by ring
          rw [h1]
          have h2 : (γ₂ - γ₁) * ‖(x.val : H)‖ ^ 2 ≤ |γ₂ - γ₁| * ‖(x.val : H)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
          have h3 : |γ₂ - γ₁| * ‖(x.val : H)‖ ^ 2 ≤ |γ₂ - γ₁| * (q.eval x.val + γ₁ * ‖(x.val : H)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hγ₁ x.val) (abs_nonneg _)
          nlinarith
        have hnn : 0 ≤ 1 + |γ₂ - γ₁| := by positivity
        have hsq' : ‖(⟨x.val⟩ : FormSpace q γ₂ hγ₂)‖ ^ 2 ≤
            (Real.sqrt (1 + |γ₂ - γ₁|) * ‖x‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hnn]; exact hsq
        nlinarith [norm_nonneg (⟨x.val⟩ : FormSpace q γ₂ hγ₂),
          mul_nonneg (Real.sqrt_nonneg (1 + |γ₂ - γ₁|)) (norm_nonneg x)])
  let bwd : FormSpace q γ₂ hγ₂ →L[ℂ] FormSpace q γ₁ hγ₁ :=
    LinearMap.mkContinuous
      { toFun := fun x => ⟨x.val⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (Real.sqrt (1 + |γ₁ - γ₂|))
      (fun x => by
        change ‖(⟨x.val⟩ : FormSpace q γ₁ hγ₁)‖ ≤ Real.sqrt (1 + |γ₁ - γ₂|) * ‖x‖
        have hsq : ‖(⟨x.val⟩ : FormSpace q γ₁ hγ₁)‖ ^ 2 ≤ (1 + |γ₁ - γ₂|) * ‖x‖ ^ 2 := by
          rw [norm_sq_eq, norm_sq_eq]
          have h1 : q.eval x.val + γ₁ * ‖(x.val : H)‖ ^ 2 =
              (q.eval x.val + γ₂ * ‖(x.val : H)‖ ^ 2) + (γ₁ - γ₂) * ‖(x.val : H)‖ ^ 2 := by ring
          rw [h1]
          have h2 : (γ₁ - γ₂) * ‖(x.val : H)‖ ^ 2 ≤ |γ₁ - γ₂| * ‖(x.val : H)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
          have h3 : |γ₁ - γ₂| * ‖(x.val : H)‖ ^ 2 ≤ |γ₁ - γ₂| * (q.eval x.val + γ₂ * ‖(x.val : H)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hγ₂ x.val) (abs_nonneg _)
          nlinarith
        have hnn : 0 ≤ 1 + |γ₁ - γ₂| := by positivity
        have hsq' : ‖(⟨x.val⟩ : FormSpace q γ₁ hγ₁)‖ ^ 2 ≤
            (Real.sqrt (1 + |γ₁ - γ₂|) * ‖x‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hnn]; exact hsq
        nlinarith [norm_nonneg (⟨x.val⟩ : FormSpace q γ₁ hγ₁),
          mul_nonneg (Real.sqrt_nonneg (1 + |γ₁ - γ₂|)) (norm_nonneg x)])
  exact ContinuousLinearEquiv.equivOfInverse fwd bwd (fun _ => rfl) (fun _ => rfl)

theorem completeSpace_iff {γ₁ γ₂ : ℝ} (hγ₁ : q.IsCoerciveShift γ₁) (hγ₂ : q.IsCoerciveShift γ₂) :
    CompleteSpace (FormSpace q γ₁ hγ₁) ↔ CompleteSpace (FormSpace q γ₂ hγ₂) := by
  have hdir : ∀ {α β : ℝ} (hα : q.IsCoerciveShift α) (hβ : q.IsCoerciveShift β),
      CompleteSpace (FormSpace q α hα) → CompleteSpace (FormSpace q β hβ) := by
    intro α β hα hβ _
    let e := shiftEquiv hα hβ
    exact Metric.complete_of_cauchySeq_tendsto fun u hu => by
      have hc : CauchySeq (fun n => e.symm (u n)) :=
        e.symm.toContinuousLinearMap.uniformContinuous.comp_cauchySeq hu
      obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
      refine ⟨e x, ?_⟩
      simpa [Function.comp_def, e.apply_symm_apply] using e.continuous.tendsto x |>.comp hx
  exact ⟨hdir hγ₁ hγ₂, hdir hγ₂ hγ₁⟩

end FormSpace

/-! ### Closed forms, closability, form closure, and form cores -/

/-- A semibounded form is closed if its shifted form space is complete (independent of `γ`). -/
def IsClosed (q : SemiboundedForm H) : Prop :=
  ∃ (γ : ℝ) (hγ : q.IsCoerciveShift γ), CompleteSpace (FormSpace q γ hγ)

theorem IsClosed.completeSpace {q : SemiboundedForm H} (hq : q.IsClosed)
    {γ : ℝ} (hγ : q.IsCoerciveShift γ) : CompleteSpace (FormSpace q γ hγ) := by
  obtain ⟨γ₀, hγ₀, hC⟩ := hq
  exact (FormSpace.completeSpace_iff hγ₀ hγ).mp hC

/-- A sequence `u : ℕ → q.domain` is form-Cauchy if `q[u m - u n] + γ ‖u m - u n‖² → 0`
(equivalently Cauchy in `FormSpace q γ hγ`). -/
def IsFormCauchy (q : SemiboundedForm H) (u : ℕ → q.domain) : Prop :=
  ∀ (γ : ℝ) (hγ : q.IsCoerciveShift γ), CauchySeq (fun n => (⟨u n⟩ : FormSpace q γ hγ))

theorem isFormCauchy_iff_of_shift {q : SemiboundedForm H} {u : ℕ → q.domain}
    {γ : ℝ} (hγ : q.IsCoerciveShift γ) :
    q.IsFormCauchy u ↔ CauchySeq (fun n => (⟨u n⟩ : FormSpace q γ hγ)) :=
  ⟨fun h => h γ hγ, fun h _γ' hγ' =>
    (FormSpace.shiftEquiv hγ hγ').toContinuousLinearMap.uniformContinuous.comp_cauchySeq h⟩

/-- A semibounded form is closable if every form-Cauchy sequence converging to `0` in `H`
converges to `0` in the form norm. -/
def IsClosable (q : SemiboundedForm H) : Prop :=
  ∀ (u : ℕ → q.domain), q.IsFormCauchy u →
    Tendsto (fun n => (u n : H)) atTop (𝓝 0) →
    Tendsto (fun n => q.eval (u n)) atTop (𝓝 0)

theorem IsClosed.isClosable {q : SemiboundedForm H} (hq : q.IsClosed) : q.IsClosable := by
  intro u hu hzero
  obtain ⟨γ, hγ⟩ := q.exists_coerciveShift
  have : CompleteSpace (FormSpace q γ hγ) := hq.completeSpace hγ
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (hu γ hγ)
  have hxH : Tendsto (fun n => (u n : H)) atTop (𝓝 (x.val : H)) :=
    (FormSpace.toHilbert q γ hγ).continuous.tendsto x |>.comp hx
  have hx0 : (x.val : H) = 0 := tendsto_nhds_unique hxH hzero
  have hx_eq : x = 0 := FormSpace.ext (Subtype.ext hx0)
  rw [hx_eq] at hx
  have hnorm : Tendsto (fun n => ‖(⟨u n⟩ : FormSpace q γ hγ)‖ ^ 2) atTop (𝓝 0) := by
    simpa using (hx.norm.pow 2)
  have hnormH : Tendsto (fun n => γ * ‖(u n : H)‖ ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := γ)).mul (hzero.norm.pow 2)
  have hsub := hnorm.sub hnormH
  simpa [FormSpace.norm_sq_eq] using hsub

/-- For a closable form, the extended embedding `Completion (FormSpace q γ hγ) →L[ℂ] H`
is injective. -/
theorem fromCompletion_toHilbert_injective [CompleteSpace H] {q : SemiboundedForm H}
    (hc : q.IsClosable) {γ : ℝ} (hγ : q.IsCoerciveShift γ) :
    Function.Injective (FormSpace.toHilbert q γ hγ).fromCompletion := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  have hdense : DenseRange ((↑) : FormSpace q γ hγ → Completion (FormSpace q γ hγ)) :=
    Completion.denseRange_coe
  have hmem : z ∈ _root_.closure (Set.range ((↑) : FormSpace q γ hγ → Completion (FormSpace q γ hγ))) :=
    hdense z
  rw [mem_closure_iff_seq_limit] at hmem
  obtain ⟨s, hs, hlim⟩ := hmem
  choose v hv using hs
  have hv_lim : Tendsto (fun n => (v n : Completion (FormSpace q γ hγ))) atTop (𝓝 z) := by
    simpa [hv] using hlim
  have hCauchy : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hv_lim.cauchySeq ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    simpa [Completion.dist_eq] using hN m hm n hn
  have hHlim : Tendsto (fun n => ((v n).val : H)) atTop (𝓝 0) := by
    have h1 := (FormSpace.toHilbert q γ hγ).fromCompletion.continuous.tendsto z |>.comp hv_lim
    simpa [Function.comp_def, hz] using h1
  have hq0 : Tendsto (fun n => q.eval (v n).val) atTop (𝓝 0) :=
    hc (fun n => (v n).val) ((isFormCauchy_iff_of_shift hγ).mpr hCauchy) hHlim
  have hnorm_v : Tendsto (fun n => ‖v n‖ ^ 2) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n => q.eval (v n).val + γ * ‖((v n).val : H)‖ ^ 2) atTop (𝓝 0) := by
      simpa using hq0.add ((tendsto_const_nhds (x := γ)).mul (hHlim.norm.pow 2))
    simpa only [FormSpace.norm_sq_eq] using h2
  have hv0 : Tendsto (fun n => (v n : Completion (FormSpace q γ hγ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsqrt := hnorm_v.sqrt
    simpa [Completion.norm_coe, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  exact tendsto_nhds_unique hv_lim hv0

/-- Auxiliary closure of a closable form using an explicit coercive shift `γ`. -/
def closureWithShift [CompleteSpace H] (q : SemiboundedForm H) (hc : q.IsClosable)
    (γ : ℝ) (hγ : q.IsCoerciveShift γ) : SemiboundedForm H := by
  let ι : Completion (FormSpace q γ hγ) →L[ℂ] H := (FormSpace.toHilbert q γ hγ).fromCompletion
  have hinj : Function.Injective ι := fromCompletion_toHilbert_injective hc hγ
  let e : Completion (FormSpace q γ hγ) ≃ₗ[ℂ] LinearMap.range ι.toLinearMap :=
    LinearEquiv.ofInjective ι.toLinearMap hinj
  refine
    { domain := LinearMap.range ι.toLinearMap
      toSesq :=
        { toFun := fun x =>
            { toFun := fun y =>
                ⟪e.symm x, e.symm y⟫_ℂ - (γ : ℂ) * ⟪(x : H), (y : H)⟫_ℂ
              map_add' := fun y₁ y₂ => by
                simp only [map_add, inner_add_right, Submodule.coe_add]
                ring
              map_smul' := fun c y => by
                simp only [map_smul, inner_smul_right, SetLike.val_smul, RingHom.id_apply]
                ring }
          map_add' := fun x₁ x₂ => by
            ext y
            simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, inner_add_left,
              Submodule.coe_add, LinearMap.add_apply]
            ring
          map_smul' := fun c x => by
            ext y
            simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, inner_smul_left,
              SetLike.val_smul, LinearMap.smul_apply, smul_eq_mul]
            ring }
      isHermitian := fun x y => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_mul, Complex.conj_ofReal,
          inner_conj_symm]
      bddBelow := by
        refine ⟨-γ, fun x => ?_⟩
        change (-γ) * ‖(x : H)‖ ^ 2 ≤
          (⟪e.symm x, e.symm x⟫_ℂ - (γ : ℂ) * ⟪(x : H), (x : H)⟫_ℂ).re
        have h1 : (⟪e.symm x, e.symm x⟫_ℂ).re = ‖e.symm x‖ ^ 2 :=
          inner_self_eq_norm_sq (𝕜 := ℂ) (e.symm x)
        have h2 : (⟪(x : H), (x : H)⟫_ℂ).re = ‖(x : H)‖ ^ 2 :=
          inner_self_eq_norm_sq (𝕜 := ℂ) (x : H)
        rw [Complex.sub_re, Complex.re_ofReal_mul, h1, h2]
        linarith [sq_nonneg ‖e.symm x‖] }

theorem closureWithShift_isCoerciveShift [CompleteSpace H] (q : SemiboundedForm H)
    (hc : q.IsClosable) (γ : ℝ) (hγ : q.IsCoerciveShift γ) :
    (q.closureWithShift hc γ hγ).IsCoerciveShift γ := by
  let ι : Completion (FormSpace q γ hγ) →L[ℂ] H := (FormSpace.toHilbert q γ hγ).fromCompletion
  have hinj : Function.Injective ι := fromCompletion_toHilbert_injective hc hγ
  let e : Completion (FormSpace q γ hγ) ≃ₗ[ℂ] LinearMap.range ι.toLinearMap :=
    LinearEquiv.ofInjective ι.toLinearMap hinj
  have hnorm_ι : ∀ z : Completion (FormSpace q γ hγ), ‖ι z‖ ≤ ‖z‖ := by
    intro z
    induction z using Completion.induction_on with
    | hp => exact isClosed_le (continuous_norm.comp ι.continuous) continuous_norm
    | ih w =>
      dsimp only [ι]
      rw [ContinuousLinearMap.fromCompletion_apply_coe, Completion.norm_coe]
      exact FormSpace.norm_coe_le w
  intro x
  let x' : LinearMap.range ι.toLinearMap := ⟨x.1, x.2⟩
  have hx_eq : (x : H) = ι (e.symm x') := by
    have := e.apply_symm_apply x'
    exact (congrArg Subtype.val this).symm
  have heval : (q.closureWithShift hc γ hγ).eval x + γ * ‖(x : H)‖ ^ 2 = ‖e.symm x'‖ ^ 2 := by
    change (⟪e.symm x', e.symm x'⟫_ℂ - (γ : ℂ) * ⟪(x : H), (x : H)⟫_ℂ).re + γ * ‖(x : H)‖ ^ 2 = _
    have h1 : (⟪e.symm x', e.symm x'⟫_ℂ).re = ‖e.symm x'‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) (e.symm x')
    have h2 : (⟪(x : H), (x : H)⟫_ℂ).re = ‖(x : H)‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) (x : H)
    rw [Complex.sub_re, Complex.re_ofReal_mul, h1, h2]
    ring
  rw [heval, hx_eq]
  exact pow_le_pow_left₀ (norm_nonneg _) (hnorm_ι (e.symm x')) 2

theorem closureWithShift_isClosed [CompleteSpace H] (q : SemiboundedForm H)
    (hc : q.IsClosable) (γ : ℝ) (hγ : q.IsCoerciveShift γ) :
    (q.closureWithShift hc γ hγ).IsClosed := by
  have hγ' := closureWithShift_isCoerciveShift q hc γ hγ
  refine ⟨γ, hγ', ?_⟩
  let ι : Completion (FormSpace q γ hγ) →L[ℂ] H := (FormSpace.toHilbert q γ hγ).fromCompletion
  have hinj : Function.Injective ι := fromCompletion_toHilbert_injective hc hγ
  let e : Completion (FormSpace q γ hγ) ≃ₗ[ℂ] LinearMap.range ι.toLinearMap :=
    LinearEquiv.ofInjective ι.toLinearMap hinj
  let iso : Completion (FormSpace q γ hγ) ≃ₗᵢ[ℂ] FormSpace (q.closureWithShift hc γ hγ) γ hγ' :=
    { toFun := fun z => ⟨e z⟩
      invFun := fun x => e.symm x.val
      left_inv := fun z => e.symm_apply_apply z
      right_inv := fun x => FormSpace.ext (e.apply_symm_apply x.val)
      map_add' := fun _ _ => FormSpace.ext (map_add e _ _)
      map_smul' := fun _ _ => FormSpace.ext (map_smul e _ _)
      norm_map' := fun z => by
        change ‖(⟨e z⟩ : FormSpace (q.closureWithShift hc γ hγ) γ hγ')‖ = ‖z‖
        have hsq : ‖(⟨e z⟩ : FormSpace (q.closureWithShift hc γ hγ) γ hγ')‖ ^ 2 = ‖z‖ ^ 2 := by
          rw [FormSpace.norm_sq_eq]
          change (⟪e.symm (e z), e.symm (e z)⟫_ℂ - (γ : ℂ) * ⟪((e z : _) : H), ((e z : _) : H)⟫_ℂ).re +
            γ * ‖((e z : _) : H)‖ ^ 2 = ‖z‖ ^ 2
          have h1 : (⟪z, z⟫_ℂ).re = ‖z‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) z
          have h2 : (⟪((e z : _) : H), ((e z : _) : H)⟫_ℂ).re = ‖((e z : _) : H)‖ ^ 2 :=
            inner_self_eq_norm_sq (𝕜 := ℂ) ((e z : _) : H)
          rw [e.symm_apply_apply, Complex.sub_re, Complex.re_ofReal_mul, h1, h2]
          ring
        nlinarith [norm_nonneg (⟨e z⟩ : FormSpace (q.closureWithShift hc γ hγ) γ hγ'),
          norm_nonneg z] }
  exact Metric.complete_of_cauchySeq_tendsto fun u hu => by
    have hc' : CauchySeq (fun n => iso.symm (u n)) :=
      iso.symm.isometry.uniformContinuous.comp_cauchySeq hu
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc'
    refine ⟨iso z, ?_⟩
    simpa [Function.comp_def, iso.apply_symm_apply] using iso.continuous.tendsto z |>.comp hz

theorem le_closureWithShift_domain [CompleteSpace H] (q : SemiboundedForm H)
    (hc : q.IsClosable) (γ : ℝ) (hγ : q.IsCoerciveShift γ) :
    q.domain ≤ (q.closureWithShift hc γ hγ).domain := by
  intro x hx
  refine ⟨((⟨⟨x, hx⟩⟩ : FormSpace q γ hγ) : Completion (FormSpace q γ hγ)), ?_⟩
  change (FormSpace.toHilbert q γ hγ).fromCompletion
    ((⟨⟨x, hx⟩⟩ : FormSpace q γ hγ) : Completion (FormSpace q γ hγ)) = x
  rw [ContinuousLinearMap.fromCompletion_apply_coe]
  rfl

theorem closureWithShift_eval_eq [CompleteSpace H] (q : SemiboundedForm H)
    (hc : q.IsClosable) (γ : ℝ) (hγ : q.IsCoerciveShift γ) (x : q.domain) :
    (q.closureWithShift hc γ hγ).eval ⟨x.1, le_closureWithShift_domain q hc γ hγ x.2⟩ = q.eval x := by
  let ι : Completion (FormSpace q γ hγ) →L[ℂ] H := (FormSpace.toHilbert q γ hγ).fromCompletion
  have hinj : Function.Injective ι := fromCompletion_toHilbert_injective hc hγ
  let e : Completion (FormSpace q γ hγ) ≃ₗ[ℂ] LinearMap.range ι.toLinearMap :=
    LinearEquiv.ofInjective ι.toLinearMap hinj
  let z : Completion (FormSpace q γ hγ) := (⟨x⟩ : FormSpace q γ hγ)
  have hez : e z = ⟨x.1, le_closureWithShift_domain q hc γ hγ x.2⟩ := by
    apply Subtype.ext
    change (FormSpace.toHilbert q γ hγ).fromCompletion z = x.1
    rw [ContinuousLinearMap.fromCompletion_apply_coe]
    rfl
  have hsym : e.symm ⟨x.1, le_closureWithShift_domain q hc γ hγ x.2⟩ = z := by
    rw [← hez, e.symm_apply_apply]
  change (⟪e.symm ⟨x.1, le_closureWithShift_domain q hc γ hγ x.2⟩,
    e.symm ⟨x.1, le_closureWithShift_domain q hc γ hγ x.2⟩⟫_ℂ -
    (γ : ℂ) * ⟪(x : H), (x : H)⟫_ℂ).re = q.eval x
  rw [hsym]
  dsimp only [z]
  rw [Completion.inner_coe, FormSpace.inner_def, add_sub_cancel_right]
  rfl

/-- A submodule `S ≤ q.domain` is a form core of `q` if `S` is dense in `FormSpace q γ hγ`. -/
def HasFormCore (q : SemiboundedForm H) (S : Submodule ℂ H) : Prop :=
  ∃ _hle : S ≤ q.domain, ∀ (γ : ℝ) (hγ : q.IsCoerciveShift γ),
    Dense {x : FormSpace q γ hγ | (x.val : H) ∈ S}

theorem HasFormCore.le_domain {q : SemiboundedForm H} {S : Submodule ℂ H}
    (h : q.HasFormCore S) : S ≤ q.domain := h.1

theorem hasFormCore_iff_of_shift {q : SemiboundedForm H} {S : Submodule ℂ H}
    {γ : ℝ} (hγ : q.IsCoerciveShift γ) :
    q.HasFormCore S ↔ ∃ _hle : S ≤ q.domain, Dense {x : FormSpace q γ hγ | (x.val : H) ∈ S} := by
  constructor
  · rintro ⟨hle, hd⟩; exact ⟨hle, hd γ hγ⟩
  · rintro ⟨hle, hd⟩
    refine ⟨hle, fun γ' hγ' => ?_⟩
    have hpre : {x : FormSpace q γ' hγ' | (x.val : H) ∈ S} =
        (FormSpace.shiftEquiv hγ hγ').symm ⁻¹' {x : FormSpace q γ hγ | (x.val : H) ∈ S} := rfl
    rw [hpre]
    exact hd.preimage (FormSpace.shiftEquiv hγ hγ').symm.toHomeomorph.isOpenMap

theorem closureWithShift_hasFormCore [CompleteSpace H] (q : SemiboundedForm H)
    (hc : q.IsClosable) (γ : ℝ) (hγ : q.IsCoerciveShift γ) :
    (q.closureWithShift hc γ hγ).HasFormCore q.domain := by
  have hγ' := closureWithShift_isCoerciveShift q hc γ hγ
  rw [hasFormCore_iff_of_shift hγ']
  refine ⟨le_closureWithShift_domain q hc γ hγ, ?_⟩
  let ι : Completion (FormSpace q γ hγ) →L[ℂ] H := (FormSpace.toHilbert q γ hγ).fromCompletion
  have hinj : Function.Injective ι := fromCompletion_toHilbert_injective hc hγ
  let e : Completion (FormSpace q γ hγ) ≃ₗ[ℂ] LinearMap.range ι.toLinearMap :=
    LinearEquiv.ofInjective ι.toLinearMap hinj
  let iso : Completion (FormSpace q γ hγ) ≃ₗᵢ[ℂ] FormSpace (q.closureWithShift hc γ hγ) γ hγ' :=
    { toFun := fun z => ⟨e z⟩
      invFun := fun x => e.symm x.val
      left_inv := fun z => e.symm_apply_apply z
      right_inv := fun x => FormSpace.ext (e.apply_symm_apply x.val)
      map_add' := fun _ _ => FormSpace.ext (map_add e _ _)
      map_smul' := fun _ _ => FormSpace.ext (map_smul e _ _)
      norm_map' := fun z => by
        change ‖(⟨e z⟩ : FormSpace (q.closureWithShift hc γ hγ) γ hγ')‖ = ‖z‖
        have hsq : ‖(⟨e z⟩ : FormSpace (q.closureWithShift hc γ hγ) γ hγ')‖ ^ 2 = ‖z‖ ^ 2 := by
          rw [FormSpace.norm_sq_eq]
          change (⟪e.symm (e z), e.symm (e z)⟫_ℂ - (γ : ℂ) * ⟪((e z : _) : H), ((e z : _) : H)⟫_ℂ).re +
            γ * ‖((e z : _) : H)‖ ^ 2 = ‖z‖ ^ 2
          have h1 : (⟪z, z⟫_ℂ).re = ‖z‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) z
          have h2 : (⟪((e z : _) : H), ((e z : _) : H)⟫_ℂ).re = ‖((e z : _) : H)‖ ^ 2 :=
            inner_self_eq_norm_sq (𝕜 := ℂ) ((e z : _) : H)
          rw [e.symm_apply_apply, Complex.sub_re, Complex.re_ofReal_mul, h1, h2]
          ring
        nlinarith [norm_nonneg (⟨e z⟩ : FormSpace (q.closureWithShift hc γ hγ) γ hγ'),
          norm_nonneg z] }
  have hsub : Set.range (iso ∘ ((↑) : FormSpace q γ hγ → Completion (FormSpace q γ hγ))) ⊆
      {x : FormSpace (q.closureWithShift hc γ hγ) γ hγ' | (x.val : H) ∈ q.domain} := by
    rintro _ ⟨w, rfl⟩
    change ((e (w : Completion (FormSpace q γ hγ)) : _) : H) ∈ q.domain
    have : ((e (w : Completion (FormSpace q γ hγ)) : _) : H) = (w.val : H) := by
      change (FormSpace.toHilbert q γ hγ).fromCompletion w = (w.val : H)
      rw [ContinuousLinearMap.fromCompletion_apply_coe]; rfl
    rw [this]
    exact w.val.2
  refine Dense.mono hsub ?_
  have hpre : Set.range (iso ∘ ((↑) : FormSpace q γ hγ → Completion (FormSpace q γ hγ))) =
      iso.symm ⁻¹' Set.range ((↑) : FormSpace q γ hγ → Completion (FormSpace q γ hγ)) := by
    ext y
    simp only [Set.mem_range, Set.mem_preimage, Function.comp_apply]
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨w, (iso.symm_apply_apply _).symm⟩
    · rintro ⟨w, hw⟩
      exact ⟨w, by rw [hw, iso.apply_symm_apply]⟩
  rw [hpre]
  exact Completion.denseRange_coe.preimage iso.symm.toHomeomorph.isOpenMap

/-- Any two closed forms sharing a common form core on which they agree are equal. -/
theorem eq_of_hasFormCore_eq [CompleteSpace H] {q₁ q₂ : SemiboundedForm H}
    (hc₁ : q₁.IsClosed) (hc₂ : q₂.IsClosed) {S : Submodule ℂ H}
    (h1 : q₁.HasFormCore S) (h2 : q₂.HasFormCore S)
    (heq : ∀ x : S, q₁.eval ⟨x.1, h1.le_domain x.2⟩ = q₂.eval ⟨x.1, h2.le_domain x.2⟩) :
    q₁ = q₂ := by
  obtain ⟨γ₁, hγ₁⟩ := q₁.exists_coerciveShift
  obtain ⟨γ₂, hγ₂⟩ := q₂.exists_coerciveShift
  let γ : ℝ := max γ₁ γ₂
  have hγ₁' : q₁.IsCoerciveShift γ := fun x =>
    (hγ₁ x).trans (by gcongr; exact le_max_left γ₁ γ₂)
  have hγ₂' : q₂.IsCoerciveShift γ := fun x =>
    (hγ₂ x).trans (by gcongr; exact le_max_right γ₁ γ₂)
  have : CompleteSpace (FormSpace q₁ γ hγ₁') := hc₁.completeSpace hγ₁'
  have : CompleteSpace (FormSpace q₂ γ hγ₂') := hc₂.completeSpace hγ₂'
  suffices hsub : ∀ {q₁ q₂ : SemiboundedForm H}
      (hγ₁' : q₁.IsCoerciveShift γ) (hγ₂' : q₂.IsCoerciveShift γ)
      [CompleteSpace (FormSpace q₁ γ hγ₁')] [CompleteSpace (FormSpace q₂ γ hγ₂')]
      (h1 : q₁.HasFormCore S) (h2 : q₂.HasFormCore S)
      (_ : ∀ x : S, q₁.eval ⟨x.1, h1.le_domain x.2⟩ = q₂.eval ⟨x.1, h2.le_domain x.2⟩),
      ∃ hdom : q₁.domain ≤ q₂.domain,
        ∀ x : q₁.domain, q₁.eval x = q₂.eval ⟨x.1, hdom x.2⟩ by
    obtain ⟨hdom12, hval12⟩ := hsub hγ₁' hγ₂' h1 h2 heq
    obtain ⟨hdom21, _⟩ := hsub hγ₂' hγ₁' h2 h1 (fun x => (heq x).symm)
    exact ext_eval (le_antisymm hdom12 hdom21) fun x hx1 hx2 => hval12 ⟨x, hx1⟩
  intro q₁ q₂ hγ₁' hγ₂' _ _ h1 h2 heq
  have hmem : ∀ x : q₁.domain, ∃ hx2 : x.1 ∈ q₂.domain, q₁.eval x = q₂.eval ⟨x.1, hx2⟩ := by
    intro x
    have hcl : (⟨x⟩ : FormSpace q₁ γ hγ₁') ∈
        _root_.closure {y : FormSpace q₁ γ hγ₁' | (y.val : H) ∈ S} := h1.2 γ hγ₁' ⟨x⟩
    rw [mem_closure_iff_seq_limit] at hcl
    obtain ⟨u, huS, hulim⟩ := hcl
    let v : ℕ → FormSpace q₂ γ hγ₂' := fun n => ⟨⟨(u n).val.1, h2.le_domain (huS n)⟩⟩
    have hv_cauchy : CauchySeq v := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hulim.cauchySeq ε hε
      refine ⟨N, fun m hm n hn => ?_⟩
      have hdist_eq : dist (v m) (v n) = dist (u m) (u n) := by
        rw [dist_eq_norm, dist_eq_norm]
        have hsq : ‖v m - v n‖ ^ 2 = ‖u m - u n‖ ^ 2 := by
          rw [FormSpace.norm_sq_eq, FormSpace.norm_sq_eq]
          have hsubS : (u m).val.1 - (u n).val.1 ∈ S := S.sub_mem (huS m) (huS n)
          have hval := heq ⟨(u m).val.1 - (u n).val.1, hsubS⟩
          change q₂.eval ⟨(u m).val.1 - (u n).val.1, _⟩ + γ * ‖(u m).val.1 - (u n).val.1‖ ^ 2 =
            q₁.eval ⟨(u m).val.1 - (u n).val.1, _⟩ + γ * ‖(u m).val.1 - (u n).val.1‖ ^ 2
          rw [hval]
        nlinarith [norm_nonneg (v m - v n), norm_nonneg (u m - u n)]
      rw [hdist_eq]
      exact hN m hm n hn
    obtain ⟨y, hylim⟩ := cauchySeq_tendsto_of_complete hv_cauchy
    have huH : Tendsto (fun n => ((u n).val : H)) atTop (𝓝 (x : H)) :=
      (FormSpace.toHilbert q₁ γ hγ₁').continuous.tendsto ⟨x⟩ |>.comp hulim
    have hvH : Tendsto (fun n => ((u n).val : H)) atTop (𝓝 (y.val : H)) :=
      (FormSpace.toHilbert q₂ γ hγ₂').continuous.tendsto y |>.comp hylim
    have hxy : (x : H) = (y.val : H) := tendsto_nhds_unique huH hvH
    refine ⟨hxy ▸ y.val.2, ?_⟩
    have hn1 : Tendsto (fun n => ‖u n‖ ^ 2) atTop (𝓝 (‖(⟨x⟩ : FormSpace q₁ γ hγ₁')‖ ^ 2)) :=
      hulim.norm.pow 2
    have hn2 : Tendsto (fun n => ‖v n‖ ^ 2) atTop (𝓝 (‖y‖ ^ 2)) :=
      hylim.norm.pow 2
    have hneq : ∀ n, ‖u n‖ ^ 2 = ‖v n‖ ^ 2 := fun n => by
      rw [FormSpace.norm_sq_eq, FormSpace.norm_sq_eq]
      have := heq ⟨(u n).val.1, huS n⟩
      simpa [v] using this
    simp_rw [← hneq] at hn2
    have hnorm_eq : ‖(⟨x⟩ : FormSpace q₁ γ hγ₁')‖ ^ 2 = ‖y‖ ^ 2 :=
      tendsto_nhds_unique hn1 hn2
    rw [FormSpace.norm_sq_eq, FormSpace.norm_sq_eq] at hnorm_eq
    have hyval : q₂.eval ⟨x.1, hxy ▸ y.val.2⟩ = q₂.eval y.val := by
      congr 1; exact Subtype.ext hxy
    rw [hyval]
    have hnorm_eq' : q₁.eval x + γ * ‖(x : H)‖ ^ 2 = q₂.eval y.val + γ * ‖(x : H)‖ ^ 2 := by
      simpa [← hxy] using hnorm_eq
    linarith
  exact ⟨fun x hx => (hmem ⟨x, hx⟩).1, fun x => (hmem x).2⟩

/-- The canonical closure `q.closure` of a closable semibounded form (equals `q` if not closable). -/
def closure [CompleteSpace H] (q : SemiboundedForm H) : SemiboundedForm H :=
  open scoped Classical in
  if hc : q.IsClosable then
    q.closureWithShift hc q.exists_coerciveShift.choose q.exists_coerciveShift.choose_spec
  else q

theorem closure_isClosed [CompleteSpace H] {q : SemiboundedForm H} (hc : q.IsClosable) :
    q.closure.IsClosed := by
  classical
  simp only [closure, hc, ↓reduceDIte]
  exact closureWithShift_isClosed q hc _ _

theorem le_closure_domain [CompleteSpace H] {q : SemiboundedForm H} (hc : q.IsClosable) :
    q.domain ≤ q.closure.domain := by
  classical
  simp only [closure, hc, ↓reduceDIte]
  exact le_closureWithShift_domain q hc _ _

theorem closure_eval_eq [CompleteSpace H] {q : SemiboundedForm H} (hc : q.IsClosable)
    (x : q.domain) :
    q.closure.eval ⟨x.1, le_closure_domain hc x.2⟩ = q.eval x := by
  classical
  have hcl : q.closure = q.closureWithShift hc q.exists_coerciveShift.choose
      q.exists_coerciveShift.choose_spec := by simp only [closure, hc, ↓reduceDIte]
  have hdom : ∀ (q' : SemiboundedForm H) (hq' : q.closure = q') (hx' : x.1 ∈ q'.domain),
      q.closure.eval ⟨x.1, le_closure_domain hc x.2⟩ = q'.eval ⟨x.1, hx'⟩ := by
    rintro _ rfl hx'; rfl
  rw [hdom _ hcl (le_closureWithShift_domain q hc _ _ x.2)]
  exact closureWithShift_eval_eq q hc _ _ x

theorem closure_hasFormCore [CompleteSpace H] {q : SemiboundedForm H} (hc : q.IsClosable) :
    q.closure.HasFormCore q.domain := by
  classical
  simp only [closure, hc, ↓reduceDIte]
  exact closureWithShift_hasFormCore q hc _ _

theorem closure_eq_self [CompleteSpace H] {q : SemiboundedForm H} (hq : q.IsClosed) :
    q.closure = q := by
  have hc := hq.isClosable
  refine eq_of_hasFormCore_eq (closure_isClosed hc) hq (closure_hasFormCore hc) ?_ ?_
  · obtain ⟨γ, hγ⟩ := q.exists_coerciveShift
    rw [hasFormCore_iff_of_shift hγ]
    refine ⟨le_rfl, ?_⟩
    have : {x : FormSpace q γ hγ | (x.val : H) ∈ q.domain} = Set.univ :=
      Set.eq_univ_of_forall fun x => x.val.2
    rw [this]; exact dense_univ
  · intro x; exact closure_eval_eq hc x

/-- On any form core `S` of a closed form `q`, the form infimum over `S` equals `q.formInf`. -/
theorem formInf_eq_of_hasFormCore [Nontrivial H] {q : SemiboundedForm H} {S : Submodule ℂ H}
    (hcore : q.HasFormCore S) (hDS : Dense (S : Set H)) :
    q.formInf = (q.domRestrict S).formInf := by
  have hle : q ≤ q.domRestrict S :=
    ⟨inf_le_right, fun _ => le_rfl⟩
  have hDS' : Dense ((q.domRestrict S).domain : Set H) := by
    rwa [domRestrict_domain, inf_eq_left.mpr hcore.le_domain]
  refine le_antisymm (formInf_le_formInf_of_le hle hDS') ?_
  obtain ⟨γ, hγ⟩ := q.exists_coerciveShift
  obtain ⟨m, hm⟩ := q.bddBelow
  have hne_q : {r : ℝ | ∃ x : q.domain, ‖(x : H)‖ = 1 ∧ r = q.eval x}.Nonempty := by
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have hmem := (hDS.mono hcore.le_domain) v
    rw [Metric.mem_closure_iff] at hmem
    obtain ⟨u, hu, huv⟩ := hmem ‖v‖ (norm_pos_iff.mpr hv)
    have hu0 : u ≠ 0 := fun h0 => lt_irrefl ‖v‖ (by simp [h0] at huv)
    let x : q.domain := ⟨((‖u‖⁻¹ : ℝ) : ℂ) • u, q.domain.smul_mem _ hu⟩
    have hx1 : ‖(x : H)‖ = 1 := by
      change ‖((‖u‖⁻¹ : ℝ) : ℂ) • u‖ = 1
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)]
    exact ⟨q.eval x, x, hx1, rfl⟩
  have hbdd_S : BddBelow {r : ℝ | ∃ x : (q.domRestrict S).domain, ‖(x : H)‖ = 1 ∧
      r = (q.domRestrict S).eval x} :=
    ⟨m, by
      rintro r ⟨x, hx1, rfl⟩
      rw [domRestrict_eval]
      simpa [eval, hx1] using hm ⟨x.1, x.2.2⟩⟩
  refine le_csInf hne_q ?_
  rintro r ⟨x, hx1, rfl⟩
  -- Approximate `x` in `FormSpace q γ hγ` by a sequence `u_n` in `S`.
  have hcl : (⟨x⟩ : FormSpace q γ hγ) ∈
      _root_.closure {y : FormSpace q γ hγ | (y.val : H) ∈ S} := hcore.2 γ hγ ⟨x⟩
  rw [mem_closure_iff_seq_limit] at hcl
  obtain ⟨u, huS, hulim⟩ := hcl
  have huH : Tendsto (fun n => ‖((u n).val : H)‖) atTop (𝓝 1) := by
    have h1 := ((FormSpace.toHilbert q γ hγ).continuous.tendsto ⟨x⟩ |>.comp hulim).norm
    simpa [hx1] using h1
  have hu_eval : Tendsto (fun n => q.eval (u n).val) atTop (𝓝 (q.eval x)) := by
    have h1 : Tendsto (fun n => ‖u n‖ ^ 2 - γ * ‖((u n).val : H)‖ ^ 2) atTop
        (𝓝 (‖(⟨x⟩ : FormSpace q γ hγ)‖ ^ 2 - γ * (1 : ℝ) ^ 2)) :=
      (hulim.norm.pow 2).sub ((tendsto_const_nhds (x := γ)).mul (huH.pow 2))
    simpa [FormSpace.norm_sq_eq, hx1] using h1
  have hquot : Tendsto (fun n => q.eval (u n).val / ‖((u n).val : H)‖ ^ 2) atTop
      (𝓝 (q.eval x)) := by
    have h := hu_eval.div (huH.pow 2) (by norm_num)
    simpa [Pi.div_def] using h
  refine ge_of_tendsto hquot ?_
  filter_upwards [huH.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
  let y : (q.domRestrict S).domain :=
    ⟨((‖((u n).val : H)‖⁻¹ : ℝ) : ℂ) • (u n).val.1,
      S.smul_mem _ (huS n), q.domain.smul_mem _ (u n).val.2⟩
  have hy1 : ‖(y : H)‖ = 1 := by
    change ‖((‖((u n).val : H)‖⁻¹ : ℝ) : ℂ) • ((u n).val : H)‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
      inv_mul_cancel₀ hn.ne']
  have hyeval : (q.domRestrict S).eval y = q.eval (u n).val / ‖((u n).val : H)‖ ^ 2 := by
    rw [domRestrict_eval]
    have hmk : (⟨y.1, y.2.2⟩ : q.domain) = ((‖((u n).val : H)‖⁻¹ : ℝ) : ℂ) • (u n).val := rfl
    rw [hmk, eval_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
      inv_pow, inv_mul_eq_div]
  rw [← hyeval]
  exact csInf_le hbdd_S ⟨y, hy1, rfl⟩

theorem closure_formInf_eq [Nontrivial H] [CompleteSpace H] {q : SemiboundedForm H}
    (hc : q.IsClosable) (hD : Dense (q.domain : Set H)) :
    q.closure.formInf = q.formInf := by
  rw [formInf_eq_of_hasFormCore (closure_hasFormCore hc) hD]
  unfold formInf
  congr 1
  ext r
  constructor
  · rintro ⟨x, hx1, rfl⟩
    refine ⟨⟨x.1, x.2.1⟩, hx1, ?_⟩
    rw [domRestrict_eval]
    exact closure_eval_eq hc ⟨x.1, x.2.1⟩
  · rintro ⟨x, hx1, rfl⟩
    refine ⟨⟨x.1, x.2, le_closure_domain hc x.2⟩, hx1, ?_⟩
    rw [domRestrict_eval]
    exact (closure_eval_eq hc x).symm

/-! ### Standard closability constructors -/

/-- The quadratic form `q_T(x, y) = ⟪x, T y⟫` associated to a symmetric semibounded operator `T`. -/
def ofSymmetricOperator (T : H →ₗ.[ℂ] H) (hB : T.BddBelow) : SemiboundedForm H where
  domain := T.domain
  toSesq :=
    { toFun := fun x =>
        { toFun := fun y => ⟪(x : H), T y⟫_ℂ
          map_add' := fun y₁ y₂ => by rw [T.map_add, inner_add_right]
          map_smul' := fun c y => by rw [T.map_smul, inner_smul_right]; rfl }
      map_add' := fun x₁ x₂ => by ext y; simp [inner_add_left]
      map_smul' := fun c x => by ext y; simp [inner_smul_left] }
  isHermitian := fun x y => by
    obtain ⟨m, hsym, _⟩ := hB
    simp only [LinearMap.coe_mk, AddHom.coe_mk, inner_conj_symm, hsym y x]
  bddBelow := by
    obtain ⟨m, _, hm⟩ := hB
    exact ⟨m, hm⟩

/-- Every quadratic form induced by a symmetric semibounded operator is closable. -/
theorem ofSymmetricOperator_isClosable (T : H →ₗ.[ℂ] H) (hB : T.BddBelow) :
    (ofSymmetricOperator T hB).IsClosable := by
  set q := ofSymmetricOperator T hB
  intro u hu hzero
  obtain ⟨γ, hγ⟩ := q.exists_coerciveShift
  have hCauchy : CauchySeq (fun n => (⟨u n⟩ : FormSpace q γ hγ)) := hu γ hγ
  suffices hnorm : Tendsto (fun n => ‖(⟨u n⟩ : FormSpace q γ hγ)‖ ^ 2) atTop (𝓝 0) by
    have h2 : Tendsto (fun n => γ * ‖(u n : H)‖ ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := γ)).mul (hzero.norm.pow 2)
    simpa [FormSpace.norm_sq_eq] using hnorm.sub h2
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hM_bdd : ∃ M : ℝ, 0 < M ∧ ∀ n, ‖(⟨u n⟩ : FormSpace q γ hγ)‖ ≤ M := by
    obtain ⟨R, hR⟩ := hCauchy.isBounded_range.subset_closedBall (0 : FormSpace q γ hγ)
    refine ⟨max R 1, by positivity, fun n => ?_⟩
    have hmem : (⟨u n⟩ : FormSpace q γ hγ) ∈ Metric.closedBall 0 R := hR ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left R 1)
  obtain ⟨M, hMpos, hM⟩ := hM_bdd
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hCauchy (ε / (2 * M)) (div_pos hε (by positivity))
  -- Fix `m = N₁`; then `⟪u_n, u_m⟫_q = ⟪u_n, (T + γ) u_m⟫ → 0` as `n → ∞`.
  let w : H := T (u N₁) + (γ : ℂ) • (u N₁ : H)
  have hcross : Tendsto (fun n => (⟪(⟨u n⟩ : FormSpace q γ hγ), (⟨u N₁⟩ : FormSpace q γ hγ)⟫_ℂ).re)
      atTop (𝓝 0) := by
    have heq : ∀ n, ⟪(⟨u n⟩ : FormSpace q γ hγ), (⟨u N₁⟩ : FormSpace q γ hγ)⟫_ℂ =
        ⟪(u n : H), w⟫_ℂ := fun n => by
      rw [FormSpace.inner_def]
      change ⟪(u n : H), T (u N₁)⟫_ℂ + (γ : ℂ) * ⟪(u n : H), (u N₁ : H)⟫_ℂ =
        ⟪(u n : H), T (u N₁) + (γ : ℂ) • (u N₁ : H)⟫_ℂ
      rw [inner_add_right, inner_smul_right]
    simp_rw [heq]
    have hcont : Continuous fun x : H => (⟪x, w⟫_ℂ).re :=
      Complex.continuous_re.comp (continuous_id.inner continuous_const)
    simpa [Function.comp_def] using hcont.tendsto 0 |>.comp hzero
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hcross (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
  have hsplit : ‖(⟨u n⟩ : FormSpace q γ hγ)‖ ^ 2 =
      (⟪(⟨u n⟩ : FormSpace q γ hγ), (⟨u n⟩ : FormSpace q γ hγ) - (⟨u N₁⟩ : FormSpace q γ hγ)⟫_ℂ).re +
      (⟪(⟨u n⟩ : FormSpace q γ hγ), (⟨u N₁⟩ : FormSpace q γ hγ)⟫_ℂ).re := by
    rw [← Complex.add_re, ← inner_add_right, sub_add_cancel]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) (E := FormSpace q γ hγ) ⟨u n⟩).symm
  rw [hsplit]
  have h1 : (⟪(⟨u n⟩ : FormSpace q γ hγ), (⟨u n⟩ : FormSpace q γ hγ) - (⟨u N₁⟩ : FormSpace q γ hγ)⟫_ℂ).re ≤
      M * (ε / (2 * M)) := by
    have hcs := (Complex.re_le_norm _).trans
      (norm_inner_le_norm (𝕜 := ℂ) (⟨u n⟩ : FormSpace q γ hγ)
        ((⟨u n⟩ : FormSpace q γ hγ) - ⟨u N₁⟩))
    have hd : ‖(⟨u n⟩ : FormSpace q γ hγ) - (⟨u N₁⟩ : FormSpace q γ hγ)‖ < ε / (2 * M) := by
      simpa [dist_eq_norm] using hN₁ n (le_trans (le_max_left _ _) hn) N₁ le_rfl
    exact hcs.trans (mul_le_mul (hM n) hd.le (norm_nonneg _) hMpos.le)
  have h2 : (⟪(⟨u n⟩ : FormSpace q γ hγ), (⟨u N₁⟩ : FormSpace q γ hγ)⟫_ℂ).re < ε / 2 := by
    have := hN₂ n (le_trans (le_max_right _ _) hn)
    rw [Real.dist_eq, sub_zero] at this
    exact lt_of_le_of_lt (le_abs_self _) this
  have h1' : M * (ε / (2 * M)) = ε / 2 := by field_simp
  linarith

/-- Nonnegative quadratic form `q_S(x, y) = ⟪S x, S y⟫_K` induced by a partially defined
linear map `S : H →ₗ.[ℂ] K`. -/
def ofLinearPMap (S : H →ₗ.[ℂ] K) : SemiboundedForm H where
  domain := S.domain
  toSesq :=
    { toFun := fun x =>
        { toFun := fun y => ⟪S x, S y⟫_ℂ
          map_add' := fun y₁ y₂ => by rw [S.map_add, inner_add_right]
          map_smul' := fun c y => by rw [S.map_smul, inner_smul_right]; rfl }
      map_add' := fun x₁ x₂ => by ext y; simp [S.map_add, inner_add_left]
      map_smul' := fun c x => by ext y; simp [S.map_smul, inner_smul_left] }
  isHermitian := fun x y => inner_conj_symm _ _
  bddBelow := ⟨0, fun x => by
    change 0 * ‖(x : H)‖ ^ 2 ≤ (⟪S x, S x⟫_ℂ).re
    have hnorm : (⟪S x, S x⟫_ℂ).re = ‖S x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (S x)
    rw [zero_mul, hnorm]
    exact sq_nonneg _⟩

@[simp]
theorem ofLinearPMap_eval (S : H →ₗ.[ℂ] K) (x : S.domain) :
    (ofLinearPMap S).eval x = ‖S x‖ ^ 2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) (S x)

/-- If `S : H →ₗ.[ℂ] K` is closed (and `H, K` are complete), then `q_S(x) = ‖S x‖²` is closed. -/
theorem ofLinearPMap_isClosed [CompleteSpace H] [CompleteSpace K] {S : H →ₗ.[ℂ] K}
    (hS : S.IsClosed) : (ofLinearPMap S).IsClosed := by
  set q := ofLinearPMap S
  have h1 : q.IsCoerciveShift 1 := fun x => by
    have hev : q.eval x = ‖S ⟨x.1, x.2⟩‖ ^ 2 := ofLinearPMap_eval S ⟨x.1, x.2⟩
    rw [one_mul, hev]; linarith [sq_nonneg ‖S ⟨x.1, x.2⟩‖]
  refine ⟨1, h1, ?_⟩
  exact Metric.complete_of_cauchySeq_tendsto fun u hu => by
    let v : ℕ → S.domain := fun n => ⟨(u n).val.1, (u n).val.2⟩
    have hH : CauchySeq (fun n => ((v n : S.domain) : H)) :=
      (FormSpace.toHilbert q 1 h1).uniformContinuous.comp_cauchySeq hu
    have hK : CauchySeq (fun n => S (v n)) := by
      rw [Metric.cauchySeq_iff] at hu ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hu ε hε
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [dist_eq_norm, ← S.map_sub]
      have hd := hN m hm n hn
      rw [dist_eq_norm] at hd
      have hsq : ‖S (v m - v n)‖ ^ 2 ≤ ‖u m - u n‖ ^ 2 := by
        rw [FormSpace.norm_sq_eq]
        change ‖S (v m - v n)‖ ^ 2 ≤
          (ofLinearPMap S).eval (v m - v n) + 1 * ‖((v m : S.domain) : H) - ((v n : S.domain) : H)‖ ^ 2
        rw [ofLinearPMap_eval]
        linarith [sq_nonneg ‖((v m : S.domain) : H) - ((v n : S.domain) : H)‖]
      have hle : ‖S (v m - v n)‖ ≤ ‖u m - u n‖ := by
        nlinarith [norm_nonneg (S (v m - v n)), norm_nonneg (u m - u n)]
      exact lt_of_le_of_lt hle hd
    obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hH
    obtain ⟨y₀, hy₀⟩ := cauchySeq_tendsto_of_complete hK
    have hmem : (x₀, y₀) ∈ S.graph :=
      hS.mem_of_tendsto (hx₀.prodMk_nhds hy₀)
        (Eventually.of_forall fun n => S.mem_graph (v n))
    rw [LinearPMap.mem_graph_iff] at hmem
    obtain ⟨x, hx1, hx2⟩ := hmem
    refine ⟨⟨⟨x.1, x.2⟩⟩, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h1' : Tendsto (fun n => ‖((v n : S.domain) : H) - (x : H)‖ ^ 2) atTop (𝓝 0) := by
      simpa [hx1] using (tendsto_iff_norm_sub_tendsto_zero.mp hx₀).pow 2
    have h2' : Tendsto (fun n => ‖S (v n) - S x‖ ^ 2) atTop (𝓝 0) := by
      simpa [hx2] using (tendsto_iff_norm_sub_tendsto_zero.mp hy₀).pow 2
    have hsum : Tendsto (fun n => ‖u n - ⟨⟨x.1, x.2⟩⟩‖ ^ 2) atTop (𝓝 0) := by
      have h := h2'.add h1'
      have heq : ∀ n, ‖u n - ⟨⟨x.1, x.2⟩⟩‖ ^ 2 =
          ‖S (v n) - S x‖ ^ 2 + ‖((v n : S.domain) : H) - (x : H)‖ ^ 2 := fun n => by
        rw [FormSpace.norm_sq_eq]
        change (ofLinearPMap S).eval (v n - x) + 1 * ‖((v n : S.domain) : H) - (x : H)‖ ^ 2 = _
        rw [ofLinearPMap_eval, S.map_sub, one_mul]
      simpa [heq] using h
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsum (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have hlt := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hlt
    nlinarith [norm_nonneg (u n - ⟨⟨x.1, x.2⟩⟩)]

/-- If `S : H →ₗ.[ℂ] K` is closable, then `q_S(x) = ‖S x‖²` is closable. -/
theorem ofLinearPMap_isClosable [CompleteSpace H] [CompleteSpace K] {S : H →ₗ.[ℂ] K}
    (hS : S.IsClosable) : (ofLinearPMap S).IsClosable := by
  intro u hu hzero
  let v : ℕ → S.domain := fun n => ⟨(u n).1, (u n).2⟩
  have h1 : (ofLinearPMap S).IsCoerciveShift 1 := fun x => by
    have hev : (ofLinearPMap S).eval x = ‖S ⟨x.1, x.2⟩‖ ^ 2 := ofLinearPMap_eval S ⟨x.1, x.2⟩
    rw [one_mul, hev]; linarith [sq_nonneg ‖S ⟨x.1, x.2⟩‖]
  have hCauchy := hu 1 h1
  have hK : CauchySeq (fun n => S (v n)) := by
    rw [Metric.cauchySeq_iff] at hCauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hCauchy ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm, ← S.map_sub]
    have hd := hN m hm n hn
    rw [dist_eq_norm] at hd
    have hsq : ‖S (v m - v n)‖ ^ 2 ≤ ‖(⟨u m⟩ : FormSpace _ 1 h1) - ⟨u n⟩‖ ^ 2 := by
      rw [FormSpace.norm_sq_eq]
      change ‖S (v m - v n)‖ ^ 2 ≤
        (ofLinearPMap S).eval (v m - v n) + 1 * ‖(u m : H) - (u n : H)‖ ^ 2
      rw [ofLinearPMap_eval]
      linarith [sq_nonneg ‖(u m : H) - (u n : H)‖]
    have hle : ‖S (v m - v n)‖ ≤ ‖(⟨u m⟩ : FormSpace _ 1 h1) - ⟨u n⟩‖ := by
      nlinarith [norm_nonneg (S (v m - v n)), norm_nonneg ((⟨u m⟩ : FormSpace _ 1 h1) - ⟨u n⟩)]
    exact lt_of_le_of_lt hle hd
  obtain ⟨y₀, hy₀⟩ := cauchySeq_tendsto_of_complete hK
  have hmem : ((0 : H), y₀) ∈ S.closure.graph := by
    rw [← hS.graph_closure_eq_closure_graph]
    exact S.graph.isClosed_topologicalClosure.mem_of_tendsto (hzero.prodMk_nhds hy₀)
      (Eventually.of_forall fun n => S.graph.le_topologicalClosure (S.mem_graph (v n)))
  have hy0 : y₀ = 0 := S.closure.graph_fst_eq_zero_snd hmem rfl
  rw [hy0] at hy₀
  have hev : ∀ n, (ofLinearPMap S).eval (u n) = ‖S (v n)‖ ^ 2 := fun n => ofLinearPMap_eval S (v n)
  simp_rw [hev]
  simpa using (hy₀.norm.pow 2)

/-- The sum of two closed semibounded forms is closed. -/
theorem IsClosed.add [CompleteSpace H] {q₁ q₂ : SemiboundedForm H}
    (h₁ : q₁.IsClosed) (h₂ : q₂.IsClosed) : (q₁ + q₂).IsClosed := by
  obtain ⟨γ₁, hγ₁⟩ := q₁.exists_coerciveShift
  obtain ⟨γ₂, hγ₂⟩ := q₂.exists_coerciveShift
  have : CompleteSpace (FormSpace q₁ γ₁ hγ₁) := h₁.completeSpace hγ₁
  have : CompleteSpace (FormSpace q₂ γ₂ hγ₂) := h₂.completeSpace hγ₂
  have hγ : (q₁ + q₂).IsCoerciveShift (γ₁ + γ₂) := fun x => by
    rw [add_eval, add_mul]
    have h1x := hγ₁ ⟨x.1, x.2.1⟩
    have h2x := hγ₂ ⟨x.1, x.2.2⟩
    linarith [sq_nonneg ‖(x : H)‖]
  refine ⟨γ₁ + γ₂, hγ, Metric.complete_of_cauchySeq_tendsto fun u hu => ?_⟩
  have h1c : CauchySeq (fun n => (⟨⟨(u n).val.1, (u n).val.2.1⟩⟩ : FormSpace q₁ γ₁ hγ₁)) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have hd := hN m hm n hn
    rw [dist_eq_norm] at hd ⊢
    have hsq : ‖(⟨⟨(u m).val.1, (u m).val.2.1⟩⟩ : FormSpace q₁ γ₁ hγ₁) -
        ⟨⟨(u n).val.1, (u n).val.2.1⟩⟩‖ ^ 2 ≤ ‖u m - u n‖ ^ 2 := by
      rw [FormSpace.norm_sq_eq, FormSpace.norm_sq_eq, add_eval, add_mul]
      let d₁ : q₁.domain := ⟨(u m).val.1 - (u n).val.1, q₁.domain.sub_mem (u m).val.2.1 (u n).val.2.1⟩
      let d₂ : q₂.domain := ⟨(u m).val.1 - (u n).val.1, q₂.domain.sub_mem (u m).val.2.2 (u n).val.2.2⟩
      have h2nn := hγ₂ d₂
      change q₁.eval d₁ + γ₁ * ‖(d₁ : H)‖ ^ 2 ≤
        q₁.eval d₁ + q₂.eval d₂ + (γ₁ * ‖(d₁ : H)‖ ^ 2 + γ₂ * ‖(d₂ : H)‖ ^ 2)
      linarith [sq_nonneg ‖(d₂ : H)‖]
    have hle : ‖(⟨⟨(u m).val.1, (u m).val.2.1⟩⟩ : FormSpace q₁ γ₁ hγ₁) -
        ⟨⟨(u n).val.1, (u n).val.2.1⟩⟩‖ ≤ ‖u m - u n‖ := by
      nlinarith [norm_nonneg ((⟨⟨(u m).val.1, (u m).val.2.1⟩⟩ : FormSpace q₁ γ₁ hγ₁) -
        ⟨⟨(u n).val.1, (u n).val.2.1⟩⟩), norm_nonneg (u m - u n)]
    exact lt_of_le_of_lt hle hd
  have h2c : CauchySeq (fun n => (⟨⟨(u n).val.1, (u n).val.2.2⟩⟩ : FormSpace q₂ γ₂ hγ₂)) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have hd := hN m hm n hn
    rw [dist_eq_norm] at hd ⊢
    have hsq : ‖(⟨⟨(u m).val.1, (u m).val.2.2⟩⟩ : FormSpace q₂ γ₂ hγ₂) -
        ⟨⟨(u n).val.1, (u n).val.2.2⟩⟩‖ ^ 2 ≤ ‖u m - u n‖ ^ 2 := by
      rw [FormSpace.norm_sq_eq, FormSpace.norm_sq_eq, add_eval, add_mul]
      let d₁ : q₁.domain := ⟨(u m).val.1 - (u n).val.1, q₁.domain.sub_mem (u m).val.2.1 (u n).val.2.1⟩
      let d₂ : q₂.domain := ⟨(u m).val.1 - (u n).val.1, q₂.domain.sub_mem (u m).val.2.2 (u n).val.2.2⟩
      have h1nn := hγ₁ d₁
      change q₂.eval d₂ + γ₂ * ‖(d₂ : H)‖ ^ 2 ≤
        q₁.eval d₁ + q₂.eval d₂ + (γ₁ * ‖(d₁ : H)‖ ^ 2 + γ₂ * ‖(d₂ : H)‖ ^ 2)
      linarith [sq_nonneg ‖(d₁ : H)‖]
    have hle : ‖(⟨⟨(u m).val.1, (u m).val.2.2⟩⟩ : FormSpace q₂ γ₂ hγ₂) -
        ⟨⟨(u n).val.1, (u n).val.2.2⟩⟩‖ ≤ ‖u m - u n‖ := by
      nlinarith [norm_nonneg ((⟨⟨(u m).val.1, (u m).val.2.2⟩⟩ : FormSpace q₂ γ₂ hγ₂) -
        ⟨⟨(u n).val.1, (u n).val.2.2⟩⟩), norm_nonneg (u m - u n)]
    exact lt_of_le_of_lt hle hd
  obtain ⟨x₁, hx₁⟩ := cauchySeq_tendsto_of_complete h1c
  obtain ⟨x₂, hx₂⟩ := cauchySeq_tendsto_of_complete h2c
  have hH1 : Tendsto (fun n => ((u n).val : H)) atTop (𝓝 (x₁.val : H)) :=
    (FormSpace.toHilbert q₁ γ₁ hγ₁).continuous.tendsto x₁ |>.comp hx₁
  have hH2 : Tendsto (fun n => ((u n).val : H)) atTop (𝓝 (x₂.val : H)) :=
    (FormSpace.toHilbert q₂ γ₂ hγ₂).continuous.tendsto x₂ |>.comp hx₂
  have hxeq : (x₁.val : H) = (x₂.val : H) := tendsto_nhds_unique hH1 hH2
  let x : FormSpace (q₁ + q₂) (γ₁ + γ₂) hγ := ⟨⟨x₁.val.1, x₁.val.2, hxeq ▸ x₂.val.2⟩⟩
  refine ⟨x, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1n : Tendsto (fun n => ‖(⟨⟨(u n).val.1, (u n).val.2.1⟩⟩ : FormSpace q₁ γ₁ hγ₁) - x₁‖ ^ 2)
      atTop (𝓝 0) := by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hx₁).pow 2
  have h2n : Tendsto (fun n => ‖(⟨⟨(u n).val.1, (u n).val.2.2⟩⟩ : FormSpace q₂ γ₂ hγ₂) - x₂‖ ^ 2)
      atTop (𝓝 0) := by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hx₂).pow 2
  have hsum : Tendsto (fun n => ‖u n - x‖ ^ 2) atTop (𝓝 0) := by
    have h := h1n.add h2n
    have heq : ∀ n, ‖u n - x‖ ^ 2 =
        ‖(⟨⟨(u n).val.1, (u n).val.2.1⟩⟩ : FormSpace q₁ γ₁ hγ₁) - x₁‖ ^ 2 +
        ‖(⟨⟨(u n).val.1, (u n).val.2.2⟩⟩ : FormSpace q₂ γ₂ hγ₂) - x₂‖ ^ 2 := fun n => by
      rw [FormSpace.norm_sq_eq, FormSpace.norm_sq_eq, FormSpace.norm_sq_eq, add_eval, add_mul]
      let d₁ : q₁.domain := ⟨(u n).val.1 - x₁.val.1, q₁.domain.sub_mem (u n).val.2.1 x₁.val.2⟩
      let d₂' : q₂.domain :=
        ⟨(u n).val.1 - x₁.val.1, q₂.domain.sub_mem (u n).val.2.2 (hxeq ▸ x₂.val.2)⟩
      let d₂ : q₂.domain := ⟨(u n).val.1 - x₂.val.1, q₂.domain.sub_mem (u n).val.2.2 x₂.val.2⟩
      have h2eq : q₂.eval d₂' = q₂.eval d₂ := by
        congr 1; exact Subtype.ext (by simp [d₂', d₂, hxeq])
      have h2norm : ‖(u n).val.1 - x₁.val.1‖ = ‖(u n).val.1 - x₂.val.1‖ := by rw [hxeq]
      change q₁.eval d₁ + q₂.eval d₂' +
        (γ₁ * ‖(u n).val.1 - x₁.val.1‖ ^ 2 + γ₂ * ‖(u n).val.1 - x₁.val.1‖ ^ 2) =
        q₁.eval d₁ + γ₁ * ‖(u n).val.1 - x₁.val.1‖ ^ 2 +
        (q₂.eval d₂ + γ₂ * ‖(u n).val.1 - x₂.val.1‖ ^ 2)
      rw [h2eq, h2norm]
      ring
    simpa [heq] using h
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsum.sqrt

/-- The sum of two closable semibounded forms is closable. -/
theorem IsClosable.add [CompleteSpace H] {q₁ q₂ : SemiboundedForm H}
    (h₁ : q₁.IsClosable) (h₂ : q₂.IsClosable) : (q₁ + q₂).IsClosable := by
  intro u hu hzero
  obtain ⟨γ₁, hγ₁⟩ := q₁.exists_coerciveShift
  obtain ⟨γ₂, hγ₂⟩ := q₂.exists_coerciveShift
  have hγ : (q₁ + q₂).IsCoerciveShift (γ₁ + γ₂) := fun x => by
    rw [add_eval, add_mul]
    linarith [hγ₁ ⟨x.1, x.2.1⟩, hγ₂ ⟨x.1, x.2.2⟩, sq_nonneg ‖(x : H)‖]
  have huc := hu (γ₁ + γ₂) hγ
  have h1c : CauchySeq (fun n => (⟨⟨(u n).1, (u n).2.1⟩⟩ : FormSpace q₁ γ₁ hγ₁)) := by
    rw [Metric.cauchySeq_iff] at huc ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := huc ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have hd := hN m hm n hn
    rw [dist_eq_norm] at hd ⊢
    have hsq : ‖(⟨⟨(u m).1, (u m).2.1⟩⟩ : FormSpace q₁ γ₁ hγ₁) -
        ⟨⟨(u n).1, (u n).2.1⟩⟩‖ ^ 2 ≤
        ‖(⟨u m⟩ : FormSpace (q₁ + q₂) (γ₁ + γ₂) hγ) - ⟨u n⟩‖ ^ 2 := by
      rw [FormSpace.norm_sq_eq, FormSpace.norm_sq_eq, add_eval, add_mul]
      let d₁ : q₁.domain := ⟨(u m).1 - (u n).1, q₁.domain.sub_mem (u m).2.1 (u n).2.1⟩
      let d₂ : q₂.domain := ⟨(u m).1 - (u n).1, q₂.domain.sub_mem (u m).2.2 (u n).2.2⟩
      have h2nn := hγ₂ d₂
      change q₁.eval d₁ + γ₁ * ‖(d₁ : H)‖ ^ 2 ≤
        q₁.eval d₁ + q₂.eval d₂ + (γ₁ * ‖(d₁ : H)‖ ^ 2 + γ₂ * ‖(d₂ : H)‖ ^ 2)
      linarith [sq_nonneg ‖(d₂ : H)‖]
    have hle : ‖(⟨⟨(u m).1, (u m).2.1⟩⟩ : FormSpace q₁ γ₁ hγ₁) -
        ⟨⟨(u n).1, (u n).2.1⟩⟩‖ ≤
        ‖(⟨u m⟩ : FormSpace (q₁ + q₂) (γ₁ + γ₂) hγ) - ⟨u n⟩‖ := by
      nlinarith [norm_nonneg ((⟨⟨(u m).1, (u m).2.1⟩⟩ : FormSpace q₁ γ₁ hγ₁) -
        ⟨⟨(u n).1, (u n).2.1⟩⟩),
        norm_nonneg ((⟨u m⟩ : FormSpace (q₁ + q₂) (γ₁ + γ₂) hγ) - ⟨u n⟩)]
    exact lt_of_le_of_lt hle hd
  have h2c : CauchySeq (fun n => (⟨⟨(u n).1, (u n).2.2⟩⟩ : FormSpace q₂ γ₂ hγ₂)) := by
    rw [Metric.cauchySeq_iff] at huc ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := huc ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have hd := hN m hm n hn
    rw [dist_eq_norm] at hd ⊢
    have hsq : ‖(⟨⟨(u m).1, (u m).2.2⟩⟩ : FormSpace q₂ γ₂ hγ₂) -
        ⟨⟨(u n).1, (u n).2.2⟩⟩‖ ^ 2 ≤
        ‖(⟨u m⟩ : FormSpace (q₁ + q₂) (γ₁ + γ₂) hγ) - ⟨u n⟩‖ ^ 2 := by
      rw [FormSpace.norm_sq_eq, FormSpace.norm_sq_eq, add_eval, add_mul]
      let d₁ : q₁.domain := ⟨(u m).1 - (u n).1, q₁.domain.sub_mem (u m).2.1 (u n).2.1⟩
      let d₂ : q₂.domain := ⟨(u m).1 - (u n).1, q₂.domain.sub_mem (u m).2.2 (u n).2.2⟩
      have h1nn := hγ₁ d₁
      change q₂.eval d₂ + γ₂ * ‖(d₂ : H)‖ ^ 2 ≤
        q₁.eval d₁ + q₂.eval d₂ + (γ₁ * ‖(d₁ : H)‖ ^ 2 + γ₂ * ‖(d₂ : H)‖ ^ 2)
      linarith [sq_nonneg ‖(d₁ : H)‖]
    have hle : ‖(⟨⟨(u m).1, (u m).2.2⟩⟩ : FormSpace q₂ γ₂ hγ₂) -
        ⟨⟨(u n).1, (u n).2.2⟩⟩‖ ≤
        ‖(⟨u m⟩ : FormSpace (q₁ + q₂) (γ₁ + γ₂) hγ) - ⟨u n⟩‖ := by
      nlinarith [norm_nonneg ((⟨⟨(u m).1, (u m).2.2⟩⟩ : FormSpace q₂ γ₂ hγ₂) -
        ⟨⟨(u n).1, (u n).2.2⟩⟩),
        norm_nonneg ((⟨u m⟩ : FormSpace (q₁ + q₂) (γ₁ + γ₂) hγ) - ⟨u n⟩)]
    exact lt_of_le_of_lt hle hd
  have ht1 := h₁ (fun n => ⟨(u n).1, (u n).2.1⟩) ((isFormCauchy_iff_of_shift hγ₁).mpr h1c) hzero
  have ht2 := h₂ (fun n => ⟨(u n).1, (u n).2.2⟩) ((isFormCauchy_iff_of_shift hγ₂).mpr h2c) hzero
  simpa [add_eval] using ht1.add ht2

end SemiboundedForm

end PauliFierzUV.Foundations.Operators
