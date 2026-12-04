import PauliFierzUV.Foundations.Operators.ResolventSpectrum
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Perturbation Theory for Unbounded Self-Adjoint Operators

This file proves the core perturbation and essential self-adjointness theorems for unbounded
operators on a complex Hilbert space `H`:

- `IsRelativelyBounded`: relative operator boundedness `‖B x‖ ≤ a ‖A x‖ + b ‖x‖`.
- `isSemiboundedBelow_of_resolvent_Iio`: a self-adjoint operator whose resolvent set contains
  `(-∞, m₀)` is semibounded below by `m₀` (elementary C*-algebraic proof via `cfc_nonneg`).
- **Kato–Rellich Theorem (`katoRellich`, `katoRellichOp`, `katoRellich_hasCore`,
  `katoRellich_isSemiboundedBelow`)**: symmetric perturbations with relative bound `a < 1`
  preserve self-adjointness, operator domain, operator cores, and semiboundedness with lower bound
  `m - (b + a |m|) / (1 - a)`.
- **Kato–Rellich Continuation (`katoRellichContinuation`)**: self-adjointness, domain equality,
  and core preservation for `H₀ + t V` (`t ∈ [0, 1]`) under an arbitrary finite relative bound
  combined with a uniform a priori estimate `‖H₀ x‖ ≤ C (‖(H₀ + t V) x‖ + ‖x‖)`.
- **Nelson's Commutator Theorem (`nelsonCommutator`, `nelsonCommutator_of_core`)**:
  essential self-adjointness of a symmetric operator `A` dominated by a comparison operator `N ≥ 0`
  with commutator form bound `‖⟪A x, N x⟫ - ⟪N x, A x⟫‖ ≤ d Re ⟪x, N x⟫`.
-/

noncomputable section

open scoped InnerProductSpace ComplexConjugate CStarAlgebra
open Filter Topology

namespace PauliFierzUV.Foundations.Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Relative Operator Boundedness -/

/-- `B` is relatively `A`-bounded with constants `(a, b)` if `D(A) ≤ D(B)` and
`‖B x‖ ≤ a ‖A x‖ + b ‖x‖` for all `x ∈ D(A)`. -/
def IsRelativelyBounded (B A : H →ₗ.[ℂ] H) (a b : ℝ) : Prop :=
  ∃ hdom : A.domain ≤ B.domain, 0 ≤ a ∧ 0 ≤ b ∧
    ∀ x : A.domain, ‖B ⟨x.1, hdom x.2⟩‖ ≤ a * ‖A x‖ + b * ‖(x : H)‖

/-! ### Semiboundedness from a Real Resolvent Ray -/

/-- If `T` is self-adjoint and every real `r < m₀` lies in `operatorResolventSet T`,
then `T` is semibounded below by `m₀`. -/
theorem isSemiboundedBelow_of_resolvent_Iio {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) {m₀ : ℝ}
    (hres : ∀ r : ℝ, r < m₀ → (r : ℂ) ∈ operatorResolventSet T) :
    T.IsSemiboundedBelow m₀ := by
  have hsym : T.IsSymmetric := isSelfAdjoint_isSymmetric hT
  refine ⟨hsym, fun x => ?_⟩
  -- For every `a₀ < m₀`, `a₀ * ‖x‖² ≤ Re ⟪x, T x⟫`!
  have hlt_all : ∀ a₀ : ℝ, a₀ < m₀ → a₀ * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), T x⟫_ℂ).re := by
    intro a₀ ha₀
    have ha₀_res : (a₀ : ℂ) ∈ operatorResolventSet T := hres a₀ ha₀
    set R : H →L[ℂ] H := resolvent T (a₀ : ℂ)
    have hRsa : IsSelfAdjoint R := resolvent_real_isSelfAdjoint hT ha₀_res
    -- Every `r ∈ spectrum ℝ R` is nonnegative (otherwise `a₀ + r⁻¹ < a₀ < m₀` lies in `realSpectrum T`)
    have hspec_nn : ∀ r ∈ spectrum ℝ R, 0 ≤ r := by
      intro r hr
      by_contra hneg
      push Not at hneg
      set lam : ℝ := a₀ + r⁻¹
      have hlam_lt : lam < a₀ := by
        have : r⁻¹ < 0 := inv_lt_zero.mpr hneg
        dsimp [lam]; linarith
      have hlam_mem : lam ∈ realSpectrum T := by
        rw [mem_realSpectrum_iff_inv_mem_real_spectrum_resolvent ha₀_res hlam_lt.ne]
        have heq : (lam - a₀)⁻¹ = r := by dsimp [lam]; simp [inv_inv]
        rwa [heq]
      exact hlam_mem (hres lam (lt_trans hlam_lt ha₀))
    have hRnn : 0 ≤ R := by
      rw [← cfc_id ℝ R]
      exact cfc_nonneg hspec_nn
    set y : H := T x - (a₀ : ℂ) • (x : H)
    have hRy : R y = (x : H) := resolvent_subScalar_apply ha₀_res x
    have hpos : 0 ≤ (⟪y, R y⟫_ℂ).re :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hRnn).re_inner_nonneg_right y
    rw [hRy] at hpos
    have hexp : (⟪T x - (a₀ : ℂ) • (x : H), (x : H)⟫_ℂ).re =
        (⟪(x : H), T x⟫_ℂ).re - a₀ * ‖(x : H)‖ ^ 2 := by
      have hxx : (⟪(x : H), (x : H)⟫_ℂ).re = ‖(x : H)‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (x : H)
      rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal, Complex.sub_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hxx, hsym x x]
    rw [hexp] at hpos
    linarith
  by_cases hx0 : (x : H) = 0
  · rw [hx0, norm_zero, sq, mul_zero, mul_zero, inner_zero_left, Complex.zero_re]
  · by_contra hlt
    push Not at hlt
    have hnx : 0 < ‖(x : H)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
    set q : ℝ := (⟪(x : H), T x⟫_ℂ).re / ‖(x : H)‖ ^ 2
    have hq_lt : q < m₀ := (div_lt_iff₀ hnx).mpr hlt
    set a₀ : ℝ := (q + m₀) / 2
    have ha₀_lt : a₀ < m₀ := by dsimp [a₀]; linarith
    have ha₀_gt : q < a₀ := by dsimp [a₀]; linarith
    have hle := hlt_all a₀ ha₀_lt
    have hgt : (⟪(x : H), T x⟫_ℂ).re < a₀ * ‖(x : H)‖ ^ 2 := by
      have := (div_lt_iff₀ hnx).mp ha₀_gt
      exact this
    linarith

/-! ### Kato–Rellich Theorem -/

omit [CompleteSpace H] in
private lemma add_isSymmetric {A B : H →ₗ.[ℂ] H} (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    (A + B).IsSymmetric := fun x y => by
  have hxA : (x : H) ∈ A.domain := x.2.1
  have hxB : (x : H) ∈ B.domain := x.2.2
  have hyA : (y : H) ∈ A.domain := y.2.1
  have hyB : (y : H) ∈ B.domain := y.2.2
  have h1 : (A + B) x = A ⟨x.1, hxA⟩ + B ⟨x.1, hxB⟩ := rfl
  have h2 : (A + B) y = A ⟨y.1, hyA⟩ + B ⟨y.1, hyB⟩ := rfl
  rw [h1, h2, inner_add_left, inner_add_right, hA ⟨x.1, hxA⟩ ⟨y.1, hyA⟩, hB ⟨x.1, hxB⟩ ⟨y.1, hyB⟩]

omit [CompleteSpace H] in
private lemma pythagoras_sub_imag {A : H →ₗ.[ℂ] H} (hA : A.IsSymmetric) (μ : ℝ) (x : A.domain) :
    ‖A x - ((μ : ℂ) * Complex.I) • (x : H)‖ ^ 2 = ‖A x‖ ^ 2 + μ ^ 2 * ‖(x : H)‖ ^ 2 := by
  have h1 := hA.norm_subScalar_sq ((μ : ℂ) * Complex.I) x
  simpa [LinearPMap.subScalar] using h1

/-- **Kato–Rellich Theorem**: if `A` is self-adjoint, `B` is symmetric with `D(A) ≤ D(B)` and
`‖B x‖ ≤ a ‖A x‖ + b ‖x‖` for some `0 ≤ a < 1` and `0 ≤ b`, then `A + B` is self-adjoint on
`D(A + B) = D(A)`. -/
theorem katoRellich {A : SelfAdjointOperator H} {B : H →ₗ.[ℂ] H}
    (hBsym : B.IsSymmetric) (hdom : A.toPMap.domain ≤ B.domain)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b)
    (hrel : ∀ x : A.toPMap.domain, ‖B ⟨x.1, hdom x.2⟩‖ ≤ a * ‖A.toPMap x‖ + b * ‖(x : H)‖) :
    IsSelfAdjoint (A.toPMap + B) ∧ (A.toPMap + B).domain = A.toPMap.domain := by
  have hdom_eq : (A.toPMap + B).domain = A.toPMap.domain := inf_eq_left.mpr hdom
  refine ⟨?_, hdom_eq⟩
  -- Choose `μ > 0` with `a + b / μ < 1`!
  set μ : ℝ := max 1 (2 * b / (1 - a) + 1)
  have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hμ_big : a + b / μ < 1 := by
    have h1 : 2 * b / (1 - a) < μ := by linarith [le_max_right 1 (2 * b / (1 - a) + 1)]
    have h2 : b / μ < 1 - a := by
      rw [div_lt_iff₀ hμ_pos]
      have h3 : 2 * b < μ * (1 - a) := by
        have := (div_lt_iff₀ (sub_pos.mpr ha1)).mp h1
        linarith
      linarith
    linarith
  -- Show `range((A + B) - z) = ⊤` for any `z = (ν : ℂ) * I` with `|ν| = μ`!
  have hrange : ∀ ν : ℝ, |ν| = μ →
      LinearMap.range ((A.toPMap + B).subScalar ((ν : ℂ) * Complex.I)).toFun = ⊤ := by
    intro ν hν
    have hν_ne : ν ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hν; linarith
    set z : ℂ := (ν : ℂ) * Complex.I
    have hz_res : z ∈ operatorResolventSet A.toPMap :=
      (mem_operatorResolventSet_of_im_ne_zero A.isSelfAdjoint (by simp [z, hν_ne])).1
    set R : H →L[ℂ] H := resolvent A.toPMap z
    -- Bounded operator `K := B ∘ R` with `‖K‖ ≤ a + b / μ < 1`!
    let K : H →L[ℂ] H :=
      LinearMap.mkContinuous
        { toFun := fun y => B ⟨R y, hdom (resolvent_mem_domain hz_res y)⟩
          map_add' := fun y₁ y₂ => by
            have hmk : (⟨R (y₁ + y₂), hdom (resolvent_mem_domain hz_res (y₁ + y₂))⟩ : B.domain) =
                ⟨R y₁, hdom (resolvent_mem_domain hz_res y₁)⟩ +
                ⟨R y₂, hdom (resolvent_mem_domain hz_res y₂)⟩ := Subtype.ext (map_add R y₁ y₂)
            rw [hmk, B.map_add]
          map_smul' := fun c y => by
            have hmk : (⟨R (c • y), hdom (resolvent_mem_domain hz_res (c • y))⟩ : B.domain) =
                c • ⟨R y, hdom (resolvent_mem_domain hz_res y)⟩ := Subtype.ext (map_smul R c y)
            rw [hmk, B.map_smul, RingHom.id_apply] }
        (a + b / μ) fun y => by
          set x : A.toPMap.domain := ⟨R y, resolvent_mem_domain hz_res y⟩
          have hAx : A.toPMap x - z • (x : H) = y := subScalar_resolvent_apply hz_res y
          have hpyth := pythagoras_sub_imag A.isSymmetric ν x
          rw [hAx] at hpyth
          have hA_le : ‖A.toPMap x‖ ≤ ‖y‖ := by
            have : ‖A.toPMap x‖ ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith [sq_nonneg ν, sq_nonneg ‖(x : H)‖]
            nlinarith [norm_nonneg (A.toPMap x), norm_nonneg y]
          have hx_le : ‖(x : H)‖ ≤ μ⁻¹ * ‖y‖ := by
            have hμ2 : μ ^ 2 * ‖(x : H)‖ ^ 2 ≤ ‖y‖ ^ 2 := by
              have hν2 : ν ^ 2 = μ ^ 2 := by rw [← sq_abs ν, hν]
              nlinarith [sq_nonneg ‖A.toPMap x‖]
            have h1 : (μ * ‖(x : H)‖) ^ 2 ≤ ‖y‖ ^ 2 := by rwa [mul_pow]
            have h2 : μ * ‖(x : H)‖ ≤ ‖y‖ := by nlinarith [norm_nonneg (x : H), norm_nonneg y]
            rw [inv_mul_eq_div, le_div_iff₀' hμ_pos]
            exact h2
          calc ‖B ⟨x.1, hdom x.2⟩‖
              ≤ a * ‖A.toPMap x‖ + b * ‖(x : H)‖ := hrel x
            _ ≤ a * ‖y‖ + b * (μ⁻¹ * ‖y‖) := add_le_add
                (mul_le_mul_of_nonneg_left hA_le ha0)
                (mul_le_mul_of_nonneg_left hx_le hb)
            _ = (a + b / μ) * ‖y‖ := by simp [div_eq_mul_inv]; ring
    have hK_lt : ‖K‖ < 1 :=
      lt_of_le_of_lt (LinearMap.mkContinuous_norm_le _ (by positivity) _) hμ_big
    set U := Units.oneSub (-K) (by simpa using hK_lt)
    rw [Submodule.eq_top_iff']
    intro f
    set y : H := (↑U⁻¹ : H →L[ℂ] H) f
    have hUy : y + K y = f := by
      have h1 := congrArg (fun L : H →L[ℂ] H => L f) U.mul_inv
      have hval : (↑U : H →L[ℂ] H) = 1 + K := by change 1 - (-K) = 1 + K; abel
      rw [hval] at h1
      simpa using h1
    have hRy_mem : R y ∈ (A.toPMap + B).domain :=
      ⟨resolvent_mem_domain hz_res y, hdom (resolvent_mem_domain hz_res y)⟩
    refine ⟨⟨R y, hRy_mem⟩, ?_⟩
    change (A.toPMap ⟨R y, resolvent_mem_domain hz_res y⟩ +
        B ⟨R y, hdom (resolvent_mem_domain hz_res y)⟩) - z • R y = f
    have hAy : A.toPMap ⟨R y, resolvent_mem_domain hz_res y⟩ - z • R y = y :=
      subScalar_resolvent_apply hz_res y
    calc (A.toPMap ⟨R y, resolvent_mem_domain hz_res y⟩ +
            B ⟨R y, hdom (resolvent_mem_domain hz_res y)⟩) - z • R y
        = (A.toPMap ⟨R y, resolvent_mem_domain hz_res y⟩ - z • R y) + K y := by
          change _ = _ + B ⟨R y, hdom (resolvent_mem_domain hz_res y)⟩
          abel
      _ = y + K y := by rw [hAy]
      _ = f := hUy
  refine isSelfAdjoint_of_range_subScalar_pm_I (add_isSymmetric A.isSymmetric hBsym) hμ_pos.ne'
    (hrange μ (abs_of_pos hμ_pos)) ?_
  have hneg : (-(μ * Complex.I) : ℂ) = (((-μ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [hneg]
  exact hrange (-μ) (by rw [abs_neg, abs_of_pos hμ_pos])

/-- Bundled `SelfAdjointOperator` for the Kato–Rellich sum `A + B`. -/
def katoRellichOp (A : SelfAdjointOperator H) (B : H →ₗ.[ℂ] H)
    (hBsym : B.IsSymmetric) (hdom : A.toPMap.domain ≤ B.domain)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b)
    (hrel : ∀ x : A.toPMap.domain, ‖B ⟨x.1, hdom x.2⟩‖ ≤ a * ‖A.toPMap x‖ + b * ‖(x : H)‖) :
    SelfAdjointOperator H where
  toPMap := A.toPMap + B
  isSelfAdjoint := (katoRellich hBsym hdom ha0 ha1 hb hrel).1

/-- **Kato–Rellich Core Preservation**: every operator core of `A` is an operator core of `A + B`. -/
theorem katoRellich_hasCore {A : SelfAdjointOperator H} {B : H →ₗ.[ℂ] H}
    (hBsym : B.IsSymmetric) (hdom : A.toPMap.domain ≤ B.domain)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b)
    (hrel : ∀ x : A.toPMap.domain, ‖B ⟨x.1, hdom x.2⟩‖ ≤ a * ‖A.toPMap x‖ + b * ‖(x : H)‖)
    {D : Submodule ℂ H} (hcore : A.toPMap.HasCore D) :
    (A.toPMap + B).HasCore D := by
  obtain ⟨hSA, hdom_eq⟩ := katoRellich hBsym hdom ha0 ha1 hb hrel
  exact (hasCore_iff_of_domain_eq A.isClosed hSA.isClosed hdom_eq.symm D).mp hcore

/-- **Kato–Rellich Semiboundedness Preservation**: if `A ≥ m`, then
`A + B ≥ m - (b + a * |m|) / (1 - a)`. -/
theorem katoRellich_isSemiboundedBelow {A : SelfAdjointOperator H} {B : H →ₗ.[ℂ] H}
    (hBsym : B.IsSymmetric) (hdom : A.toPMap.domain ≤ B.domain)
    {m a b : ℝ} (hAm : A.toPMap.IsSemiboundedBelow m)
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b)
    (hrel : ∀ x : A.toPMap.domain, ‖B ⟨x.1, hdom x.2⟩‖ ≤ a * ‖A.toPMap x‖ + b * ‖(x : H)‖) :
    (A.toPMap + B).IsSemiboundedBelow (m - (b + a * |m|) / (1 - a)) := by
  have hSA := (katoRellich hBsym hdom ha0 ha1 hb hrel).1
  refine isSemiboundedBelow_of_resolvent_Iio hSA fun r hr => ?_
  have hrm : r < m := by
    have : 0 ≤ (b + a * |m|) / (1 - a) := div_nonneg (by positivity) (sub_pos.mpr ha1).le
    linarith
  set d : ℝ := m - r
  have hd_pos : 0 < d := sub_pos.mpr hrm
  have hr_resA : (r : ℂ) ∈ operatorResolventSet A.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound A.isSelfAdjoint hAm hrm).1
  set R : H →L[ℂ] H := resolvent A.toPMap (r : ℂ)
  -- Check `c := a + (b + a * |m|) / d < 1`!
  set c : ℝ := a + (b + a * |m|) / d
  have hc_lt : c < 1 := by
    have h1 : (b + a * |m|) / (1 - a) < d := by dsimp [d]; linarith
    have h2 : b + a * |m| < d * (1 - a) := by
      have := (div_lt_iff₀ (sub_pos.mpr ha1)).mp h1; linarith
    have h3 : (b + a * |m|) / d < 1 - a := (div_lt_iff₀ hd_pos).mpr (by linarith)
    dsimp [c]; linarith
  -- Bounded `K := B ∘ R` with `‖K‖ ≤ c < 1`!
  let K : H →L[ℂ] H :=
    LinearMap.mkContinuous
      { toFun := fun y => B ⟨R y, hdom (resolvent_mem_domain hr_resA y)⟩
        map_add' := fun y₁ y₂ => by
          have hmk : (⟨R (y₁ + y₂), hdom (resolvent_mem_domain hr_resA (y₁ + y₂))⟩ : B.domain) =
              ⟨R y₁, hdom (resolvent_mem_domain hr_resA y₁)⟩ +
              ⟨R y₂, hdom (resolvent_mem_domain hr_resA y₂)⟩ := Subtype.ext (map_add R y₁ y₂)
          rw [hmk, B.map_add]
        map_smul' := fun s y => by
          have hmk : (⟨R (s • y), hdom (resolvent_mem_domain hr_resA (s • y))⟩ : B.domain) =
              s • ⟨R y, hdom (resolvent_mem_domain hr_resA y)⟩ := Subtype.ext (map_smul R s y)
          rw [hmk, B.map_smul, RingHom.id_apply] }
      c fun y => by
        set x : A.toPMap.domain := ⟨R y, resolvent_mem_domain hr_resA y⟩
        have hAx : A.toPMap x - (r : ℂ) • (x : H) = y := subScalar_resolvent_apply hr_resA y
        -- `y = (A x - m x) + d x`, with `Re ⟪A x - m x, x⟫ ≥ 0`!
        have hsplit : y = (A.toPMap x - (m : ℂ) • (x : H)) + (d : ℂ) • (x : H) := by
          rw [← hAx]
          have : (d : ℂ) = (m : ℂ) - (r : ℂ) := by dsimp [d]; push_cast; ring
          rw [this, sub_smul]; abel
        have hsq : ‖A.toPMap x - (m : ℂ) • (x : H)‖ ^ 2 + d ^ 2 * ‖(x : H)‖ ^ 2 ≤ ‖y‖ ^ 2 := by
          rw [hsplit, norm_add_sq (𝕜 := ℂ), norm_smul, Complex.norm_real,
            Real.norm_of_nonneg hd_pos.le, mul_pow]
          have hre : 0 ≤ RCLike.re ⟪A.toPMap x - (m : ℂ) • (x : H), (d : ℂ) • (x : H)⟫_ℂ := by
            change 0 ≤ (⟪A.toPMap x - (m : ℂ) • (x : H), (d : ℂ) • (x : H)⟫_ℂ).re
            have hxx : (⟪(x : H), (x : H)⟫_ℂ).re = ‖(x : H)‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (x : H)
            rw [inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero, inner_sub_left, inner_smul_left, Complex.conj_ofReal,
              Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
              sub_zero, hxx, A.isSymmetric x x]
            have := hAm.2 x
            nlinarith
          linarith
        have hAm_le : ‖A.toPMap x - (m : ℂ) • (x : H)‖ ≤ ‖y‖ := by
          have : ‖A.toPMap x - (m : ℂ) • (x : H)‖ ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith [sq_nonneg d, sq_nonneg ‖(x : H)‖]
          nlinarith [norm_nonneg (A.toPMap x - (m : ℂ) • (x : H)), norm_nonneg y]
        have hx_le : ‖(x : H)‖ ≤ d⁻¹ * ‖y‖ := by
          have h1 : (d * ‖(x : H)‖) ^ 2 ≤ ‖y‖ ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg ‖A.toPMap x - (m : ℂ) • (x : H)‖]
          have h2 : d * ‖(x : H)‖ ≤ ‖y‖ := by nlinarith [norm_nonneg (x : H), norm_nonneg y]
          rw [inv_mul_eq_div, le_div_iff₀' hd_pos]
          exact h2
        have hA_le : ‖A.toPMap x‖ ≤ ‖y‖ + |m| * (d⁻¹ * ‖y‖) := by
          have htri : A.toPMap x = (A.toPMap x - (m : ℂ) • (x : H)) + (m : ℂ) • (x : H) := by abel
          calc ‖A.toPMap x‖
              ≤ ‖A.toPMap x - (m : ℂ) • (x : H)‖ + ‖(m : ℂ) • (x : H)‖ := by
                conv_lhs => rw [htri]
                exact norm_add_le _ _
            _ = ‖A.toPMap x - (m : ℂ) • (x : H)‖ + |m| * ‖(x : H)‖ := by
                rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
            _ ≤ ‖y‖ + |m| * (d⁻¹ * ‖y‖) := add_le_add hAm_le (mul_le_mul_of_nonneg_left hx_le (abs_nonneg m))
        calc ‖B ⟨x.1, hdom x.2⟩‖
            ≤ a * ‖A.toPMap x‖ + b * ‖(x : H)‖ := hrel x
          _ ≤ a * (‖y‖ + |m| * (d⁻¹ * ‖y‖)) + b * (d⁻¹ * ‖y‖) := add_le_add
              (mul_le_mul_of_nonneg_left hA_le ha0)
              (mul_le_mul_of_nonneg_left hx_le hb)
          _ = c * ‖y‖ := by dsimp [c]; simp [div_eq_mul_inv]; ring
  have hK_lt : ‖K‖ < 1 := lt_of_le_of_lt (LinearMap.mkContinuous_norm_le _ (by positivity) _) hc_lt
  set U := Units.oneSub (-K) (by simpa using hK_lt)
  have hU_val : (↑U : H →L[ℂ] H) = 1 + K := by change 1 - (-K) = 1 + K; abel
  refine ⟨R ∘L (↑U⁻¹ : H →L[ℂ] H), fun f => ?_, fun x => ?_⟩
  · set y : H := (↑U⁻¹ : H →L[ℂ] H) f
    have hUy : y + K y = f := by
      have h1 := congrArg (fun L : H →L[ℂ] H => L f) U.mul_inv
      rw [hU_val] at h1
      simpa using h1
    have hmem : R y ∈ (A.toPMap + B).domain :=
      ⟨resolvent_mem_domain hr_resA y, hdom (resolvent_mem_domain hr_resA y)⟩
    refine ⟨hmem, ?_⟩
    change (A.toPMap ⟨R y, resolvent_mem_domain hr_resA y⟩ +
        B ⟨R y, hdom (resolvent_mem_domain hr_resA y)⟩) - (r : ℂ) • R y = f
    have hAy : A.toPMap ⟨R y, resolvent_mem_domain hr_resA y⟩ - (r : ℂ) • R y = y :=
      subScalar_resolvent_apply hr_resA y
    calc (A.toPMap ⟨R y, resolvent_mem_domain hr_resA y⟩ +
            B ⟨R y, hdom (resolvent_mem_domain hr_resA y)⟩) - (r : ℂ) • R y
        = (A.toPMap ⟨R y, resolvent_mem_domain hr_resA y⟩ - (r : ℂ) • R y) + K y := by
          change _ = _ + B ⟨R y, hdom (resolvent_mem_domain hr_resA y)⟩; abel
      _ = y + K y := by rw [hAy]
      _ = f := hUy
  · set y : H := A.toPMap ⟨x.1, x.2.1⟩ - (r : ℂ) • (x : H)
    have hRy : R y = (x : H) := resolvent_subScalar_apply hr_resA ⟨x.1, x.2.1⟩
    have hKy : K y = B ⟨x.1, x.2.2⟩ := by
      change B ⟨R y, hdom (resolvent_mem_domain hr_resA y)⟩ = B ⟨x.1, x.2.2⟩
      congr 1; exact Subtype.ext hRy
    have hsum : (A.toPMap + B) x - (r : ℂ) • (x : H) = (↑U : H →L[ℂ] H) y := by
      rw [hU_val]
      change (A.toPMap ⟨x.1, x.2.1⟩ + B ⟨x.1, x.2.2⟩) - (r : ℂ) • (x : H) = y + K y
      rw [hKy]; dsimp [y]; abel
    change R ((↑U⁻¹ : H →L[ℂ] H) ((A.toPMap + B) x - (r : ℂ) • (x : H))) = (x : H)
    rw [hsum]
    have h2 : (↑U⁻¹ : H →L[ℂ] H) ((↑U : H →L[ℂ] H) y) = y := by
      have h1 : (↑U⁻¹ : H →L[ℂ] H) * (↑U : H →L[ℂ] H) = 1 := U.inv_mul
      exact congrArg (fun L : H →L[ℂ] H => L y) h1
    rw [h2, hRy]

/-! ### Kato–Rellich Continuation Along a One-Parameter Family -/

/-- **Kato–Rellich Continuation Theorem**: suppose `H₀` is self-adjoint, `V` is symmetric with
`D(H₀) ≤ D(V)` and `‖V x‖ ≤ M ‖H₀ x‖ + M₀ ‖x‖` (with ANY finite `M, M₀ ≥ 0`), and we have the
uniform a priori bound `‖H₀ x‖ ≤ C (‖(H₀ + t V) x‖ + ‖x‖)` for all `t ∈ [0, 1]` and `x ∈ D(H₀)`.
Then `H₀ + V` is self-adjoint on `D(H₀ + V) = D(H₀)`, and every core of `H₀` is a core of
`H₀ + V`. -/
theorem katoRellichContinuation {H₀ : SelfAdjointOperator H} {V : H →ₗ.[ℂ] H}
    (hVsym : V.IsSymmetric) (hdom : H₀.toPMap.domain ≤ V.domain)
    {M M₀ C : ℝ} (hM : 0 ≤ M) (hM₀ : 0 ≤ M₀) (hC : 0 ≤ C)
    (hV_bdd : ∀ x : H₀.toPMap.domain, ‖V ⟨x.1, hdom x.2⟩‖ ≤ M * ‖H₀.toPMap x‖ + M₀ * ‖(x : H)‖)
    (hapriori : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : H₀.toPMap.domain,
      ‖H₀.toPMap x‖ ≤ C * (‖H₀.toPMap x + (t : ℂ) • V ⟨x.1, hdom x.2⟩‖ + ‖(x : H)‖)) :
    IsSelfAdjoint (H₀.toPMap + V) ∧
    (H₀.toPMap + V).domain = H₀.toPMap.domain ∧
    (∀ D : Submodule ℂ H, H₀.toPMap.HasCore D → (H₀.toPMap + V).HasCore D) := by
  -- Choose `N : ℕ` with `N ≥ 1` and `(M * C) / N < 1 / 2`!
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * M * C + 1)
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN.le
  set δ : ℝ := ((N : ℝ))⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr hN_pos
  have hδMC : δ * M * C < 1 / 2 := by
    dsimp [δ]
    rw [inv_mul_eq_div, div_mul_eq_mul_div, div_lt_iff₀ hN_pos]
    linarith
  -- Helper: real scalar multiple of a symmetric `LinearPMap` is symmetric!
  have hsmul_sym : ∀ r : ℝ, ((r : ℂ) • V).IsSymmetric := fun r x y => by
    change ⟪(r : ℂ) • V x, (y : H)⟫_ℂ = ⟪(x : H), (r : ℂ) • V y⟫_ℂ
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, hVsym x y]
  -- Induct on `k ≤ N` that `H_k := H₀ + ((k / N : ℝ) : ℂ) • V` is self-adjoint on `D(H₀)`!
  have hstep : ∀ k : ℕ, k ≤ N →
      IsSelfAdjoint (H₀.toPMap + (((k : ℝ) / (N : ℝ) : ℝ) : ℂ) • V) ∧
      (H₀.toPMap + (((k : ℝ) / (N : ℝ) : ℝ) : ℂ) • V).domain = H₀.toPMap.domain := by
    intro k hk
    induction k with
    | zero =>
      have heq : H₀.toPMap + (((0 : ℕ) / (N : ℝ) : ℝ) : ℂ) • V = H₀.toPMap := by
        refine LinearPMap.ext ?_ ?_
        · exact inf_eq_left.mpr hdom
        · intro x hx₁ hx₂
          change H₀.toPMap ⟨x, hx₁.1⟩ + (((0 : ℕ) / (N : ℝ) : ℝ) : ℂ) • V ⟨x, hx₁.2⟩ = H₀.toPMap ⟨x, hx₂⟩
          simp
      rw [heq]
      exact ⟨H₀.isSelfAdjoint, rfl⟩
    | succ k ih =>
      have hk' : k ≤ N := Nat.le_of_succ_le hk
      obtain ⟨hSA_k, hdom_k⟩ := ih hk'
      set tk : ℝ := (k : ℝ) / (N : ℝ)
      have htk_mem : tk ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hk')⟩
      let Hk : SelfAdjointOperator H := ⟨H₀.toPMap + (tk : ℂ) • V, hSA_k⟩
      have hHk_dom : Hk.toPMap.domain ≤ ((δ : ℂ) • V).domain := hdom_k ▸ hdom
      have hrel_step : ∀ x : Hk.toPMap.domain,
          ‖((δ : ℂ) • V) ⟨x.1, hHk_dom x.2⟩‖ ≤
            (δ * M * C) * ‖Hk.toPMap x‖ + (δ * M * C + δ * M₀) * ‖(x : H)‖ := by
        intro x
        have hx0 : x.1 ∈ H₀.toPMap.domain := hdom_k ▸ x.2
        have hHk_val : Hk.toPMap x = H₀.toPMap ⟨x.1, hx0⟩ + (tk : ℂ) • V ⟨x.1, hdom hx0⟩ := rfl
        have hap := hapriori tk htk_mem ⟨x.1, hx0⟩
        rw [← hHk_val] at hap
        have hVb := hV_bdd ⟨x.1, hx0⟩
        change ‖(δ : ℂ) • V ⟨x.1, hdom hx0⟩‖ ≤ _
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
        calc δ * ‖V ⟨x.1, hdom hx0⟩‖
            ≤ δ * (M * ‖H₀.toPMap ⟨x.1, hx0⟩‖ + M₀ * ‖(x : H)‖) :=
              mul_le_mul_of_nonneg_left hVb hδ_pos.le
          _ ≤ δ * (M * (C * (‖Hk.toPMap x‖ + ‖(x : H)‖)) + M₀ * ‖(x : H)‖) := by gcongr
          _ = (δ * M * C) * ‖Hk.toPMap x‖ + (δ * M * C + δ * M₀) * ‖(x : H)‖ := by ring
      have hKR := katoRellich (hsmul_sym δ) hHk_dom (by positivity) (by linarith) (by positivity) hrel_step
      -- Identify `Hk + δ • V = H₀ + ((k + 1) / N) • V`!
      have heq_next : Hk.toPMap + (δ : ℂ) • V =
          H₀.toPMap + ((((k + 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) • V := by
        refine LinearPMap.ext ?_ ?_
        · rw [hKR.2, hdom_k]
          exact (inf_eq_left.mpr hdom).symm
        · intro x hx₁ hx₂
          have hx0 : x ∈ H₀.toPMap.domain := hx₂.1
          change (H₀.toPMap ⟨x, hx₁.1.1⟩ + (tk : ℂ) • V ⟨x, hx₁.1.2⟩) +
              (δ : ℂ) • V ⟨x, hx₁.2⟩ =
            H₀.toPMap ⟨x, hx₂.1⟩ + ((((k + 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) • V ⟨x, hx₂.2⟩
          rw [add_assoc, ← add_smul]
          congr 2
          dsimp [tk, δ]
          push_cast
          field_simp [hN_pos.ne']
      rw [← heq_next]
      exact ⟨hKR.1, hKR.2.trans hdom_k⟩
  -- Specialize at `k = N` (`N / N = 1`)!
  obtain ⟨hSA_N, hdom_N⟩ := hstep N le_rfl
  have heq_one : H₀.toPMap + (((N : ℝ) / (N : ℝ) : ℝ) : ℂ) • V = H₀.toPMap + V := by
    refine LinearPMap.ext ?_ ?_
    · rw [hdom_N]; exact (inf_eq_left.mpr hdom).symm
    · intro x hx₁ hx₂
      have hdiv : (((N : ℝ) / (N : ℝ) : ℝ) : ℂ) = 1 := by rw [div_self hN_pos.ne', Complex.ofReal_one]
      have h1 : (H₀.toPMap + (((N : ℝ) / (N : ℝ) : ℝ) : ℂ) • V) ⟨x, hx₁⟩ =
          H₀.toPMap ⟨x, hx₂.1⟩ + (((N : ℝ) / (N : ℝ) : ℝ) : ℂ) • V ⟨x, hx₂.2⟩ := rfl
      rw [h1, hdiv, one_smul]
      rfl
  rw [heq_one] at hSA_N hdom_N
  refine ⟨hSA_N, hdom_N, fun D hcore => ?_⟩
  exact (hasCore_iff_of_domain_eq H₀.isClosed hSA_N.isClosed hdom_N.symm D).mp hcore

/-! ### Nelson's Commutator Theorem -/

/-- **Nelson's Commutator Theorem (on `D(N)`)**: if `N ≥ 0` is self-adjoint, `A` is symmetric with
`D(N) ≤ D(A)`, and `‖⟪A x, N x⟫ - ⟪N x, A x⟫‖ ≤ d * Re ⟪x, N x⟫` for all `x ∈ D(N)` (`d ≥ 0`),
then `A|_{D(N)}` is essentially self-adjoint. -/
theorem nelsonCommutator {N : SelfAdjointOperator H} {A : H →ₗ.[ℂ] H}
    (hN0 : N.toPMap.IsSemiboundedBelow 0) (hAsym : A.IsSymmetric)
    (hdom : N.toPMap.domain ≤ A.domain) {d : ℝ} (hd : 0 ≤ d)
    (hcomm : ∀ x : N.toPMap.domain,
      ‖⟪A ⟨x.1, hdom x.2⟩, N.toPMap x⟫_ℂ - ⟪N.toPMap x, A ⟨x.1, hdom x.2⟩⟫_ℂ‖ ≤
        d * (⟪(x : H), N.toPMap x⟫_ℂ).re) :
    (A.domRestrict N.toPMap.domain).IsEssentiallySelfAdjoint := by
  set T : H →ₗ.[ℂ] H := A.domRestrict N.toPMap.domain
  have hT_dom : T.domain = N.toPMap.domain := inf_eq_left.mpr hdom
  have hT_dense : T.IsDenselyDefined := by
    change Dense (T.domain : Set H)
    rw [hT_dom]
    exact N.dense_domain
  have hT_sym : T.IsSymmetric := fun x y =>
    hAsym ⟨x.1, hdom (hT_dom ▸ x.2)⟩ ⟨y.1, hdom (hT_dom ▸ y.2)⟩
  set μ : ℝ := d / 2 + 1
  have hμ_pos : 0 < μ := by dsimp [μ]; linarith
  have hresN : ((-1 : ℝ) : ℂ) ∈ operatorResolventSet N.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound N.isSelfAdjoint hN0 (by norm_num)).1
  -- Show `range(T - (ν * I))` is dense whenever `|ν| = μ > d / 2`!
  have hdense : ∀ ν : ℝ, |ν| = μ →
      Dense (LinearMap.range (T.subScalar ((ν : ℂ) * Complex.I)).toFun : Set H) := by
    intro ν hν
    rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe]
    suffices htop : (LinearMap.range (T.subScalar ((ν : ℂ) * Complex.I)).toFun).topologicalClosure = ⊤ by
      rw [htop]; rfl
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro ψ hψ
    -- Test with `u := (N + 1)⁻¹ ψ ∈ D(N)`, so `ψ = N u + u`!
    set u : N.toPMap.domain := ⟨resolvent N.toPMap ((-1 : ℝ) : ℂ) ψ, resolvent_mem_domain hresN ψ⟩
    have hψ_eq : ψ = N.toPMap u + (u : H) := by
      have h1 : N.toPMap u - ((-1 : ℝ) : ℂ) • (u : H) = ψ := subScalar_resolvent_apply hresN ψ
      rw [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, sub_neg_eq_add] at h1
      exact h1.symm
    have hψ_orth : ⟪ψ, A ⟨u.1, hdom u.2⟩ - ((ν : ℂ) * Complex.I) • (u : H)⟫_ℂ = 0 := by
      have huT : (u : H) ∈ T.domain := hT_dom.symm.le u.2
      exact (Submodule.mem_orthogonal' _ ψ).mp hψ _ ⟨⟨u.1, huT⟩, rfl⟩
    rw [inner_sub_right, inner_smul_right, sub_eq_zero] at hψ_orth
    -- Compute `⟪ψ, u⟫ = Re ⟪u, N u⟫ + ‖u‖²` (real and nonnegative!)
    have hNu_real : (⟪(u : H), N.toPMap u⟫_ℂ).im = 0 := by
      have hconj : starRingEnd ℂ ⟪(u : H), N.toPMap u⟫_ℂ = ⟪(u : H), N.toPMap u⟫_ℂ := by
        rw [inner_conj_symm]; exact N.isSymmetric u u
      exact Complex.conj_eq_iff_im.mp hconj
    have hψu_eq : ⟪ψ, (u : H)⟫_ℂ = (((⟪(u : H), N.toPMap u⟫_ℂ).re + ‖(u : H)‖ ^ 2 : ℝ) : ℂ) := by
      rw [hψ_eq, inner_add_left, N.isSymmetric u u, Complex.ofReal_add]
      congr 1
      · apply Complex.ext <;> simp [hNu_real]
      · simp [inner_self_eq_norm_sq_to_K]
    -- Identity: `⟪ψ, A u⟫ - ⟪A u, ψ⟫ = ⟪N u, A u⟫ - ⟪A u, N u⟫`!
    have hdiff_id : ⟪ψ, A ⟨u.1, hdom u.2⟩⟫_ℂ - ⟪A ⟨u.1, hdom u.2⟩, ψ⟫_ℂ =
        ⟪N.toPMap u, A ⟨u.1, hdom u.2⟩⟫_ℂ - ⟪A ⟨u.1, hdom u.2⟩, N.toPMap u⟫_ℂ := by
      rw [hψ_eq, inner_add_left, inner_add_right]
      have hsym_u : ⟪(u : H), A ⟨u.1, hdom u.2⟩⟫_ℂ = ⟪A ⟨u.1, hdom u.2⟩, (u : H)⟫_ℂ :=
        (hAsym ⟨u.1, hdom u.2⟩ ⟨u.1, hdom u.2⟩).symm
      rw [hsym_u]; ring
    -- Meanwhile from `hψ_orth`: `⟪ψ, A u⟫ - ⟪A u, ψ⟫ = 2 * ν * I * (Re ⟪u, N u⟫ + ‖u‖²)`!
    have hdiff_lhs : ⟪ψ, A ⟨u.1, hdom u.2⟩⟫_ℂ - ⟪A ⟨u.1, hdom u.2⟩, ψ⟫_ℂ =
        ((2 * ν * ((⟪(u : H), N.toPMap u⟫_ℂ).re + ‖(u : H)‖ ^ 2) : ℝ) : ℂ) * Complex.I := by
      rw [← inner_conj_symm (A ⟨u.1, hdom u.2⟩) ψ, hψ_orth, hψu_eq]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    -- Take norms: `2 μ (Re ⟪u, N u⟫ + ‖u‖²) ≤ d * Re ⟪u, N u⟫`!
    have hNu_nn : 0 ≤ (⟪(u : H), N.toPMap u⟫_ℂ).re := by simpa [zero_mul] using hN0.2 u
    have hnorm_lhs : ‖⟪ψ, A ⟨u.1, hdom u.2⟩⟫_ℂ - ⟪A ⟨u.1, hdom u.2⟩, ψ⟫_ℂ‖ =
        2 * μ * ((⟪(u : H), N.toPMap u⟫_ℂ).re + ‖(u : H)‖ ^ 2) := by
      rw [hdiff_lhs, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hν,
        abs_of_nonneg (add_nonneg hNu_nn (sq_nonneg _))]
    have hnorm_rhs : ‖⟪N.toPMap u, A ⟨u.1, hdom u.2⟩⟫_ℂ - ⟪A ⟨u.1, hdom u.2⟩, N.toPMap u⟫_ℂ‖ ≤
        d * (⟪(u : H), N.toPMap u⟫_ℂ).re := by
      rw [← norm_neg, neg_sub]
      exact hcomm u
    have hineq : 2 * μ * ((⟪(u : H), N.toPMap u⟫_ℂ).re + ‖(u : H)‖ ^ 2) ≤
        d * (⟪(u : H), N.toPMap u⟫_ℂ).re := by
      rw [← hnorm_lhs, hdiff_id]
      exact hnorm_rhs
    have hu0 : (u : H) = 0 := by
      have hsq0 : ‖(u : H)‖ ^ 2 ≤ 0 := by dsimp [μ] at hineq; nlinarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))
    exact resolvent_injective hresN (hu0.trans (map_zero _).symm)
  refine isEssentiallySelfAdjoint_of_dense_range_pm_I hT_dense hT_sym hμ_pos.ne'
    (hdense μ (abs_of_pos hμ_pos)) ?_
  have hneg : (-(μ * Complex.I) : ℂ) = (((-μ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [hneg]
  exact hdense (-μ) (by rw [abs_neg, abs_of_pos hμ_pos])

/-- **Nelson's Commutator Theorem (Core Version)**: if `N ≥ 0` is self-adjoint with operator core
`D`, `A` is symmetric with `D(N) ≤ D(A)` and `‖A x‖ ≤ c₁ ‖N x‖ + c₂ ‖x‖` on `D(N)`, and the
commutator bound `‖⟪A x, N x⟫ - ⟪N x, A x⟫‖ ≤ d * Re ⟪x, N x⟫` holds on the core `D`, then
`A|_D` is essentially self-adjoint (and its closure equals the closure of `A|_{D(N)}`). -/
theorem nelsonCommutator_of_core {N : SelfAdjointOperator H} {A : H →ₗ.[ℂ] H}
    (hN0 : N.toPMap.IsSemiboundedBelow 0) (hAsym : A.IsSymmetric)
    (hdom : N.toPMap.domain ≤ A.domain)
    {D : Submodule ℂ H} (hcore : N.toPMap.HasCore D)
    {c₁ c₂ d : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hd : 0 ≤ d)
    (hAbdd : ∀ x : N.toPMap.domain, ‖A ⟨x.1, hdom x.2⟩‖ ≤ c₁ * ‖N.toPMap x‖ + c₂ * ‖(x : H)‖)
    (hcomm : ∀ x : D,
      ‖⟪A ⟨x.1, hdom (hcore.le_domain x.2)⟩, N.toPMap ⟨x.1, hcore.le_domain x.2⟩⟫_ℂ -
        ⟪N.toPMap ⟨x.1, hcore.le_domain x.2⟩, A ⟨x.1, hdom (hcore.le_domain x.2)⟩⟫_ℂ‖ ≤
        d * (⟪(x : H), N.toPMap ⟨x.1, hcore.le_domain x.2⟩⟫_ℂ).re) :
    (A.domRestrict D).IsEssentiallySelfAdjoint ∧
    (A.domRestrict D).closure = (A.domRestrict N.toPMap.domain).closure := by
  -- Helper: given any `x ∈ D(N)`, produce a sequence `u_n ∈ D` converging to `x` in `N`-graph norm AND `A`-graph norm!
  have hseq_approx : ∀ x : N.toPMap.domain,
      ∃ (u : ℕ → H) (hu_mem : ∀ n, u n ∈ D),
        Tendsto u atTop (nhds (x : H)) ∧
        Tendsto (fun n => N.toPMap ⟨u n, hcore.le_domain (hu_mem n)⟩) atTop (nhds (N.toPMap x)) ∧
        Tendsto (fun n => A ⟨u n, hdom (hcore.le_domain (hu_mem n))⟩) atTop (nhds (A ⟨x.1, hdom x.2⟩)) := by
    intro x
    have hclN : (N.toPMap.domRestrict D).IsClosable :=
      N.isClosed.isClosable.leIsClosable LinearPMap.domRestrict_le
    have hmem_cl : ((x : H), N.toPMap x) ∈ _root_.closure ((N.toPMap.domRestrict D).graph : Set (H × H)) := by
      have h1 : ((x : H), N.toPMap x) ∈ (N.toPMap.domRestrict D).closure.graph := by
        rw [hcore.closure_eq]; exact N.toPMap.mem_graph x
      rw [← hclN.graph_closure_eq_closure_graph] at h1
      exact h1
    have hex : ∀ n : ℕ, ∃ u : H, ∃ hu : u ∈ D,
        ‖u - (x : H)‖ < ((n : ℝ) + 1)⁻¹ ∧
        ‖N.toPMap ⟨u, hcore.le_domain hu⟩ - N.toPMap x‖ < ((n : ℝ) + 1)⁻¹ := fun n => by
      obtain ⟨⟨u, v⟩, huv, hdist⟩ := Metric.mem_closure_iff.mp hmem_cl ((n : ℝ) + 1)⁻¹ (by positivity)
      rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at huv
      obtain ⟨xu, rfl, rfl⟩ := huv
      have hxuD : (xu : H) ∈ D := xu.2.1
      have hval : (N.toPMap.domRestrict D) xu = N.toPMap ⟨xu.1, hcore.le_domain hxuD⟩ :=
        (LinearPMap.domRestrict_le : N.toPMap.domRestrict D ≤ N.toPMap).2 rfl
      rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm, hval] at hdist
      exact ⟨xu.1, hxuD, by simpa [norm_sub_rev] using hdist.1, by simpa [norm_sub_rev] using hdist.2⟩
    choose u hu_mem hu_dist hNu_dist using hex
    have hu_x : Tendsto u atTop (nhds (x : H)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M, hM⟩ := exists_nat_gt ε⁻¹
      refine ⟨M, fun n hn => ?_⟩
      rw [dist_eq_norm]
      calc ‖u n - (x : H)‖ < ((n : ℝ) + 1)⁻¹ := hu_dist n
        _ < ε := by
            rw [inv_lt_comm₀ (by positivity) hε]
            have : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
    have hu_Nx : Tendsto (fun n => N.toPMap ⟨u n, hcore.le_domain (hu_mem n)⟩) atTop (nhds (N.toPMap x)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M, hM⟩ := exists_nat_gt ε⁻¹
      refine ⟨M, fun n hn => ?_⟩
      rw [dist_eq_norm]
      calc ‖N.toPMap ⟨u n, hcore.le_domain (hu_mem n)⟩ - N.toPMap x‖ < ((n : ℝ) + 1)⁻¹ := hNu_dist n
        _ < ε := by
            rw [inv_lt_comm₀ (by positivity) hε]
            have : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
    have hu_Ax : Tendsto (fun n => A ⟨u n, hdom (hcore.le_domain (hu_mem n))⟩)
        atTop (nhds (A ⟨x.1, hdom x.2⟩)) := by
      rw [Metric.tendsto_atTop] at hu_x hu_Nx ⊢
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := hu_Nx (ε / (2 * (c₁ + 1))) (by positivity)
      obtain ⟨N₂, hN₂⟩ := hu_x (ε / (2 * (c₂ + 1))) (by positivity)
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      rw [dist_eq_norm]
      set dx : N.toPMap.domain := ⟨u n, hcore.le_domain (hu_mem n)⟩ - x
      have hdiff : A ⟨u n, hdom (hcore.le_domain (hu_mem n))⟩ - A ⟨x.1, hdom x.2⟩ =
          A ⟨dx.1, hdom dx.2⟩ := by
        have hmk : (⟨dx.1, hdom dx.2⟩ : A.domain) =
            ⟨u n, hdom (hcore.le_domain (hu_mem n))⟩ - ⟨x.1, hdom x.2⟩ := rfl
        rw [hmk, A.map_sub]
      rw [hdiff]
      have h1 : ‖N.toPMap dx‖ < ε / (2 * (c₁ + 1)) := by
        have := hN₁ n (le_trans (le_max_left _ _) hn)
        rwa [dist_eq_norm, ← N.toPMap.map_sub] at this
      have h2 : ‖(dx : H)‖ < ε / (2 * (c₂ + 1)) := by
        have := hN₂ n (le_trans (le_max_right _ _) hn)
        rwa [dist_eq_norm] at this
      calc ‖A ⟨dx.1, hdom dx.2⟩‖
          ≤ c₁ * ‖N.toPMap dx‖ + c₂ * ‖(dx : H)‖ := hAbdd dx
        _ ≤ (c₁ + 1) * ‖N.toPMap dx‖ + (c₂ + 1) * ‖(dx : H)‖ := by nlinarith [norm_nonneg (N.toPMap dx), norm_nonneg (dx : H)]
        _ < (c₁ + 1) * (ε / (2 * (c₁ + 1))) + (c₂ + 1) * (ε / (2 * (c₂ + 1))) :=
            add_lt_add (mul_lt_mul_of_pos_left h1 (by linarith)) (mul_lt_mul_of_pos_left h2 (by linarith))
        _ = ε := by field_simp [(show c₁ + 1 ≠ 0 by linarith), (show c₂ + 1 ≠ 0 by linarith)]; ring
    exact ⟨u, hu_mem, hu_x, hu_Nx, hu_Ax⟩
  -- 1. Extend the commutator inequality from `D` to ALL of `D(N)` by `N`-graph-norm density!
  have hcomm_full : ∀ x : N.toPMap.domain,
      ‖⟪A ⟨x.1, hdom x.2⟩, N.toPMap x⟫_ℂ - ⟪N.toPMap x, A ⟨x.1, hdom x.2⟩⟫_ℂ‖ ≤
        d * (⟪(x : H), N.toPMap x⟫_ℂ).re := by
    intro x
    obtain ⟨u, hu_mem, hu_x, hu_Nx, hu_Ax⟩ := hseq_approx x
    have hL : Tendsto (fun n =>
        ‖⟪A ⟨u n, hdom (hcore.le_domain (hu_mem n))⟩, N.toPMap ⟨u n, hcore.le_domain (hu_mem n)⟩⟫_ℂ -
          ⟪N.toPMap ⟨u n, hcore.le_domain (hu_mem n)⟩, A ⟨u n, hdom (hcore.le_domain (hu_mem n))⟩⟫_ℂ‖)
        atTop (nhds ‖⟪A ⟨x.1, hdom x.2⟩, N.toPMap x⟫_ℂ - ⟪N.toPMap x, A ⟨x.1, hdom x.2⟩⟫_ℂ‖) :=
      ((hu_Ax.inner hu_Nx).sub (hu_Nx.inner hu_Ax)).norm
    have hR : Tendsto (fun n => d * (⟪u n, N.toPMap ⟨u n, hcore.le_domain (hu_mem n)⟩⟫_ℂ).re)
        atTop (nhds (d * (⟪(x : H), N.toPMap x⟫_ℂ).re)) :=
      tendsto_const_nhds.mul (Complex.continuous_re.continuousAt.tendsto.comp (hu_x.inner hu_Nx))
    exact le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun n => hcomm ⟨u n, hu_mem n⟩)
  -- 2. Apply `nelsonCommutator` to get essential self-adjointness of `A|_{D(N)}`!
  have hesa_N : (A.domRestrict N.toPMap.domain).IsEssentiallySelfAdjoint :=
    nelsonCommutator hN0 hAsym hdom hd hcomm_full
  -- 3. Show `(A.domRestrict D).closure = (A.domRestrict N.toPMap.domain).closure` via graph closures!
  have hD_le_N : A.domRestrict D ≤ A.domRestrict N.toPMap.domain := by
    refine ⟨fun x hx => ⟨hcore.le_domain hx.1, hx.2⟩, fun _ _ hx => ?_⟩
    change A ⟨_, _⟩ = A ⟨_, _⟩
    congr 1; exact Subtype.ext hx
  have hclos_D : (A.domRestrict D).IsClosable := hesa_N.1.leIsClosable hD_le_N
  have hgraph_eq : (A.domRestrict D).graph.topologicalClosure =
      (A.domRestrict N.toPMap.domain).graph.topologicalClosure := by
    apply le_antisymm
    · exact Submodule.topologicalClosure_mono (LinearPMap.le_graph_of_le hD_le_N)
    · change ((A.domRestrict N.toPMap.domain).graph.topologicalClosure : Set (H × H)) ⊆
        ((A.domRestrict D).graph.topologicalClosure : Set (H × H))
      rw [Submodule.topologicalClosure_coe, Submodule.topologicalClosure_coe]
      refine closure_minimal ?_ isClosed_closure
      rintro ⟨x, y⟩ hxy
      rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hxy
      obtain ⟨x', rfl, rfl⟩ := hxy
      obtain ⟨u, hu_mem, hu_x, _, hu_Ax⟩ := hseq_approx ⟨x'.1, x'.2.1⟩
      have hseq_mem : ∀ n, (u n, A ⟨u n, hdom (hcore.le_domain (hu_mem n))⟩) ∈
          ((A.domRestrict D).graph : Set (H × H)) := fun n => by
        rw [SetLike.mem_coe, LinearPMap.mem_graph_iff]
        exact ⟨⟨u n, hu_mem n, hdom (hcore.le_domain (hu_mem n))⟩, rfl, rfl⟩
      exact mem_closure_of_tendsto (hu_x.prodMk_nhds hu_Ax) (Eventually.of_forall hseq_mem)
  have hcl_eq : (A.domRestrict D).closure = (A.domRestrict N.toPMap.domain).closure := by
    apply LinearPMap.eq_of_eq_graph
    rw [← hclos_D.graph_closure_eq_closure_graph, ← hesa_N.1.graph_closure_eq_closure_graph,
      hgraph_eq]
  exact ⟨⟨hclos_D, hcl_eq ▸ hesa_N.2⟩, hcl_eq⟩

end PauliFierzUV.Foundations.Operators
