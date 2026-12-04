import PauliFierzUV.Foundations.Operators.Unbounded
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# Resolvent, Spectrum, and Bottom of the Spectrum for Unbounded Operators

This file develops the spectral theory of unbounded operators `T : H →ₗ.[ℂ] H` on a complex
Hilbert space `H` using Mathlib's `CStarAlgebra (H →L[ℂ] H)` and continuous functional calculus
(without requiring projection-valued measures):
- `operatorResolventSet`, `operatorSpectrum`, `realSpectrum`, `infSpectrum`, `resolvent`,
  `shiftedResolvent`, `rayleighInf`.
- Existence and norm bounds of `resolvent T z` for `z.im ≠ 0` and for `a < m` when `T ≥ m`.
- First resolvent identity, adjoint of the resolvent, and the algebraic Spectral Mapping Theorem
  `z ∈ σ(T) ↔ (z - a)⁻¹ ∈ spectrum ℂ (resolvent T a)`.
- **Spectral Bottom Theorem**: for every semibounded self-adjoint operator `T` on a
  nontrivial Hilbert space `H`, `infSpectrum T ∈ realSpectrum T` (nonempty, attained),
  `infSpectrum T = a + ‖resolvent T a‖⁻¹`, and `infSpectrum T = rayleighInf T`.
- Unitary invariance and positive scaling of the spectrum and its bottom.
-/

noncomputable section

open scoped InnerProductSpace ComplexConjugate LinearPMap CStarAlgebra
open Filter Topology

namespace PauliFierzUV.Foundations.Operators

variable {H H₁ H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-! ### Definitions of resolvent set, spectrum, resolvent, and bottom of spectrum -/

/-- Resolvent set `ρ(T) ⊆ ℂ`: points `z` where `T - zI` admits a bounded two-sided inverse
`R : H →L[ℂ] H`. -/
def operatorResolventSet (T : H →ₗ.[ℂ] H) : Set ℂ :=
  {z : ℂ | ∃ R : H →L[ℂ] H,
    (∀ y : H, ∃ h : R y ∈ T.domain, T ⟨R y, h⟩ - z • R y = y) ∧
    (∀ x : T.domain, R (T x - z • (x : H)) = (x : H))}

/-- Spectrum `σ(T) := ρ(T)ᶜ ⊆ ℂ` of an unbounded operator. -/
def operatorSpectrum (T : H →ₗ.[ℂ] H) : Set ℂ :=
  (operatorResolventSet T)ᶜ

/-- Real spectrum `σ_ℝ(T) := {λ : ℝ | (λ : ℂ) ∈ σ(T)}`. -/
def realSpectrum (T : H →ₗ.[ℂ] H) : Set ℝ :=
  {r : ℝ | (r : ℂ) ∈ operatorSpectrum T}

/-- Bottom of the spectrum `inf σ(T) := sInf (realSpectrum T)`. -/
def infSpectrum (T : H →ₗ.[ℂ] H) : ℝ :=
  sInf (realSpectrum T)

/-- Resolvent operator `(T - zI)⁻¹ : H →L[ℂ] H` for `z ∈ ρ(T)` (junk value `0` outside `ρ(T)`). -/
def resolvent (T : H →ₗ.[ℂ] H) (z : ℂ) : H →L[ℂ] H :=
  open scoped Classical in
  if hz : z ∈ operatorResolventSet T then hz.choose else 0

/-- Shifted resolvent `(T + μI)⁻¹ := resolvent T (-(μ : ℂ))` for `μ : ℝ`. -/
def shiftedResolvent (T : H →ₗ.[ℂ] H) (μ : ℝ) : H →L[ℂ] H :=
  resolvent T (-(μ : ℂ))

/-- Rayleigh / numerical-range infimum on `T.domain`. -/
def rayleighInf (T : H →ₗ.[ℂ] H) : ℝ :=
  sInf {r : ℝ | ∃ x : T.domain, ‖(x : H)‖ = 1 ∧ r = (⟪(x : H), T x⟫_ℂ).re}

/-! ### Basic resolvent API -/

omit [CompleteSpace H] in
theorem resolvent_mem_domain {T : H →ₗ.[ℂ] H} {z : ℂ} (hz : z ∈ operatorResolventSet T) (y : H) :
    resolvent T z y ∈ T.domain := by
  classical
  simpa [resolvent, hz] using (hz.choose_spec.1 y).1

omit [CompleteSpace H] in
theorem subScalar_resolvent_apply {T : H →ₗ.[ℂ] H} {z : ℂ} (hz : z ∈ operatorResolventSet T)
    (y : H) :
    T ⟨resolvent T z y, resolvent_mem_domain hz y⟩ - z • resolvent T z y = y := by
  classical
  have h := (hz.choose_spec.1 y).2
  convert h using 2
  · congr 1
    apply Subtype.ext
    simp [resolvent, hz]
  · simp [resolvent, hz]

omit [CompleteSpace H] in
theorem resolvent_subScalar_apply {T : H →ₗ.[ℂ] H} {z : ℂ} (hz : z ∈ operatorResolventSet T)
    (x : T.domain) :
    resolvent T z (T x - z • (x : H)) = (x : H) := by
  classical
  simpa [resolvent, hz] using hz.choose_spec.2 x

omit [CompleteSpace H] in
theorem resolvent_eq_of_spec {T : H →ₗ.[ℂ] H} {z : ℂ} {R : H →L[ℂ] H}
    (h1 : ∀ y : H, ∃ h : R y ∈ T.domain, T ⟨R y, h⟩ - z • R y = y)
    (h2 : ∀ x : T.domain, R (T x - z • (x : H)) = (x : H)) :
    resolvent T z = R := by
  have hz : z ∈ operatorResolventSet T := ⟨R, h1, h2⟩
  ext y
  obtain ⟨hx, hTx⟩ := h1 y
  have h := resolvent_subScalar_apply hz ⟨R y, hx⟩
  rw [hTx] at h
  exact h

omit [CompleteSpace H] in
theorem resolvent_injective {T : H →ₗ.[ℂ] H} {z : ℂ} (hz : z ∈ operatorResolventSet T) :
    Function.Injective (resolvent T z) := by
  intro y₁ y₂ heq
  have h1 := subScalar_resolvent_apply hz y₁
  have h2 := subScalar_resolvent_apply hz y₂
  rw [← h1, ← h2]
  congr 1
  · congr 1; exact Subtype.ext heq
  · rw [heq]

omit [CompleteSpace H] in
theorem range_resolvent_eq_domain {T : H →ₗ.[ℂ] H} {z : ℂ} (hz : z ∈ operatorResolventSet T) :
    LinearMap.range (resolvent T z).toLinearMap = T.domain := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact resolvent_mem_domain hz y
  · intro hx
    exact ⟨T ⟨x, hx⟩ - z • x, resolvent_subScalar_apply hz ⟨x, hx⟩⟩

omit [CompleteSpace H] in
/-- Consistency with Mathlib's bounded `spectrum ℂ A` for continuous linear maps. -/
theorem operatorResolventSet_toPMap_eq (A : H →L[ℂ] H) :
    operatorResolventSet (A.toPMap ⊤) = resolventSet ℂ A := by
  ext z
  change z ∈ operatorResolventSet (A.toPMap ⊤) ↔ IsUnit (algebraMap ℂ (H →L[ℂ] H) z - A)
  constructor
  · rintro ⟨R, h1, h2⟩
    have hmul1 : (algebraMap ℂ (H →L[ℂ] H) z - A) * (-R) = 1 := by
      ext y
      obtain ⟨_, hy⟩ := h1 y
      have hy' : A (R y) - z • R y = y := hy
      change z • (-R y) - A (-R y) = y
      rw [smul_neg, map_neg, sub_neg_eq_add, neg_add_eq_sub, hy']
    have hmul2 : (-R) * (algebraMap ℂ (H →L[ℂ] H) z - A) = 1 := by
      ext x
      have hx' : R (A x - z • x) = x := h2 ⟨x, Submodule.mem_top⟩
      change -(R (z • x - A x)) = x
      rw [← neg_sub (A x) (z • x), map_neg, neg_neg, hx']
    exact ⟨⟨algebraMap ℂ (H →L[ℂ] H) z - A, -R, hmul1, hmul2⟩, rfl⟩
  · rintro ⟨U, hU⟩
    let R : H →L[ℂ] H := -((U⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)
    refine ⟨R, fun y => ⟨Submodule.mem_top, ?_⟩, fun x => ?_⟩
    · have hmul : (algebraMap ℂ (H →L[ℂ] H) z - A) * ((U⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) = 1 := by
        rw [← hU]; exact U.mul_inv
      have hy : z • ((U⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) y -
          A (((U⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) y) = y := by
        simpa [Algebra.algebraMap_eq_smul_one] using congrArg (fun L : H →L[ℂ] H => L y) hmul
      change A (R y) - z • R y = y
      dsimp only [R]
      rw [neg_apply, map_neg, smul_neg, sub_neg_eq_add, neg_add_eq_sub, hy]
    · have hmul : ((U⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) * (algebraMap ℂ (H →L[ℂ] H) z - A) = 1 := by
        rw [← hU]; exact U.inv_mul
      have hx : ((U⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) (z • (x : H) - A (x : H)) = (x : H) := by
        simpa [Algebra.algebraMap_eq_smul_one] using congrArg (fun L : H →L[ℂ] H => L (x : H)) hmul
      change -(((U⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) (A (x : H) - z • (x : H))) = (x : H)
      rw [← neg_sub (z • (x : H)) (A (x : H)), map_neg, neg_neg, hx]

omit [CompleteSpace H] in
theorem operatorSpectrum_toPMap_eq (A : H →L[ℂ] H) :
    operatorSpectrum (A.toPMap ⊤) = spectrum ℂ A := by
  simp [operatorSpectrum, spectrum, operatorResolventSet_toPMap_eq]

/-! ### Resolvent identities -/

omit [CompleteSpace H] in
/-- First resolvent identity: `R(z) - R(w) = (z - w) • (R(z) ∘L R(w))`. -/
theorem resolvent_sub_resolvent {T : H →ₗ.[ℂ] H} {z w : ℂ}
    (hz : z ∈ operatorResolventSet T) (hw : w ∈ operatorResolventSet T) :
    resolvent T z - resolvent T w = (z - w) • (resolvent T z ∘L resolvent T w) := by
  ext y
  let x : T.domain := ⟨resolvent T w y, resolvent_mem_domain hw y⟩
  have hwx : T x - w • (x : H) = y := subScalar_resolvent_apply hw y
  have h1 : resolvent T z y - resolvent T w y =
      resolvent T z (T x - w • (x : H)) - (x : H) := by rw [hwx]
  have h2 : T x - w • (x : H) = (T x - z • (x : H)) + (z - w) • (x : H) := by
    rw [sub_smul]; abel
  rw [sub_apply, h1, h2, map_add, resolvent_subScalar_apply hz x,
    map_smul, smul_apply, ContinuousLinearMap.comp_apply]
  abel

omit [CompleteSpace H] in
theorem resolvent_commute {T : H →ₗ.[ℂ] H} {z w : ℂ}
    (hz : z ∈ operatorResolventSet T) (hw : w ∈ operatorResolventSet T) :
    resolvent T z ∘L resolvent T w = resolvent T w ∘L resolvent T z := by
  by_cases hzw : z = w
  · rw [hzw]
  have h1 := resolvent_sub_resolvent hz hw
  have h2 := resolvent_sub_resolvent hw hz
  have h3 : (z - w) • (resolvent T z ∘L resolvent T w) =
      (z - w) • (resolvent T w ∘L resolvent T z) := by
    rw [← h1, ← neg_sub (resolvent T w) (resolvent T z), h2, ← neg_smul, neg_sub]
  exact smul_right_injective _ (sub_ne_zero.mpr hzw) h3

theorem resolvent_adjoint {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) {z : ℂ}
    (hz : z ∈ operatorResolventSet T) (hzc : conj z ∈ operatorResolventSet T) :
    (resolvent T z).adjoint = resolvent T (conj z) := by
  have hsym := isSelfAdjoint_isSymmetric hT
  refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  let u : T.domain := ⟨resolvent T z x, resolvent_mem_domain hz x⟩
  let v : T.domain := ⟨resolvent T (conj z) y, resolvent_mem_domain hzc y⟩
  have hu : T u - z • (u : H) = x := subScalar_resolvent_apply hz x
  have hv : T v - conj z • (v : H) = y := subScalar_resolvent_apply hzc y
  calc ⟪resolvent T z x, y⟫_ℂ
      = ⟪(u : H), T v - conj z • (v : H)⟫_ℂ := by rw [hv]
    _ = ⟪(u : H), T v⟫_ℂ - conj z * ⟪(u : H), (v : H)⟫_ℂ := by
        rw [inner_sub_right, inner_smul_right]
    _ = ⟪T u, (v : H)⟫_ℂ - conj z * ⟪(u : H), (v : H)⟫_ℂ := by rw [hsym u v]
    _ = ⟪T u - z • (u : H), (v : H)⟫_ℂ := by rw [inner_sub_left, inner_smul_left]
    _ = ⟪x, resolvent T (conj z) y⟫_ℂ := by rw [hu]

/-! ### Existence of resolvents for self-adjoint operators -/

/-- Helper: constructing a resolvent from closedness, coercivity `c ‖x‖ ≤ ‖(T - z) x‖`, and
dense range of `T - z`. -/
private theorem mem_operatorResolventSet_of_bound_of_dense_range {T : H →ₗ.[ℂ] H}
    (hC : T.IsClosed) {z : ℂ} {c : ℝ} (hc : 0 < c)
    (hbd : ∀ x : T.domain, c * ‖(x : H)‖ ≤ ‖T.subScalar z x‖)
    (hdense : Dense (LinearMap.range (T.subScalar z).toFun : Set H)) :
    z ∈ operatorResolventSet T ∧ ‖resolvent T z‖ ≤ c⁻¹ := by
  have hCz : (T.subScalar z).IsClosed := (subScalar_isClosed_iff z).mpr hC
  have hclosed_range : IsClosed (LinearMap.range (T.subScalar z).toFun : Set H) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u y hu hlim
    choose x hx using hu
    have hCauchy : CauchySeq (fun n => (x n : H)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (c * ε) (mul_pos hc hε)
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [dist_eq_norm]
      have h1 := hbd (x m - x n)
      have hdiff : T.subScalar z (x m - x n) = u m - u n := by
        change (T.subScalar z).toFun (x m - x n) = u m - u n
        rw [map_sub, hx m, hx n]
      rw [hdiff] at h1
      have hdist : ‖u m - u n‖ < c * ε := by simpa [dist_eq_norm] using hN m hm n hn
      exact lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 hdist) hc.le
    obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hCauchy
    have hmem : (x₀, y) ∈ (T.subScalar z).graph :=
      hCz.mem_of_tendsto (hx₀.prodMk_nhds hlim)
        (Eventually.of_forall fun n => by
          rw [SetLike.mem_coe, LinearPMap.mem_graph_iff]
          exact ⟨x n, rfl, hx n⟩)
    rw [LinearPMap.mem_graph_iff] at hmem
    obtain ⟨x', -, hval⟩ := hmem
    exact ⟨x', hval⟩
  have hsurj : Function.Surjective (T.subScalar z).toFun := by
    have htop : (LinearMap.range (T.subScalar z).toFun : Set H) = Set.univ :=
      hclosed_range.closure_eq ▸ hdense.closure_eq
    intro y
    have hy : y ∈ LinearMap.range (T.subScalar z).toFun := by
      rw [← SetLike.mem_coe, htop]; trivial
    exact hy
  have hinj : Function.Injective (T.subScalar z).toFun := by
    intro x₁ x₂ heq
    have h1 : c * ‖(x₁ : H) - (x₂ : H)‖ ≤ ‖(T.subScalar z).toFun (x₁ - x₂)‖ := hbd (x₁ - x₂)
    rw [map_sub, heq, sub_self, norm_zero] at h1
    have h0 : ‖(x₁ : H) - (x₂ : H)‖ = 0 := le_antisymm (by nlinarith) (norm_nonneg _)
    exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp h0))
  let e : T.domain ≃ₗ[ℂ] H := LinearEquiv.ofBijective (T.subScalar z).toFun ⟨hinj, hsurj⟩
  let Rlin : H →ₗ[ℂ] H := T.domain.subtype.comp e.symm.toLinearMap
  have hRbd : ∀ y : H, ‖Rlin y‖ ≤ c⁻¹ * ‖y‖ := fun y => by
    have h1 := hbd (e.symm y)
    have h2 : T.subScalar z (e.symm y) = y := e.apply_symm_apply y
    rw [h2] at h1
    change ‖(e.symm y : H)‖ ≤ c⁻¹ * ‖y‖
    rw [inv_mul_eq_div, le_div_iff₀ hc]
    linarith
  let R : H →L[ℂ] H := Rlin.mkContinuous c⁻¹ hRbd
  have hspec1 : ∀ y : H, ∃ h : R y ∈ T.domain, T ⟨R y, h⟩ - z • R y = y := fun y =>
    ⟨(e.symm y).2, e.apply_symm_apply y⟩
  have hspec2 : ∀ x : T.domain, R (T x - z • (x : H)) = (x : H) := fun x => by
    change ((e.symm (e x) : T.domain) : H) = (x : H)
    rw [e.symm_apply_apply]
  have hReq : resolvent T z = R := resolvent_eq_of_spec hspec1 hspec2
  refine ⟨⟨R, hspec1, hspec2⟩, ?_⟩
  rw [hReq]
  exact ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le) hRbd

/-- For a self-adjoint operator `T`, every `z ∉ ℝ` lies in the resolvent set with
`‖resolvent T z‖ ≤ |z.im|⁻¹`. -/
theorem mem_operatorResolventSet_of_im_ne_zero {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    {z : ℂ} (hz : z.im ≠ 0) :
    z ∈ operatorResolventSet T ∧ ‖resolvent T z‖ ≤ |z.im|⁻¹ := by
  have hsym := isSelfAdjoint_isSymmetric hT
  refine mem_operatorResolventSet_of_bound_of_dense_range hT.isClosed (abs_pos.mpr hz)
    (fun x => hsym.abs_im_mul_norm_le_norm_subScalar z x) ?_
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe]
  suffices htop : (LinearMap.range (T.subScalar z).toFun).topologicalClosure = ⊤ by
    rw [htop]; rfl
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro y hy
  have hy_mem : y ∈ T†.domain := by
    apply LinearPMap.mem_adjoint_domain_of_exists
    refine ⟨conj z • y, fun x => ?_⟩
    have h0 : ⟪y, T x - z • (x : H)⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal' _ y).mp hy _ ⟨x, rfl⟩
    simp only [inner_sub_right, inner_smul_right, sub_eq_zero] at h0
    rw [h0, inner_smul_left, Complex.conj_conj]
  have hy_dom : y ∈ T.domain := by rwa [LinearPMap.isSelfAdjoint_def.mp hT] at hy_mem
  have hy_val : T ⟨y, hy_dom⟩ = conj z • y := by
    have h1 := LinearPMap.adjoint_apply_eq hT.dense_domain ⟨y, hy_mem⟩ (x₀ := conj z • y) fun x => by
      have h0 : ⟪y, T x - z • (x : H)⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal' _ y).mp hy _ ⟨x, rfl⟩
      simp only [inner_sub_right, inner_smul_right, sub_eq_zero] at h0
      change ⟪conj z • y, (x : H)⟫_ℂ = ⟪y, T x⟫_ℂ
      rw [h0, inner_smul_left, Complex.conj_conj]
    have h2 : T† ⟨y, hy_mem⟩ = T ⟨y, hy_dom⟩ := by
      have hSA : T† = T := LinearPMap.isSelfAdjoint_def.mp hT
      exact (LinearPMap.dExt_iff.mp hSA).2 rfl
    exact h2.symm.trans h1
  have hbd := hsym.abs_im_mul_norm_le_norm_subScalar (conj z) ⟨y, hy_dom⟩
  change |(conj z).im| * ‖y‖ ≤ ‖T ⟨y, hy_dom⟩ - conj z • y‖ at hbd
  rw [hy_val, sub_self, norm_zero, Complex.conj_im, abs_neg] at hbd
  have him : 0 < |z.im| := abs_pos.mpr hz
  have hny : ‖y‖ = 0 := le_antisymm (by nlinarith) (norm_nonneg _)
  exact norm_eq_zero.mp hny

theorem im_eq_zero_of_mem_operatorSpectrum {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    {z : ℂ} (hz : z ∈ operatorSpectrum T) : z.im = 0 := by
  by_contra hne
  exact hz (mem_operatorResolventSet_of_im_ne_zero hT hne).1

/-- For a self-adjoint operator `T` bounded below by `m` and any real `a < m`,
`(a : ℂ) ∈ operatorResolventSet T` and `‖resolvent T a‖ ≤ (m - a)⁻¹`. -/
theorem mem_operatorResolventSet_of_lt_lowerBound {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    {m a : ℝ} (hB : T.IsSemiboundedBelow m) (ha : a < m) :
    (a : ℂ) ∈ operatorResolventSet T ∧ ‖resolvent T (a : ℂ)‖ ≤ (m - a)⁻¹ := by
  have hma : 0 < m - a := sub_pos.mpr ha
  refine mem_operatorResolventSet_of_bound_of_dense_range hT.isClosed hma
    (fun x => hB.sub_mul_norm_le_norm_subScalar ha.le x) ?_
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe]
  suffices htop : (LinearMap.range (T.subScalar (a : ℂ)).toFun).topologicalClosure = ⊤ by
    rw [htop]; rfl
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro y hy
  have hy_mem : y ∈ T†.domain := by
    apply LinearPMap.mem_adjoint_domain_of_exists
    refine ⟨(a : ℂ) • y, fun x => ?_⟩
    have h0 : ⟪y, T x - (a : ℂ) • (x : H)⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal' _ y).mp hy _ ⟨x, rfl⟩
    simp only [inner_sub_right, inner_smul_right, sub_eq_zero] at h0
    rw [h0, inner_smul_left, Complex.conj_ofReal]
  have hy_dom : y ∈ T.domain := by rwa [LinearPMap.isSelfAdjoint_def.mp hT] at hy_mem
  have hy_val : T ⟨y, hy_dom⟩ = (a : ℂ) • y := by
    have h1 := LinearPMap.adjoint_apply_eq hT.dense_domain ⟨y, hy_mem⟩ (x₀ := (a : ℂ) • y) fun x => by
      have h0 : ⟪y, T x - (a : ℂ) • (x : H)⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal' _ y).mp hy _ ⟨x, rfl⟩
      simp only [inner_sub_right, inner_smul_right, sub_eq_zero] at h0
      change ⟪(a : ℂ) • y, (x : H)⟫_ℂ = ⟪y, T x⟫_ℂ
      rw [h0, inner_smul_left, Complex.conj_ofReal]
    have h2 : T† ⟨y, hy_mem⟩ = T ⟨y, hy_dom⟩ :=
      (LinearPMap.dExt_iff.mp (LinearPMap.isSelfAdjoint_def.mp hT)).2 rfl
    exact h2.symm.trans h1
  have hbd := hB.sub_mul_norm_le_norm_subScalar ha.le ⟨y, hy_dom⟩
  change (m - a) * ‖y‖ ≤ ‖T ⟨y, hy_dom⟩ - (a : ℂ) • y‖ at hbd
  rw [hy_val, sub_self, norm_zero] at hbd
  exact norm_eq_zero.mp (le_antisymm (by nlinarith) (norm_nonneg _))

theorem resolvent_real_isSelfAdjoint {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    {a : ℝ} (ha : (a : ℂ) ∈ operatorResolventSet T) :
    IsSelfAdjoint (resolvent T (a : ℂ)) := by
  change (resolvent T (a : ℂ)).adjoint = resolvent T (a : ℂ)
  have hconj : conj (a : ℂ) = (a : ℂ) := Complex.conj_ofReal a
  simpa [hconj] using resolvent_adjoint hT ha (hconj.symm ▸ ha)

theorem resolvent_real_isPositive {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    {m a : ℝ} (hB : T.IsSemiboundedBelow m) (ha : a < m) :
    (resolvent T (a : ℂ)).IsPositive := by
  have hres := (mem_operatorResolventSet_of_lt_lowerBound hT hB ha).1
  rw [ContinuousLinearMap.isPositive_def']
  refine ⟨resolvent_real_isSelfAdjoint hT hres, fun y => ?_⟩
  let x : T.domain := ⟨resolvent T (a : ℂ) y, resolvent_mem_domain hres y⟩
  have hx : T x - (a : ℂ) • (x : H) = y := subScalar_resolvent_apply hres y
  change 0 ≤ (⟪resolvent T (a : ℂ) y, y⟫_ℂ).re
  have h1 : ⟪resolvent T (a : ℂ) y, y⟫_ℂ = ⟪(x : H), T x⟫_ℂ - (a : ℂ) * ⟪(x : H), (x : H)⟫_ℂ := by
    change ⟪(x : H), y⟫_ℂ = _
    rw [← hx, inner_sub_right, inner_smul_right]
  have hnorm : (⟪(x : H), (x : H)⟫_ℂ).re = ‖(x : H)‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (x : H)
  rw [h1, Complex.sub_re, Complex.re_ofReal_mul, hnorm]
  have := hB.2 x
  have hma : 0 ≤ m - a := sub_nonneg.mpr ha.le
  nlinarith [sq_nonneg ‖(x : H)‖]

theorem resolvent_real_nonneg {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    {m a : ℝ} (hB : T.IsSemiboundedBelow m) (ha : a < m) :
    0 ≤ resolvent T (a : ℂ) :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (resolvent_real_isPositive hT hB ha)

theorem resolvent_real_norm_pos [Nontrivial H] {T : H →ₗ.[ℂ] H} (_hT : IsSelfAdjoint T)
    {a : ℝ} (ha : (a : ℂ) ∈ operatorResolventSet T) :
    0 < ‖resolvent T (a : ℂ)‖ := by
  obtain ⟨y, hy⟩ := exists_ne (0 : H)
  have hne : resolvent T (a : ℂ) y ≠ 0 := by
    intro h0
    apply hy
    exact resolvent_injective ha (h0.trans (map_zero _).symm)
  have hpos : 0 < ‖resolvent T (a : ℂ) y‖ := norm_pos_iff.mpr hne
  have hle := (resolvent T (a : ℂ)).le_opNorm y
  by_contra hle0
  push Not at hle0
  have h0 : ‖resolvent T (a : ℂ)‖ = 0 := le_antisymm hle0 (norm_nonneg _)
  rw [h0, zero_mul] at hle
  linarith

/-! ### Spectral Mapping Theorem for the Resolvent -/

omit [CompleteSpace H] in
/-- **Algebraic Spectral Mapping Theorem for the Resolvent**: for any `a ∈ ρ(T)` and `z ≠ a`,
`z ∈ ρ(T) ↔ (z - a)⁻¹ ∈ resolventSet ℂ (resolvent T a)`. -/
theorem mem_operatorResolventSet_iff_inv_mem_resolventSet_resolvent {T : H →ₗ.[ℂ] H}
    {a z : ℂ} (ha : a ∈ operatorResolventSet T) (hza : z ≠ a) :
    z ∈ operatorResolventSet T ↔ (z - a)⁻¹ ∈ resolventSet ℂ (resolvent T a) := by
  set R := resolvent T a
  set μ := (z - a)⁻¹
  have hμ0 : μ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hza)
  have hza_eq : z - a = μ⁻¹ := (inv_inv (z - a)).symm
  change z ∈ operatorResolventSet T ↔ IsUnit (algebraMap ℂ (H →L[ℂ] H) μ - R)
  rw [Algebra.algebraMap_eq_smul_one]
  constructor
  · intro hz
    set S := resolvent T z
    let X : H →L[ℂ] H := μ⁻¹ • (1 : H →L[ℂ] H) + (μ ^ 2)⁻¹ • S
    have hres : S - R = μ⁻¹ • (S ∘L R) := by
      simpa [S, R, hza_eq] using resolvent_sub_resolvent hz ha
    have hcomm : S ∘L R = R ∘L S := resolvent_commute hz ha
    have hleft : (μ • (1 : H →L[ℂ] H) - R) * X = 1 := by
      change (μ • (1 : H →L[ℂ] H) - R) ∘L (μ⁻¹ • 1 + (μ ^ 2)⁻¹ • S) = 1
      ext y
      have hres_y : S y - R y = μ⁻¹ • S (R y) := by
        simpa using congrArg (fun L : H →L[ℂ] H => L y) hres
      have hcomm_y : S (R y) = R (S y) := congrArg (fun L : H →L[ℂ] H => L y) hcomm
      simp only [ContinuousLinearMap.comp_apply, sub_apply, add_apply, smul_apply,
        one_apply_eq_self, map_add, map_smul, smul_sub]
      have h1 : μ⁻¹ • (μ • y) = y := by rw [smul_smul, inv_mul_cancel₀ hμ0, one_smul]
      have h2 : (μ ^ 2)⁻¹ • (μ • S y) = μ⁻¹ • S y := by
        rw [smul_smul]; congr 1; field_simp
      have h3 : (μ ^ 2)⁻¹ • R (S y) = μ⁻¹ • (S y - R y) := by
        rw [← hcomm_y, hres_y, smul_smul]; congr 1; field_simp
      rw [h1, h2, h3, smul_sub]
      abel
    have hright : X * (μ • (1 : H →L[ℂ] H) - R) = 1 := by
      change (μ⁻¹ • 1 + (μ ^ 2)⁻¹ • S) ∘L (μ • (1 : H →L[ℂ] H) - R) = 1
      ext y
      have hres_y : S y - R y = μ⁻¹ • S (R y) := by
        simpa using congrArg (fun L : H →L[ℂ] H => L y) hres
      simp only [ContinuousLinearMap.comp_apply, sub_apply, add_apply, smul_apply,
        one_apply_eq_self, map_sub, map_smul, smul_add]
      have h1 : μ • (μ⁻¹ • y) = y := by rw [smul_smul, mul_inv_cancel₀ hμ0, one_smul]
      have h2 : μ • ((μ ^ 2)⁻¹ • S y) = μ⁻¹ • S y := by
        rw [smul_smul]; congr 1; field_simp
      have h3 : (μ ^ 2)⁻¹ • S (R y) = μ⁻¹ • (S y - R y) := by
        rw [hres_y, smul_smul]; congr 1; field_simp
      rw [h1, h2, h3, smul_sub]
      abel
    exact ⟨⟨μ • 1 - R, X, hleft, hright⟩, rfl⟩
  · rintro ⟨U, hU⟩
    let Uinv : H →L[ℂ] H := (U⁻¹ : (H →L[ℂ] H)ˣ)
    have hUleft : (μ • (1 : H →L[ℂ] H) - R) ∘L Uinv = 1 := by
      rw [← hU]; exact U.mul_inv
    have hUright : Uinv ∘L (μ • (1 : H →L[ℂ] H) - R) = 1 := by
      rw [← hU]; exact U.inv_mul
    let S : H →L[ℂ] H := μ • (R ∘L Uinv)
    refine ⟨S, fun y => ?_, fun x => ?_⟩
    · refine ⟨T.domain.smul_mem μ (resolvent_mem_domain ha (Uinv y)), ?_⟩
      have hSmk : (⟨S y, T.domain.smul_mem μ (resolvent_mem_domain ha (Uinv y))⟩ : T.domain) =
          μ • ⟨R (Uinv y), resolvent_mem_domain ha (Uinv y)⟩ := rfl
      rw [hSmk, T.map_smul]
      have hTa : T ⟨R (Uinv y), resolvent_mem_domain ha (Uinv y)⟩ = Uinv y + a • R (Uinv y) :=
        eq_add_of_sub_eq (subScalar_resolvent_apply ha (Uinv y))
      rw [hTa]
      have hU_y : μ • Uinv y - R (Uinv y) = y := by
        simpa [ContinuousLinearMap.comp_apply, sub_apply, smul_apply, one_apply_eq_self] using
          congrArg (fun L : H →L[ℂ] H => L y) hUleft
      have hz_split : z • S y = a • S y + μ⁻¹ • S y := by
        have hz' : z = a + μ⁻¹ := by rw [← hza_eq]; ring
        rw [hz', add_smul]
      rw [hz_split]
      have hS_def : S y = μ • R (Uinv y) := rfl
      have h1 : μ⁻¹ • S y = R (Uinv y) := by
        rw [hS_def, smul_smul, inv_mul_cancel₀ hμ0, one_smul]
      rw [smul_add, h1, hS_def, smul_comm a μ (R (Uinv y))]
      calc μ • Uinv y + μ • (a • R (Uinv y)) - (μ • (a • R (Uinv y)) + R (Uinv y))
          = μ • Uinv y - R (Uinv y) := by abel
        _ = y := hU_y
    · let w : H := T x - a • (x : H)
      have hRw : R w = (x : H) := resolvent_subScalar_apply ha x
      have hTz : T x - z • (x : H) = μ⁻¹ • ((μ • (1 : H →L[ℂ] H) - R) w) := by
        have hz' : z = a + μ⁻¹ := by rw [← hza_eq]; ring
        simp only [sub_apply, smul_apply, one_apply_eq_self, hRw, smul_sub, smul_smul,
          inv_mul_cancel₀ hμ0, one_smul]
        rw [hz', add_smul]
        dsimp [w]
        abel
      rw [hTz, map_smul]
      have hUR : Uinv ((μ • (1 : H →L[ℂ] H) - R) w) = w := by
        simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L : H →L[ℂ] H => L w) hUright
      change μ⁻¹ • (μ • R (Uinv ((μ • (1 : H →L[ℂ] H) - R) w))) = (x : H)
      rw [hUR, hRw, smul_smul, inv_mul_cancel₀ hμ0, one_smul]

omit [CompleteSpace H] in
theorem mem_operatorSpectrum_iff_inv_mem_spectrum_resolvent {T : H →ₗ.[ℂ] H}
    {a z : ℂ} (ha : a ∈ operatorResolventSet T) (hza : z ≠ a) :
    z ∈ operatorSpectrum T ↔ (z - a)⁻¹ ∈ spectrum ℂ (resolvent T a) := by
  change z ∉ operatorResolventSet T ↔ (z - a)⁻¹ ∉ resolventSet ℂ (resolvent T a)
  exact not_iff_not.mpr (mem_operatorResolventSet_iff_inv_mem_resolventSet_resolvent ha hza)

omit [CompleteSpace H] in
theorem mem_realSpectrum_iff_inv_mem_real_spectrum_resolvent {T : H →ₗ.[ℂ] H}
    {a r : ℝ} (ha : (a : ℂ) ∈ operatorResolventSet T) (hra : r ≠ a) :
    r ∈ realSpectrum T ↔ (r - a)⁻¹ ∈ spectrum ℝ (resolvent T (a : ℂ)) := by
  have hraC : (r : ℂ) ≠ (a : ℂ) := by exact_mod_cast hra
  have h1 := mem_operatorSpectrum_iff_inv_mem_spectrum_resolvent ha hraC
  have h2 : (((r - a)⁻¹ : ℝ) : ℂ) = ((r : ℂ) - (a : ℂ))⁻¹ := by push_cast; rfl
  rw [realSpectrum, Set.mem_ofPred_eq, h1, ← h2]
  exact (spectrum.algebraMap_mem_iff ℂ (a := resolvent T (a : ℂ)) (r := (r - a)⁻¹)).symm

/-! ### Core Spectral Bottom Theorem (`inf σ(T) = rayleighInf T`) -/

/-- For any semibounded self-adjoint operator `T ≥ m` on a nontrivial Hilbert space `H`
and any shift `a < m`, `infSpectrum T = a + ‖resolvent T a‖⁻¹` and this value is attained
in `realSpectrum T`. -/
theorem infSpectrum_eq_add_inv_norm_resolvent [Nontrivial H] {T : H →ₗ.[ℂ] H}
    (hT : IsSelfAdjoint T) {m a : ℝ} (hB : T.IsSemiboundedBelow m) (ha : a < m) :
    infSpectrum T = a + ‖resolvent T (a : ℂ)‖⁻¹ ∧
    a + ‖resolvent T (a : ℂ)‖⁻¹ ∈ realSpectrum T := by
  set R := resolvent T (a : ℂ)
  have hres : (a : ℂ) ∈ operatorResolventSet T :=
    (mem_operatorResolventSet_of_lt_lowerBound hT hB ha).1
  have hRnn : 0 ≤ R := resolvent_real_nonneg hT hB ha
  have hRpos : 0 < ‖R‖ := resolvent_real_norm_pos hT hres
  have hnorm_mem : ‖R‖ ∈ spectrum ℝ R := CStarAlgebra.norm_mem_spectrum_of_nonneg R hRnn
  set lamStar : ℝ := a + ‖R‖⁻¹
  have hlam_ne : lamStar ≠ a := by
    have : 0 < ‖R‖⁻¹ := inv_pos.mpr hRpos
    linarith
  have hlam_mem : lamStar ∈ realSpectrum T := by
    rw [mem_realSpectrum_iff_inv_mem_real_spectrum_resolvent hres hlam_ne]
    have heq : (lamStar - a)⁻¹ = ‖R‖ := by
      simp [lamStar, inv_inv]
    rwa [heq]
  have hlower : ∀ r ∈ realSpectrum T, lamStar ≤ r := by
    intro r hr
    have hrm : m ≤ r := by
      by_contra hlt
      push Not at hlt
      exact hr (mem_operatorResolventSet_of_lt_lowerBound hT hB hlt).1
    have hra : a < r := lt_of_lt_of_le ha hrm
    have hinv_mem : (r - a)⁻¹ ∈ spectrum ℝ R :=
      (mem_realSpectrum_iff_inv_mem_real_spectrum_resolvent hres hra.ne').mp hr
    have hinv_le : (r - a)⁻¹ ≤ ‖R‖ := by
      calc (r - a)⁻¹ ≤ ‖(r - a)⁻¹‖ := Real.le_norm_self _
        _ ≤ ‖R‖ := spectrum.norm_le_norm_of_mem hinv_mem
    have hpos_ra : 0 < r - a := sub_pos.mpr hra
    have h1 : ‖R‖⁻¹ ≤ r - a := by
      rw [inv_le_comm₀ hRpos hpos_ra]
      exact hinv_le
    linarith
  have hinf : infSpectrum T = lamStar :=
    le_antisymm (csInf_le ⟨lamStar, hlower⟩ hlam_mem) (le_csInf ⟨lamStar, hlam_mem⟩ hlower)
  exact ⟨hinf, hlam_mem⟩

/-- Anti-junk theorem: for every semibounded self-adjoint operator on a nontrivial Hilbert space,
`infSpectrum T ∈ realSpectrum T` (in particular `realSpectrum T` is nonempty and bounded below). -/
theorem infSpectrum_mem_realSpectrum [Nontrivial H] {T : H →ₗ.[ℂ] H}
    (hT : IsSelfAdjoint T) (hB : T.BddBelow) :
    infSpectrum T ∈ realSpectrum T := by
  obtain ⟨m, hm⟩ := hB
  have h := infSpectrum_eq_add_inv_norm_resolvent hT hm (a := m - 1) (by linarith)
  rw [h.1]
  exact h.2

/-- Key C*-algebra inequality: for `0 ≤ R` in `H →L[ℂ] H`, `R ^ 2 ≤ ‖R‖ • R`. -/
private theorem sq_le_norm_smul_of_nonneg [Nontrivial H] {R : H →L[ℂ] H} (hR : 0 ≤ R) :
    R ^ 2 ≤ ‖R‖ • R := by
  have hSA : IsSelfAdjoint R := .of_nonneg hR
  have hle : cfc (fun t : ℝ => t ^ 2) R ≤ cfc (fun t : ℝ => ‖R‖ * t) R := by
    refine cfc_mono fun t ht => ?_
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hR ht
    have htn : t ≤ ‖R‖ := (Real.le_norm_self t).trans (spectrum.norm_le_norm_of_mem ht)
    nlinarith
  rw [cfc_pow_id (R := ℝ) R 2 hSA, cfc_const_mul (R := ℝ) ‖R‖ (fun t => t) R,
    cfc_id' (R := ℝ) R hSA] at hle
  exact hle

/-- A semibounded self-adjoint operator is bounded below by `infSpectrum T`. -/
theorem isSemiboundedBelow_infSpectrum [Nontrivial H] {T : H →ₗ.[ℂ] H}
    (hT : IsSelfAdjoint T) (hB : T.BddBelow) :
    T.IsSemiboundedBelow (infSpectrum T) := by
  obtain ⟨m, hm⟩ := hB
  set a : ℝ := m - 1
  have ha : a < m := by linarith
  set R := resolvent T (a : ℂ)
  have hres := (mem_operatorResolventSet_of_lt_lowerBound hT hm ha).1
  have hRnn : 0 ≤ R := resolvent_real_nonneg hT hm ha
  have hRpos : 0 < ‖R‖ := resolvent_real_norm_pos hT hres
  have hRSA : IsSelfAdjoint R := .of_nonneg hRnn
  have hinf := (infSpectrum_eq_add_inv_norm_resolvent hT hm ha).1
  have hsq : R ^ 2 ≤ ‖R‖ • R := sq_le_norm_smul_of_nonneg hRnn
  refine ⟨isSelfAdjoint_isSymmetric hT, fun x => ?_⟩
  let y : H := T x - (a : ℂ) • (x : H)
  have hRy : R y = (x : H) := resolvent_subScalar_apply hres x
  have hpos_diff : (‖R‖ • R - R ^ 2).IsPositive :=
    ContinuousLinearMap.le_def.mp hsq
  have hinner := hpos_diff.re_inner_nonneg_left y
  simp only [sub_apply, smul_apply, inner_sub_left, map_sub, sub_nonneg] at hinner
  change (⟪(R ^ 2) y, y⟫_ℂ).re ≤ (⟪‖R‖ • R y, y⟫_ℂ).re at hinner
  have h1 : (⟪(R ^ 2) y, y⟫_ℂ).re = ‖(x : H)‖ ^ 2 := by
    have hpow : (R ^ 2) y = R (R y) := rfl
    rw [hpow]
    have hsymR : ⟪R (R y), y⟫_ℂ = ⟪R y, R y⟫_ℂ := by
      have := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hRSA (R y) y
      exact this
    rw [hsymR, hRy]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (x : H)
  have h2 : (⟪‖R‖ • R y, y⟫_ℂ).re = ‖R‖ * ((⟪(x : H), T x⟫_ℂ).re - a * ‖(x : H)‖ ^ 2) := by
    have hsm : ‖R‖ • R y = (‖R‖ : ℂ) • R y := (Complex.coe_smul ‖R‖ (R y)).symm
    rw [hsm, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, hRy]
    congr 1
    have hya : ⟪(x : H), y⟫_ℂ = ⟪(x : H), T x⟫_ℂ - (a : ℂ) * ⟪(x : H), (x : H)⟫_ℂ := by
      rw [show y = T x - (a : ℂ) • (x : H) from rfl, inner_sub_right, inner_smul_right]
    have hnorm : (⟪(x : H), (x : H)⟫_ℂ).re = ‖(x : H)‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (x : H)
    rw [hya, Complex.sub_re, Complex.re_ofReal_mul, hnorm]
  rw [h1, h2] at hinner
  rw [hinf]
  have hdiv : ‖R‖⁻¹ * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), T x⟫_ℂ).re - a * ‖(x : H)‖ ^ 2 := by
    rw [inv_mul_eq_div, div_le_iff₀ hRpos]
    linarith
  linarith

/-- Variational characterization of `infSpectrum T`: `c ≤ infSpectrum T ↔ T ≥ c`. -/
theorem le_infSpectrum_iff [Nontrivial H] {T : H →ₗ.[ℂ] H}
    (hT : IsSelfAdjoint T) (hB : T.BddBelow) (c : ℝ) :
    c ≤ infSpectrum T ↔ T.IsSemiboundedBelow c := by
  constructor
  · intro hc
    have hinf := isSemiboundedBelow_infSpectrum hT hB
    refine ⟨hinf.1, fun x => ?_⟩
    calc c * ‖(x : H)‖ ^ 2 ≤ infSpectrum T * ‖(x : H)‖ ^ 2 := by
          gcongr
      _ ≤ (⟪(x : H), T x⟫_ℂ).re := hinf.2 x
  · intro hc
    set a : ℝ := c - 1
    have ha : a < c := by linarith
    have hres := mem_operatorResolventSet_of_lt_lowerBound hT hc ha
    have hinf := (infSpectrum_eq_add_inv_norm_resolvent hT hc ha).1
    have hRpos : 0 < ‖resolvent T (a : ℂ)‖ := resolvent_real_norm_pos hT hres.1
    have hRle : ‖resolvent T (a : ℂ)‖ ≤ 1 := by
      simpa [a] using hres.2
    have hinv : 1 ≤ ‖resolvent T (a : ℂ)‖⁻¹ := (one_le_inv₀ hRpos).mpr hRle
    rw [hinf]
    linarith

/-- **Spectral-Rayleigh Coincidence**: for every semibounded self-adjoint operator `T`
on a nontrivial Hilbert space `H`, `infSpectrum T = rayleighInf T`. -/
theorem infSpectrum_eq_rayleighInf [Nontrivial H] {T : H →ₗ.[ℂ] H}
    (hT : IsSelfAdjoint T) (hB : T.BddBelow) :
    infSpectrum T = rayleighInf T := by
  have hS_ne : {r : ℝ | ∃ x : T.domain, ‖(x : H)‖ = 1 ∧ r = (⟪(x : H), T x⟫_ℂ).re}.Nonempty := by
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have hmem : v ∈ _root_.closure (T.domain : Set H) := hT.dense_domain v
    rw [Metric.mem_closure_iff] at hmem
    obtain ⟨u, hu, huv⟩ := hmem ‖v‖ (norm_pos_iff.mpr hv)
    have hu0 : u ≠ 0 := by
      intro h0
      rw [h0, dist_zero_right] at huv
      exact lt_irrefl _ huv
    let x : T.domain := ⟨((‖u‖⁻¹ : ℝ) : ℂ) • u, T.domain.smul_mem _ hu⟩
    have hxnorm : ‖(x : H)‖ = 1 := by
      change ‖((‖u‖⁻¹ : ℝ) : ℂ) • u‖ = 1
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)]
    exact ⟨(⟪(x : H), T x⟫_ℂ).re, x, hxnorm, rfl⟩
  have hS_bdd : BddBelow {r : ℝ | ∃ x : T.domain, ‖(x : H)‖ = 1 ∧ r = (⟪(x : H), T x⟫_ℂ).re} := by
    refine ⟨infSpectrum T, ?_⟩
    rintro r ⟨x, hx1, rfl⟩
    have h := (isSemiboundedBelow_infSpectrum hT hB).2 x
    rw [hx1, one_pow, mul_one] at h
    exact h
  apply le_antisymm
  · exact le_csInf hS_ne fun r ⟨x, hx1, hr⟩ => by
      rw [hr]
      have h := (isSemiboundedBelow_infSpectrum hT hB).2 x
      rwa [hx1, one_pow, mul_one] at h
  · rw [le_infSpectrum_iff hT hB]
    refine ⟨isSelfAdjoint_isSymmetric hT, fun x => ?_⟩
    by_cases hx0 : (x : H) = 0
    · have : x = 0 := Subtype.ext hx0
      simp [this]
    have hnx : 0 < ‖(x : H)‖ := norm_pos_iff.mpr hx0
    let u : T.domain := ((‖(x : H)‖⁻¹ : ℝ) : ℂ) • x
    have hunorm : ‖(u : H)‖ = 1 := by
      change ‖((‖(x : H)‖⁻¹ : ℝ) : ℂ) • (x : H)‖ = 1
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le),
        inv_mul_cancel₀ hnx.ne']
    have hray : rayleighInf T ≤ (⟪(u : H), T u⟫_ℂ).re :=
      csInf_le hS_bdd ⟨u, hunorm, rfl⟩
    have hscale : (⟪(u : H), T u⟫_ℂ).re = (⟪(x : H), T x⟫_ℂ).re / ‖(x : H)‖ ^ 2 := by
      have hTu : T u = ((‖(x : H)‖⁻¹ : ℝ) : ℂ) • T x := T.map_smul _ x
      change (⟪((‖(x : H)‖⁻¹ : ℝ) : ℂ) • (x : H), T u⟫_ℂ).re = _
      rw [hTu, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
        ← Complex.ofReal_mul, Complex.re_ofReal_mul]
      field_simp
    rw [hscale, le_div_iff₀ (sq_pos_of_pos hnx)] at hray
    exact hray

/-- Exact norm of the real resolvent below `infSpectrum T`. -/
theorem norm_resolvent_real_eq [Nontrivial H] {T : H →ₗ.[ℂ] H}
    (hT : IsSelfAdjoint T) (hB : T.BddBelow) {a : ℝ} (ha : a < infSpectrum T) :
    ‖resolvent T (a : ℂ)‖ = (infSpectrum T - a)⁻¹ := by
  have hinf := (infSpectrum_eq_add_inv_norm_resolvent hT
    (isSemiboundedBelow_infSpectrum hT hB) ha).1
  have hsub : infSpectrum T - a = ‖resolvent T (a : ℂ)‖⁻¹ := by linarith
  rw [hsub, inv_inv]

/-! ### Unitary invariance and positive scaling -/

omit [CompleteSpace H₁] [CompleteSpace H₂] in
theorem operatorResolventSet_conjUnitary (U : H₁ ≃ₗᵢ[ℂ] H₂) (T : H₁ →ₗ.[ℂ] H₁) :
    operatorResolventSet (T.conjUnitary U) = operatorResolventSet T := by
  ext z
  constructor
  · rintro ⟨R, h1, h2⟩
    let R' : H₁ →L[ℂ] H₁ := U.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L R ∘L
      U.toContinuousLinearEquiv.toContinuousLinearMap
    refine ⟨R', fun y => ?_, fun x => ?_⟩
    · obtain ⟨hmem, heq⟩ := h1 (U y)
      rcases Submodule.mem_map.mp hmem with ⟨x₀, hx₀, hx₀eq⟩
      have hx₀eq' : U x₀ = R (U y) := hx₀eq
      have hR'y : R' y = x₀ := by
        change U.symm (R (U y)) = x₀
        rw [← hx₀eq', U.symm_apply_apply]
      refine ⟨hR'y ▸ hx₀, ?_⟩
      have h1' : T.conjUnitary U ⟨R (U y), hmem⟩ = U (T ⟨R' y, hR'y ▸ hx₀⟩) := by
        have hmk : (⟨R (U y), hmem⟩ : (T.conjUnitary U).domain) =
            ⟨U (R' y), conjUnitary_mem U T (hR'y ▸ hx₀)⟩ := by
          apply Subtype.ext; simp [hR'y, hx₀eq']
        rw [hmk, conjUnitary_apply U T ⟨R' y, hR'y ▸ hx₀⟩]
      rw [h1'] at heq
      have h2' : U (T ⟨R' y, hR'y ▸ hx₀⟩ - z • R' y) = U y := by
        rw [map_sub, map_smul]
        have : U (R' y) = R (U y) := U.apply_symm_apply (R (U y))
        rw [this]
        exact heq
      exact U.injective h2'
    · let y : (T.conjUnitary U).domain := ⟨U (x : H₁), conjUnitary_mem U T x.2⟩
      have hy : T.conjUnitary U y - z • (y : H₂) = U (T x - z • (x : H₁)) := by
        rw [conjUnitary_apply U T x, map_sub, map_smul]
      have h2y := h2 y
      rw [hy] at h2y
      change U.symm (R (U (T x - z • (x : H₁)))) = (x : H₁)
      rw [h2y]
      exact U.symm_apply_apply (x : H₁)
  · rintro ⟨R, h1, h2⟩
    let R' : H₂ →L[ℂ] H₂ := U.toContinuousLinearEquiv.toContinuousLinearMap ∘L R ∘L
      U.symm.toContinuousLinearEquiv.toContinuousLinearMap
    refine ⟨R', fun y => ?_, fun x => ?_⟩
    · obtain ⟨hmem, heq⟩ := h1 (U.symm y)
      refine ⟨conjUnitary_mem U T hmem, ?_⟩
      change T.conjUnitary U ⟨U (R (U.symm y)), conjUnitary_mem U T hmem⟩ -
        z • U (R (U.symm y)) = y
      rw [conjUnitary_apply U T ⟨R (U.symm y), hmem⟩, ← map_smul, ← map_sub, heq,
        U.apply_symm_apply]
    · rcases Submodule.mem_map.mp x.2 with ⟨x₀, hx₀, hx₀eq⟩
      have hx₀eq' : U x₀ = (x : H₂) := hx₀eq
      have hx : x = ⟨U x₀, conjUnitary_mem U T hx₀⟩ := Subtype.ext hx₀eq'.symm
      rw [hx, conjUnitary_apply U T ⟨x₀, hx₀⟩]
      change U (R (U.symm (U (T ⟨x₀, hx₀⟩) - z • U x₀))) = U x₀
      rw [← map_smul U, ← map_sub U, U.symm_apply_apply, h2 ⟨x₀, hx₀⟩]

omit [CompleteSpace H₁] [CompleteSpace H₂] in
theorem operatorSpectrum_conjUnitary (U : H₁ ≃ₗᵢ[ℂ] H₂) (T : H₁ →ₗ.[ℂ] H₁) :
    operatorSpectrum (T.conjUnitary U) = operatorSpectrum T := by
  simp [operatorSpectrum, operatorResolventSet_conjUnitary]

omit [CompleteSpace H₁] [CompleteSpace H₂] in
theorem realSpectrum_conjUnitary (U : H₁ ≃ₗᵢ[ℂ] H₂) (T : H₁ →ₗ.[ℂ] H₁) :
    realSpectrum (T.conjUnitary U) = realSpectrum T := by
  ext r; simp [realSpectrum, operatorSpectrum_conjUnitary]

omit [CompleteSpace H₁] [CompleteSpace H₂] in
theorem infSpectrum_conjUnitary (U : H₁ ≃ₗᵢ[ℂ] H₂) (T : H₁ →ₗ.[ℂ] H₁) :
    infSpectrum (T.conjUnitary U) = infSpectrum T := by
  simp [infSpectrum, realSpectrum_conjUnitary]

omit [CompleteSpace H₁] [CompleteSpace H₂] in
theorem resolvent_conjUnitary (U : H₁ ≃ₗᵢ[ℂ] H₂) (T : H₁ →ₗ.[ℂ] H₁) {z : ℂ}
    (hz : z ∈ operatorResolventSet T) :
    resolvent (T.conjUnitary U) z =
      U.toContinuousLinearEquiv.toContinuousLinearMap ∘L resolvent T z ∘L
        U.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  apply resolvent_eq_of_spec
  · intro y
    have hmem : resolvent T z (U.symm y) ∈ T.domain := resolvent_mem_domain hz (U.symm y)
    refine ⟨conjUnitary_mem U T hmem, ?_⟩
    change T.conjUnitary U ⟨U (resolvent T z (U.symm y)), conjUnitary_mem U T hmem⟩ -
      z • U (resolvent T z (U.symm y)) = y
    rw [conjUnitary_apply U T ⟨resolvent T z (U.symm y), hmem⟩, ← map_smul, ← map_sub,
      subScalar_resolvent_apply hz, U.apply_symm_apply]
  · intro x
    rcases Submodule.mem_map.mp x.2 with ⟨x₀, hx₀, hx₀eq⟩
    have hx₀eq' : U x₀ = (x : H₂) := hx₀eq
    have hx : x = ⟨U x₀, conjUnitary_mem U T hx₀⟩ := Subtype.ext hx₀eq'.symm
    rw [hx, conjUnitary_apply U T ⟨x₀, hx₀⟩]
    change U (resolvent T z (U.symm (U (T ⟨x₀, hx₀⟩) - z • U x₀))) = U x₀
    rw [← map_smul U, ← map_sub U, U.symm_apply_apply, resolvent_subScalar_apply hz ⟨x₀, hx₀⟩]

omit [CompleteSpace H] in
theorem operatorResolventSet_smul {T : H →ₗ.[ℂ] H} {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    z ∈ operatorResolventSet (c • T) ↔ (c⁻¹ * z) ∈ operatorResolventSet T := by
  constructor
  · rintro ⟨R, h1, h2⟩
    refine ⟨c • R, fun y => ?_, fun x => ?_⟩
    · obtain ⟨hmem, heq⟩ := h1 y
      refine ⟨T.domain.smul_mem c hmem, ?_⟩
      change T ⟨c • R y, T.domain.smul_mem c hmem⟩ - (c⁻¹ * z) • (c • R y) = y
      have hmk : (⟨c • R y, T.domain.smul_mem c hmem⟩ : T.domain) = c • ⟨R y, hmem⟩ := rfl
      rw [hmk, T.map_smul, smul_smul, mul_comm (c⁻¹ * z) c, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
      exact heq
    · have h2x := h2 x
      simp only [LinearPMap.smul_apply] at h2x
      have hrewrite : c • T x - z • (x : H) = c • (T x - (c⁻¹ * z) • (x : H)) := by
        rw [smul_sub, smul_smul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
      rw [hrewrite, map_smul] at h2x
      exact h2x
  · rintro ⟨R, h1, h2⟩
    refine ⟨c⁻¹ • R, fun y => ?_, fun x => ?_⟩
    · obtain ⟨hmem, heq⟩ := h1 y
      refine ⟨T.domain.smul_mem c⁻¹ hmem, ?_⟩
      change (c • T) ⟨c⁻¹ • R y, T.domain.smul_mem c⁻¹ hmem⟩ - z • (c⁻¹ • R y) = y
      have hmk : (⟨c⁻¹ • R y, T.domain.smul_mem c⁻¹ hmem⟩ : (c • T).domain) =
          c⁻¹ • ⟨R y, hmem⟩ := rfl
      rw [hmk, LinearPMap.smul_apply, T.map_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
        smul_smul, mul_comm z c⁻¹]
      exact heq
    · have h2x := h2 x
      have hrewrite : c • T x - z • (x : H) = c • (T x - (c⁻¹ * z) • (x : H)) := by
        rw [smul_sub, smul_smul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
      simp only [LinearPMap.smul_apply, smul_apply, hrewrite, map_smul,
        h2x, smul_smul, mul_inv_cancel₀ hc, one_smul]

theorem infSpectrum_smul_pos [Nontrivial H] {T : H →ₗ.[ℂ] H}
    (hT : IsSelfAdjoint T) (hB : T.BddBelow) {c : ℝ} (hc : 0 < c) :
    infSpectrum ((c : ℂ) • T) = c * infSpectrum T := by
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hspec : realSpectrum ((c : ℂ) • T) = (fun r : ℝ => c * r) '' realSpectrum T := by
    ext r
    simp only [realSpectrum, operatorSpectrum, Set.mem_ofPred_eq, Set.mem_compl_iff,
      Set.mem_image, operatorResolventSet_smul hcC]
    constructor
    · intro hr
      refine ⟨c⁻¹ * r, ?_, mul_inv_cancel_left₀ hc.ne' r⟩
      simpa [Complex.ofReal_mul, Complex.ofReal_inv] using hr
    · rintro ⟨s, hs, rfl⟩
      simpa [Complex.ofReal_mul, Complex.ofReal_inv, inv_mul_cancel_left₀ hcC] using hs
  rw [infSpectrum, hspec]
  have hne : (realSpectrum T).Nonempty := ⟨infSpectrum T, infSpectrum_mem_realSpectrum hT hB⟩
  have hbdd : BddBelow (realSpectrum T) := by
    obtain ⟨m, hm⟩ := hB
    refine ⟨m, fun r hr => ?_⟩
    by_contra hlt
    push Not at hlt
    exact hr (mem_operatorResolventSet_of_lt_lowerBound hT hm hlt).1
  exact (Real.sInf_smul_of_nonneg hc.le (realSpectrum T)).symm ▸ by
    congr 1

end PauliFierzUV.Foundations.Operators
