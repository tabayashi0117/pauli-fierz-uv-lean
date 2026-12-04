import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Unbounded Operators on Complex Hilbert Spaces

Extensions to Mathlib's `LinearPMap` (`H →ₗ.[ℂ] H`):
- Symmetry (`LinearPMap.IsSymmetric`), dense domain (`IsDenselyDefined`), essential
  self-adjointness (`IsEssentiallySelfAdjoint`), and semiboundedness (`IsSemiboundedBelow`).
- Bundled `SelfAdjointOperator H` wrapper around `LinearPMap` + `IsSelfAdjoint`.
- Scalar shifts `subScalar`, adjoint of shifts, and fundamental self-adjointness criteria
  (both real-shift surjectivity and `±iμ` surjectivity).
- Closed-graph domination and core equivalence for closed operators sharing a domain.
- Unitary conjugation `conjUnitary` preserving symmetry, closedness, adjoints, self-adjointness,
  cores, and semiboundedness.
-/

noncomputable section

open scoped InnerProductSpace ComplexConjugate LinearPMap
open Filter Topology

namespace PauliFierzUV.Foundations.Operators

variable {H H₁ H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-! ### Basic predicates on `LinearPMap` -/

/-- An unbounded operator `T` is symmetric if `⟪T x, y⟫ = ⟪x, T y⟫` on `T.domain`. -/
def _root_.LinearPMap.IsSymmetric (T : H →ₗ.[ℂ] H) : Prop :=
  T.IsFormalAdjoint T

/-- An unbounded operator is densely defined if its domain is dense in `H`. -/
def _root_.LinearPMap.IsDenselyDefined (T : H →ₗ.[ℂ] H) : Prop :=
  Dense (T.domain : Set H)

/-- Essential self-adjointness: closable with self-adjoint closure. -/
def _root_.LinearPMap.IsEssentiallySelfAdjoint [CompleteSpace H] (T : H →ₗ.[ℂ] H) : Prop :=
  T.IsClosable ∧ IsSelfAdjoint T.closure

/-- Semiboundedness from below by `m : ℝ`: symmetric and `m ‖x‖² ≤ Re ⟪x, T x⟫`. -/
def _root_.LinearPMap.IsSemiboundedBelow (T : H →ₗ.[ℂ] H) (m : ℝ) : Prop :=
  T.IsSymmetric ∧ ∀ x : T.domain, m * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), T x⟫_ℂ).re

/-- Existence of a real lower bound for a symmetric unbounded operator. -/
def _root_.LinearPMap.BddBelow (T : H →ₗ.[ℂ] H) : Prop :=
  ∃ m : ℝ, T.IsSemiboundedBelow m

/-- Shift `T - z • I` with definitionally unchanged domain `T.domain`. -/
def _root_.LinearPMap.subScalar (T : H →ₗ.[ℂ] H) (z : ℂ) : H →ₗ.[ℂ] H where
  domain := T.domain
  toFun := T.toFun - z • T.domain.subtype

@[simp]
theorem subScalar_domain (T : H →ₗ.[ℂ] H) (z : ℂ) :
    (T.subScalar z).domain = T.domain := rfl

@[simp]
theorem subScalar_apply (T : H →ₗ.[ℂ] H) (z : ℂ) (x : T.domain) :
    T.subScalar z x = T x - z • (x : H) := rfl

/-! ### Symmetry and self-adjointness basics -/

theorem _root_.LinearPMap.IsSymmetric.inner_eq {T : H →ₗ.[ℂ] H} (hT : T.IsSymmetric)
    (x y : T.domain) : ⟪T x, (y : H)⟫_ℂ = ⟪(x : H), T y⟫_ℂ :=
  hT x y

theorem _root_.LinearPMap.IsSymmetric.inner_self_conj {T : H →ₗ.[ℂ] H} (hT : T.IsSymmetric)
    (x : T.domain) : conj ⟪(x : H), T x⟫_ℂ = ⟪(x : H), T x⟫_ℂ := by
  rw [inner_conj_symm, hT x x]

theorem _root_.LinearPMap.IsSymmetric.inner_self_im_eq_zero {T : H →ₗ.[ℂ] H} (hT : T.IsSymmetric)
    (x : T.domain) : (⟪(x : H), T x⟫_ℂ).im = 0 :=
  Complex.conj_eq_iff_im.mp (hT.inner_self_conj x)

theorem _root_.LinearPMap.IsSymmetric.inner_self_eq_re {T : H →ₗ.[ℂ] H} (hT : T.IsSymmetric)
    (x : T.domain) : ⟪(x : H), T x⟫_ℂ = ((⟪(x : H), T x⟫_ℂ).re : ℂ) :=
  (Complex.conj_eq_iff_re.mp (hT.inner_self_conj x)).symm

theorem _root_.LinearPMap.IsSymmetric.le_adjoint [CompleteSpace H] {T : H →ₗ.[ℂ] H}
    (hD : T.IsDenselyDefined) (hT : T.IsSymmetric) : T ≤ T† :=
  LinearPMap.IsFormalAdjoint.le_adjoint hD hT

theorem _root_.LinearPMap.IsSymmetric.isClosable [CompleteSpace H] {T : H →ₗ.[ℂ] H}
    (hD : T.IsDenselyDefined) (hT : T.IsSymmetric) : T.IsClosable :=
  LinearPMap.isClosable_iff_exists_closed_extension.mpr
    ⟨T†, LinearPMap.adjoint_isClosed hD, hT.le_adjoint hD⟩

theorem _root_.LinearPMap.IsSymmetric.mono {S T : H →ₗ.[ℂ] H} (hT : T.IsSymmetric) (hle : S ≤ T) :
    S.IsSymmetric := fun x y => by
  have hx : S x = T ⟨x, hle.1 x.2⟩ := hle.2 rfl
  have hy : S y = T ⟨y, hle.1 y.2⟩ := hle.2 rfl
  rw [hx, hy]
  exact hT ⟨x, hle.1 x.2⟩ ⟨y, hle.1 y.2⟩

theorem _root_.LinearPMap.IsSymmetric.closure_le_adjoint [CompleteSpace H] {T : H →ₗ.[ℂ] H}
    (hD : T.IsDenselyDefined) (hT : T.IsSymmetric) : T.closure ≤ T† := by
  have hcl := LinearPMap.adjoint_isClosed hD
  have hle := hT.le_adjoint hD
  have := hcl.isClosable.closure_mono hle
  rwa [LinearPMap.eq_of_eq_graph
    (hcl.isClosable.graph_closure_eq_closure_graph.symm.trans hcl.submodule_topologicalClosure_eq)]
    at this

theorem _root_.LinearPMap.IsSymmetric.closure_isSymmetric [CompleteSpace H] {T : H →ₗ.[ℂ] H}
    (hD : T.IsDenselyDefined) (hT : T.IsSymmetric) : T.closure.IsSymmetric := by
  intro x y
  have hcl : T.IsClosable := hT.isClosable hD
  have hx : ((x : H), T.closure x) ∈ _root_.closure (T.graph : Set (H × H)) := by
    have := T.closure.mem_graph x
    rw [← hcl.graph_closure_eq_closure_graph] at this
    exact this
  have hy : ((y : H), T.closure y) ∈ _root_.closure (T.graph : Set (H × H)) := by
    have := T.closure.mem_graph y
    rw [← hcl.graph_closure_eq_closure_graph] at this
    exact this
  rw [Metric.mem_closure_iff] at hx hy
  have hcont : ∀ ε > 0, ‖⟪T.closure x, (y : H)⟫_ℂ - ⟪(x : H), T.closure y⟫_ℂ‖ < ε := by
    intro ε hε
    let M : ℝ := ‖(x : H)‖ + ‖T.closure x‖ + ‖(y : H)‖ + ‖T.closure y‖ + 1
    have hM : 0 < M := by positivity
    let δ : ℝ := min 1 (ε / (4 * M))
    have hδ : 0 < δ := lt_min one_pos (div_pos hε (by positivity))
    obtain ⟨p, hp, hxp⟩ := hx δ hδ
    obtain ⟨q, hq, hyq⟩ := hy δ hδ
    rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hp hq
    obtain ⟨a, ha1, ha2⟩ := hp
    obtain ⟨b, hb1, hb2⟩ := hq
    rw [Prod.dist_eq, max_lt_iff] at hxp hyq
    simp only [dist_eq_norm] at hxp hyq
    have hxa : ‖(x : H) - (a : H)‖ < δ := by simpa [ha1] using hxp.1
    have hTxa : ‖T.closure x - T a‖ < δ := by simpa [ha2] using hxp.2
    have hyb : ‖(y : H) - (b : H)‖ < δ := by simpa [hb1] using hyq.1
    have hTyb : ‖T.closure y - T b‖ < δ := by simpa [hb2] using hyq.2
    have hsym : ⟪T a, (b : H)⟫_ℂ = ⟪(a : H), T b⟫_ℂ := hT a b
    have hsplit : ⟪T.closure x, (y : H)⟫_ℂ - ⟪(x : H), T.closure y⟫_ℂ =
        ⟪T.closure x - T a, (y : H)⟫_ℂ + ⟪T a, (y : H) - (b : H)⟫_ℂ -
        ⟪(x : H) - (a : H), T.closure y⟫_ℂ - ⟪(a : H), T.closure y - T b⟫_ℂ := by
      simp only [inner_sub_left, inner_sub_right, hsym]
      ring
    have ha_le : ‖(a : H)‖ ≤ ‖(x : H)‖ + 1 := by
      have := norm_sub_norm_le (a : H) (x : H)
      have h1 : δ ≤ 1 := min_le_left _ _
      linarith [norm_sub_rev (x : H) (a : H)]
    have hTa_le : ‖T a‖ ≤ ‖T.closure x‖ + 1 := by
      have := norm_sub_norm_le (T a) (T.closure x)
      have h1 : δ ≤ 1 := min_le_left _ _
      linarith [norm_sub_rev (T.closure x) (T a)]
    calc ‖⟪T.closure x, (y : H)⟫_ℂ - ⟪(x : H), T.closure y⟫_ℂ‖
        = ‖⟪T.closure x - T a, (y : H)⟫_ℂ + ⟪T a, (y : H) - (b : H)⟫_ℂ -
            ⟪(x : H) - (a : H), T.closure y⟫_ℂ - ⟪(a : H), T.closure y - T b⟫_ℂ‖ := by rw [hsplit]
      _ ≤ ‖⟪T.closure x - T a, (y : H)⟫_ℂ‖ + ‖⟪T a, (y : H) - (b : H)⟫_ℂ‖ +
            ‖⟪(x : H) - (a : H), T.closure y⟫_ℂ‖ + ‖⟪(a : H), T.closure y - T b⟫_ℂ‖ := by
          have h1 := norm_sub_le (⟪T.closure x - T a, (y : H)⟫_ℂ + ⟪T a, (y : H) - (b : H)⟫_ℂ -
            ⟪(x : H) - (a : H), T.closure y⟫_ℂ) ⟪(a : H), T.closure y - T b⟫_ℂ
          have h2 := norm_sub_le (⟪T.closure x - T a, (y : H)⟫_ℂ + ⟪T a, (y : H) - (b : H)⟫_ℂ)
            ⟪(x : H) - (a : H), T.closure y⟫_ℂ
          have h3 := norm_add_le ⟪T.closure x - T a, (y : H)⟫_ℂ ⟪T a, (y : H) - (b : H)⟫_ℂ
          linarith
      _ ≤ ‖T.closure x - T a‖ * ‖(y : H)‖ + ‖T a‖ * ‖(y : H) - (b : H)‖ +
            ‖(x : H) - (a : H)‖ * ‖T.closure y‖ + ‖(a : H)‖ * ‖T.closure y - T b‖ := by
          gcongr <;> exact norm_inner_le_norm _ _
      _ ≤ δ * ‖(y : H)‖ + (‖T.closure x‖ + 1) * δ + δ * ‖T.closure y‖ + (‖(x : H)‖ + 1) * δ := by
          gcongr
      _ = δ * (‖(x : H)‖ + ‖T.closure x‖ + ‖(y : H)‖ + ‖T.closure y‖ + 2) := by ring
      _ ≤ δ * (2 * M) := by
          gcongr
          dsimp [M]
          linarith [norm_nonneg (x : H), norm_nonneg (T.closure x),
            norm_nonneg (y : H), norm_nonneg (T.closure y)]
      _ ≤ (ε / (4 * M)) * (2 * M) := by
          gcongr
          exact min_le_right _ _
      _ = ε / 2 := by field_simp; ring
      _ < ε := half_lt_self hε
  by_contra hne
  have hpos : 0 < ‖⟪T.closure x, (y : H)⟫_ℂ - ⟪(x : H), T.closure y⟫_ℂ‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  exact lt_irrefl _ (hcont _ hpos)

theorem isSelfAdjoint_isSymmetric [CompleteSpace H] {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) :
    T.IsSymmetric := by
  have hfa := LinearPMap.adjoint_isFormalAdjoint hT.dense_domain
  rwa [LinearPMap.isSelfAdjoint_def.mp hT] at hfa

theorem isSelfAdjoint_eq_of_le [CompleteSpace H] {S T : H →ₗ.[ℂ] H}
    (hS : IsSelfAdjoint S) (hT : T.IsSymmetric) (hle : S ≤ T) : S = T := by
  have hD : T.IsDenselyDefined := hS.dense_domain.mono hle.1
  have h1 : T ≤ T† := hT.le_adjoint hD
  have h2 : T† ≤ S† := by
    have hfa : T†.IsFormalAdjoint S := fun x y =>
      (LinearPMap.adjoint_isFormalAdjoint hD x ⟨y, hle.1 y.2⟩).trans
        (by rw [← hle.2 (rfl : (y : H) = (⟨y, hle.1 y.2⟩ : T.domain))])
    exact hfa.symm.le_adjoint hS.dense_domain
  have h3 : S† = S := LinearPMap.isSelfAdjoint_def.mp hS
  exact le_antisymm hle (h1.trans (h2.trans h3.le))

theorem isSelfAdjoint_eq_of_isSelfAdjoint_of_le [CompleteSpace H] {S T : H →ₗ.[ℂ] H}
    (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T) (hle : S ≤ T) : S = T :=
  isSelfAdjoint_eq_of_le hS (isSelfAdjoint_isSymmetric hT) hle

/-! ### Shift identities and lower bounds -/

theorem _root_.LinearPMap.IsSymmetric.norm_subScalar_sq {T : H →ₗ.[ℂ] H} (hT : T.IsSymmetric)
    (z : ℂ) (x : T.domain) :
    ‖T.subScalar z x‖ ^ 2 = ‖T.subScalar (z.re : ℂ) x‖ ^ 2 + z.im ^ 2 * ‖(x : H)‖ ^ 2 := by
  change ‖T x - z • (x : H)‖ ^ 2 = ‖T x - (z.re : ℂ) • (x : H)‖ ^ 2 + z.im ^ 2 * ‖(x : H)‖ ^ 2
  have hsplit : T x - z • (x : H) = (T x - (z.re : ℂ) • (x : H)) - (z.im • Complex.I) • (x : H) := by
    have hz : z = (z.re : ℂ) + z.im • Complex.I := by
      simp [Complex.real_smul]
    conv_lhs => rw [hz]
    rw [add_smul, sub_add_eq_sub_sub]
  rw [hsplit, norm_sub_sq (𝕜 := ℂ)]
  have hre_sym : (⟪T x - (z.re : ℂ) • (x : H), (x : H)⟫_ℂ).im = 0 := by
    simp only [inner_sub_left, inner_smul_left, Complex.conj_ofReal,
      inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul]
    rw [hT x x, Complex.sub_im, hT.inner_self_im_eq_zero x, Complex.ofReal_im, sub_zero]
  have hcross : RCLike.re ⟪T x - (z.re : ℂ) • (x : H), (z.im • Complex.I) • (x : H)⟫_ℂ = 0 := by
    rw [inner_smul_right]
    change ((z.im • Complex.I) * ⟪T x - (z.re : ℂ) • (x : H), (x : H)⟫_ℂ).re = 0
    simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub, zero_mul, sub_zero]
    rw [hre_sym, mul_zero, neg_zero]
  have hnorm2 : ‖(z.im • Complex.I) • (x : H)‖ ^ 2 = z.im ^ 2 * ‖(x : H)‖ ^ 2 := by
    rw [norm_smul, norm_smul, Complex.norm_I, mul_one, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hcross, hnorm2]
  ring

theorem _root_.LinearPMap.IsSymmetric.abs_im_mul_norm_le_norm_subScalar {T : H →ₗ.[ℂ] H}
    (hT : T.IsSymmetric) (z : ℂ) (x : T.domain) :
    |z.im| * ‖(x : H)‖ ≤ ‖T.subScalar z x‖ := by
  have hsq : (|z.im| * ‖(x : H)‖) ^ 2 ≤ ‖T.subScalar z x‖ ^ 2 := by
    rw [hT.norm_subScalar_sq z x, mul_pow, sq_abs]
    linarith [sq_nonneg ‖T.subScalar (z.re : ℂ) x‖]
  nlinarith [norm_nonneg (T.subScalar z x), mul_nonneg (abs_nonneg z.im) (norm_nonneg (x : H))]

theorem _root_.LinearPMap.IsSemiboundedBelow.sub_mul_norm_le_norm_subScalar {T : H →ₗ.[ℂ] H}
    {m a : ℝ} (hT : T.IsSemiboundedBelow m) (_ha : a ≤ m) (x : T.domain) :
    (m - a) * ‖(x : H)‖ ≤ ‖T.subScalar (a : ℂ) x‖ := by
  change (m - a) * ‖(x : H)‖ ≤ ‖T x - (a : ℂ) • (x : H)‖
  by_cases hx : ‖(x : H)‖ = 0
  · rw [hx, mul_zero]; exact norm_nonneg _
  have hxpos : 0 < ‖(x : H)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
  have h1 : (m - a) * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), T x - (a : ℂ) • (x : H)⟫_ℂ).re := by
    simp only [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
      Complex.coe_algebraMap, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.sub_re, Complex.ofReal_re]
    linarith [hT.2 x]
  have h2 : (⟪(x : H), T x - (a : ℂ) • (x : H)⟫_ℂ).re ≤ ‖(x : H)‖ * ‖T x - (a : ℂ) • (x : H)‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  nlinarith

theorem subScalar_adjoint [CompleteSpace H] {T : H →ₗ.[ℂ] H}
    (hD : T.IsDenselyDefined) (z : ℂ) :
    (T.subScalar z)† = T†.subScalar (conj z) := by
  have hDz : Dense ((T.subScalar z).domain : Set H) := hD
  apply LinearPMap.ext
  · ext y
    simp only [LinearPMap.mem_adjoint_domain_iff, subScalar_domain]
    change Continuous (fun x : T.domain => ⟪y, T x - z • (x : H)⟫_ℂ) ↔
      Continuous (fun x : T.domain => ⟪y, T x⟫_ℂ)
    have heq : (fun x : T.domain => ⟪y, T x - z • (x : H)⟫_ℂ) =
        (fun x : T.domain => ⟪y, T x⟫_ℂ) - (fun x : T.domain => z * ⟪y, (x : H)⟫_ℂ) := by
      ext x; simp [inner_sub_right, inner_smul_right]
    rw [heq]
    have hcont_sub : Continuous (fun x : T.domain => z * ⟪y, (x : H)⟫_ℂ) := by fun_prop
    constructor
    · intro h
      have h' := h.add hcont_sub
      simpa [sub_add_cancel] using h'
    · intro h
      exact h.sub hcont_sub
  · intro y hy1 hy2
    refine LinearPMap.adjoint_apply_eq hDz ⟨y, hy1⟩ fun x => ?_
    change ⟪T† ⟨y, hy2⟩ - (conj z) • y, (x : H)⟫_ℂ = ⟪y, T ⟨x, x.2⟩ - z • (x : H)⟫_ℂ
    simp only [inner_sub_left, inner_smul_left, Complex.conj_conj,
      inner_sub_right, inner_smul_right]
    have hfa := LinearPMap.adjoint_isFormalAdjoint hD ⟨y, hy2⟩ ⟨x, x.2⟩
    rw [hfa]

theorem subScalar_isClosed_iff {T : H →ₗ.[ℂ] H} (z : ℂ) :
    (T.subScalar z).IsClosed ↔ T.IsClosed := by
  let φ : (H × H) ≃L[ℂ] (H × H) :=
    { toFun := fun p => (p.1, p.2 - z • p.1)
      invFun := fun p => (p.1, p.2 + z • p.1)
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun ⟨a, b⟩ => by simp
      map_add' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => by simp [smul_add]; abel
      map_smul' := fun c ⟨a, b⟩ => by
        simp only [Prod.smul_mk, RingHom.id_apply, smul_sub, smul_comm c z a]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hset : ((T.subScalar z).graph : Set (H × H)) = φ '' (T.graph : Set (H × H)) := by
    ext ⟨a, b⟩
    simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff, Set.mem_image, Prod.exists]
    constructor
    · rintro ⟨x, rfl, rfl⟩
      exact ⟨(x : H), T x, ⟨x, rfl, rfl⟩, rfl⟩
    · rintro ⟨a', b', ⟨x, rfl, rfl⟩, h⟩
      have h1 : (x : H) = a := congrArg Prod.fst h
      have h2 : T x - z • (x : H) = b := congrArg Prod.snd h
      exact ⟨x, h1, h2⟩
  rw [LinearPMap.IsClosed, LinearPMap.IsClosed, hset]
  exact φ.toHomeomorph.isClosed_image

/-! ### Fundamental self-adjointness criteria -/

/-- **Real-shift self-adjointness criterion**: if `T` is symmetric and `range(T - λ) = ⊤`
for some real `λ`, then `T` is self-adjoint (and automatically densely defined). -/
theorem isSelfAdjoint_of_range_subReal_eq_top [CompleteSpace H] {T : H →ₗ.[ℂ] H}
    (hT : T.IsSymmetric) (r : ℝ) (hrange : LinearMap.range (T.subScalar (r : ℂ)).toFun = ⊤) :
    IsSelfAdjoint T := by
  have hsym_r : ∀ x y : T.domain, ⟪T x - (r : ℂ) • (x : H), (y : H)⟫_ℂ =
      ⟪(x : H), T y - (r : ℂ) • (y : H)⟫_ℂ := fun x y => by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, hT x y]
  have hD : T.IsDenselyDefined := by
    rw [LinearPMap.IsDenselyDefined, dense_iff_closure_eq, ← Submodule.topologicalClosure_coe]
    suffices htop : T.domain.topologicalClosure = ⊤ by rw [htop]; rfl
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro y hy
    obtain ⟨x, hx⟩ : ∃ x : T.domain, T x - (r : ℂ) • (x : H) = y := by
      have : y ∈ LinearMap.range (T.subScalar (r : ℂ)).toFun := hrange.symm ▸ Submodule.mem_top
      exact this
    have hx0 : (x : H) = 0 := by
      apply ext_inner_right ℂ
      intro w
      obtain ⟨u, hu⟩ : ∃ u : T.domain, T u - (r : ℂ) • (u : H) = w := by
        have : w ∈ LinearMap.range (T.subScalar (r : ℂ)).toFun := hrange.symm ▸ Submodule.mem_top
        exact this
      rw [← hu, ← hsym_r x u, hx, inner_zero_left]
      exact (Submodule.mem_orthogonal' T.domain y).mp hy (u : H) u.2
    have hxeq : x = 0 := Subtype.ext hx0
    rw [← hx, hxeq, T.map_zero, ZeroMemClass.coe_zero, smul_zero, sub_zero]
  rw [LinearPMap.isSelfAdjoint_def]
  refine le_antisymm ?_ (hT.le_adjoint hD)
  refine ⟨fun y hy => ?_, fun y x hyx => ?_⟩
  · have hmem : T† ⟨y, hy⟩ - (r : ℂ) • y ∈ LinearMap.range (T.subScalar (r : ℂ)).toFun :=
      hrange.symm ▸ Submodule.mem_top
    obtain ⟨x, hx⟩ := hmem
    change T ⟨x, x.2⟩ - (r : ℂ) • (x : H) = T† ⟨y, hy⟩ - (r : ℂ) • y at hx
    have hyx : y = (x : H) := by
      apply ext_inner_left ℂ
      intro w
      obtain ⟨u, hu⟩ : ∃ u : T.domain, T u - (r : ℂ) • (u : H) = w := by
        have : w ∈ LinearMap.range (T.subScalar (r : ℂ)).toFun := hrange.symm ▸ Submodule.mem_top
        exact this
      rw [← hu]
      suffices hzero : ⟪T u - (r : ℂ) • (u : H), y - (x : H)⟫_ℂ = 0 by
        rwa [inner_sub_right, sub_eq_zero] at hzero
      rw [inner_sub_right, hsym_r u ⟨x, x.2⟩, hx]
      simp only [inner_sub_left, inner_smul_left, Complex.conj_ofReal,
        inner_sub_right, inner_smul_right]
      have hfa : ⟪T† ⟨y, hy⟩, (u : H)⟫_ℂ = ⟪y, T u⟫_ℂ :=
        LinearPMap.adjoint_isFormalAdjoint hD ⟨y, hy⟩ u
      rw [← inner_conj_symm (T u) y, ← hfa, inner_conj_symm]
      ring
    exact hyx ▸ x.2
  · have hle := hT.le_adjoint hD
    exact (hle.2 hyx.symm).symm

/-- **Fundamental `±iμ` criterion for self-adjointness**: if `T` is symmetric and
`range(T - iμ) = ⊤` and `range(T + iμ) = ⊤` for some `μ ≠ 0`, then `IsSelfAdjoint T`. -/
theorem isSelfAdjoint_of_range_subScalar_pm_I [CompleteSpace H] {T : H →ₗ.[ℂ] H}
    (hT : T.IsSymmetric) {μ : ℝ} (_hμ : μ ≠ 0)
    (hplus : LinearMap.range (T.subScalar (μ * Complex.I)).toFun = ⊤)
    (hminus : LinearMap.range (T.subScalar (-(μ * Complex.I))).toFun = ⊤) :
    IsSelfAdjoint T := by
  have hD : T.IsDenselyDefined := by
    rw [LinearPMap.IsDenselyDefined, dense_iff_closure_eq, ← Submodule.topologicalClosure_coe]
    suffices htop : T.domain.topologicalClosure = ⊤ by rw [htop]; rfl
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro y hy
    obtain ⟨x, hx⟩ : ∃ x : T.domain, T x - (μ * Complex.I) • (x : H) = y := by
      have : y ∈ LinearMap.range (T.subScalar (μ * Complex.I)).toFun := hplus.symm ▸ Submodule.mem_top
      exact this
    have hx0 : (x : H) = 0 := by
      apply ext_inner_right ℂ
      intro w
      obtain ⟨u, hu⟩ : ∃ u : T.domain, T u - (-(μ * Complex.I)) • (u : H) = w := by
        have : w ∈ LinearMap.range (T.subScalar (-(μ * Complex.I))).toFun :=
          hminus.symm ▸ Submodule.mem_top
        exact this
      rw [← hu, inner_zero_left]
      have hsym : ⟪T x - (μ * Complex.I) • (x : H), (u : H)⟫_ℂ =
          ⟪(x : H), T u - (-(μ * Complex.I)) • (u : H)⟫_ℂ := by
        simp only [neg_smul, sub_neg_eq_add, inner_sub_left, inner_add_right, inner_smul_left,
          inner_smul_right, map_mul, Complex.conj_ofReal, Complex.conj_I, hT x u, mul_neg]
        ring
      rw [← hsym, hx]
      exact (Submodule.mem_orthogonal' T.domain y).mp hy (u : H) u.2
    have hxeq : x = 0 := Subtype.ext hx0
    rw [← hx, hxeq, T.map_zero, ZeroMemClass.coe_zero, smul_zero, sub_zero]
  rw [LinearPMap.isSelfAdjoint_def]
  refine le_antisymm ?_ (hT.le_adjoint hD)
  refine ⟨fun y hy => ?_, fun y x hyx => ((hT.le_adjoint hD).2 hyx.symm).symm⟩
  have hmem : T† ⟨y, hy⟩ - (μ * Complex.I) • y ∈
      LinearMap.range (T.subScalar (μ * Complex.I)).toFun :=
    hplus.symm ▸ Submodule.mem_top
  obtain ⟨x, hx⟩ := hmem
  change T ⟨x, x.2⟩ - (μ * Complex.I) • (x : H) = T† ⟨y, hy⟩ - (μ * Complex.I) • y at hx
  have hyx : y = (x : H) := by
    apply ext_inner_left ℂ
    intro w
    obtain ⟨u, hu⟩ : ∃ u : T.domain, T u - (-(μ * Complex.I)) • (u : H) = w := by
      have : w ∈ LinearMap.range (T.subScalar (-(μ * Complex.I))).toFun :=
        hminus.symm ▸ Submodule.mem_top
      exact this
    rw [← hu]
    suffices hzero : ⟪T u - (-(μ * Complex.I)) • (u : H), y - (x : H)⟫_ℂ = 0 by
      rwa [inner_sub_right, sub_eq_zero] at hzero
    rw [inner_sub_right]
    have hsym_u : ⟪T u - (-(μ * Complex.I)) • (u : H), (x : H)⟫_ℂ =
        ⟪(u : H), T ⟨x, x.2⟩ - (μ * Complex.I) • (x : H)⟫_ℂ := by
      simp only [inner_sub_left, inner_sub_right, inner_smul_left,
        inner_smul_right, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, hT u ⟨x, x.2⟩]
      ring
    rw [hsym_u, hx]
    simp only [inner_sub_left, inner_smul_left, inner_sub_right,
      inner_smul_right, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
    have hfa : ⟪T† ⟨y, hy⟩, (u : H)⟫_ℂ = ⟪y, T u⟫_ℂ :=
      LinearPMap.adjoint_isFormalAdjoint hD ⟨y, hy⟩ u
    rw [← inner_conj_symm (T u) y, ← hfa, inner_conj_symm]
    ring
  exact hyx ▸ x.2

/-- If `T` is closed and symmetric and `z.im ≠ 0`, then `range(T - z)` is closed. -/
theorem _root_.LinearPMap.IsSymmetric.isClosed_range_subScalar [CompleteSpace H] {T : H →ₗ.[ℂ] H}
    (hT : T.IsSymmetric) (hC : T.IsClosed) {z : ℂ} (hz : z.im ≠ 0) :
    IsClosed (LinearMap.range (T.subScalar z).toFun : Set H) := by
  have hCz : (T.subScalar z).IsClosed := (subScalar_isClosed_iff z).mpr hC
  rw [← isSeqClosed_iff_isClosed]
  intro u y hu hlim
  choose x hx using hu
  have hCauchy_x : CauchySeq (fun n => (x n : H)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have him : 0 < |z.im| := abs_pos.mpr hz
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (|z.im| * ε) (mul_pos him hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hbd := hT.abs_im_mul_norm_le_norm_subScalar z (x m - x n)
    have hdiff : T.subScalar z (x m - x n) = u m - u n := by
      change (T.subScalar z).toFun (x m - x n) = u m - u n
      rw [map_sub, hx m, hx n]
    rw [hdiff] at hbd
    have hdist : ‖u m - u n‖ < |z.im| * ε := by simpa [dist_eq_norm] using hN m hm n hn
    have : |z.im| * ‖(x m : H) - (x n : H)‖ < |z.im| * ε := lt_of_le_of_lt hbd hdist
    exact lt_of_mul_lt_mul_left this him.le
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hCauchy_x
  have hmem : (x₀, y) ∈ (T.subScalar z).graph := by
    have hseq : Tendsto (fun n => ((x n : H), u n)) atTop (𝓝 (x₀, y)) := hx₀.prodMk_nhds hlim
    have hmem_n : ∀ n, ((x n : H), u n) ∈ ((T.subScalar z).graph : Set (H × H)) := fun n => by
      rw [SetLike.mem_coe, LinearPMap.mem_graph_iff]
      exact ⟨x n, rfl, hx n⟩
    exact hCz.mem_of_tendsto hseq (Eventually.of_forall hmem_n)
  rw [LinearPMap.mem_graph_iff] at hmem
  obtain ⟨x', -, hval⟩ := hmem
  exact ⟨x', hval⟩

/-- Essential self-adjointness criterion: if `T` is densely defined symmetric and
`range(T - iμ)` and `range(T + iμ)` are dense for some `μ ≠ 0`, then `T` is essentially
self-adjoint. -/
theorem isEssentiallySelfAdjoint_of_dense_range_pm_I [CompleteSpace H] {T : H →ₗ.[ℂ] H}
    (hD : T.IsDenselyDefined) (hT : T.IsSymmetric) {μ : ℝ} (hμ : μ ≠ 0)
    (hplus : Dense (LinearMap.range (T.subScalar (μ * Complex.I)).toFun : Set H))
    (hminus : Dense (LinearMap.range (T.subScalar (-(μ * Complex.I))).toFun : Set H)) :
    T.IsEssentiallySelfAdjoint := by
  have hcl : T.IsClosable := hT.isClosable hD
  refine ⟨hcl, ?_⟩
  have hsym_cl : T.closure.IsSymmetric := hT.closure_isSymmetric hD
  have hC_cl : T.closure.IsClosed := hcl.closure_isClosed
  refine isSelfAdjoint_of_range_subScalar_pm_I hsym_cl hμ ?_ ?_
  · have hclosed := hsym_cl.isClosed_range_subScalar hC_cl (z := μ * Complex.I) (by simp [hμ])
    have hsub : (LinearMap.range (T.subScalar (μ * Complex.I)).toFun : Set H) ⊆
        (LinearMap.range (T.closure.subScalar (μ * Complex.I)).toFun : Set H) := by
      rintro y ⟨x, rfl⟩
      refine ⟨⟨x, T.le_closure.1 x.2⟩, ?_⟩
      change T.closure ⟨x, T.le_closure.1 x.2⟩ - (μ * Complex.I) • (x : H) =
        T ⟨x, x.2⟩ - (μ * Complex.I) • (x : H)
      rw [← T.le_closure.2 (rfl : (x : H) = (⟨x, T.le_closure.1 x.2⟩ : T.closure.domain))]
      rfl
    have hdense : Dense (LinearMap.range (T.closure.subScalar (μ * Complex.I)).toFun : Set H) :=
      hplus.mono hsub
    rw [Submodule.eq_top_iff']
    intro v
    have hv : v ∈ (LinearMap.range (T.closure.subScalar (μ * Complex.I)).toFun : Set H) := by
      rw [← hclosed.closure_eq, hdense.closure_eq]; trivial
    exact hv
  · have hclosed := hsym_cl.isClosed_range_subScalar hC_cl (z := -(μ * Complex.I)) (by simp [hμ])
    have hsub : (LinearMap.range (T.subScalar (-(μ * Complex.I))).toFun : Set H) ⊆
        (LinearMap.range (T.closure.subScalar (-(μ * Complex.I))).toFun : Set H) := by
      rintro y ⟨x, rfl⟩
      refine ⟨⟨x, T.le_closure.1 x.2⟩, ?_⟩
      change T.closure ⟨x, T.le_closure.1 x.2⟩ - (-(μ * Complex.I)) • (x : H) =
        T ⟨x, x.2⟩ - (-(μ * Complex.I)) • (x : H)
      rw [← T.le_closure.2 (rfl : (x : H) = (⟨x, T.le_closure.1 x.2⟩ : T.closure.domain))]
      rfl
    have hdense : Dense (LinearMap.range (T.closure.subScalar (-(μ * Complex.I))).toFun : Set H) :=
      hminus.mono hsub
    rw [Submodule.eq_top_iff']
    intro v
    have hv : v ∈ (LinearMap.range (T.closure.subScalar (-(μ * Complex.I))).toFun : Set H) := by
      rw [← hclosed.closure_eq, hdense.closure_eq]; trivial
    exact hv

/-- Essential self-adjointness via trivial deficiency subspaces `ker(T† ± iμ) = ⊥`. -/
theorem isEssentiallySelfAdjoint_of_ker_adjoint_pm_I [CompleteSpace H] {T : H →ₗ.[ℂ] H}
    (hD : T.IsDenselyDefined) (hT : T.IsSymmetric) {μ : ℝ} (hμ : μ ≠ 0)
    (hker_plus : (T†.subScalar (μ * Complex.I)).ker = ⊥)
    (hker_minus : (T†.subScalar (-(μ * Complex.I))).ker = ⊥) :
    T.IsEssentiallySelfAdjoint := by
  refine isEssentiallySelfAdjoint_of_dense_range_pm_I hD hT hμ ?_ ?_
  · rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe]
    suffices htop : (LinearMap.range (T.subScalar (μ * Complex.I)).toFun).topologicalClosure = ⊤ by
      rw [htop]; rfl
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro y hy
    have hy_mem : y ∈ T†.domain := by
      apply LinearPMap.mem_adjoint_domain_of_exists
      refine ⟨-(μ * Complex.I) • y, fun x => ?_⟩
      have h0 : ⟪y, T x - (μ * Complex.I) • (x : H)⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal' _ y).mp hy _ ⟨x, rfl⟩
      simp only [inner_sub_right, inner_smul_right, sub_eq_zero] at h0
      rw [h0, inner_smul_left, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    have hy_val : T† ⟨y, hy_mem⟩ = -(μ * Complex.I) • y := by
      apply LinearPMap.adjoint_apply_eq hD
      intro x
      have h0 : ⟪y, T x - (μ * Complex.I) • (x : H)⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal' _ y).mp hy _ ⟨x, rfl⟩
      simp only [inner_sub_right, inner_smul_right, sub_eq_zero] at h0
      change ⟪-(μ * Complex.I) • y, (x : H)⟫_ℂ = ⟪y, T x⟫_ℂ
      rw [h0, inner_smul_left, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    have hy_ker : y ∈ (T†.subScalar (-(μ * Complex.I))).ker := by
      rw [LinearPMap.mem_ker_iff]
      refine ⟨⟨y, hy_mem⟩, rfl, ?_⟩
      change T† ⟨y, hy_mem⟩ - (-(μ * Complex.I)) • y = 0
      simp [hy_val]
    rw [hker_minus] at hy_ker
    exact hy_ker
  · rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe]
    suffices htop :
        (LinearMap.range (T.subScalar (-(μ * Complex.I))).toFun).topologicalClosure = ⊤ by
      rw [htop]; rfl
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro y hy
    have hy_mem : y ∈ T†.domain := by
      apply LinearPMap.mem_adjoint_domain_of_exists
      refine ⟨(μ * Complex.I) • y, fun x => ?_⟩
      have h0 : ⟪y, T x - (-(μ * Complex.I)) • (x : H)⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal' _ y).mp hy _ ⟨x, rfl⟩
      simp only [inner_sub_right, inner_smul_right, neg_mul, sub_neg_eq_add] at h0
      rw [inner_smul_left, map_mul, Complex.conj_ofReal, Complex.conj_I]
      have h0' : ⟪y, T x⟫_ℂ = -((μ : ℂ) * Complex.I * ⟪y, (x : H)⟫_ℂ) := eq_neg_of_add_eq_zero_left h0
      rw [h0']
      ring
    have hy_val : T† ⟨y, hy_mem⟩ = (μ * Complex.I) • y := by
      apply LinearPMap.adjoint_apply_eq hD
      intro x
      have h0 : ⟪y, T x - (-(μ * Complex.I)) • (x : H)⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal' _ y).mp hy _ ⟨x, rfl⟩
      simp only [inner_sub_right, inner_smul_right, neg_mul, sub_neg_eq_add] at h0
      rw [inner_smul_left, map_mul, Complex.conj_ofReal, Complex.conj_I]
      have h0' : ⟪y, T x⟫_ℂ = -((μ : ℂ) * Complex.I * ⟪y, (x : H)⟫_ℂ) := eq_neg_of_add_eq_zero_left h0
      rw [h0']
      ring
    have hy_ker : y ∈ (T†.subScalar (μ * Complex.I)).ker := by
      rw [LinearPMap.mem_ker_iff]
      refine ⟨⟨y, hy_mem⟩, rfl, ?_⟩
      change T† ⟨y, hy_mem⟩ - (μ * Complex.I) • y = 0
      simp [hy_val]
    rw [hker_plus] at hy_ker
    exact hy_ker

/-! ### Bundled `SelfAdjointOperator` -/

/-- A bundled self-adjoint unbounded operator on a complex Hilbert space `H`. -/
@[ext]
structure SelfAdjointOperator (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  toPMap : H →ₗ.[ℂ] H
  isSelfAdjoint : IsSelfAdjoint toPMap

attribute [coe] SelfAdjointOperator.toPMap

instance [CompleteSpace H] : CoeOut (SelfAdjointOperator H) (H →ₗ.[ℂ] H) :=
  ⟨SelfAdjointOperator.toPMap⟩

namespace SelfAdjointOperator

variable [CompleteSpace H]

theorem isSymmetric (T : SelfAdjointOperator H) : T.toPMap.IsSymmetric :=
  isSelfAdjoint_isSymmetric T.isSelfAdjoint

theorem isClosed (T : SelfAdjointOperator H) : T.toPMap.IsClosed :=
  T.isSelfAdjoint.isClosed

theorem dense_domain (T : SelfAdjointOperator H) : Dense (T.toPMap.domain : Set H) :=
  T.isSelfAdjoint.dense_domain

/-- Promote a bounded self-adjoint `ContinuousLinearMap` to a `SelfAdjointOperator`. -/
def ofCLM (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) : SelfAdjointOperator H where
  toPMap := A.toPMap ⊤
  isSelfAdjoint := by
    rw [LinearPMap.isSelfAdjoint_def,
      ContinuousLinearMap.toPMap_adjoint_eq_adjoint_toPMap_of_dense A dense_univ]
    have : A.adjoint = A := hA
    rw [this]

end SelfAdjointOperator

/-! ### Closed-graph domination and core equivalence -/

/-- The graph of `T` viewed as a submodule of the `L²` product `WithLp 2 (H × H)`. -/
def graphL2 (T : H →ₗ.[ℂ] H) : Submodule ℂ (WithLp 2 (H × H)) :=
  T.graph.map (WithLp.linearEquiv 2 ℂ (H × H)).symm.toLinearMap

theorem isClosed_graphL2_iff {T : H →ₗ.[ℂ] H} :
    IsClosed (graphL2 T : Set (WithLp 2 (H × H))) ↔ T.IsClosed := by
  have hset : (graphL2 T : Set (WithLp 2 (H × H))) =
      (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm '' (T.graph : Set (H × H)) := by
    ext p
    simp [graphL2, SetLike.mem_coe]
  rw [LinearPMap.IsClosed, hset]
  exact (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.toHomeomorph.isClosed_image

/-- **Closed-graph domination**: if `A` and `B` are closed operators and `A.domain ≤ B.domain`,
then `B` is relatively bounded with respect to `A`: `‖B x‖ ≤ C (‖A x‖ + ‖x‖)`. -/
theorem graphNorm_dominated_of_domain_le [CompleteSpace H] {A B : H →ₗ.[ℂ] H}
    (hA : A.IsClosed) (hB : B.IsClosed) (hdom : A.domain ≤ B.domain) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : A.domain, ‖B ⟨x, hdom x.2⟩‖ ≤ C * (‖A x‖ + ‖(x : H)‖) := by
  have : CompleteSpace (graphL2 A) := (isClosed_graphL2_iff.mpr hA).completeSpace_coe
  have hmemA : ∀ p : graphL2 A, (WithLp.ofLp (p : WithLp 2 (H × H))).1 ∈ A.domain := by
    rintro ⟨p, hp⟩
    rcases Submodule.mem_map.mp hp with ⟨⟨a, b⟩, hab, rfl⟩
    exact LinearPMap.mem_domain_of_mem_graph hab
  let g : graphL2 A →ₗ[ℂ] H :=
    { toFun := fun p => B ⟨(WithLp.ofLp (p : WithLp 2 (H × H))).1, hdom (hmemA p)⟩
      map_add' := fun p q => by
        have := B.map_add ⟨_, hdom (hmemA p)⟩ ⟨_, hdom (hmemA q)⟩
        exact this
      map_smul' := fun c p => by
        have := B.map_smul c ⟨_, hdom (hmemA p)⟩
        exact this }
  have hclosed_g : IsClosed (g.graph : Set (graphL2 A × H)) := by
    have hcont : Continuous (fun q : graphL2 A × H =>
        ((WithLp.ofLp (q.1 : WithLp 2 (H × H))).1, q.2)) := by
      refine Continuous.prodMk ?_ continuous_snd
      exact continuous_fst.comp ((WithLp.prodContinuousLinearEquiv 2 ℂ H H).continuous.comp
        (continuous_subtype_val.comp continuous_fst))
    have hpre : (g.graph : Set (graphL2 A × H)) =
        (fun q : graphL2 A × H => ((WithLp.ofLp (q.1 : WithLp 2 (H × H))).1, q.2)) ⁻¹'
          (B.graph : Set (H × H)) := by
      ext ⟨p, y⟩
      simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_preimage,
        LinearPMap.mem_graph_iff]
      constructor
      · rintro rfl
        exact ⟨⟨(WithLp.ofLp (p : WithLp 2 (H × H))).1, hdom (hmemA p)⟩, rfl, rfl⟩
      · rintro ⟨z, hz1, hz2⟩
        have hz : z = ⟨(WithLp.ofLp (p : WithLp 2 (H × H))).1, hdom (hmemA p)⟩ :=
          Subtype.ext hz1
        rw [← hz2, hz]
        rfl
    rw [hpre]
    exact hB.preimage hcont
  let gL : graphL2 A →L[ℂ] H := ContinuousLinearMap.ofIsClosedGraph hclosed_g
  refine ⟨‖gL‖, norm_nonneg gL, fun x => ?_⟩
  let px : graphL2 A :=
    ⟨WithLp.toLp 2 ((x : H), A x), Submodule.mem_map.mpr ⟨((x : H), A x), A.mem_graph x, rfl⟩⟩
  have hgx : gL px = B ⟨x, hdom x.2⟩ := rfl
  rw [← hgx]
  refine (gL.le_opNorm px).trans ?_
  gcongr
  have hnorm_px : ‖px‖ ≤ ‖(x : H)‖ + ‖A x‖ := by
    have hsq : ‖px‖ ^ 2 = ‖(x : H)‖ ^ 2 + ‖A x‖ ^ 2 := by
      change ‖WithLp.toLp 2 ((x : H), A x)‖ ^ 2 = _
      exact WithLp.prod_norm_sq_eq_of_L2 _
    nlinarith [norm_nonneg px, norm_nonneg (x : H), norm_nonneg (A x)]
  linarith

/-- If `A` and `B` are closed operators with the same domain, then they have the same cores. -/
theorem hasCore_iff_of_domain_eq [CompleteSpace H] {A B : H →ₗ.[ℂ] H}
    (hA : A.IsClosed) (hB : B.IsClosed) (hdom : A.domain = B.domain) (S : Submodule ℂ H) :
    A.HasCore S ↔ B.HasCore S := by
  suffices h : ∀ {A B : H →ₗ.[ℂ] H}, A.IsClosed → B.IsClosed → A.domain = B.domain →
      A.HasCore S → B.HasCore S from
    ⟨h hA hB hdom, h hB hA hdom.symm⟩
  intro A B hA hB hdom hcore
  obtain ⟨C, hC0, hC⟩ := graphNorm_dominated_of_domain_le hA hB hdom.le
  refine ⟨hdom ▸ hcore.le_domain, ?_⟩
  have hcl_le : (B.domRestrict S).closure ≤ B := by
    have h1 := hB.isClosable.closure_mono (LinearPMap.domRestrict_le : B.domRestrict S ≤ B)
    have hB_cl : B.closure = B := LinearPMap.eq_of_eq_graph
      (hB.isClosable.graph_closure_eq_closure_graph.symm.trans hB.submodule_topologicalClosure_eq)
    rwa [hB_cl] at h1
  refine le_antisymm hcl_le ?_
  apply LinearPMap.le_of_le_graph
  have hclB : (B.domRestrict S).IsClosable := hB.isClosable.leIsClosable LinearPMap.domRestrict_le
  rw [← hclB.graph_closure_eq_closure_graph]
  rintro ⟨a, b⟩ hab
  rw [LinearPMap.mem_graph_iff] at hab
  obtain ⟨xb, rfl, rfl⟩ := hab
  let xa : A.domain := ⟨xb, hdom.symm.le xb.2⟩
  have hmemA : ((xb : H), A xa) ∈ (A.domRestrict S).closure.graph := by
    rw [hcore.closure_eq]
    exact A.mem_graph xa
  have hclA : (A.domRestrict S).IsClosable := hA.isClosable.leIsClosable LinearPMap.domRestrict_le
  rw [← hclA.graph_closure_eq_closure_graph] at hmemA
  change ((xb : H), A xa) ∈ _root_.closure ((A.domRestrict S).graph : Set (H × H)) at hmemA
  change ((xb : H), B xb) ∈ _root_.closure ((B.domRestrict S).graph : Set (H × H))
  rw [Metric.mem_closure_iff] at hmemA ⊢
  intro ε hε
  let δ : ℝ := ε / (2 * C + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨⟨u, v⟩, huv, hdist⟩ := hmemA δ hδ
  rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at huv
  obtain ⟨xu, rfl, rfl⟩ := huv
  have hxuS : (xu : H) ∈ S := xu.2.1
  have hxuA : (xu : H) ∈ A.domain := xu.2.2
  have hxuB : (xu : H) ∈ (B.domRestrict S).domain := ⟨hxuS, hdom.le hxuA⟩
  refine ⟨((xu : H), B.domRestrict S ⟨xu, hxuB⟩),
    (B.domRestrict S).mem_graph ⟨xu, hxuB⟩, ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hdist ⊢
  rw [dist_eq_norm, dist_eq_norm] at hdist ⊢
  refine ⟨lt_of_lt_of_le hdist.1 (div_le_self hε.le (by linarith)), ?_⟩
  have hBres : B.domRestrict S ⟨xu, hxuB⟩ = B ⟨xu, hdom.le hxuA⟩ :=
    (LinearPMap.domRestrict_le : B.domRestrict S ≤ B).2 rfl
  have hAres : A.domRestrict S xu = A ⟨xu, hxuA⟩ :=
    (LinearPMap.domRestrict_le : A.domRestrict S ≤ A).2 rfl
  have hdiff : B xb - B.domRestrict S ⟨xu, hxuB⟩ = B (xb - ⟨xu, hdom.le hxuA⟩) := by
    rw [hBres, B.map_sub]
  rw [hdiff]
  have hbd := hC (xa - ⟨xu, hxuA⟩)
  have hA_diff : A (xa - ⟨xu, hxuA⟩) = A xa - A.domRestrict S xu := by
    rw [A.map_sub, hAres]
  rw [hA_diff] at hbd
  calc ‖B (xb - ⟨xu, hdom.le hxuA⟩)‖
      = ‖B ⟨(xa - ⟨xu, hxuA⟩ : A.domain), hdom.le (xa - ⟨xu, hxuA⟩).2⟩‖ := rfl
    _ ≤ C * (‖A xa - A.domRestrict S xu‖ + ‖(xa : H) - (xu : H)‖) := hbd
    _ ≤ C * (δ + δ) := by
        gcongr
        · exact hdist.2.le
        · exact hdist.1.le
    _ = 2 * C * δ := by ring
    _ < (2 * C + 1) * δ := by nlinarith
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-! ### Unitary conjugation of unbounded operators -/

private theorem mem_domain_symm_of_mem_map (U : H₁ ≃ₗᵢ[ℂ] H₂) (T : H₁ →ₗ.[ℂ] H₁)
    {y : H₂} (hy : y ∈ T.domain.map U.toLinearMap) : U.symm y ∈ T.domain := by
  rcases Submodule.mem_map.mp hy with ⟨x, hx, hxy⟩
  have hxy' : U x = y := hxy
  rw [← hxy', U.symm_apply_apply]
  exact hx

/-- Unitary conjugation `U T U*` of an unbounded operator `T : H₁ →ₗ.[ℂ] H₁` by
`U : H₁ ≃ₗᵢ[ℂ] H₂`. -/
def _root_.LinearPMap.conjUnitary (U : H₁ ≃ₗᵢ[ℂ] H₂) (T : H₁ →ₗ.[ℂ] H₁) : H₂ →ₗ.[ℂ] H₂ where
  domain := T.domain.map U.toLinearMap
  toFun :=
    { toFun := fun y => U (T ⟨U.symm (y : H₂), mem_domain_symm_of_mem_map U T y.2⟩)
      map_add' := fun y₁ y₂ => by
        let x₁ : T.domain := ⟨U.symm (y₁ : H₂), mem_domain_symm_of_mem_map U T y₁.2⟩
        let x₂ : T.domain := ⟨U.symm (y₂ : H₂), mem_domain_symm_of_mem_map U T y₂.2⟩
        have hsum : (⟨U.symm ((y₁ + y₂ : _) : H₂), mem_domain_symm_of_mem_map U T (y₁ + y₂).2⟩ :
            T.domain) = x₁ + x₂ := Subtype.ext (map_add U.symm (y₁ : H₂) (y₂ : H₂))
        rw [hsum, T.map_add, map_add]
      map_smul' := fun c y => by
        let x : T.domain := ⟨U.symm (y : H₂), mem_domain_symm_of_mem_map U T y.2⟩
        have hsmul : (⟨U.symm ((c • y : _) : H₂), mem_domain_symm_of_mem_map U T (c • y).2⟩ :
            T.domain) = c • x := Subtype.ext (map_smul U.symm c (y : H₂))
        rw [RingHom.id_apply, hsmul, T.map_smul, map_smul] }

@[simp]
theorem conjUnitary_domain (U : H₁ ≃ₗᵢ[ℂ] H₂) (T : H₁ →ₗ.[ℂ] H₁) :
    (T.conjUnitary U).domain = T.domain.map U.toLinearMap := rfl

theorem conjUnitary_mem (U : H₁ ≃ₗᵢ[ℂ] H₂) (T : H₁ →ₗ.[ℂ] H₁) {x : H₁} (hx : x ∈ T.domain) :
    U x ∈ (T.conjUnitary U).domain :=
  Submodule.mem_map.mpr ⟨x, hx, rfl⟩

theorem conjUnitary_apply (U : H₁ ≃ₗᵢ[ℂ] H₂) (T : H₁ →ₗ.[ℂ] H₁) (x : T.domain)
    (hx : U (x : H₁) ∈ (T.conjUnitary U).domain := conjUnitary_mem U T x.2) :
    T.conjUnitary U ⟨U (x : H₁), hx⟩ = U (T x) := by
  change U (T ⟨U.symm (U (x : H₁)), _⟩) = U (T x)
  congr 2
  apply Subtype.ext
  exact U.symm_apply_apply (x : H₁)

theorem conjUnitary_apply_symm (U : H₁ ≃ₗᵢ[ℂ] H₂) (T : H₁ →ₗ.[ℂ] H₁)
    (y : (T.conjUnitary U).domain) :
    T.conjUnitary U y = U (T ⟨U.symm (y : H₂), mem_domain_symm_of_mem_map U T y.2⟩) := rfl

theorem conjUnitary_dense_domain (U : H₁ ≃ₗᵢ[ℂ] H₂) {T : H₁ →ₗ.[ℂ] H₁}
    (hD : T.IsDenselyDefined) : (T.conjUnitary U).IsDenselyDefined := by
  rw [LinearPMap.IsDenselyDefined, conjUnitary_domain, Submodule.map_coe]
  have heq : (U.toLinearMap '' (T.domain : Set H₁)) = U.symm ⁻¹' (T.domain : Set H₁) := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro hy
      exact ⟨U.symm y, hy, U.apply_symm_apply y⟩
  rw [heq]
  exact hD.preimage U.symm.toHomeomorph.isOpenMap

theorem conjUnitary_isSymmetric (U : H₁ ≃ₗᵢ[ℂ] H₂) {T : H₁ →ₗ.[ℂ] H₁}
    (hT : T.IsSymmetric) : (T.conjUnitary U).IsSymmetric := by
  intro y₁ y₂
  rcases Submodule.mem_map.mp y₁.2 with ⟨x₁, hx₁, hxy₁⟩
  rcases Submodule.mem_map.mp y₂.2 with ⟨x₂, hx₂, hxy₂⟩
  have hy₁ : y₁ = ⟨U x₁, conjUnitary_mem U T hx₁⟩ := Subtype.ext hxy₁.symm
  have hy₂ : y₂ = ⟨U x₂, conjUnitary_mem U T hx₂⟩ := Subtype.ext hxy₂.symm
  rw [hy₁, hy₂, conjUnitary_apply U T ⟨x₁, hx₁⟩, conjUnitary_apply U T ⟨x₂, hx₂⟩]
  simp only [LinearIsometryEquiv.inner_map_map]
  exact hT ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩

theorem conjUnitary_isSemiboundedBelow (U : H₁ ≃ₗᵢ[ℂ] H₂) {T : H₁ →ₗ.[ℂ] H₁} {m : ℝ}
    (hT : T.IsSemiboundedBelow m) : (T.conjUnitary U).IsSemiboundedBelow m := by
  refine ⟨conjUnitary_isSymmetric U hT.1, fun y => ?_⟩
  rcases Submodule.mem_map.mp y.2 with ⟨x, hx, hxy⟩
  have hy : y = ⟨U x, conjUnitary_mem U T hx⟩ := Subtype.ext hxy.symm
  rw [hy, conjUnitary_apply U T ⟨x, hx⟩]
  simp only [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.inner_map_map]
  exact hT.2 ⟨x, hx⟩

theorem conjUnitary_adjoint [CompleteSpace H₁] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) {T : H₁ →ₗ.[ℂ] H₁} (hD : T.IsDenselyDefined) :
    (T.conjUnitary U)† = (T†).conjUnitary U := by
  have hDU := conjUnitary_dense_domain U hD
  apply LinearPMap.ext
  · ext y
    simp only [LinearPMap.mem_adjoint_domain_iff, conjUnitary_domain, Submodule.mem_map]
    constructor
    · intro hcont
      refine ⟨U.symm y, ?_, U.apply_symm_apply y⟩
      let e : T.domain → (T.conjUnitary U).domain :=
        fun x => ⟨U (x : H₁), conjUnitary_mem U T x.2⟩
      have he : Continuous e := Continuous.subtype_mk (U.continuous.comp continuous_subtype_val) _
      have hcomp : ((innerₛₗ ℂ (U.symm y)).comp T.toFun : T.domain → ℂ) =
          ((innerₛₗ ℂ y).comp (T.conjUnitary U).toFun) ∘ e := by
        ext x
        simp only [LinearMap.comp_apply, LinearPMap.toFun_eq_coe, innerₛₗ_apply_apply,
          Function.comp_apply, e, conjUnitary_apply]
        rw [← U.inner_map_map (U.symm y) (T x), U.apply_symm_apply]
      rw [hcomp]
      exact hcont.comp he
    · rintro ⟨w, hw, rfl⟩
      let e' : (T.conjUnitary U).domain → T.domain := fun z =>
        ⟨U.symm (z : H₂), mem_domain_symm_of_mem_map U T z.2⟩
      have he' : Continuous e' :=
        Continuous.subtype_mk (U.symm.continuous.comp continuous_subtype_val) _
      have hcomp : ∀ z : (T.conjUnitary U).domain,
          ((innerₛₗ ℂ (U.toLinearMap w)).comp (T.conjUnitary U).toFun) z =
            ((innerₛₗ ℂ w).comp T.toFun) (e' z) := fun z => by
        simp only [LinearMap.comp_apply, LinearPMap.toFun_eq_coe, innerₛₗ_apply_apply,
          e', conjUnitary_apply_symm]
        exact U.inner_map_map w _
      exact (hw.comp he').congr (fun z => (hcomp z).symm)
  · intro y hy1 hy2
    rcases Submodule.mem_map.mp hy2 with ⟨w, hw, hwy⟩
    have hwy' : U w = y := hwy
    have hy2' : (⟨y, hy2⟩ : ((T†).conjUnitary U).domain) = ⟨U w, conjUnitary_mem U (T†) hw⟩ :=
      Subtype.ext hwy'.symm
    rw [hy2', conjUnitary_apply U (T†) ⟨w, hw⟩]
    refine LinearPMap.adjoint_apply_eq hDU ⟨y, hy1⟩ fun z => ?_
    rcases Submodule.mem_map.mp z.2 with ⟨x, hx, hxz⟩
    have hxz' : U x = (z : H₂) := hxz
    have hz : z = ⟨U x, conjUnitary_mem U T hx⟩ := Subtype.ext hxz'.symm
    rw [hz, conjUnitary_apply U T ⟨x, hx⟩]
    change ⟪U (T† ⟨w, hw⟩), U x⟫_ℂ = ⟪y, U (T ⟨x, hx⟩)⟫_ℂ
    rw [← hwy', U.inner_map_map, U.inner_map_map]
    exact LinearPMap.adjoint_isFormalAdjoint hD ⟨w, hw⟩ ⟨x, hx⟩

theorem conjUnitary_isSelfAdjoint [CompleteSpace H₁] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) {T : H₁ →ₗ.[ℂ] H₁} (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (T.conjUnitary U) := by
  rw [LinearPMap.isSelfAdjoint_def, conjUnitary_adjoint U hT.dense_domain,
    LinearPMap.isSelfAdjoint_def.mp hT]

/-- Unitary conjugation of a bundled `SelfAdjointOperator`. -/
def SelfAdjointOperator.conjUnitary [CompleteSpace H₁] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (T : SelfAdjointOperator H₁) : SelfAdjointOperator H₂ where
  toPMap := T.toPMap.conjUnitary U
  isSelfAdjoint := conjUnitary_isSelfAdjoint U T.isSelfAdjoint

theorem conjUnitary_smul (U : H₁ ≃ₗᵢ[ℂ] H₂) (c : ℂ) (T : H₁ →ₗ.[ℂ] H₁) :
    (c • T).conjUnitary U = c • (T.conjUnitary U) := by
  apply LinearPMap.ext
  · rfl
  · intro y hy1 hy2
    rcases Submodule.mem_map.mp hy1 with ⟨x, hx, hxy⟩
    have hxy' : U x = y := hxy
    have h1 : (⟨y, hy1⟩ : ((c • T).conjUnitary U).domain) =
        ⟨U x, conjUnitary_mem U (c • T) hx⟩ := Subtype.ext hxy'.symm
    have h2 : (⟨y, hy2⟩ : (c • T.conjUnitary U).domain) =
        ⟨U x, conjUnitary_mem U T hx⟩ := Subtype.ext hxy'.symm
    rw [h1, h2, conjUnitary_apply U (c • T) ⟨x, hx⟩, LinearPMap.smul_apply]
    change U (c • T ⟨x, hx⟩) = c • (T.conjUnitary U ⟨U x, conjUnitary_mem U T hx⟩)
    rw [conjUnitary_apply U T ⟨x, hx⟩, map_smul]

end PauliFierzUV.Foundations.Operators
