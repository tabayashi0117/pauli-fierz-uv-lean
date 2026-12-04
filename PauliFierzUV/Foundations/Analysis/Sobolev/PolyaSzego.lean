import PauliFierzUV.Foundations.Analysis.Basic
import PauliFierzUV.Foundations.Analysis.IMS.Localization
import PauliFierzUV.Foundations.Analysis.Sobolev.WeakGrad
import PauliFierzUV.Foundations.Analysis.Sobolev.Density
import PauliFierzUV.Foundations.Analysis.Sobolev.ChainRule
import PauliFierzUV.Foundations.Analysis.Sobolev.Laplacian
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Pólya–Szegő Symmetric Decreasing Rearrangement in `ℝ³` via Polarization

This module proves the 3D Pólya–Szegő symmetrization theorem (`exists_radial_decreasing_polya_szego`)
without geometric measure theory, coarea formulas, or isoperimetric inequalities, using the
polarization + Arzelà–Ascoli method:

1. **Affine half-space reflections `reflHalf e c` and two-point polarization `polarize e c`**:
   for any unit vector `e : Vec3` (`‖e‖ = 1`) and `c ≤ 0`, `reflHalf e c z = z - 2 (⟪z, e⟫ - c) e`
   is a measure-preserving isometric involution satisfying `‖σ z‖² - ‖z‖² = -4 c (⟪z, e⟫ - c) ≥ 0`
   on `H = {z | c ≤ ⟪z, e⟫}`.
2. **Exact invariance of `L¹`, `L²`, support, Lipschitz constant, and Dirichlet energy**:
   every polarization `polarize e c h` of a nonnegative compactly supported `L`-Lipschitz function
   `h` preserves nonnegativity, `B(0, R₀)` support, `LipschitzWith L`, `∫ h`, `∫ h²`, and (via
   Rademacher's theorem `LipschitzWith.integral_lineDeriv_mul_eq` and `HasWeakGradOn.posPart`)
   preserves the Dirichlet energy `∫ ‖∇(polarize e c h)‖² = ∫ ‖∇h‖²` **identically**.
3. **Arzelà–Ascoli compactness & Fourier–Fatou `H¹` lower semicontinuity**:
   the uniform closure `K` of the polarization orbit of `f ∈ C_c^∞(ℝ³)` in `C_b(closedBall 0 R₁, ℝ)`
   is compact (`BoundedContinuousFunction.arzela_ascoli`), closed under `polarize e c`, preserves
   `∫ g = ∫ f` and `∫ g² = ∫ f²`, and satisfies `∫ ‖weakGrad g‖² ≤ ∫ ‖gradC f‖²` (via
   `plancherel_weakGrad_norm_sq` and `Lp.eLpNorm_le_of_ae_tendsto`).
4. **Maximizing `g ↦ ∫ exp(-‖x‖²) g(x)` over compact `K`**:
   any maximizer `g_* ∈ K` cannot be strictly improved by any half-space polarization with `c < 0`,
   forcing `g_*(y) ≤ g_*(x)` for every `‖x‖ ≤ ‖y‖` (radial symmetry and radial monotonicity!).
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff InnerProductSpace NNReal BoundedContinuousFunction

namespace PauliFierzUV.Foundations.Analysis

open PauliFierzUV.Foundations.Analysis.IMS

/-! ### Section 1: Affine Half-Space Reflections and Polarization -/

/-- Linear Householder reflection `R_e(z) = z - 2 ⟪z, e⟫ e` across `eᗮ` for unit `e : Vec3`. -/
def reflLin {e : Vec3} (he : ‖e‖ = 1) : Vec3 ≃ₗᵢ[ℝ] Vec3 where
  toFun z := z - (2 * ⟪z, e⟫_ℝ) • e
  invFun z := z - (2 * ⟪z, e⟫_ℝ) • e
  map_add' x y := by rw [inner_add_left, mul_add, add_smul]; abel
  map_smul' r x := by
    simp only [RingHom.id_apply, real_inner_smul_left, smul_sub, smul_smul]
    congr 2; ring
  left_inv z := by
    simp only [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow,
      mul_one]
    rw [show 2 * (⟪z, e⟫_ℝ - 2 * ⟪z, e⟫_ℝ) = -(2 * ⟪z, e⟫_ℝ) by ring, neg_smul, sub_neg_eq_add,
      sub_add_cancel]
  right_inv z := by
    simp only [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow,
      mul_one]
    rw [show 2 * (⟪z, e⟫_ℝ - 2 * ⟪z, e⟫_ℝ) = -(2 * ⟪z, e⟫_ℝ) by ring, neg_smul, sub_neg_eq_add,
      sub_add_cancel]
  norm_map' z := by
    change ‖z - (2 * ⟪z, e⟫_ℝ) • e‖ = ‖z‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_smul, he, mul_one,
      Real.norm_eq_abs, sq_abs, real_inner_smul_right]
    ring

@[simp] lemma reflLin_apply {e : Vec3} (he : ‖e‖ = 1) (z : Vec3) :
    reflLin he z = z - (2 * ⟪z, e⟫_ℝ) • e := rfl

lemma inner_reflLin_right {e : Vec3} (he : ‖e‖ = 1) (x y : Vec3) :
    ⟪x, reflLin he y⟫_ℝ = ⟪reflLin he x, y⟫_ℝ := by
  simp only [reflLin_apply, inner_sub_right, inner_sub_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_comm y e]
  ring

/-- Affine reflection across the hyperplane `{z | ⟪z, e⟫_ℝ = c}`:
`reflHalf e c z = z - 2 (⟪z, e⟫_ℝ - c) • e`. -/
def reflHalf (e : Vec3) (c : ℝ) (z : Vec3) : Vec3 :=
  z - (2 * (⟪z, e⟫_ℝ - c)) • e

lemma reflHalf_eq_reflLin_add {e : Vec3} (he : ‖e‖ = 1) (c : ℝ) (z : Vec3) :
    reflHalf e c z = reflLin he z + (2 * c) • e := by
  unfold reflHalf
  rw [reflLin_apply]
  have h1 : (2 * (⟪z, e⟫_ℝ - c)) • e = (2 * ⟪z, e⟫_ℝ) • e - (2 * c) • e := by
    rw [mul_sub, sub_smul]
  rw [h1]; abel

lemma reflHalf_involutive {e : Vec3} (he : ‖e‖ = 1) (c : ℝ) (z : Vec3) :
    reflHalf e c (reflHalf e c z) = z := by
  have he2 : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  unfold reflHalf
  rw [inner_sub_left, real_inner_smul_left, he2, mul_one]
  rw [show 2 * (⟪z, e⟫_ℝ - 2 * (⟪z, e⟫_ℝ - c) - c) = -(2 * (⟪z, e⟫_ℝ - c)) by ring,
    neg_smul, sub_neg_eq_add, sub_add_cancel]

lemma inner_reflHalf {e : Vec3} (he : ‖e‖ = 1) (c : ℝ) (z : Vec3) :
    ⟪reflHalf e c z, e⟫_ℝ = 2 * c - ⟪z, e⟫_ℝ := by
  have he2 : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  unfold reflHalf
  rw [inner_sub_left, real_inner_smul_left, he2, mul_one]; ring

lemma norm_reflHalf_sub {e : Vec3} (he : ‖e‖ = 1) (c : ℝ) (x y : Vec3) :
    ‖reflHalf e c x - reflHalf e c y‖ = ‖x - y‖ := by
  rw [reflHalf_eq_reflLin_add he c x, reflHalf_eq_reflLin_add he c y, add_sub_add_right_eq_sub,
    ← map_sub, LinearIsometryEquiv.norm_map]

lemma norm_sq_reflHalf_sub_self {e : Vec3} (he : ‖e‖ = 1) (c : ℝ) (z : Vec3) :
    ‖reflHalf e c z‖ ^ 2 - ‖z‖ ^ 2 = -4 * c * (⟪z, e⟫_ℝ - c) := by
  unfold reflHalf
  rw [norm_sub_sq_real, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, real_inner_smul_right]
  ring

lemma norm_le_norm_reflHalf {e : Vec3} (he : ‖e‖ = 1) {c : ℝ} (hc : c ≤ 0)
    {z : Vec3} (hz : c ≤ ⟪z, e⟫_ℝ) :
    ‖z‖ ≤ ‖reflHalf e c z‖ := by
  have hsq : ‖z‖ ^ 2 ≤ ‖reflHalf e c z‖ ^ 2 := by
    have hdiff := norm_sq_reflHalf_sub_self he c z
    have hnn : 0 ≤ -4 * c * (⟪z, e⟫_ℝ - c) := mul_nonneg (by linarith) (by linarith)
    linarith
  nlinarith [norm_nonneg z, norm_nonneg (reflHalf e c z)]

lemma norm_lt_norm_reflHalf {e : Vec3} (he : ‖e‖ = 1) {c : ℝ} (hc : c < 0)
    {z : Vec3} (hz : c < ⟪z, e⟫_ℝ) :
    ‖z‖ < ‖reflHalf e c z‖ := by
  have hsq : ‖z‖ ^ 2 < ‖reflHalf e c z‖ ^ 2 := by
    have hdiff := norm_sq_reflHalf_sub_self he c z
    have hpos : 0 < -4 * c * (⟪z, e⟫_ℝ - c) := mul_pos (by linarith) (by linarith)
    linarith
  nlinarith [norm_nonneg z, norm_nonneg (reflHalf e c z)]

/-- When `x ∈ H` (`c ≤ ⟪x, e⟫`) and `y ∉ H` (`⟪y, e⟫ < c`), reflecting `y` brings it closer to `x`:
`‖x - reflHalf e c y‖ ≤ ‖x - y‖`. -/
lemma norm_sub_reflHalf_le {e : Vec3} (he : ‖e‖ = 1) (c : ℝ)
    {x y : Vec3} (hx : c ≤ ⟪x, e⟫_ℝ) (hy : ⟪y, e⟫_ℝ ≤ c) :
    ‖x - reflHalf e c y‖ ≤ ‖x - y‖ := by
  have hsq : ‖x - reflHalf e c y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    have hdiff : x - reflHalf e c y = (x - y) + (2 * (⟪y, e⟫_ℝ - c)) • e := by
      unfold reflHalf; abel
    rw [hdiff, norm_add_sq_real, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right, inner_sub_left]
    have hprod : 4 * (⟪y, e⟫_ℝ - c) * (⟪x, e⟫_ℝ - c) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith
  nlinarith [norm_nonneg (x - reflHalf e c y), norm_nonneg (x - y)]

/-- `reflHalf e c` as a `MeasurableEquiv` involution preserving Lebesgue measure on `Vec3`. -/
def reflHalfMeasEquiv {e : Vec3} (he : ‖e‖ = 1) (c : ℝ) : Vec3 ≃ᵐ Vec3 where
  toFun := reflHalf e c
  invFun := reflHalf e c
  left_inv := reflHalf_involutive he c
  right_inv := reflHalf_involutive he c
  measurable_toFun := by
    have hcont : Continuous (reflHalf e c) := by
      have heq : reflHalf e c = fun z => reflLin he z + (2 * c) • e :=
        funext (reflHalf_eq_reflLin_add he c)
      rw [heq]; exact (reflLin he).continuous.add continuous_const
    exact hcont.measurable
  measurable_invFun := by
    have hcont : Continuous (reflHalf e c) := by
      have heq : reflHalf e c = fun z => reflLin he z + (2 * c) • e :=
        funext (reflHalf_eq_reflLin_add he c)
      rw [heq]; exact (reflLin he).continuous.add continuous_const
    exact hcont.measurable

lemma measurePreserving_reflHalf {e : Vec3} (he : ‖e‖ = 1) (c : ℝ) :
    MeasurePreserving (reflHalf e c) volume volume := by
  have heq : reflHalf e c = (fun z : Vec3 => z + (2 * c) • e) ∘ reflLin he :=
    funext (reflHalf_eq_reflLin_add he c)
  rw [heq]
  exact (measurePreserving_add_right volume ((2 * c) • e)).comp (reflLin he).measurePreserving

/-- The affine hyperplane `{z : Vec3 | ⟪z, e⟫_ℝ = c}` has 3D Lebesgue measure zero when `‖e‖ = 1`. -/
lemma volume_hyperplane_inner_eq_zero {e : Vec3} (he : ‖e‖ = 1) (c : ℝ) :
    volume {z : Vec3 | ⟪z, e⟫_ℝ = c} = 0 := by
  have he2 : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  let S : AffineSubspace ℝ Vec3 := AffineSubspace.mk' (c • e) (LinearMap.ker (innerSL ℝ e).toLinearMap)
  have hS_eq : (S : Set Vec3) = {z : Vec3 | ⟪z, e⟫_ℝ = c} := by
    ext z
    simp only [S, SetLike.mem_coe, AffineSubspace.mem_mk', LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, innerSL_apply_apply, mem_ofPred_eq, vsub_eq_sub,
      inner_sub_right, real_inner_smul_right, he2, mul_one, real_inner_comm e z, sub_eq_zero]
  have hS_ne : S ≠ ⊤ := by
    intro htop
    have hmem : c • e + e ∈ (S : Set Vec3) := by rw [htop]; trivial
    rw [hS_eq] at hmem
    simp only [mem_ofPred_eq, inner_add_left, real_inner_smul_left, he2, mul_one] at hmem
    linarith
  rw [← hS_eq]
  exact Measure.addHaar_affineSubspace volume S hS_ne

/-- Two-point polarization of `h : Vec3 → ℝ` with respect to the half-space `{z | c ≤ ⟪z, e⟫_ℝ}`. -/
def polarize (e : Vec3) (c : ℝ) (h : Vec3 → ℝ) (z : Vec3) : ℝ :=
  if c ≤ ⟪z, e⟫_ℝ then max (h z) (h (reflHalf e c z)) else min (h z) (h (reflHalf e c z))

lemma polarize_nonneg {e : Vec3} {c : ℝ} {h : Vec3 → ℝ} (hh : ∀ z, 0 ≤ h z) (z : Vec3) :
    0 ≤ polarize e c h z := by
  unfold polarize
  split_ifs
  · exact le_max_of_le_left (hh z)
  · exact le_min (hh z) (hh _)

lemma polarize_le_bound {e : Vec3} {c M : ℝ} {h : Vec3 → ℝ} (hh : ∀ z, h z ≤ M) (z : Vec3) :
    polarize e c h z ≤ M := by
  unfold polarize
  split_ifs
  · exact max_le (hh z) (hh _)
  · exact min_le_of_left_le (hh z)

lemma polarize_eq_zero_of_ball {e : Vec3} (he : ‖e‖ = 1) {c R : ℝ} (hc : c ≤ 0)
    {h : Vec3 → ℝ} (hh0 : ∀ z, 0 ≤ h z) (hsupp : ∀ z, R ≤ ‖z‖ → h z = 0)
    {z : Vec3} (hz : R ≤ ‖z‖) :
    polarize e c h z = 0 := by
  unfold polarize
  split_ifs with hH
  · have hσ : R ≤ ‖reflHalf e c z‖ := hz.trans (norm_le_norm_reflHalf he hc hH)
    rw [hsupp z hz, hsupp _ hσ, max_self]
  · rw [hsupp z hz, min_eq_left (hh0 _)]

/-- **Lipschitz preservation under polarization**: if `h` is `L`-Lipschitz, then so is `polarize e c h`. -/
lemma lipschitzWith_polarize {e : Vec3} (he : ‖e‖ = 1) (c : ℝ) {L : ℝ≥0} {h : Vec3 → ℝ}
    (hh : LipschitzWith L h) :
    LipschitzWith L (polarize e c h) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq, dist_eq_norm]
  have hL : ∀ u v : Vec3, |h u - h v| ≤ L * ‖u - v‖ := fun u v => by
    have h1 := hh.dist_le_mul u v
    rwa [Real.dist_eq, dist_eq_norm] at h1
  have hmax_min : ∀ (a b d f : ℝ), |max a b - max d f| ≤ max |a - d| |b - f| := fun a b d f => by
    rw [abs_le]
    constructor
    · simp only [neg_le_sub_iff_le_add]
      have h1 : d ≤ max a b + max |a - d| |b - f| := by
        have := neg_abs_le (a - d); linarith [le_max_left a b, le_max_left |a - d| |b - f|]
      have h2 : f ≤ max a b + max |a - d| |b - f| := by
        have := neg_abs_le (b - f); linarith [le_max_right a b, le_max_right |a - d| |b - f|]
      exact max_le h1 h2
    · have h1 : a ≤ max d f + max |a - d| |b - f| := by
        have := le_abs_self (a - d); linarith [le_max_left d f, le_max_left |a - d| |b - f|]
      have h2 : b ≤ max d f + max |a - d| |b - f| := by
        have := le_abs_self (b - f); linarith [le_max_right d f, le_max_right |a - d| |b - f|]
      linarith [max_le h1 h2]
  have hmin_min : ∀ (a b d f : ℝ), |min a b - min d f| ≤ max |a - d| |b - f| := fun a b d f => by
    have hmin_eq : ∀ u v : ℝ, min u v = -max (-u) (-v) := fun u v => by
      rcases le_total u v with h | h
      · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
      · rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]
    have h1 := hmax_min (-a) (-b) (-d) (-f)
    have heq : |min a b - min d f| = |max (-a) (-b) - max (-d) (-f)| := by
      rw [hmin_eq a b, hmin_eq d f, ← abs_neg]
      congr 1; ring
    rw [heq]
    simpa only [neg_sub_neg, abs_sub_comm] using h1
  unfold polarize
  by_cases hx : c ≤ ⟪x, e⟫_ℝ <;> by_cases hy : c ≤ ⟪y, e⟫_ℝ
  · simp only [hx, hy, ↓reduceIte]
    refine (hmax_min _ _ _ _).trans (max_le (hL x y) ?_)
    simpa only [norm_reflHalf_sub he c x y] using hL (reflHalf e c x) (reflHalf e c y)
  · simp only [hx, hy, ↓reduceIte]
    have hy' : ⟪y, e⟫_ℝ ≤ c := (not_le.mp hy).le
    have hcross : ‖x - reflHalf e c y‖ ≤ ‖x - y‖ := norm_sub_reflHalf_le he c hx hy'
    have hcross' : ‖reflHalf e c x - y‖ ≤ ‖x - y‖ := by
      have h1 := norm_reflHalf_sub he c x (reflHalf e c y)
      rw [reflHalf_involutive he c y] at h1
      rwa [h1]
    rw [abs_le]
    constructor
    · -- `-(L ‖x - y‖) ≤ max(hx, hσx) - min(hy, hσy)`
      have h1 := hL x y
      rw [abs_le] at h1
      linarith [le_max_left (h x) (h (reflHalf e c x)), min_le_left (h y) (h (reflHalf e c y))]
    · -- `max(hx, hσx) - min(hy, hσy) ≤ L ‖x - y‖`
      have hxx : h x - h y ≤ L * ‖x - y‖ := (le_abs_self _).trans (hL x y)
      have hxσ : h x - h (reflHalf e c y) ≤ L * ‖x - y‖ :=
        ((le_abs_self _).trans (hL x (reflHalf e c y))).trans
          (mul_le_mul_of_nonneg_left hcross L.coe_nonneg)
      have hσx : h (reflHalf e c x) - h y ≤ L * ‖x - y‖ :=
        ((le_abs_self _).trans (hL (reflHalf e c x) y)).trans
          (mul_le_mul_of_nonneg_left hcross' L.coe_nonneg)
      have hσσ : h (reflHalf e c x) - h (reflHalf e c y) ≤ L * ‖x - y‖ :=
        ((le_abs_self _).trans (hL (reflHalf e c x) (reflHalf e c y))).trans_eq
          (by rw [norm_reflHalf_sub he c x y])
      have hmax_le : max (h x) (h (reflHalf e c x)) ≤ min (h y) (h (reflHalf e c y)) + L * ‖x - y‖ := by
        refine max_le ?_ ?_
        · rcases le_total (h y) (h (reflHalf e c y)) with hle | hle
          · rw [min_eq_left hle]; linarith
          · rw [min_eq_right hle]; linarith
        · rcases le_total (h y) (h (reflHalf e c y)) with hle | hle
          · rw [min_eq_left hle]; linarith
          · rw [min_eq_right hle]; linarith
      linarith
  · simp only [hx, hy, ↓reduceIte]
    rw [abs_sub_comm]
    have hx' : ⟪x, e⟫_ℝ ≤ c := (not_le.mp hx).le
    have hcross : ‖y - reflHalf e c x‖ ≤ ‖y - x‖ := norm_sub_reflHalf_le he c hy hx'
    have hcross' : ‖reflHalf e c y - x‖ ≤ ‖y - x‖ := by
      have h1 := norm_reflHalf_sub he c y (reflHalf e c x)
      rw [reflHalf_involutive he c x] at h1
      rwa [h1]
    rw [norm_sub_rev y x] at hcross hcross'
    rw [abs_le]
    constructor
    · have h1 := hL y x
      rw [norm_sub_rev y x, abs_le] at h1
      linarith [le_max_left (h y) (h (reflHalf e c y)), min_le_left (h x) (h (reflHalf e c x))]
    · have hyx : h y - h x ≤ L * ‖x - y‖ := by
        simpa only [norm_sub_rev y x] using (le_abs_self _).trans (hL y x)
      have hyσ : h y - h (reflHalf e c x) ≤ L * ‖x - y‖ :=
        ((le_abs_self _).trans (hL y (reflHalf e c x))).trans
          (mul_le_mul_of_nonneg_left hcross L.coe_nonneg)
      have hσy : h (reflHalf e c y) - h x ≤ L * ‖x - y‖ :=
        ((le_abs_self _).trans (hL (reflHalf e c y) x)).trans
          (mul_le_mul_of_nonneg_left hcross' L.coe_nonneg)
      have hσσ : h (reflHalf e c y) - h (reflHalf e c x) ≤ L * ‖x - y‖ :=
        ((le_abs_self _).trans (hL (reflHalf e c y) (reflHalf e c x))).trans_eq
          (by rw [norm_reflHalf_sub he c y x, norm_sub_rev y x])
      have hmax_le : max (h y) (h (reflHalf e c y)) ≤ min (h x) (h (reflHalf e c x)) + L * ‖x - y‖ := by
        refine max_le ?_ ?_
        · rcases le_total (h x) (h (reflHalf e c x)) with hle | hle
          · rw [min_eq_left hle]; linarith
          · rw [min_eq_right hle]; linarith
        · rcases le_total (h x) (h (reflHalf e c x)) with hle | hle
          · rw [min_eq_left hle]; linarith
          · rw [min_eq_right hle]; linarith
      linarith
  · simp only [hx, hy, ↓reduceIte]
    refine (hmin_min _ _ _ _).trans (max_le (hL x y) ?_)
    simpa only [norm_reflHalf_sub he c x y] using hL (reflHalf e c x) (reflHalf e c y)

/-- Splitting any integral over `Vec3` into the open half-space `H° = {c < ⟪z, e⟫}` and its
reflection `σ(H°)`. -/
lemma integral_eq_setIntegral_openHalf_add {e : Vec3} (he : ‖e‖ = 1) (c : ℝ)
    {F : Vec3 → ℝ} (hF : Integrable F volume) :
    ∫ z : Vec3, F z = ∫ z in {z : Vec3 | c < ⟪z, e⟫_ℝ}, (F z + F (reflHalf e c z)) := by
  let Hp : Set Vec3 := {z : Vec3 | c < ⟪z, e⟫_ℝ}
  let Hm : Set Vec3 := {z : Vec3 | ⟪z, e⟫_ℝ < c}
  have hHp_meas : MeasurableSet Hp :=
    isOpen_lt continuous_const (continuous_id.inner continuous_const) |>.measurableSet
  have hHm_meas : MeasurableSet Hm :=
    isOpen_lt (continuous_id.inner continuous_const) continuous_const |>.measurableSet
  have hdisj : Disjoint Hp Hm := Set.disjoint_left.mpr fun z h1 h2 => by
    simp only [Hp, Hm, mem_ofPred_eq] at h1 h2; linarith
  have hunion_ae : (Hp ∪ Hm : Set Vec3) =ᵐ[volume] Set.univ := by
    rw [ae_eq_set]
    refine ⟨by simp, ?_⟩
    have hsub : Set.univ \ (Hp ∪ Hm) ⊆ {z : Vec3 | ⟪z, e⟫_ℝ = c} := by
      intro z ⟨_, hnot⟩
      simp only [mem_union, Hp, Hm, mem_ofPred_eq, not_or, not_lt] at hnot ⊢
      linarith
    exact measure_mono_null hsub (volume_hyperplane_inner_eq_zero he c)
  have hsplit : ∫ z : Vec3, F z = (∫ z in Hp, F z) + ∫ z in Hm, F z := by
    rw [← setIntegral_univ, ← setIntegral_congr_set hunion_ae,
      setIntegral_union hdisj hHm_meas hF.integrableOn hF.integrableOn]
  have hpre : reflHalf e c ⁻¹' Hm = Hp := by
    ext z
    simp only [mem_preimage, Hm, Hp, mem_ofPred_eq, inner_reflHalf he c z]
    constructor <;> intro h <;> linarith
  have hmp := measurePreserving_reflHalf he c
  have hHm_eq : ∫ z in Hm, F z = ∫ z in Hp, F (reflHalf e c z) := by
    have h1 := hmp.setIntegral_preimage_emb (reflHalfMeasEquiv he c).measurableEmbedding F Hm
    change ∫ z in reflHalf e c ⁻¹' Hm, F (reflHalf e c z) = ∫ z in Hm, F z at h1
    rw [hpre] at h1
    exact h1.symm
  have hcomp_int : IntegrableOn (fun z => F (reflHalf e c z)) Hp volume := by
    have h1 := (hmp.integrableOn_comp_preimage (reflHalfMeasEquiv he c).measurableEmbedding
      (f := F) (s := Hm)).mpr hF.integrableOn
    change IntegrableOn (fun z => F (reflHalf e c z)) (reflHalf e c ⁻¹' Hm) volume at h1
    rwa [hpre] at h1
  rw [hsplit, hHm_eq, ← integral_add hF.integrableOn hcomp_int]

/-- For any continuous `Φ : ℝ → ℝ`, polarization preserves `∫ Φ(h x)` when integrable. -/
lemma integral_comp_polarize {e : Vec3} (he : ‖e‖ = 1) (c : ℝ) (Φ : ℝ → ℝ)
    {h : Vec3 → ℝ} (h1 : Integrable (fun z => Φ (h z)) volume)
    (h2 : Integrable (fun z => Φ (polarize e c h z)) volume) :
    ∫ z : Vec3, Φ (polarize e c h z) = ∫ z : Vec3, Φ (h z) := by
  rw [integral_eq_setIntegral_openHalf_add he c h2, integral_eq_setIntegral_openHalf_add he c h1]
  refine setIntegral_congr_fun
    ((isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet) fun z hz => ?_
  simp only [mem_ofPred_eq] at hz
  have hσ_lt : ¬ c ≤ ⟪reflHalf e c z, e⟫_ℝ := by
    rw [inner_reflHalf he c z]; linarith
  simp only [polarize, hz.le, ↓reduceIte, hσ_lt, reflHalf_involutive he c z]
  rcases le_total (h z) (h (reflHalf e c z)) with hle | hle
  · rw [max_eq_right hle, min_eq_right hle, add_comm]
  · rw [max_eq_left hle, min_eq_left hle]

/-! ### Section 2: Rademacher Weak Gradient and Exact Dirichlet Energy Invariance -/

/-- Complexified Rademacher coordinate gradient of a real Lipschitz function `h : Vec3 → ℝ`. -/
def lipGrad (h : Vec3 → ℝ) (x : Vec3) : Vec3C :=
  WithLp.toLp 2 fun i => ((lineDeriv ℝ h x (stdBasis i) : ℝ) : ℂ)

/-- Any compactly supported Lipschitz function `h : Vec3 → ℝ` belongs to `H¹(ℝ³)` with weak
gradient `lipGrad h`. -/
theorem hasWeakGradOn_of_lipschitzWith {L : ℝ≥0} {h : Vec3 → ℝ}
    (hh : LipschitzWith L h) (hcs : HasCompactSupport h) :
    HasWeakGradOn Set.univ (fun x => (h x : ℂ)) (lipGrad h) := by
  have hmem_h : MemLp (fun x => (h x : ℂ)) 2 (volume.restrict Set.univ) := by
    rw [Measure.restrict_univ]
    exact (Complex.continuous_ofReal.comp hh.continuous).memLp_of_hasCompactSupport
      (hcs.comp_left Complex.ofReal_zero)
  have hsupp_ld : ∀ i : Fin 3, ∀ x ∉ tsupport h, lineDeriv ℝ h x (stdBasis i) = 0 := by
    intro i x hx
    have hopen : IsOpen (tsupport h)ᶜ := isClosed_tsupport h |>.isOpen_compl
    have hev : h =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hhd : HasLineDerivAt ℝ h 0 x (stdBasis i) :=
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (by
        have hcont : Continuous (fun t : ℝ => x + t • stdBasis i) :=
          continuous_const.add (continuous_id.smul continuous_const)
        have h0 : x + (0 : ℝ) • stdBasis i = x := by simp
        exact (hcont.tendsto 0).eventually (h0 ▸ hev)))
    exact hhd.lineDeriv
  have hmem_g : MemLp (lipGrad h) 2 (volume.restrict Set.univ) := by
    rw [Measure.restrict_univ]
    have hmeas : AEStronglyMeasurable (lipGrad h) volume := by
      have hsum : lipGrad h = fun x => ∑ i : Fin 3, ((lineDeriv ℝ h x (stdBasis i) : ℝ) : ℂ) • stdBasisC i := by
        ext x j; simp [lipGrad, Finset.sum_apply, stdBasisC_apply]
      rw [hsum]
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ => ?_
      exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (aestronglyMeasurable_lineDeriv hh.continuous volume)).smul aestronglyMeasurable_const
    let K := tsupport h
    have hK_fin : volume K < ⊤ := hcs.measure_lt_top
    have hind : MemLp (K.indicator fun _ : Vec3 => (Real.sqrt 3 * (L : ℝ))) 2 volume :=
      memLp_indicator_const 2 (isClosed_tsupport h).measurableSet.nullMeasurableSet _ (Or.inr hK_fin.ne)
    refine hind.mono' hmeas (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      have hsq : ‖lipGrad h x‖ ^ 2 ≤ (Real.sqrt 3 * (L : ℝ)) ^ 2 := by
        rw [norm_sq_vecC, mul_pow, Real.sq_sqrt (by norm_num)]
        have hle : ∀ i : Fin 3, ‖lipGrad h x i‖ ^ 2 ≤ (L : ℝ) ^ 2 := fun i => by
          have h1 : ‖lineDeriv ℝ h x (stdBasis i)‖ ≤ (L : ℝ) * ‖stdBasis i‖ :=
            norm_lineDeriv_le_of_lipschitz ℝ hh
          rw [norm_stdBasis, mul_one] at h1
          simp only [lipGrad, WithLp.ofLp_toLp, Complex.norm_real]
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2
        calc ∑ i : Fin 3, ‖lipGrad h x i‖ ^ 2
            ≤ ∑ _i : Fin 3, (L : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => hle i
          _ = 3 * (L : ℝ) ^ 2 := by simp
      have hnn : 0 ≤ Real.sqrt 3 * (L : ℝ) := by positivity
      nlinarith [norm_nonneg (lipGrad h x)]
    · rw [Set.indicator_of_notMem hx]
      have h0 : lipGrad h x = 0 := by
        ext i; simp [lipGrad, hsupp_ld i x hx]
      simp [h0]
  refine ⟨hmem_h, hmem_g, fun φ hφ hφ_cs _ i => ?_⟩
  rw [Measure.restrict_univ]
  obtain ⟨D, hφ_lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hφ_cs hφ (by simp)
  have hibp := LipschitzWith.integral_lineDeriv_mul_eq (μ := volume) hh hφ_lip hφ_cs (stdBasis i)
  have hline_φ : ∀ x : Vec3, lineDeriv ℝ φ x (-stdBasis i) = -fderiv ℝ φ x (stdBasis i) := fun x => by
    rw [(hφ.differentiable (by simp) x).lineDeriv_eq_fderiv, map_neg]
  simp_rw [hline_φ, neg_mul, integral_neg] at hibp
  have hC := congrArg (fun r : ℝ => (r : ℂ)) hibp
  have hL_int : Integrable (fun x : Vec3 => lineDeriv ℝ h x (stdBasis i) * φ x) volume := by
    have hφ1 : Integrable φ volume := hφ.continuous.integrable_of_hasCompactSupport hφ_cs
    have hld_top := hh.memLp_lineDeriv (μ := volume) (stdBasis i)
    exact (hφ1.smul_of_top_left hld_top).congr (Eventually.of_forall fun x => by simp [mul_comm])
  have hR_int : Integrable (fun x : Vec3 => fderiv ℝ φ x (stdBasis i) * h x) volume := by
    have hcont : Continuous (fun x : Vec3 => fderiv ℝ φ x (stdBasis i) * h x) :=
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).mul hh.continuous
    have hcs_prod : HasCompactSupport (fun x : Vec3 => fderiv ℝ φ x (stdBasis i) * h x) :=
      ((hφ_cs.fderiv ℝ).comp_left (g := fun L : Vec3 →L[ℝ] ℝ => L (stdBasis i)) (by simp)).mul_right
    exact hcont.integrable_of_hasCompactSupport hcs_prod
  have h1 : (∫ x : Vec3, (fderiv ℝ φ x (stdBasis i) : ℂ) * (h x : ℂ)) =
      ((∫ x : Vec3, fderiv ℝ φ x (stdBasis i) * h x : ℝ) : ℂ) := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul] using
      (Complex.ofRealCLM.integral_comp_comm hR_int)
  have h2 : (∫ x : Vec3, (φ x : ℂ) * lipGrad h x i) =
      ((∫ x : Vec3, lineDeriv ℝ h x (stdBasis i) * φ x : ℝ) : ℂ) := by
    have heq : (fun x : Vec3 => (φ x : ℂ) * lipGrad h x i) =
        fun x => ((lineDeriv ℝ h x (stdBasis i) * φ x : ℝ) : ℂ) := by
      ext x; simp [lipGrad, mul_comm]
    rw [heq]
    simpa only [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.integral_comp_comm hL_int)
  rw [h1, h2, hC, Complex.ofReal_neg, neg_neg]

/-- For `h` Lipschitz and `σ = reflHalf e c`, `‖lipGrad (h ∘ σ) x‖² = ‖lipGrad h (σ x)‖²` a.e. -/
private lemma norm_sq_lipGrad_comp_reflHalf_ae {e : Vec3} (he : ‖e‖ = 1) (c : ℝ)
    {L : ℝ≥0} {h : Vec3 → ℝ} (hh : LipschitzWith L h) :
    ∀ᵐ x ∂volume, ‖lipGrad (fun y => h (reflHalf e c y)) x‖ ^ 2 = ‖lipGrad h (reflHalf e c x)‖ ^ 2 := by
  have hdiff_h : ∀ᵐ x ∂volume, DifferentiableAt ℝ h x := hh.ae_differentiableAt
  have hmp := measurePreserving_reflHalf he c
  have hdiff_σ : ∀ᵐ x ∂volume, DifferentiableAt ℝ h (reflHalf e c x) :=
    hmp.quasiMeasurePreserving.ae hdiff_h
  filter_upwards [hdiff_σ] with x hx
  have hσ_fd : HasFDerivAt (reflHalf e c) (reflLin he).toContinuousLinearMap x := by
    have heq : reflHalf e c = fun z => reflLin he z + (2 * c) • e := funext (reflHalf_eq_reflLin_add he c)
    rw [heq]
    exact (reflLin he).toContinuousLinearMap.hasFDerivAt.add_const ((2 * c) • e)
  have hcomp_fd : HasFDerivAt (fun y => h (reflHalf e c y))
      ((fderiv ℝ h (reflHalf e c x)).comp (reflLin he).toContinuousLinearMap) x :=
    hx.hasFDerivAt.comp x hσ_fd
  set v : Vec3 := (InnerProductSpace.toDual ℝ Vec3).symm (fderiv ℝ h (reflHalf e c x))
  have hv_apply : ∀ w : Vec3, fderiv ℝ h (reflHalf e c x) w = ⟪v, w⟫_ℝ := fun w => by
    have h1 := LinearIsometryEquiv.apply_symm_apply (InnerProductSpace.toDual ℝ Vec3)
      (fderiv ℝ h (reflHalf e c x))
    exact congrArg (fun F : StrongDual ℝ Vec3 => F w) h1.symm
  have hL : ‖lipGrad (fun y => h (reflHalf e c y)) x‖ ^ 2 = ‖reflLin he v‖ ^ 2 := by
    rw [norm_sq_vecC, norm_sq_vec]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hld : lineDeriv ℝ (fun y => h (reflHalf e c y)) x (stdBasis i) = (reflLin he v) i := by
      rw [hcomp_fd.differentiableAt.lineDeriv_eq_fderiv, hcomp_fd.fderiv,
        ContinuousLinearMap.comp_apply, hv_apply,
        show (reflLin he).toContinuousLinearMap (stdBasis i) = reflLin he (stdBasis i) from rfl,
        inner_reflLin_right he v (stdBasis i), inner_stdBasis_right]
    simp only [lipGrad, WithLp.ofLp_toLp, hld, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hR : ‖lipGrad h (reflHalf e c x)‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_vecC, norm_sq_vec]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hld : lineDeriv ℝ h (reflHalf e c x) (stdBasis i) = v i := by
      rw [hx.lineDeriv_eq_fderiv, hv_apply, inner_stdBasis_right]
    simp only [lipGrad, WithLp.ofLp_toLp, hld, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hL, hR, LinearIsometryEquiv.norm_map]

/-- **Exact Dirichlet Energy Invariance under Polarization**:
for any compactly supported Lipschitz `h : Vec3 → ℝ`, `‖e‖ = 1`, `c ≤ 0`,
`∫ ‖lipGrad (polarize e c h) x‖² = ∫ ‖lipGrad h x‖²`. -/
theorem integral_norm_sq_lipGrad_polarize {e : Vec3} (he : ‖e‖ = 1) {c : ℝ} (hc : c ≤ 0)
    {L : ℝ≥0} {h : Vec3 → ℝ} (hh : LipschitzWith L h) (hcs : HasCompactSupport h)
    (hh0 : ∀ z, 0 ≤ h z) :
    ∫ x : Vec3, ‖lipGrad (polarize e c h) x‖ ^ 2 = ∫ x : Vec3, ‖lipGrad h x‖ ^ 2 := by
  let p := polarize e c h
  let hσ : Vec3 → ℝ := fun z => h (reflHalf e c z)
  have hp_lip : LipschitzWith L p := lipschitzWith_polarize he c hh
  have hp_cs : HasCompactSupport p := by
    obtain ⟨R, hR⟩ := hcs.isBounded.subset_closedBall (0 : Vec3)
    have hR0 : ∀ z, max R 0 + 1 ≤ ‖z‖ → h z = 0 := fun z hz =>
      image_eq_zero_of_notMem_tsupport fun hm => by
        have hle : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hm
        linarith [le_max_left R 0]
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec3) (max R 0 + 1)) ?_
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    exact hz (polarize_eq_zero_of_ball he hc hh0 hR0 (not_le.mp hgt).le)
  have hσ_lip : LipschitzWith L hσ := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simpa only [hσ, dist_eq_norm, norm_reflHalf_sub he c x y] using hh.dist_le_mul (reflHalf e c x) (reflHalf e c y)
  have hσ_cs : HasCompactSupport hσ := by
    let eHomeo : Vec3 ≃ₜ Vec3 :=
      { toFun := reflHalf e c
        invFun := reflHalf e c
        left_inv := reflHalf_involutive he c
        right_inv := reflHalf_involutive he c
        continuous_toFun := by
          have : reflHalf e c = fun z => reflLin he z + (2 * c) • e := funext (reflHalf_eq_reflLin_add he c)
          rw [this]; exact (reflLin he).continuous.add continuous_const
        continuous_invFun := by
          have : reflHalf e c = fun z => reflLin he z + (2 * c) • e := funext (reflHalf_eq_reflLin_add he c)
          rw [this]; exact (reflLin he).continuous.add continuous_const }
    exact hcs.comp_homeomorph eHomeo
  have hw_h := hasWeakGradOn_of_lipschitzWith hh hcs
  have hw_p := hasWeakGradOn_of_lipschitzWith hp_lip hp_cs
  have hw_σ := hasWeakGradOn_of_lipschitzWith hσ_lip hσ_cs
  let Hp : Set Vec3 := {z : Vec3 | c < ⟪z, e⟫_ℝ}
  let Hm : Set Vec3 := {z : Vec3 | ⟪z, e⟫_ℝ < c}
  have hHp_open : IsOpen Hp := isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have hHm_open : IsOpen Hm := isOpen_lt (continuous_id.inner continuous_const) continuous_const
  -- On `Hp`, `p = h + max(hσ - h, 0)`, so `lipGrad p = if h < hσ then lipGrad hσ else lipGrad h` a.e.
  have hp_Hp_ae : ∀ᵐ x ∂(volume.restrict Hp),
      lipGrad p x = if h x < hσ x then lipGrad hσ x else lipGrad h x := by
    have hdiff_wg : HasWeakGradOn Hp (fun x => ((hσ x - h x : ℝ) : ℂ)) (fun x => lipGrad hσ x - lipGrad h x) := by
      have h1 := (hw_σ.mono_open (subset_univ Hp)).sub (hw_h.mono_open (subset_univ Hp))
      exact h1.congr_ae (Eventually.of_forall fun x => by simp) (Eventually.of_forall fun x => rfl)
    have hpos := HasWeakGradOn.posPart hHp_open hdiff_wg
    have hsum := (hw_h.mono_open (subset_univ Hp)).add hpos
    have hsum_eq : (fun x => (h x : ℂ) + ((max (hσ x - h x) 0 : ℝ) : ℂ)) =ᵐ[volume.restrict Hp]
        fun x => (p x : ℂ) := by
      refine ae_restrict_of_forall_mem hHp_open.measurableSet fun x hx => ?_
      simp only [Hp, mem_ofPred_eq] at hx
      simp only [p, polarize, hx.le, ↓reduceIte, hσ, ← Complex.ofReal_add]
      congr 1
      rcases le_total (h x) (h (reflHalf e c x)) with hle | hle
      · rw [max_eq_left (by linarith), max_eq_right hle]; ring
      · rw [max_eq_right (by linarith), max_eq_left hle]; ring
    have hwg_p_Hp : HasWeakGradOn Hp (fun x => (p x : ℂ))
        (fun x => if h x < hσ x then lipGrad hσ x else lipGrad h x) := by
      refine (hsum.congr_ae hsum_eq EventuallyEq.rfl).congr_ae EventuallyEq.rfl (Eventually.of_forall fun x => ?_)
      dsimp only [Pi.add_apply]
      by_cases hlt : h x < hσ x
      · have h0 : 0 < hσ x - h x := by linarith
        simp [hlt, h0]
      · have h0 : ¬ 0 < hσ x - h x := by linarith
        simp [hlt, h0]
    exact (hw_p.mono_open (subset_univ Hp)).unique_ae hHp_open hwg_p_Hp
  -- On `Hm`, `p = h + hσ - (h + max(hσ - h, 0))`, so `lipGrad p = if h < hσ then lipGrad h else lipGrad hσ` a.e.
  have hp_Hm_ae : ∀ᵐ x ∂(volume.restrict Hm),
      lipGrad p x = if h x < hσ x then lipGrad h x else lipGrad hσ x := by
    have hdiff_wg : HasWeakGradOn Hm (fun x => ((hσ x - h x : ℝ) : ℂ)) (fun x => lipGrad hσ x - lipGrad h x) := by
      have h1 := (hw_σ.mono_open (subset_univ Hm)).sub (hw_h.mono_open (subset_univ Hm))
      exact h1.congr_ae (Eventually.of_forall fun x => by simp) (Eventually.of_forall fun x => rfl)
    have hpos := HasWeakGradOn.posPart hHm_open hdiff_wg
    have hcomb := (hw_σ.mono_open (subset_univ Hm)).sub hpos
    have hcomb_eq : (fun x => (hσ x : ℂ) - ((max (hσ x - h x) 0 : ℝ) : ℂ)) =ᵐ[volume.restrict Hm]
        fun x => (p x : ℂ) := by
      refine ae_restrict_of_forall_mem hHm_open.measurableSet fun x hx => ?_
      simp only [Hm, mem_ofPred_eq] at hx
      have hnot : ¬ c ≤ ⟪x, e⟫_ℝ := not_le.mpr hx
      simp only [p, polarize, hnot, ↓reduceIte, hσ, ← Complex.ofReal_sub]
      congr 1
      rcases le_total (h x) (h (reflHalf e c x)) with hle | hle
      · rw [max_eq_left (by linarith), min_eq_left hle]; ring
      · rw [max_eq_right (by linarith), min_eq_right hle]; ring
    have hwg_p_Hm : HasWeakGradOn Hm (fun x => (p x : ℂ))
        (fun x => if h x < hσ x then lipGrad h x else lipGrad hσ x) := by
      refine (hcomb.congr_ae hcomb_eq EventuallyEq.rfl).congr_ae EventuallyEq.rfl (Eventually.of_forall fun x => ?_)
      dsimp only [Pi.sub_apply]
      by_cases hlt : h x < hσ x
      · have h0 : 0 < hσ x - h x := by linarith
        simp [hlt, h0]
      · have h0 : ¬ 0 < hσ x - h x := by linarith
        simp [hlt, h0]
    exact (hw_p.mono_open (subset_univ Hm)).unique_ae hHm_open hwg_p_Hm
  -- Pull `hp_Hm_ae` back to `Hp` via `reflHalf e c` and add the two squared norms!
  have hpre : reflHalf e c ⁻¹' Hm = Hp := by
    ext z; simp only [mem_preimage, Hm, Hp, mem_ofPred_eq, inner_reflHalf he c z]
    constructor <;> intro h <;> linarith
  have hmp := measurePreserving_reflHalf he c
  have hmp_res : MeasurePreserving (reflHalf e c) (volume.restrict Hp) (volume.restrict Hm) := by
    rw [← hpre]; exact hmp.restrict_preimage hHm_open.measurableSet
  have hp_Hm_pull : ∀ᵐ x ∂(volume.restrict Hp),
      lipGrad p (reflHalf e c x) =
        if h (reflHalf e c x) < h x then lipGrad h (reflHalf e c x) else lipGrad hσ (reflHalf e c x) := by
    filter_upwards [hmp_res.quasiMeasurePreserving.ae hp_Hm_ae] with x hx
    simpa only [hσ, reflHalf_involutive he c x] using hx
  have hnorm_σ1 : ∀ᵐ x ∂(volume.restrict Hp), ‖lipGrad hσ x‖ ^ 2 = ‖lipGrad h (reflHalf e c x)‖ ^ 2 :=
    ae_restrict_of_ae (norm_sq_lipGrad_comp_reflHalf_ae he c hh)
  have hnorm_σ2 : ∀ᵐ x ∂(volume.restrict Hp), ‖lipGrad hσ (reflHalf e c x)‖ ^ 2 = ‖lipGrad h x‖ ^ 2 := by
    filter_upwards [hmp_res.quasiMeasurePreserving.ae (ae_restrict_of_ae (norm_sq_lipGrad_comp_reflHalf_ae he c hh))] with x hx
    simpa only [reflHalf_involutive he c x] using hx
  -- Also on `{x ∈ Hp | h x = hσ x}`, `lipGrad h x = lipGrad hσ x` a.e. (`eq_zero_ae_on_zero_set`)!
  have heq_set : ∀ᵐ x ∂(volume.restrict Hp), hσ x = h x → lipGrad hσ x = lipGrad h x := by
    have hdiff_wg : HasWeakGradOn Hp (fun x => ((hσ x - h x : ℝ) : ℂ)) (fun x => lipGrad hσ x - lipGrad h x) := by
      have h1 := (hw_σ.mono_open (subset_univ Hp)).sub (hw_h.mono_open (subset_univ Hp))
      exact h1.congr_ae (Eventually.of_forall fun x => by simp) (Eventually.of_forall fun x => rfl)
    filter_upwards [HasWeakGradOn.eq_zero_ae_on_zero_set hHp_open hdiff_wg] with x hx heq
    have h0 : ((hσ x - h x : ℝ) : ℂ) = 0 := by simp [heq]
    exact sub_eq_zero.mp (hx h0)
  have hint_p : Integrable (fun x => ‖lipGrad p x‖ ^ 2) volume := by
    simpa [Measure.restrict_univ] using hw_p.2.1.norm.integrable_sq
  have hint_h : Integrable (fun x => ‖lipGrad h x‖ ^ 2) volume := by
    simpa [Measure.restrict_univ] using hw_h.2.1.norm.integrable_sq
  rw [integral_eq_setIntegral_openHalf_add he c hint_p, integral_eq_setIntegral_openHalf_add he c hint_h]
  refine integral_congr_ae ?_
  filter_upwards [hp_Hp_ae, hp_Hm_pull, hnorm_σ1, hnorm_σ2, heq_set] with x h1 h2 h3 h4 h5
  rw [h1, h2]
  rcases lt_trichotomy (h x) (h (reflHalf e c x)) with hlt | heq | hgt
  · have hnot : ¬ h (reflHalf e c x) < h x := not_lt.mpr hlt.le
    simp only [hσ, hlt, hnot, ↓reduceIte]
    rw [h3, h4]; ring
  · have hnot1 : ¬ h x < h (reflHalf e c x) := by linarith
    have hnot2 : ¬ h (reflHalf e c x) < h x := by linarith
    simp only [hσ, hnot1, hnot2, ↓reduceIte]
    have hsame : lipGrad hσ x = lipGrad h x := h5 heq.symm
    have h4' : ‖lipGrad hσ (reflHalf e c x)‖ ^ 2 = ‖lipGrad h (reflHalf e c x)‖ ^ 2 := by
      rw [h4, ← hsame, h3]
    rw [h4']
  · have hnot : ¬ h x < h (reflHalf e c x) := not_lt.mpr hgt.le
    simp only [hσ, hgt, hnot, ↓reduceIte]

/-! ### Section 3: Fourier–Fatou `H¹` Lower Semicontinuity -/

/-- **Weak `H¹` Lower Semicontinuity via Plancherel + Fatou**:
if `u_n → u` in `L²(ℝ³; ℂ)` and each `u_n` has weak gradient `g_n` with `∫ ‖g_n‖² ≤ C²` (`C ≥ 0`),
then `u ∈ H¹(ℝ³)` and `∫ ‖weakGrad u‖² ≤ C²`. -/
theorem inH1_and_norm_sq_le_of_tendsto_L2 {u : Vec3 → ℂ} (hu2 : MemLp u 2 volume)
    {un : ℕ → Vec3 → ℂ} {gn : ℕ → Vec3 → Vec3C}
    (hun : ∀ n, HasWeakGradOn Set.univ (un n) (gn n))
    (htend : Tendsto (fun n => (by simpa [Measure.restrict_univ] using (hun n).1 : MemLp (un n) 2 volume).toLp (un n))
      atTop (𝓝 (hu2.toLp u)))
    {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ n, ∫ x : Vec3, ‖gn n x‖ ^ 2 ≤ C ^ 2) :
    InH1 u ∧ ∫ x : Vec3, ‖weakGrad u x‖ ^ 2 ≤ C ^ 2 := by
  let unLp : ℕ → Lp ℂ 2 (volume : Measure Vec3) := fun n =>
    (by simpa [Measure.restrict_univ] using (hun n).1 : MemLp (un n) 2 volume).toLp (un n)
  let uLp : Lp ℂ 2 (volume : Measure Vec3) := hu2.toLp u
  let fn : ℕ → Lp ℂ 2 (volume : Measure Vec3) := fun n => Fourier.physFourierₗᵢ 3 (unLp n)
  let f : Lp ℂ 2 (volume : Measure Vec3) := Fourier.physFourierₗᵢ 3 uLp
  have hf_tend : Tendsto fn atTop (𝓝 f) := ((Fourier.physFourierₗᵢ 3).continuous.tendsto uLp).comp htend
  have hmeas_tend : TendstoInMeasure volume (fun n => (fn n : Vec3 → ℂ)) atTop (f : Vec3 → ℂ) :=
    tendstoInMeasure_of_tendsto_Lp hf_tend
  obtain ⟨ns, _, hns_ae⟩ := hmeas_tend.exists_seq_tendsto_ae
  have hfn_eLp : ∀ n : ℕ,
      eLpNorm (fun k : Vec3 => (‖k‖ : ℂ) * (fn n : Vec3 → ℂ) k) 2 volume ≤ ENNReal.ofReal C := by
    intro n
    have hun2 : MemLp (un n) 2 volume := by simpa [Measure.restrict_univ] using (hun n).1
    have hpl := plancherel_weakGrad_norm_sq (hun n) hun2
    have hmem_k : MemLp (fun k : Vec3 => (‖k‖ : ℂ) * (fn n : Vec3 → ℂ) k) 2 volume := by
      have h1 := (inH1D_iff_memLp_norm_mul_physFourierₗᵢ (unLp n)).mp
        ⟨gn n, (hun n).congr_ae (by simpa [Measure.restrict_univ] using hun2.coeFn_toLp.symm) EventuallyEq.rfl⟩
      exact h1
    have hsq : eLpNorm (fun k : Vec3 => (‖k‖ : ℂ) * (fn n : Vec3 → ℂ) k) 2 volume ^ (2 : ℝ) =
        ENNReal.ofReal (∫ x : Vec3, ‖gn n x‖ ^ 2) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hmem_k.aestronglyMeasurable,
        show (2 : ENNReal).toReal = (2 : ℝ) by norm_num,
        ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one, hpl]
      have hint : Integrable (fun k : Vec3 => ‖k‖ ^ 2 * ‖(fn n : Vec3 → ℂ) k‖ ^ 2) volume := by
        simpa only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), mul_pow] using
          hmem_k.norm.integrable_sq
      rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => by positivity)]
      refine lintegral_congr fun k => ?_
      rw [← ofReal_norm, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg k), ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (by positivity), mul_pow]
    have hle_sq : eLpNorm (fun k : Vec3 => (‖k‖ : ℂ) * (fn n : Vec3 → ℂ) k) 2 volume ^ (2 : ℝ) ≤
        (ENNReal.ofReal C) ^ (2 : ℝ) := by
      rw [hsq, ENNReal.rpow_two, ← ENNReal.ofReal_pow hC]
      exact ENNReal.ofReal_le_ofReal (hbd n)
    have hrt := ENNReal.rpow_le_rpow hle_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num),
      ENNReal.rpow_one, ENNReal.rpow_one] at hrt
  have hmeas_n : ∀ m : ℕ,
      AEStronglyMeasurable (fun k : Vec3 => (‖k‖ : ℂ) * (fn (ns m) : Vec3 → ℂ) k) volume := fun m =>
    (Complex.continuous_ofReal.comp continuous_norm).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable (fn (ns m)))
  have hmeas_f : AEStronglyMeasurable (fun k : Vec3 => (‖k‖ : ℂ) * (f : Vec3 → ℂ) k) volume :=
    (Complex.continuous_ofReal.comp continuous_norm).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
  have hlim_k : ∀ᵐ k ∂volume,
      Tendsto (fun m => (‖k‖ : ℂ) * (fn (ns m) : Vec3 → ℂ) k) atTop (𝓝 ((‖k‖ : ℂ) * (f : Vec3 → ℂ) k)) := by
    filter_upwards [hns_ae] with k hk
    exact tendsto_const_nhds.mul hk
  have hf_eLp : eLpNorm (fun k : Vec3 => (‖k‖ : ℂ) * (f : Vec3 → ℂ) k) 2 volume ≤ ENNReal.ofReal C :=
    Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall fun m => hfn_eLp (ns m)) hmeas_n hmeas_f hlim_k
  have hf_mem : MemLp (fun k : Vec3 => (‖k‖ : ℂ) * (f : Vec3 → ℂ) k) 2 volume :=
    hf_eLp.trans_lt ENNReal.ofReal_lt_top
  have huLp_H1 : InH1D 3 (uLp : Vec3 → ℂ) :=
    (inH1D_iff_memLp_norm_mul_physFourierₗᵢ uLp).mpr hf_mem
  have hu_H1 : InH1 u := by
    obtain ⟨g, hg⟩ := huLp_H1
    exact ⟨g, hg.congr_ae (by simpa [Measure.restrict_univ] using hu2.coeFn_toLp) EventuallyEq.rfl⟩
  refine ⟨hu_H1, ?_⟩
  have hpl_u := plancherel_weakGrad_norm_sq hu_H1.hasWeakGradOn_weakGradOn hu2
  change ∫ x : Vec3, ‖weakGradOn Set.univ u x‖ ^ 2 ≤ C ^ 2
  rw [hpl_u]
  have hint_u : Integrable (fun k : Vec3 => ‖k‖ ^ 2 * ‖(f : Vec3 → ℂ) k‖ ^ 2) volume := by
    simpa only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), mul_pow] using
      hf_mem.norm.integrable_sq
  have hsq_u : ENNReal.ofReal (∫ k : Vec3, ‖k‖ ^ 2 * ‖(f : Vec3 → ℂ) k‖ ^ 2) ≤ ENNReal.ofReal (C ^ 2) := by
    have h1 : ENNReal.ofReal (∫ k : Vec3, ‖k‖ ^ 2 * ‖(f : Vec3 → ℂ) k‖ ^ 2) =
        eLpNorm (fun k : Vec3 => (‖k‖ : ℂ) * (f : Vec3 → ℂ) k) 2 volume ^ (2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hmeas_f,
        show (2 : ENNReal).toReal = (2 : ℝ) by norm_num,
        ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one,
        ofReal_integral_eq_lintegral_ofReal hint_u (Eventually.of_forall fun _ => by positivity)]
      refine lintegral_congr fun k => ?_
      rw [← ofReal_norm, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg k), ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (by positivity), mul_pow]
    rw [h1, ENNReal.rpow_two, ENNReal.ofReal_pow hC]
    gcongr
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg C)).mp hsq_u

/-! ### Section 4: Polarization Orbit, Arzelà–Ascoli Compactness, and Pólya–Szegő Theorem -/

/-- Inductive polarization orbit generated from `f : Vec3 → ℝ` by half-spaces containing `0`. -/
inductive InPolOrb (f : Vec3 → ℝ) : (Vec3 → ℝ) → Prop
  | base : InPolOrb f f
  | step {h : Vec3 → ℝ} {e : Vec3} {c : ℝ} :
      InPolOrb f h → ‖e‖ = 1 → c ≤ 0 → InPolOrb f (polarize e c h)

private lemma abs_max_sub_max_le (a b d k : ℝ) : |max a b - max d k| ≤ max |a - d| |b - k| := by
  rw [abs_le]
  constructor
  · simp only [neg_le_sub_iff_le_add]
    exact max_le (by linarith [neg_abs_le (a - d), le_max_left a b, le_max_left |a - d| |b - k|])
      (by linarith [neg_abs_le (b - k), le_max_right a b, le_max_right |a - d| |b - k|])
  · exact sub_le_iff_le_add.mpr (max_le
      (by linarith [le_abs_self (a - d), le_max_left d k, le_max_left |a - d| |b - k|])
      (by linarith [le_abs_self (b - k), le_max_right d k, le_max_right |a - d| |b - k|]))

private lemma abs_min_sub_min_le (a b d k : ℝ) : |min a b - min d k| ≤ max |a - d| |b - k| := by
  have hmin_eq : ∀ u v : ℝ, min u v = -max (-u) (-v) := fun u v => by
    rcases le_total u v with h | h
    · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
    · rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]
  have h1 := abs_max_sub_max_le (-a) (-b) (-d) (-k)
  have heq : |min a b - min d k| = |max (-a) (-b) - max (-d) (-k)| := by
    rw [hmin_eq a b, hmin_eq d k, ← abs_neg]
    congr 1; ring
  rw [heq]
  simpa only [neg_sub_neg, abs_sub_comm] using h1

private lemma abs_polarize_sub_le (e : Vec3) (c : ℝ) (h₁ h₂ : Vec3 → ℝ) (z : Vec3) :
    |polarize e c h₁ z - polarize e c h₂ z| ≤
      max |h₁ z - h₂ z| |h₁ (reflHalf e c z) - h₂ (reflHalf e c z)| := by
  unfold polarize
  split_ifs
  · exact abs_max_sub_max_le _ _ _ _
  · exact abs_min_sub_min_le _ _ _ _

private structure PolOrbInv (f : Vec3 → ℝ) (R₀ M : ℝ) (L : ℝ≥0) (h : Vec3 → ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ h z
  le_bound : ∀ z, h z ≤ M
  zero_outside : ∀ z, R₀ ≤ ‖z‖ → h z = 0
  lip : LipschitzWith L h
  cs : HasCompactSupport h
  int1 : ∫ x : Vec3, h x = ∫ x : Vec3, f x
  int2 : ∫ x : Vec3, (h x) ^ 2 = ∫ x : Vec3, (f x) ^ 2
  intGrad : ∫ x : Vec3, ‖lipGrad h x‖ ^ 2 = ∫ x : Vec3, ‖gradC f x‖ ^ 2

private lemma inPolOrb_inv {f : Vec3 → ℝ} {R₀ M : ℝ} {L : ℝ≥0}
    (hbase : PolOrbInv f R₀ M L f) {h : Vec3 → ℝ} (hh : InPolOrb f h) :
    PolOrbInv f R₀ M L h := by
  induction hh with
  | base => exact hbase
  | @step h e c _ he hc ih =>
    have hp_nn : ∀ z, 0 ≤ polarize e c h z := polarize_nonneg ih.nonneg
    have hp_M : ∀ z, polarize e c h z ≤ M := polarize_le_bound ih.le_bound
    have hp_0 : ∀ z, R₀ ≤ ‖z‖ → polarize e c h z = 0 :=
      fun z => polarize_eq_zero_of_ball he hc ih.nonneg ih.zero_outside
    have hp_lip : LipschitzWith L (polarize e c h) := lipschitzWith_polarize he c ih.lip
    have hp_cs : HasCompactSupport (polarize e c h) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec3) R₀) fun z hz => by
        rw [Metric.mem_closedBall, dist_zero_right]
        by_contra hgt; exact hz (hp_0 z (not_le.mp hgt).le)
    have hp_I1 : ∫ x : Vec3, polarize e c h x = ∫ x : Vec3, f x := by
      rw [← ih.int1]
      exact integral_comp_polarize he c id
        (ih.lip.continuous.integrable_of_hasCompactSupport ih.cs)
        (hp_lip.continuous.integrable_of_hasCompactSupport hp_cs)
    have hp_I2 : ∫ x : Vec3, (polarize e c h x) ^ 2 = ∫ x : Vec3, (f x) ^ 2 := by
      rw [← ih.int2]
      have h1_cs : HasCompactSupport (fun x : Vec3 => (h x) ^ 2) :=
        HasCompactSupport.of_support_subset_isCompact ih.cs fun z hz =>
          subset_tsupport h fun h0 => hz (by simp [h0])
      have h2_cs : HasCompactSupport (fun x : Vec3 => (polarize e c h x) ^ 2) :=
        HasCompactSupport.of_support_subset_isCompact hp_cs fun z hz =>
          subset_tsupport (polarize e c h) fun h0 => hz (by simp [h0])
      have h1_int : Integrable (fun x : Vec3 => (h x) ^ 2) volume :=
        (ih.lip.continuous.pow 2).integrable_of_hasCompactSupport h1_cs
      have h2_int : Integrable (fun x : Vec3 => (polarize e c h x) ^ 2) volume :=
        (hp_lip.continuous.pow 2).integrable_of_hasCompactSupport h2_cs
      exact integral_comp_polarize he c (fun r => r ^ 2) h1_int h2_int
    have hp_IG : ∫ x : Vec3, ‖lipGrad (polarize e c h) x‖ ^ 2 = ∫ x : Vec3, ‖gradC f x‖ ^ 2 := by
      rw [← ih.intGrad]
      exact integral_norm_sq_lipGrad_polarize he hc ih.lip ih.cs ih.nonneg
    exact ⟨hp_nn, hp_M, hp_0, hp_lip, hp_cs, hp_I1, hp_I2, hp_IG⟩

/-- **3D Pólya–Szegő Symmetric Decreasing Rearrangement Theorem**:
for any nonnegative `f ∈ C_c^∞(ℝ³; ℝ)`, there exists a continuous, compactly supported,
nonnegative, radially symmetric decreasing function `g : Vec3 → ℝ` with weak gradient `dg` such that
1. `∫ g = ∫ f` and `∫ g² = ∫ f²`;
2. `∫ ‖dg‖² ≤ ∫ ‖gradC f‖²`. -/
theorem exists_radial_decreasing_polya_szego {f : Vec3 → ℝ}
    (hf_cd : ContDiff ℝ ∞ f) (hf_cs : HasCompactSupport f) (hf_nn : ∀ x, 0 ≤ f x) :
    ∃ (g : Vec3 → ℝ) (dg : Vec3 → Vec3C),
      Continuous g ∧ HasCompactSupport g ∧ (∀ x, 0 ≤ g x) ∧
      (∀ x y : Vec3, ‖x‖ ≤ ‖y‖ → g y ≤ g x) ∧
      HasWeakGradOn Set.univ (fun x => (g x : ℂ)) dg ∧
      (∫ x : Vec3, g x = ∫ x : Vec3, f x) ∧
      (∫ x : Vec3, (g x) ^ 2 = ∫ x : Vec3, (f x) ^ 2) ∧
      (∫ x : Vec3, ‖dg x‖ ^ 2 ≤ ∫ x : Vec3, ‖gradC f x‖ ^ 2) := by
  classical
  -- Extract support radius `R₀ > 0`, Lipschitz constant `L`, and uniform bound `M ≥ 0`.
  obtain ⟨R, hR⟩ := hf_cs.isBounded.subset_closedBall (0 : Vec3)
  let R₀ : ℝ := max R 0 + 1
  let R₁ : ℝ := R₀ + 1
  have hR₀_lt_R₁ : R₀ < R₁ := by dsimp only [R₁]; linarith
  have hf_zero : ∀ z : Vec3, R₀ ≤ ‖z‖ → f z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun hm => by
      have hle : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hm
      dsimp only [R₀] at hz; linarith [le_max_left R 0]
  obtain ⟨L, hf_lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hf_cs hf_cd (by simp)
  obtain ⟨M0, hM0⟩ := hf_cd.continuous.bounded_above_of_compact_support hf_cs
  let M : ℝ := max M0 0
  have hf_le_M : ∀ z : Vec3, f z ≤ M := fun z =>
    (le_abs_self (f z)).trans ((by simpa [Real.norm_eq_abs] using hM0 z : |f z| ≤ M0).trans (le_max_left _ _))
  -- Establish invariants for every `h ∈ InPolOrb f`.
  have hf_lipGrad_eq : ∫ x : Vec3, ‖lipGrad f x‖ ^ 2 = ∫ x : Vec3, ‖gradC f x‖ ^ 2 := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hpt : lipGrad f x = gradC f x := by
      ext i
      simp [lipGrad, gradC_apply, (hf_cd.differentiable (by simp) x).lineDeriv_eq_fderiv]
    dsimp only
    rw [hpt]
  have hbase : PolOrbInv f R₀ M L f :=
    ⟨hf_nn, hf_le_M, hf_zero, hf_lip, hf_cs, rfl, rfl, hf_lipGrad_eq⟩
  have horb_inv : ∀ {h : Vec3 → ℝ}, InPolOrb f h → PolOrbInv f R₀ M L h :=
    fun hh => inPolOrb_inv hbase hh
  -- Work in the compact space `B₁ = closedBall 0 R₁` via `BoundedContinuousFunction B₁ ℝ`.
  let B₁ : Set Vec3 := Metric.closedBall (0 : Vec3) R₁
  have hB₁_comp : IsCompact B₁ := isCompact_closedBall (0 : Vec3) R₁
  have : CompactSpace B₁ := isCompact_iff_compactSpace.mp hB₁_comp
  let restrictB : ∀ {h : Vec3 → ℝ}, Continuous h → (B₁ →ᵇ ℝ) := fun {h} hc =>
    BoundedContinuousFunction.mkOfCompact ⟨fun x : B₁ => h x.1, hc.comp continuous_subtype_val⟩
  let A : Set (B₁ →ᵇ ℝ) :=
    { u | ∃ (h : Vec3 → ℝ) (hh : InPolOrb f h), u = restrictB (horb_inv hh).lip.continuous }
  have hA_ne : A.Nonempty := ⟨restrictB hf_cd.continuous, f, InPolOrb.base, rfl⟩
  -- Apply `BoundedContinuousFunction.arzela_ascoli` to get compactness of `K = closure A`!
  have hK_comp : IsCompact (closure A) := by
    refine BoundedContinuousFunction.arzela_ascoli (Set.Icc 0 M) isCompact_Icc A ?_ ?_
    · rintro u x ⟨h, hh, rfl⟩
      exact ⟨(horb_inv hh).nonneg x.1, (horb_inv hh).le_bound x.1⟩
    · refine UniformEquicontinuous.equicontinuous ?_
      rw [Metric.uniformEquicontinuous_iff]
      intro ε hε
      refine ⟨ε / ((L : ℝ) + 1), div_pos hε (by positivity), fun x y hxy ⟨u, huA⟩ => ?_⟩
      obtain ⟨h, hh, rfl⟩ := huA
      have hlip := (horb_inv hh).lip
      have h1 : dist (h x.1) (h y.1) ≤ (L : ℝ) * dist x.1 y.1 := hlip.dist_le_mul x.1 y.1
      have h2 : dist x.1 y.1 < ε / ((L : ℝ) + 1) := hxy
      calc dist (h x.1) (h y.1)
          ≤ (L : ℝ) * dist x.1 y.1 := h1
        _ ≤ (L : ℝ) * (ε / ((L : ℝ) + 1)) := mul_le_mul_of_nonneg_left h2.le L.coe_nonneg
        _ < ((L : ℝ) + 1) * (ε / ((L : ℝ) + 1)) := by
            have : 0 < ε / ((L : ℝ) + 1) := div_pos hε (by positivity)
            nlinarith
        _ = ε := mul_div_cancel₀ ε (by positivity)
  -- Maximize `Φ(u) := ∫ x in B₁, Real.exp (-‖x‖ ^ 2) * (if hx : x ∈ B₁ then u ⟨x, hx⟩ else 0)` over `closure A`!
  let extZero : (B₁ →ᵇ ℝ) → Vec3 → ℝ := fun u x => if hx : x ∈ B₁ then u ⟨x, hx⟩ else 0
  let Φ : (B₁ →ᵇ ℝ) → ℝ := fun u => ∫ x in B₁, Real.exp (-‖x‖ ^ 2) * extZero u x
  have hB₁_fin : volume B₁ < ⊤ := measure_closedBall_lt_top
  have hB₁_meas : MeasurableSet B₁ := Metric.isClosed_closedBall.measurableSet
  have hΦ_cont : Continuous Φ := by
    rw [Metric.continuous_iff]
    intro u ε hε
    let V1 : ℝ := volume.real B₁
    have hV1_nn : 0 ≤ V1 := ENNReal.toReal_nonneg
    refine ⟨ε / (V1 + 1), div_pos hε (by linarith), fun v hv => ?_⟩
    rw [Real.dist_eq]
    have hcont_ext : ∀ w : B₁ →ᵇ ℝ, ContinuousOn (fun x => Real.exp (-‖x‖ ^ 2) * extZero w x) B₁ := fun w => by
      have h1 : ContinuousOn (extZero w) B₁ := by
        intro x hx
        have hc := w.continuous.continuousAt (x := ⟨x, hx⟩)
        rw [Metric.continuousWithinAt_iff]
        intro η hη
        rw [Metric.continuousAt_iff] at hc
        obtain ⟨δ, hδ, hδw⟩ := hc η hη
        exact ⟨δ, hδ, fun y hy hdy => by
          simp only [extZero, hx, hy, ↓reduceDIte]
          exact hδw hdy⟩
      exact (Real.continuous_exp.comp (continuous_norm.pow 2).neg).continuousOn.mul h1
    have hint_u : IntegrableOn (fun x => Real.exp (-‖x‖ ^ 2) * extZero u x) B₁ volume :=
      (hcont_ext u).integrableOn_compact hB₁_comp
    have hint_v : IntegrableOn (fun x => Real.exp (-‖x‖ ^ 2) * extZero v x) B₁ volume :=
      (hcont_ext v).integrableOn_compact hB₁_comp
    dsimp only [Φ]
    rw [← integral_sub hint_v hint_u]
    have hle_norm : |∫ x in B₁, (Real.exp (-‖x‖ ^ 2) * extZero v x - Real.exp (-‖x‖ ^ 2) * extZero u x)| ≤
        ∫ x in B₁, dist v u := by
      refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_
      refine setIntegral_mono_on (hint_v.sub hint_u).norm (integrableOn_const (C := dist v u) (hs := hB₁_fin.ne))
        hB₁_meas fun x hx => ?_
      rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp1 : Real.exp (-‖x‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖x‖])
      have hdu : |extZero v x - extZero u x| ≤ dist v u := by
        simp only [extZero, hx, ↓reduceDIte]
        exact Real.dist_eq (v ⟨x, hx⟩) (u ⟨x, hx⟩) ▸
          BoundedContinuousFunction.dist_coe_le_dist (⟨x, hx⟩ : B₁)
      calc Real.exp (-‖x‖ ^ 2) * |extZero v x - extZero u x|
          ≤ 1 * dist v u := mul_le_mul hexp1 hdu (abs_nonneg _) zero_le_one
        _ = dist v u := one_mul _
    rw [setIntegral_const, smul_eq_mul] at hle_norm
    calc |∫ x in B₁, (Real.exp (-‖x‖ ^ 2) * extZero v x - Real.exp (-‖x‖ ^ 2) * extZero u x)|
        ≤ V1 * dist v u := hle_norm
      _ ≤ V1 * (ε / (V1 + 1)) := mul_le_mul_of_nonneg_left hv.le hV1_nn
      _ < (V1 + 1) * (ε / (V1 + 1)) := by
          have : 0 < ε / (V1 + 1) := div_pos hε (by linarith)
          nlinarith
      _ = ε := mul_div_cancel₀ ε (by linarith)
  obtain ⟨uStar, huStar_mem, huStar_max⟩ :=
    hK_comp.exists_isMaxOn (hA_ne.mono subset_closure) hΦ_cont.continuousOn
  -- Extract a sequence `hn ∈ InPolOrb f` converging uniformly on `B₁` to `uStar`!
  obtain ⟨un, hun_mem, hun_tend⟩ := mem_closure_iff_seq_limit.mp huStar_mem
  choose hn hhn_orb hun_eq using hun_mem
  let g : Vec3 → ℝ := extZero uStar
  have heval_tend : ∀ z : B₁, Tendsto (fun n => un n z) atTop (𝓝 (uStar z)) := fun z => by
    rw [Metric.tendsto_atTop] at hun_tend ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hun_tend ε hε
    exact ⟨N, fun n hn' => lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist z) (hN n hn')⟩
  -- Uniform convergence `hn n → g` on ALL of `Vec3`, plus continuity, support, `L¹`, `L²`, `H¹`!
  have hg_zero : ∀ z : Vec3, R₀ ≤ ‖z‖ → g z = 0 := fun z hz => by
    by_cases hz1 : z ∈ B₁
    · have h0 : ∀ n, un n ⟨z, hz1⟩ = 0 := fun n => by
        rw [hun_eq n]; exact (horb_inv (hhn_orb n)).zero_outside z hz
      have hlim := heval_tend ⟨z, hz1⟩
      have : uStar ⟨z, hz1⟩ = 0 := tendsto_nhds_unique hlim (by simp [h0])
      simp [g, extZero, hz1, this]
    · simp [g, extZero, hz1]
  have hg_nn : ∀ z : Vec3, 0 ≤ g z := fun z => by
    by_cases hz1 : z ∈ B₁
    · have hlim := heval_tend ⟨z, hz1⟩
      have hnn_n : ∀ n, 0 ≤ un n ⟨z, hz1⟩ := fun n => by
        rw [hun_eq n]; exact (horb_inv (hhn_orb n)).nonneg z
      have := ge_of_tendsto' hlim hnn_n
      simp [g, extZero, hz1, this]
    · simp [g, extZero, hz1]
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : ‖x‖ < R₁
    · have hxB : x ∈ B₁ := by simp [B₁, Metric.mem_closedBall, dist_zero_right, hx.le]
      have hc := uStar.continuous.continuousAt (x := ⟨x, hxB⟩)
      rw [Metric.continuousAt_iff] at hc ⊢
      intro ε hε
      obtain ⟨δ, hδ, hδu⟩ := hc ε hε
      refine ⟨min δ (R₁ - ‖x‖), lt_min hδ (by linarith), fun y hy => ?_⟩
      have hy_lt : ‖y‖ < R₁ := by
        have h1 : ‖y - x‖ < R₁ - ‖x‖ := (dist_eq_norm y x ▸ hy).trans_le (min_le_right _ _)
        linarith [norm_sub_norm_le y x]
      have hyB : y ∈ B₁ := by simp [B₁, Metric.mem_closedBall, dist_zero_right, hy_lt.le]
      simp only [g, extZero, hxB, hyB, ↓reduceDIte]
      exact hδu (hy.trans_le (min_le_left _ _))
    · have hx_gt : R₀ < ‖x‖ := lt_of_lt_of_le hR₀_lt_R₁ (not_lt.mp hx)
      have hev : g =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        have hopen : IsOpen (Metric.closedBall (0 : Vec3) R₀)ᶜ := Metric.isClosed_closedBall.isOpen_compl
        have hx_c : x ∈ (Metric.closedBall (0 : Vec3) R₀)ᶜ := by
          simp [Metric.mem_closedBall, dist_zero_right, not_le.mpr hx_gt]
        filter_upwards [hopen.mem_nhds hx_c] with y hy
        have hy_gt : R₀ < ‖y‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
        exact hg_zero y hy_gt.le
      exact continuousAt_const.congr hev.symm
  have hg_cs : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec3) R₀) fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; exact hz (hg_zero z (not_le.mp hgt).le)
  have hdist_all : ∀ (n : ℕ) (x : Vec3), |hn n x - g x| ≤ dist (un n) uStar := fun n x => by
    by_cases hx : x ∈ B₁
    · have h1 : hn n x = un n ⟨x, hx⟩ := by rw [hun_eq n]; rfl
      have h2 : g x = uStar ⟨x, hx⟩ := by simp [g, extZero, hx]
      rw [h1, h2, ← Real.dist_eq]
      exact BoundedContinuousFunction.dist_coe_le_dist (⟨x, hx⟩ : B₁)
    · have hxR : R₀ ≤ ‖x‖ := by
        have hgt : R₁ < ‖x‖ := by simpa [B₁, Metric.mem_closedBall, dist_zero_right] using hx
        linarith
      rw [(horb_inv (hhn_orb n)).zero_outside x hxR, hg_zero x hxR, sub_self, abs_zero]
      exact dist_nonneg
  -- `∫ g = ∫ f` and `∫ g² = ∫ f²` via uniform convergence on `B₁`!
  have hg_I1 : ∫ x : Vec3, g x = ∫ x : Vec3, f x := by
    have hlim : Tendsto (fun n => ∫ x : Vec3, hn n x) atTop (𝓝 (∫ x : Vec3, g x)) := by
      have hdom : Integrable (B₁.indicator fun _ : Vec3 => M) volume :=
        (integrableOn_const (C := M) (hs := hB₁_fin.ne)).integrable_indicator hB₁_meas
      refine tendsto_integral_of_dominated_convergence (B₁.indicator fun _ => M)
        (fun n => (horb_inv (hhn_orb n)).lip.continuous.aestronglyMeasurable) hdom ?_ ?_
      · intro n
        refine Eventually.of_forall fun x => ?_
        by_cases hx : x ∈ B₁
        · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg ((horb_inv (hhn_orb n)).nonneg x)]
          exact (horb_inv (hhn_orb n)).le_bound x
        · have hxR : R₀ ≤ ‖x‖ := by
            have hgt : R₁ < ‖x‖ := by simpa [B₁, Metric.mem_closedBall, dist_zero_right] using hx
            linarith
          rw [Set.indicator_of_notMem hx, (horb_inv (hhn_orb n)).zero_outside x hxR, norm_zero]
      · refine Eventually.of_forall fun x => ?_
        rw [Metric.tendsto_atTop] at hun_tend ⊢
        intro ε hε
        obtain ⟨N, hN⟩ := hun_tend ε hε
        exact ⟨N, fun n hn' => (Real.dist_eq _ _ ▸ hdist_all n x).trans_lt (hN n hn')⟩
    have hconst : (fun n => ∫ x : Vec3, hn n x) = fun _ => ∫ x : Vec3, f x :=
      funext fun n => (horb_inv (hhn_orb n)).int1
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hg_I2 : ∫ x : Vec3, (g x) ^ 2 = ∫ x : Vec3, (f x) ^ 2 := by
    have hlim : Tendsto (fun n => ∫ x : Vec3, (hn n x) ^ 2) atTop (𝓝 (∫ x : Vec3, (g x) ^ 2)) := by
      have hdom : Integrable (B₁.indicator fun _ : Vec3 => M ^ 2) volume :=
        (integrableOn_const (C := M ^ 2) (hs := hB₁_fin.ne)).integrable_indicator hB₁_meas
      refine tendsto_integral_of_dominated_convergence (B₁.indicator fun _ => M ^ 2)
        (fun n => ((horb_inv (hhn_orb n)).lip.continuous.pow 2).aestronglyMeasurable) hdom ?_ ?_
      · intro n
        refine Eventually.of_forall fun x => ?_
        by_cases hx : x ∈ B₁
        · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ ((horb_inv (hhn_orb n)).nonneg x) ((horb_inv (hhn_orb n)).le_bound x) 2
        · have hxR : R₀ ≤ ‖x‖ := by
            have hgt : R₁ < ‖x‖ := by simpa [B₁, Metric.mem_closedBall, dist_zero_right] using hx
            linarith
          rw [Set.indicator_of_notMem hx, (horb_inv (hhn_orb n)).zero_outside x hxR]; simp
      · refine Eventually.of_forall fun x => ?_
        have hpt : Tendsto (fun n => hn n x) atTop (𝓝 (g x)) := by
          rw [Metric.tendsto_atTop] at hun_tend ⊢
          intro ε hε
          obtain ⟨N, hN⟩ := hun_tend ε hε
          exact ⟨N, fun n hn' => (Real.dist_eq _ _ ▸ hdist_all n x).trans_lt (hN n hn')⟩
        exact hpt.pow 2
    have hconst : (fun n => ∫ x : Vec3, (hn n x) ^ 2) = fun _ => ∫ x : Vec3, (f x) ^ 2 :=
      funext fun n => (horb_inv (hhn_orb n)).int2
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  -- `g ∈ H¹(ℝ³)` and `∫ ‖weakGrad g‖² ≤ ∫ ‖gradC f‖²` via `inH1_and_norm_sq_le_of_tendsto_L2`!
  have hg_L2C : MemLp (fun x => (g x : ℂ)) 2 volume :=
    (Complex.continuous_ofReal.comp hg_cont).memLp_of_hasCompactSupport (hg_cs.comp_left Complex.ofReal_zero)
  have hwg_hn : ∀ n, HasWeakGradOn Set.univ (fun x => (hn n x : ℂ)) (lipGrad (hn n)) := fun n =>
    hasWeakGradOn_of_lipschitzWith (horb_inv (hhn_orb n)).lip (horb_inv (hhn_orb n)).cs
  have hL2_tend : Tendsto (fun n =>
      (by simpa [Measure.restrict_univ] using (hwg_hn n).1 : MemLp (fun x => (hn n x : ℂ)) 2 volume).toLp
        (fun x => (hn n x : ℂ))) atTop (𝓝 (hg_L2C.toLp (fun x => (g x : ℂ)))) := by
    rw [Metric.tendsto_atTop] at hun_tend ⊢
    intro ε hε
    let V1 : ℝ := volume.real B₁
    have hV1_nn : 0 ≤ V1 := ENNReal.toReal_nonneg
    obtain ⟨N, hN⟩ := hun_tend (ε / (Real.sqrt V1 + 1)) (div_pos hε (by positivity))
    refine ⟨N, fun n hn' => ?_⟩
    have hdiff_sq : ‖((by simpa [Measure.restrict_univ] using (hwg_hn n).1 :
          MemLp (fun x => (hn n x : ℂ)) 2 volume).toLp (fun x => (hn n x : ℂ))) -
        hg_L2C.toLp (fun x => (g x : ℂ))‖ ^ 2 ≤ V1 * (dist (un n) uStar) ^ 2 := by
      have h1 : ‖((by simpa [Measure.restrict_univ] using (hwg_hn n).1 :
            MemLp (fun x => (hn n x : ℂ)) 2 volume).toLp (fun x => (hn n x : ℂ))) -
          hg_L2C.toLp (fun x => (g x : ℂ))‖ ^ 2 = ∫ x : Vec3, ‖(hn n x : ℂ) - (g x : ℂ)‖ ^ 2 := by
        have hmem_n : MemLp (fun x => (hn n x : ℂ)) 2 volume := by
          simpa [Measure.restrict_univ] using (hwg_hn n).1
        have hsub : hmem_n.toLp _ - hg_L2C.toLp _ = (hmem_n.sub hg_L2C).toLp _ := by
          apply Lp.ext
          filter_upwards [Lp.coeFn_sub (hmem_n.toLp _) (hg_L2C.toLp _), hmem_n.coeFn_toLp,
            hg_L2C.coeFn_toLp, (hmem_n.sub hg_L2C).coeFn_toLp] with x a b c d
          rw [a, Pi.sub_apply, b, c, d]; rfl
        rw [hsub]
        have hnorm : ∀ (w : Lp ℂ 2 (volume : Measure Vec3)), ‖w‖ ^ 2 = ∫ x : Vec3, ‖(w : Vec3 → ℂ) x‖ ^ 2 := fun w => by
          have ha : (‖w‖ ^ 2 : ℝ) = (⟪w, w⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) w).symm
          rw [ha, L2.inner_def]
          have hre : (∫ x : Vec3, ⟪(w : Vec3 → ℂ) x, (w : Vec3 → ℂ) x⟫_ℂ).re =
              ∫ x : Vec3, (⟪(w : Vec3 → ℂ) x, (w : Vec3 → ℂ) x⟫_ℂ).re := by
            simpa only [Complex.reCLM_apply] using
              (Complex.reCLM.integral_comp_comm (L2.integrable_inner w w)).symm
          rw [hre]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          dsimp only
          exact inner_self_eq_norm_sq (𝕜 := ℂ) ((w : Vec3 → ℂ) x)
        rw [hnorm]
        refine integral_congr_ae ?_
        filter_upwards [(hmem_n.sub hg_L2C).coeFn_toLp] with x hx
        rw [hx]; rfl
      rw [h1]
      have hset : ∫ x : Vec3, ‖(hn n x : ℂ) - (g x : ℂ)‖ ^ 2 =
          ∫ x in B₁, ‖(hn n x : ℂ) - (g x : ℂ)‖ ^ 2 := by
        symm
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
        have hxR : R₀ ≤ ‖x‖ := by
          have hgt : R₁ < ‖x‖ := by simpa [B₁, Metric.mem_closedBall, dist_zero_right] using hx
          linarith
        rw [(horb_inv (hhn_orb n)).zero_outside x hxR, hg_zero x hxR]; simp
      rw [hset]
      have hmono : ∫ x in B₁, ‖(hn n x : ℂ) - (g x : ℂ)‖ ^ 2 ≤
          ∫ _x in B₁, (dist (un n) uStar) ^ 2 := by
        have hint_diff : IntegrableOn (fun x => ‖(hn n x : ℂ) - (g x : ℂ)‖ ^ 2) B₁ volume :=
          ((by simpa [Measure.restrict_univ] using (hwg_hn n).1 : MemLp _ 2 volume).sub hg_L2C).norm.integrable_sq.integrableOn
        refine setIntegral_mono_on hint_diff (integrableOn_const (C := (dist (un n) uStar) ^ 2) (hs := hB₁_fin.ne))
          hB₁_meas fun x _ => ?_
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hdist_all n x) 2
      rwa [setIntegral_const, smul_eq_mul] at hmono
    have hrt := Real.sqrt_le_sqrt hdiff_sq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hV1_nn, Real.sqrt_sq dist_nonneg] at hrt
    rw [dist_eq_norm]
    have hlt := hN n hn'
    calc ‖_‖ ≤ Real.sqrt V1 * dist (un n) uStar := hrt
      _ ≤ Real.sqrt V1 * (ε / (Real.sqrt V1 + 1)) := mul_le_mul_of_nonneg_left hlt.le (Real.sqrt_nonneg _)
      _ < (Real.sqrt V1 + 1) * (ε / (Real.sqrt V1 + 1)) := by
          have : 0 < ε / (Real.sqrt V1 + 1) := div_pos hε (by positivity)
          nlinarith
      _ = ε := mul_div_cancel₀ ε (by positivity)
  set Cgrad : ℝ := Real.sqrt (∫ x : Vec3, ‖gradC f x‖ ^ 2)
  have hCgrad_sq : Cgrad ^ 2 = ∫ x : Vec3, ‖gradC f x‖ ^ 2 :=
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  obtain ⟨hg_H1, hg_grad_le⟩ := inH1_and_norm_sq_le_of_tendsto_L2 hg_L2C hwg_hn hL2_tend
    (Real.sqrt_nonneg _) (fun n => by rw [hCgrad_sq]; exact (horb_inv (hhn_orb n)).intGrad.le)
  rw [hCgrad_sq] at hg_grad_le
  -- Prove `g` is radially symmetric and decreasing: `‖x‖ ≤ ‖y‖ → g y ≤ g x`!
  have hg_strict_dec : ∀ x y : Vec3, ‖x‖ < ‖y‖ → g y ≤ g x := by
    intro x y hxy
    have hne : x - y ≠ 0 := fun h0 => by
      have : x = y := sub_eq_zero.mp h0
      subst this; linarith
    have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr hne
    let e : Vec3 := ‖x - y‖⁻¹ • (x - y)
    have he : ‖e‖ = 1 := by
      dsimp only [e]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']
    let c : ℝ := (‖x‖ ^ 2 - ‖y‖ ^ 2) / (2 * ‖x - y‖)
    have hc_neg : c < 0 := by
      dsimp only [c]
      have hnum : ‖x‖ ^ 2 - ‖y‖ ^ 2 < 0 := by nlinarith [norm_nonneg x, norm_nonneg y]
      exact div_neg_of_neg_of_pos hnum (by positivity)
    have hdiff_c : ⟪x, e⟫_ℝ - c = ‖x - y‖ / 2 := by
      dsimp only [e, c]
      rw [real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq]
      have hsub_sq : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := norm_sub_sq_real x y
      field_simp [hnorm_pos.ne']
      linarith
    have hx_inner : c < ⟪x, e⟫_ℝ := by linarith
    have hσx : reflHalf e c x = y := by
      unfold reflHalf
      rw [hdiff_c]
      dsimp only [e]
      rw [smul_smul, show 2 * (‖x - y‖ / 2) * ‖x - y‖⁻¹ = 1 by field_simp [hnorm_pos.ne'], one_smul]
      abel
    -- Show `restrictB (polarize e c g) ∈ closure A`!
    have hpt_bound : ∀ (n : ℕ) (z : Vec3), |polarize e c (hn n) z - polarize e c g z| ≤ dist (un n) uStar :=
      fun n z => (abs_polarize_sub_le e c (hn n) g z).trans
        (max_le (hdist_all n z) (hdist_all n (reflHalf e c z)))
    have hp_cont : Continuous (polarize e c g) := by
      rw [continuous_iff_continuousAt]
      intro z₀
      rw [Metric.continuousAt_iff]
      intro ε hε
      rw [Metric.tendsto_atTop] at hun_tend
      obtain ⟨N, hN⟩ := hun_tend (ε / 3) (by positivity)
      have hcontN := (lipschitzWith_polarize he c (horb_inv (hhn_orb N)).lip).continuous.continuousAt (x := z₀)
      rw [Metric.continuousAt_iff] at hcontN
      obtain ⟨δ, hδ, hδN⟩ := hcontN (ε / 3) (by positivity)
      refine ⟨δ, hδ, fun z hz => ?_⟩
      have h1 := hpt_bound N z
      have h2 := hpt_bound N z₀
      have h3 : |polarize e c (hn N) z - polarize e c (hn N) z₀| < ε / 3 := by
        simpa [Real.dist_eq] using hδN hz
      have hNlt := hN N le_rfl
      rw [Real.dist_eq]
      have htri : |polarize e c g z - polarize e c g z₀| ≤
          |polarize e c (hn N) z - polarize e c g z| +
          |polarize e c (hn N) z - polarize e c (hn N) z₀| +
          |polarize e c (hn N) z₀ - polarize e c g z₀| := by
        calc |polarize e c g z - polarize e c g z₀|
            = |(polarize e c g z - polarize e c (hn N) z) +
                ((polarize e c (hn N) z - polarize e c (hn N) z₀) +
                  (polarize e c (hn N) z₀ - polarize e c g z₀))| := by ring_nf
          _ ≤ |polarize e c g z - polarize e c (hn N) z| +
                |(polarize e c (hn N) z - polarize e c (hn N) z₀) +
                  (polarize e c (hn N) z₀ - polarize e c g z₀)| := abs_add_le _ _
          _ ≤ |polarize e c g z - polarize e c (hn N) z| +
                (|polarize e c (hn N) z - polarize e c (hn N) z₀| +
                  |polarize e c (hn N) z₀ - polarize e c g z₀|) := by gcongr; exact abs_add_le _ _
          _ = _ := by rw [abs_sub_comm (polarize e c g z)]; ring
      linarith
    have hp_mem_K : restrictB hp_cont ∈ closure A := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      rw [Metric.tendsto_atTop] at hun_tend
      obtain ⟨N, hN⟩ := hun_tend (ε / 2) (by positivity)
      have horbN : InPolOrb f (polarize e c (hn N)) := InPolOrb.step (hhn_orb N) he hc_neg.le
      refine ⟨restrictB (horb_inv horbN).lip.continuous, ⟨polarize e c (hn N), horbN, rfl⟩, ?_⟩
      refine lt_of_le_of_lt ?_ (half_lt_self hε)
      rw [BoundedContinuousFunction.dist_le (by positivity)]
      intro z
      change |polarize e c g z.1 - polarize e c (hn N) z.1| ≤ ε / 2
      rw [abs_sub_comm]
      exact (hpt_bound N z.1).trans (hN N le_rfl).le
    -- Maximality gives `Φ(restrictB hp_cont) ≤ Φ(uStar)`.
    have hmax_ineq : Φ (restrictB hp_cont) ≤ Φ uStar := huStar_max hp_mem_K
    -- Express `Φ(restrictB hp_cont) - Φ(uStar)` as a full-space integral over `H°`!
    have hp_zero : ∀ z : Vec3, R₀ ≤ ‖z‖ → polarize e c g z = 0 :=
      fun z => polarize_eq_zero_of_ball he hc_neg.le hg_nn hg_zero
    have hp_cs : HasCompactSupport (polarize e c g) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec3) R₀) fun z hz => by
        rw [Metric.mem_closedBall, dist_zero_right]
        by_contra hgt; exact hz (hp_zero z (not_le.mp hgt).le)
    have hΦ_u : Φ uStar = ∫ z : Vec3, Real.exp (-‖z‖ ^ 2) * g z := by
      dsimp only [Φ]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
      have hxR : R₀ ≤ ‖z‖ := by
        have hgt : R₁ < ‖z‖ := by simpa [B₁, Metric.mem_closedBall, dist_zero_right] using hz
        linarith
      change Real.exp (-‖z‖ ^ 2) * g z = 0
      rw [hg_zero z hxR, mul_zero]
    have hΦ_p : Φ (restrictB hp_cont) = ∫ z : Vec3, Real.exp (-‖z‖ ^ 2) * polarize e c g z := by
      dsimp only [Φ]
      have heq_on : Set.EqOn (fun z => Real.exp (-‖z‖ ^ 2) * extZero (restrictB hp_cont) z)
          (fun z => Real.exp (-‖z‖ ^ 2) * polarize e c g z) B₁ := fun z hz => by
        simp [extZero, restrictB, hz]
      rw [setIntegral_congr_fun hB₁_meas heq_on]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
      have hxR : R₀ ≤ ‖z‖ := by
        have hgt : R₁ < ‖z‖ := by simpa [B₁, Metric.mem_closedBall, dist_zero_right] using hz
        linarith
      rw [hp_zero z hxR, mul_zero]
    have hint_eg : Integrable (fun z : Vec3 => Real.exp (-‖z‖ ^ 2) * g z) volume :=
      ((Real.continuous_exp.comp (continuous_norm.pow 2).neg).mul hg_cont).integrable_of_hasCompactSupport
        hg_cs.mul_left
    have hint_ep : Integrable (fun z : Vec3 => Real.exp (-‖z‖ ^ 2) * polarize e c g z) volume :=
      ((Real.continuous_exp.comp (continuous_norm.pow 2).neg).mul hp_cont).integrable_of_hasCompactSupport
        hp_cs.mul_left
    have hint_sub : Integrable (fun z : Vec3 =>
        Real.exp (-‖z‖ ^ 2) * polarize e c g z - Real.exp (-‖z‖ ^ 2) * g z) volume :=
      hint_ep.sub hint_eg
    let Hp : Set Vec3 := {z : Vec3 | c < ⟪z, e⟫_ℝ}
    have hHp_open : IsOpen Hp := isOpen_lt continuous_const (continuous_id.inner continuous_const)
    let D : Vec3 → ℝ := fun z =>
      (Real.exp (-‖z‖ ^ 2) - Real.exp (-‖reflHalf e c z‖ ^ 2)) *
        (max (g z) (g (reflHalf e c z)) - g z)
    have hD_int_eq : ∫ z in Hp, D z = Φ (restrictB hp_cont) - Φ uStar := by
      rw [hΦ_p, hΦ_u, ← integral_sub hint_ep hint_eg, integral_eq_setIntegral_openHalf_add he c hint_sub]
      refine setIntegral_congr_fun hHp_open.measurableSet fun z hz => ?_
      simp only [Hp, mem_ofPred_eq] at hz
      have hσ_lt : ¬ c ≤ ⟪reflHalf e c z, e⟫_ℝ := by rw [inner_reflHalf he c z]; linarith
      simp only [D, polarize, hz.le, hσ_lt, ↓reduceIte, reflHalf_involutive he c z]
      rcases le_total (g z) (g (reflHalf e c z)) with hle | hle
      · rw [max_eq_right hle, min_eq_right hle]; ring
      · rw [max_eq_left hle, min_eq_left hle]; ring
    have hD_nn : ∀ z ∈ Hp, 0 ≤ D z := fun z hz => by
      simp only [Hp, mem_ofPred_eq] at hz
      have hlt : ‖z‖ < ‖reflHalf e c z‖ := norm_lt_norm_reflHalf he hc_neg hz
      have hexp : Real.exp (-‖reflHalf e c z‖ ^ 2) < Real.exp (-‖z‖ ^ 2) :=
        Real.exp_lt_exp.mpr (by nlinarith [norm_nonneg z, norm_nonneg (reflHalf e c z)])
      exact mul_nonneg (by linarith) (sub_nonneg.mpr (le_max_left _ _))
    have hD_cont : Continuous D := by
      have hσ_c : Continuous (reflHalf e c) := by
        have : reflHalf e c = fun z => reflLin he z + (2 * c) • e := funext (reflHalf_eq_reflLin_add he c)
        rw [this]; exact (reflLin he).continuous.add continuous_const
      exact ((Real.continuous_exp.comp (continuous_norm.pow 2).neg).sub
        (Real.continuous_exp.comp ((continuous_norm.comp hσ_c).pow 2).neg)).mul
        ((hg_cont.max (hg_cont.comp hσ_c)).sub hg_cont)
    -- If `g y > g x`, then `D x > 0`, contradicting `∫_{Hp} D ≤ 0`!
    by_contra hgt
    push Not at hgt
    have hDx_pos : 0 < D x := by
      dsimp only [D]
      rw [hσx]
      have hexp : Real.exp (-‖y‖ ^ 2) < Real.exp (-‖x‖ ^ 2) :=
        Real.exp_lt_exp.mpr (by nlinarith [norm_nonneg x, norm_nonneg y])
      have hmax : max (g x) (g y) - g x = g y - g x := by rw [max_eq_right hgt.le]
      rw [hmax]
      exact mul_pos (by linarith) (by linarith)
    -- Find a small open ball `B(x, r) ⊆ Hp` where `D z ≥ D x / 2 > 0`!
    have hx_Hp : x ∈ Hp := hx_inner
    obtain ⟨r₁, hr₁, hball1⟩ := Metric.isOpen_iff.mp hHp_open x hx_Hp
    have hcD := hD_cont.continuousAt (x := x)
    rw [Metric.continuousAt_iff] at hcD
    obtain ⟨r₂, hr₂, hball2⟩ := hcD (D x / 2) (half_pos hDx_pos)
    let r : ℝ := min r₁ r₂
    have hr_pos : 0 < r := lt_min hr₁ hr₂
    have hsub : Metric.ball x r ⊆ Hp :=
      (Metric.ball_subset_ball (min_le_left _ _)).trans hball1
    have hD_int_Hp : IntegrableOn D Hp volume := by
      have h1 := hint_sub.integrableOn (s := Hp)
      have hmp := measurePreserving_reflHalf he c
      have h2 : IntegrableOn (fun z => Real.exp (-‖reflHalf e c z‖ ^ 2) * polarize e c g (reflHalf e c z) -
          Real.exp (-‖reflHalf e c z‖ ^ 2) * g (reflHalf e c z)) Hp volume := by
        have hcomp := (hmp.integrable_comp_emb (reflHalfMeasEquiv he c).measurableEmbedding).mpr hint_sub
        exact hcomp.integrableOn
      refine (h1.add h2).congr_fun (fun z hz => ?_) hHp_open.measurableSet
      simp only [Hp, mem_ofPred_eq] at hz
      have hσ_lt : ¬ c ≤ ⟪reflHalf e c z, e⟫_ℝ := by rw [inner_reflHalf he c z]; linarith
      dsimp only [Pi.add_apply, D]
      simp only [polarize, hz.le, hσ_lt, ↓reduceIte, reflHalf_involutive he c z]
      rcases le_total (g z) (g (reflHalf e c z)) with hle | hle
      · rw [max_eq_right hle, min_eq_right hle]; ring
      · rw [max_eq_left hle, min_eq_left hle]; ring
    have hpos_int : 0 < ∫ z in Hp, D z := by
      have hball_le : ∫ z in Metric.ball x r, D z ≤ ∫ z in Hp, D z :=
        setIntegral_mono_set hD_int_Hp (ae_restrict_of_forall_mem hHp_open.measurableSet hD_nn)
          hsub.eventuallyLE
      have hconst_le : ∫ _z in Metric.ball x r, (D x / 2) ≤ ∫ z in Metric.ball x r, D z := by
        refine setIntegral_mono_on (integrableOn_const (C := D x / 2) (hs := measure_ball_lt_top.ne))
          (hD_int_Hp.mono_set hsub) Metric.isOpen_ball.measurableSet fun z hz => ?_
        have hdz : |D z - D x| < D x / 2 := by
          simpa [Real.dist_eq] using hball2 (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_right _ _))
        linarith [(abs_lt.mp hdz).1]
      rw [setIntegral_const, smul_eq_mul] at hconst_le
      have hvol_pos : 0 < volume.real (Metric.ball x r) := by
        rw [Measure.real]
        exact ENNReal.toReal_pos (Metric.measure_ball_pos volume x hr_pos).ne' measure_ball_lt_top.ne
      linarith [mul_pos hvol_pos (half_pos hDx_pos)]
    linarith
  -- Upgrade `‖x‖ < ‖y‖ → g y ≤ g x` to `‖x‖ ≤ ‖y‖ → g y ≤ g x` by continuity of `g`!
  have hg_dec : ∀ x y : Vec3, ‖x‖ ≤ ‖y‖ → g y ≤ g x := by
    intro x y hle
    rcases hle.eq_or_lt with heq | hlt
    · by_cases hy0 : ‖y‖ = 0
      · have hx0 : x = 0 := norm_eq_zero.mp (heq.trans hy0)
        have hy0' : y = 0 := norm_eq_zero.mp hy0
        rw [hx0, hy0']
      · have hy_pos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy0)
        have hseq : ∀ n : ℕ, g ((1 + 1 / ((n : ℝ) + 1)) • y) ≤ g x := fun n => by
          refine hg_strict_dec x _ ?_
          rw [norm_smul, Real.norm_of_nonneg (by positivity), ← heq]
          have : 0 < 1 / ((n : ℝ) + 1) := by positivity
          nlinarith
        have htend : Tendsto (fun n : ℕ => g ((1 + 1 / ((n : ℝ) + 1)) • y)) atTop (𝓝 (g y)) := by
          have h1 : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1)) • y) atTop (𝓝 (((1 : ℝ) + 0) • y)) :=
            ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat).smul_const y
          rw [add_zero, one_smul] at h1
          exact (hg_cont.tendsto y).comp h1
        exact le_of_tendsto' htend hseq
    · exact hg_strict_dec x y hlt
  exact ⟨g, weakGrad (fun x => (g x : ℂ)), hg_cont, hg_cs, hg_nn, hg_dec,
    hg_H1.hasWeakGradOn_weakGradOn, hg_I1, hg_I2, hg_grad_le⟩

end PauliFierzUV.Foundations.Analysis
