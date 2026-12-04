import PauliFierzUV.Foundations.Analysis.Basic
import PauliFierzUV.Foundations.Analysis.Sobolev.WeakGrad
import PauliFierzUV.Foundations.Analysis.Cutoffs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# IMS Localization Formulas (Discrete, Continuous, Magnetic, and Vector-Valued)

We establish the Ismagilov–Morgan–Simon (IMS) localization identities in full generality:
1. **Pointwise algebraic IMS identity** (`ims_pointwise_finite`):
   for any finite family of real scalars `(χ_j)` and `(dχ_j)` satisfying `∑_j χ_j² = 1` and
   `∑_j χ_j dχ_j = 0`, and any vectors `u, g` in a complex Hilbert space `ℋ`:
   `∑_j ‖(χ_j : ℂ) • g + (dχ_j : ℂ) • u‖² = ‖g‖² + (∑_j dχ_j²) ‖u‖²`.
2. **Smooth-multiplier weak-gradient product rule** (`HasWeakGradOn.mul_real_of_bounded` and
   `HasWeakGradOn.mul_real_of_hasCompactSupport`):
   if `u ∈ H¹(Ω)` has weak gradient `g` and `χ : Vec d → ℝ` is `C^∞` with bounded `χ` and
   `fderiv ℝ χ` on `Ω`, then `χ u ∈ H¹(Ω)` with weak gradient `χ g + u ∇χ`.
3. **Discrete magnetic IMS formula on any open domain `Ω`** (`ims_discrete_magnetic`):
   for any finite `C^∞` partition of unity `∑_{j ∈ s} χ_j² = 1` with bounded `χ_j, ∇χ_j` on `Ω`,
   any `HasWeakGradOn Ω u g`, and any magnetic vector potential `A : Vec d → Vec d`:
   `∑_j ∫_Ω |(∇ + i A)(χ_j u)|² = ∫_Ω |(∇ + i A) u|² + ∫_Ω (∑_j |∇χ_j|²) |u|²`.
4. **Continuous magnetic IMS formula on `ℝ^d`** (`ims_continuous_magnetic`):
   for any real `j ∈ C_c^∞(ℝ^d)` with `∫ j² = 1`,
   `∫_y (∫_x |(∇ + i A)(j(· - y) u)|² dx) dy = ∫_x |(∇ + i A) u|² dx + (∫ |∇j|²) ∫_x |u|² dx`,
   together with existence of a localized translate `y₀` achieving the averaged Rayleigh bound.
5. **Commuting-multiplier quadratic-form localization** (`ims_commuting_form_sum`):
   for any degree-2 homogeneous pointwise form `q(x, v)` (`q(x, c • v) = c² q(x, v)`),
   `∑_j ∫_Ω q(x, χ_j(x) • ψ(x)) = ∫_Ω q(x, ψ(x))`.
-/

noncomputable section

open MeasureTheory Set Finset Filter
open scoped Topology ContDiff InnerProductSpace

namespace PauliFierzUV.Foundations.Analysis.IMS

/-! ### 1. Pointwise Algebraic IMS Identities in Any Complex Hilbert Space -/

/-- Pointwise algebraic IMS identity in any complex inner product space `ℋ`:
if `∑_{j ∈ s} χ_j² = 1` and `∑_{j ∈ s} χ_j dχ_j = 0`, then
`∑_{j ∈ s} ‖(χ_j : ℂ) • g + (dχ_j : ℂ) • u‖² = ‖g‖² + (∑_{j ∈ s} dχ_j²) * ‖u‖²`. -/
theorem ims_pointwise_finite {ι : Type*} {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (s : Finset ι) (χ dχ : ι → ℝ)
    (hsum : ∑ j ∈ s, χ j ^ 2 = 1)
    (horth : ∑ j ∈ s, χ j * dχ j = 0)
    (g u : ℋ) :
    ∑ j ∈ s, ‖(χ j : ℂ) • g + (dχ j : ℂ) • u‖ ^ 2 =
      ‖g‖ ^ 2 + (∑ j ∈ s, dχ j ^ 2) * ‖u‖ ^ 2 := by
  have hexpand : ∀ j : ι,
      ‖(χ j : ℂ) • g + (dχ j : ℂ) • u‖ ^ 2 =
        χ j ^ 2 * ‖g‖ ^ 2 + 2 * (χ j * dχ j) * (⟪g, u⟫_ℂ).re + dχ j ^ 2 * ‖u‖ ^ 2 := by
    intro j
    rw [norm_add_sq (𝕜 := ℂ), norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
      mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    have hre : RCLike.re ((χ j : ℂ) * ((dχ j : ℂ) * ⟪g, u⟫_ℂ)) = (χ j * dχ j) * (⟪g, u⟫_ℂ).re := by
      rw [← mul_assoc, ← Complex.ofReal_mul]
      exact Complex.re_ofReal_mul _ _
    rw [hre]
    ring
  simp_rw [hexpand]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← Finset.sum_mul, ← Finset.mul_sum, horth, hsum]
  ring

/-- Pointwise continuous IMS identity in any complex inner product space `ℋ`:
if `j, dj : Vec d → ℝ` are in `L²(ℝ^d)` with `∫ j² = 1` and `∫ j * dj = 0`, then
`∫_y ‖(j y : ℂ) • g + (dj y : ℂ) • u‖² dy = ‖g‖² + (∫_y dj(y)² dy) * ‖u‖²`. -/
theorem ims_pointwise_integral {d : ℕ} {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {j dj : Vec d → ℝ}
    (hj2 : Integrable (fun y => j y ^ 2) volume)
    (hdj2 : Integrable (fun y => dj y ^ 2) volume)
    (hjdj : Integrable (fun y => j y * dj y) volume)
    (hnorm : ∫ y : Vec d, j y ^ 2 = 1)
    (horth : ∫ y : Vec d, j y * dj y = 0)
    (g u : ℋ) :
    ∫ y : Vec d, ‖(j y : ℂ) • g + (dj y : ℂ) • u‖ ^ 2 =
      ‖g‖ ^ 2 + (∫ y : Vec d, dj y ^ 2) * ‖u‖ ^ 2 := by
  have hexpand : ∀ y : Vec d,
      ‖(j y : ℂ) • g + (dj y : ℂ) • u‖ ^ 2 =
        j y ^ 2 * ‖g‖ ^ 2 + 2 * (j y * dj y) * (⟪g, u⟫_ℂ).re + dj y ^ 2 * ‖u‖ ^ 2 := by
    intro y
    rw [norm_add_sq (𝕜 := ℂ), norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
      mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    have hre : RCLike.re ((j y : ℂ) * ((dj y : ℂ) * ⟪g, u⟫_ℂ)) = (j y * dj y) * (⟪g, u⟫_ℂ).re := by
      rw [← mul_assoc, ← Complex.ofReal_mul]
      exact Complex.re_ofReal_mul _ _
    rw [hre]
    ring
  simp_rw [hexpand]
  have hi1 : Integrable (fun y => j y ^ 2 * ‖g‖ ^ 2) volume := hj2.mul_const _
  have hi2 : Integrable (fun y => 2 * (j y * dj y) * (⟪g, u⟫_ℂ).re) volume :=
    (hjdj.const_mul 2).mul_const _
  have hi12 : Integrable (fun y => j y ^ 2 * ‖g‖ ^ 2 + 2 * (j y * dj y) * (⟪g, u⟫_ℂ).re) volume :=
    hi1.add hi2
  have hi3 : Integrable (fun y => dj y ^ 2 * ‖u‖ ^ 2) volume := hdj2.mul_const _
  rw [integral_add hi12 hi3, integral_add hi1 hi2,
    integral_mul_const, integral_mul_const, integral_const_mul, integral_mul_const,
    hnorm, horth]
  ring

/-- Derivative of a smooth partition of unity `∑_{j ∈ s} χ_j(x)² = 1` satisfies
`∑_{j ∈ s} χ_j(x) * ∂_v χ_j(x) = 0`. -/
lemma sum_mul_fderiv_eq_zero_of_sum_sq_eq_one {d : ℕ} {ι : Type*} {s : Finset ι}
    {Ω : Set (Vec d)} (hΩ : IsOpen Ω)
    {χ : ι → Vec d → ℝ} {x : Vec d} (hx : x ∈ Ω)
    (hχ : ∀ j ∈ s, DifferentiableAt ℝ (χ j) x)
    (hsum : ∀ y ∈ Ω, ∑ j ∈ s, χ j y ^ 2 = 1) (v : Vec d) :
    ∑ j ∈ s, χ j x * fderiv ℝ (χ j) x v = 0 := by
  have hsq : ∀ j ∈ s, HasFDerivAt (fun y => χ j y ^ 2) ((2 * χ j x) • fderiv ℝ (χ j) x) x := by
    intro j hj
    have hd := (hχ j hj).hasFDerivAt
    have hp := hd.pow 2
    convert hp using 1
    ext w
    simp [mul_assoc]
  have hsum_fd : HasFDerivAt (fun y => ∑ j ∈ s, χ j y ^ 2)
      (∑ j ∈ s, (2 * χ j x) • fderiv ℝ (χ j) x) x :=
    HasFDerivAt.fun_sum hsq
  have hev : (fun y => ∑ j ∈ s, χ j y ^ 2) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact hsum y hy
  have h0 : HasFDerivAt (fun y => ∑ j ∈ s, χ j y ^ 2) 0 x :=
    (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).congr_of_eventuallyEq hev
  have heq := hsum_fd.unique h0
  have happ := congrArg (fun L : Vec d →L[ℝ] ℝ => L v) heq
  simp only [_root_.sum_apply, smul_apply, zero_apply, smul_eq_mul] at happ
  have hfactor : ∑ j ∈ s, 2 * χ j x * fderiv ℝ (χ j) x v =
      2 * ∑ j ∈ s, χ j x * fderiv ℝ (χ j) x v := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- For any compactly supported `C¹` real function `j` on `Vec d`, `∫ j(y) ∂_i j(y) dy = 0`. -/
lemma integral_mul_fderiv_self_eq_zero {d : ℕ} {j : Vec d → ℝ}
    (hj : ContDiff ℝ 1 j) (hc : HasCompactSupport j) (v : Vec d) :
    ∫ y : Vec d, j y * fderiv ℝ j y v = 0 := by
  have hd_cont : Continuous (fun y => fderiv ℝ j y v) :=
    (hj.continuous_fderiv (by simp)).clm_apply continuous_const
  have hj_int : Integrable (fun y => j y * fderiv ℝ j y v) volume :=
    (hj.continuous.mul hd_cont).integrable_of_hasCompactSupport (hc.mul_right)
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := j) (g := j) (v := v)
    (by simpa [mul_comm] using hj_int)
    hj_int
    ((hj.continuous.mul hj.continuous).integrable_of_hasCompactSupport (hc.mul_right))
    (fun y _ => hj.differentiable (by simp) y)
    (fun y _ => hj.differentiable (by simp) y)
  have hcomm : (∫ y : Vec d, fderiv ℝ j y v * j y) = ∫ y : Vec d, j y * fderiv ℝ j y v :=
    integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
  linarith

/-! ### 2. Weak-Gradient Product Rule for Bounded `C^∞` Real Multipliers -/

/-- Complexified gradient vector `x ↦ (∂_i χ(x) : ℂ)_i` of a real function `χ : Vec d → ℝ`. -/
def gradC {d : ℕ} (χ : Vec d → ℝ) (x : Vec d) : VecC d :=
  (WithLp.equiv 2 (Fin d → ℂ)).symm fun i => (fderiv ℝ χ x (stdBasis i) : ℂ)

@[simp]
lemma gradC_apply {d : ℕ} (χ : Vec d → ℝ) (x : Vec d) (i : Fin d) :
    gradC χ x i = (fderiv ℝ χ x (stdBasis i) : ℂ) := rfl

lemma continuous_gradC {d : ℕ} {χ : Vec d → ℝ} (hχ : ContDiff ℝ 1 χ) :
    Continuous (gradC χ) := by
  have heq : gradC χ = (WithLp.equiv 2 (Fin d → ℂ)).symm ∘
      fun x i => (fderiv ℝ χ x (stdBasis i) : ℂ) := rfl
  rw [heq]
  refine (PiLp.homeomorph 2 (fun _ : Fin d => ℂ)).symm.continuous.comp ?_
  refine continuous_pi fun i => ?_
  exact Complex.continuous_ofReal.comp
    ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const)

lemma norm_gradC_le {d : ℕ} (χ : Vec d → ℝ) (x : Vec d) :
    ‖gradC χ x‖ ≤ Real.sqrt d * ‖fderiv ℝ χ x‖ := by
  have hsq : ‖gradC χ x‖ ^ 2 ≤ d * ‖fderiv ℝ χ x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin d, ‖gradC χ x i‖ ^ 2
        = ∑ i : Fin d, ‖fderiv ℝ χ x (stdBasis i)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => by simp [gradC_apply]
      _ ≤ ∑ _i : Fin d, ‖fderiv ℝ χ x‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 : ‖fderiv ℝ χ x (stdBasis i)‖ ≤ ‖fderiv ℝ χ x‖ * ‖stdBasis i‖ :=
            (fderiv ℝ χ x).le_opNorm (stdBasis i)
          rw [norm_stdBasis, mul_one] at h1
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = d * ‖fderiv ℝ χ x‖ ^ 2 := by simp [Finset.sum_const]
  have hrhs : (Real.sqrt d * ‖fderiv ℝ χ x‖) ^ 2 = d * ‖fderiv ℝ χ x‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  have hrhs_nn : 0 ≤ Real.sqrt d * ‖fderiv ℝ χ x‖ := by positivity
  nlinarith [norm_nonneg (gradC χ x), hrhs_nn]

/-- Weak-gradient product rule: multiplying `u ∈ H¹(Ω)` (measurable `Ω`) by a smooth real
function `χ` with bounded `χ` and `fderiv ℝ χ` on `Ω` yields `χ u ∈ H¹(Ω)` with weak
gradient `χ g + u ∇χ`. -/
theorem HasWeakGradOn.mul_real_of_bounded {d : ℕ} {Ω : Set (Vec d)} (hΩ : MeasurableSet Ω)
    {u : Vec d → ℂ} {g : Vec d → VecC d} (h : HasWeakGradOn Ω u g)
    {χ : Vec d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {M₀ M₁ : ℝ} (hM₀ : ∀ x ∈ Ω, |χ x| ≤ M₀) (hM₁ : ∀ x ∈ Ω, ‖fderiv ℝ χ x‖ ≤ M₁) :
    HasWeakGradOn Ω (fun x => (χ x : ℂ) * u x)
      (fun x => (χ x : ℂ) • g x + u x • gradC χ x) := by
  have hmem_u : MemLp (fun x => (χ x : ℂ) * u x) 2 (volume.restrict Ω) := by
    refine (h.1.norm.const_mul (max M₀ 0)).mono'
      ((Complex.continuous_ofReal.comp hχ.continuous).aestronglyMeasurable.mul h.1.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hΩ] with x hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((hM₀ x hx).trans (le_max_left _ _)) (norm_nonneg _)
  have hmem_g1 : MemLp (fun x => (χ x : ℂ) • g x) 2 (volume.restrict Ω) := by
    refine (h.2.1.norm.const_mul (max M₀ 0)).mono'
      ((Complex.continuous_ofReal.comp hχ.continuous).aestronglyMeasurable.smul h.2.1.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hΩ] with x hx
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((hM₀ x hx).trans (le_max_left _ _)) (norm_nonneg _)
  have hmem_g2 : MemLp (fun x => u x • gradC χ x) 2 (volume.restrict Ω) := by
    refine (h.1.norm.const_mul (Real.sqrt d * max M₁ 0)).mono'
      (h.1.aestronglyMeasurable.smul (continuous_gradC (hχ.of_le (by simp))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hΩ] with x hx
    rw [norm_smul, mul_comm (‖u x‖)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact (norm_gradC_le χ x).trans
      (mul_le_mul_of_nonneg_left ((hM₁ x hx).trans (le_max_left _ _)) (Real.sqrt_nonneg _))
  refine ⟨hmem_u, hmem_g1.add hmem_g2, fun φ hφ hc hsupp i => ?_⟩
  let ψ : Vec d → ℝ := fun x => χ x * φ x
  have hψ : ContDiff ℝ ∞ ψ := hχ.mul hφ
  have hψ_cs : HasCompactSupport ψ := hc.mul_left
  have hψ_supp : tsupport ψ ⊆ Ω := (tsupport_mul_subset_right (f := χ) (g := φ)).trans hsupp
  have hψ_eq := h.2.2 ψ hψ hψ_cs hψ_supp i
  have hderiv_ψ : ∀ x, fderiv ℝ ψ x (stdBasis i) =
      fderiv ℝ χ x (stdBasis i) * φ x + χ x * fderiv ℝ φ x (stdBasis i) := by
    intro x
    have hψ_mul : ψ = χ * φ := rfl
    rw [hψ_mul]
    have hf := ((hχ.differentiable (by simp)).differentiableAt (x := x)).hasFDerivAt.mul
      ((hφ.differentiable (by simp)).differentiableAt (x := x)).hasFDerivAt
    have happ := congrArg (fun L : Vec d →L[ℝ] ℝ => L (stdBasis i)) hf.fderiv
    simp only [add_apply, smul_apply, smul_eq_mul] at happ
    linarith
  have hdφ_cont : Continuous (fun x => fderiv ℝ φ x (stdBasis i)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφ_cs : HasCompactSupport (fun x => fderiv ℝ φ x (stdBasis i)) :=
    (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℝ => L (stdBasis i)) (by simp)
  have hdχφ_cont : Continuous (fun x => fderiv ℝ χ x (stdBasis i) * φ x) :=
    ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const).mul hφ.continuous
  have hdχφ_cs : HasCompactSupport (fun x => fderiv ℝ χ x (stdBasis i) * φ x) := hc.mul_left
  have hχdφ_cont : Continuous (fun x => χ x * fderiv ℝ φ x (stdBasis i)) :=
    hχ.continuous.mul hdφ_cont
  have hχdφ_cs : HasCompactSupport (fun x => χ x * fderiv ℝ φ x (stdBasis i)) := hdφ_cs.mul_left
  have hint1 : Integrable (fun x => ((fderiv ℝ χ x (stdBasis i) * φ x : ℝ) : ℂ) * u x) (volume.restrict Ω) :=
    integrable_contDiff_mul_memLp h.1 hdχφ_cont hdχφ_cs
  have hint2 : Integrable (fun x => ((χ x * fderiv ℝ φ x (stdBasis i) : ℝ) : ℂ) * u x) (volume.restrict Ω) :=
    integrable_contDiff_mul_memLp h.1 hχdφ_cont hχdφ_cs
  have hintR1 : Integrable (fun x => (φ x : ℂ) * ((χ x : ℂ) * g x i)) (volume.restrict Ω) := by
    have hψ_mem : Integrable (fun x => (ψ x : ℂ) * g x i) (volume.restrict Ω) :=
      integrable_contDiff_mul_memLp (hasWeakGradOn_coord_memLp h.2.1 i) hψ.continuous hψ_cs
    refine hψ_mem.congr (Eventually.of_forall fun x => ?_)
    simp only [ψ, Complex.ofReal_mul]; ring
  have hintR2 : Integrable (fun x => (φ x : ℂ) * (u x * (fderiv ℝ χ x (stdBasis i) : ℂ)))
      (volume.restrict Ω) := by
    refine hint1.congr (Eventually.of_forall fun x => ?_)
    simp only [Complex.ofReal_mul]; ring
  have hL_split : ∫ x in Ω, (fderiv ℝ ψ x (stdBasis i) : ℂ) * u x =
      (∫ x in Ω, ((fderiv ℝ χ x (stdBasis i) * φ x : ℝ) : ℂ) * u x) +
      (∫ x in Ω, ((χ x * fderiv ℝ φ x (stdBasis i) : ℝ) : ℂ) * u x) := by
    rw [← integral_add hint1 hint2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hderiv_ψ x]
    push_cast
    ring
  have hL_term : ∫ x in Ω, (fderiv ℝ φ x (stdBasis i) : ℂ) * ((χ x : ℂ) * u x) =
      ∫ x in Ω, ((χ x * fderiv ℝ φ x (stdBasis i) : ℝ) : ℂ) * u x := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    push_cast; ring
  have hR_split : ∫ x in Ω, (φ x : ℂ) * ((χ x : ℂ) • g x + u x • gradC χ x) i =
      (∫ x in Ω, (ψ x : ℂ) * g x i) +
      (∫ x in Ω, ((fderiv ℝ χ x (stdBasis i) * φ x : ℝ) : ℂ) * u x) := by
    have hadd := integral_add hintR1 hintR2
    have h1 : ∫ x in Ω, (φ x : ℂ) * ((χ x : ℂ) * g x i) = ∫ x in Ω, (ψ x : ℂ) * g x i := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [ψ, Complex.ofReal_mul]; ring
    have h2 : ∫ x in Ω, (φ x : ℂ) * (u x * (fderiv ℝ χ x (stdBasis i) : ℂ)) =
        ∫ x in Ω, ((fderiv ℝ χ x (stdBasis i) * φ x : ℝ) : ℂ) * u x := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Complex.ofReal_mul]; ring
    rw [← h1, ← h2, ← hadd]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [PiLp.add_apply, PiLp.smul_apply, gradC_apply, smul_eq_mul]
    ring
  rw [hL_split] at hψ_eq
  rw [hL_term, hR_split]
  linear_combination hψ_eq

/-- Weak-gradient product rule for any compactly supported smooth real multiplier `χ ∈ C_c^∞(ℝ^d)`. -/
theorem HasWeakGradOn.mul_real_of_hasCompactSupport {d : ℕ} {Ω : Set (Vec d)} (hΩ : MeasurableSet Ω)
    {u : Vec d → ℂ} {g : Vec d → VecC d} (h : HasWeakGradOn Ω u g)
    {χ : Vec d → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    HasWeakGradOn Ω (fun x => (χ x : ℂ) * u x)
      (fun x => (χ x : ℂ) • g x + u x • gradC χ x) := by
  obtain ⟨M₀, hM₀⟩ := hχ.continuous.bounded_above_of_compact_support hc
  have hfd_cont : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv (by simp)
  have hfd_cs : HasCompactSupport (fderiv ℝ χ) := hc.fderiv (𝕜 := ℝ)
  obtain ⟨M₁, hM₁⟩ := hfd_cont.bounded_above_of_compact_support hfd_cs
  exact HasWeakGradOn.mul_real_of_bounded hΩ h hχ
    (fun x _ => by simpa [Real.norm_eq_abs] using hM₀ x)
    (fun x _ => hM₁ x)

/-! ### 3. Discrete Magnetic IMS Localization Formula on Any Open Domain `Ω` -/

/-- Pointwise magnetic covariant derivative squared `∑_i |g_i + i A_i u|²`. -/
def magGradSq {d : ℕ} (A : Vec d → Vec d) (u : Vec d → ℂ) (g : Vec d → VecC d) (x : Vec d) : ℝ :=
  ∑ i : Fin d, ‖g x i + Complex.I * (A x i : ℂ) * u x‖ ^ 2

/-- **Discrete Magnetic IMS Localization Formula**:
For any open domain `Ω ⊆ ℝ^d`, any finite `C^∞` partition of unity `∑_{j ∈ s} χ_j² = 1` on `Ω`
with uniformly bounded `χ_j` and `∇χ_j` on `Ω`, any `u ∈ H¹(Ω)` with weak gradient `g`, and any
magnetic potential `A : Vec d → Vec d` such that `magGradSq A u g` is integrable on `Ω`:
`∑_{j ∈ s} ∫_Ω |(∇ + i A)(χ_j u)|² = ∫_Ω |(∇ + i A) u|² + ∫_Ω (∑_{j ∈ s} |∇χ_j|²) |u|²`. -/
theorem ims_discrete_magnetic {d : ℕ} {ι : Type*} {Ω : Set (Vec d)} (hΩ : IsOpen Ω)
    (s : Finset ι) (χ : ι → Vec d → ℝ)
    (hχ : ∀ j ∈ s, ContDiff ℝ ∞ (χ j))
    (hχ_bd : ∀ j ∈ s, ∃ M₀ M₁ : ℝ, (∀ x ∈ Ω, |χ j x| ≤ M₀) ∧ (∀ x ∈ Ω, ‖fderiv ℝ (χ j) x‖ ≤ M₁))
    (hsum : ∀ x ∈ Ω, ∑ j ∈ s, χ j x ^ 2 = 1)
    {u : Vec d → ℂ} {g : Vec d → VecC d} (hu : HasWeakGradOn Ω u g)
    (A : Vec d → Vec d)
    (hA_meas : AEStronglyMeasurable A (volume.restrict Ω))
    (hmag_int : Integrable (magGradSq A u g) (volume.restrict Ω)) :
    ∑ j ∈ s, ∫ x in Ω,
        magGradSq A (fun x => (χ j x : ℂ) * u x)
          (fun x => (χ j x : ℂ) • g x + u x • gradC (χ j) x) x =
      (∫ x in Ω, magGradSq A u g x) +
      ∫ x in Ω, (∑ j ∈ s, ∑ i : Fin d, (fderiv ℝ (χ j) x (stdBasis i)) ^ 2) * ‖u x‖ ^ 2 := by
  -- Pointwise identity on `Ω`
  have hpt : ∀ x ∈ Ω,
      ∑ j ∈ s, magGradSq A (fun y => (χ j y : ℂ) * u y)
          (fun y => (χ j y : ℂ) • g y + u y • gradC (χ j) y) x =
        magGradSq A u g x +
        (∑ j ∈ s, ∑ i : Fin d, (fderiv ℝ (χ j) x (stdBasis i)) ^ 2) * ‖u x‖ ^ 2 := by
    intro x hx
    simp only [magGradSq]
    rw [Finset.sum_comm]
    have hcoord : ∀ i : Fin d,
        ∑ j ∈ s, ‖((χ j x : ℂ) • g x + u x • gradC (χ j) x) i +
            Complex.I * (A x i : ℂ) * ((χ j x : ℂ) * u x)‖ ^ 2 =
          ‖g x i + Complex.I * (A x i : ℂ) * u x‖ ^ 2 +
          (∑ j ∈ s, (fderiv ℝ (χ j) x (stdBasis i)) ^ 2) * ‖u x‖ ^ 2 := by
      intro i
      have horth := sum_mul_fderiv_eq_zero_of_sum_sq_eq_one hΩ hx
        (fun j hj => ((hχ j hj).differentiable (by simp)).differentiableAt) hsum (stdBasis i)
      have hre : ∀ j ∈ s,
          ((χ j x : ℂ) • g x + u x • gradC (χ j) x) i +
              Complex.I * (A x i : ℂ) * ((χ j x : ℂ) * u x) =
            (χ j x : ℂ) • (g x i + Complex.I * (A x i : ℂ) * u x) +
            (fderiv ℝ (χ j) x (stdBasis i) : ℂ) • u x := by
        intro j _
        simp only [PiLp.add_apply, PiLp.smul_apply, gradC_apply, smul_eq_mul]
        ring
      have hsum_eq : ∑ j ∈ s, ‖((χ j x : ℂ) • g x + u x • gradC (χ j) x) i +
            Complex.I * (A x i : ℂ) * ((χ j x : ℂ) * u x)‖ ^ 2 =
          ∑ j ∈ s, ‖(χ j x : ℂ) • (g x i + Complex.I * (A x i : ℂ) * u x) +
            (fderiv ℝ (χ j) x (stdBasis i) : ℂ) • u x‖ ^ 2 :=
        Finset.sum_congr rfl fun j hj => by rw [hre j hj]
      rw [hsum_eq]
      exact ims_pointwise_finite (ℋ := ℂ) s (fun j => χ j x)
        (fun j => fderiv ℝ (χ j) x (stdBasis i)) (hsum x hx) horth
        (g x i + Complex.I * (A x i : ℂ) * u x) (u x)
    simp_rw [hcoord]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_comm (s := Finset.univ)]
  -- Integrability of each term in `s`
  have hu2_int : Integrable (fun x => ‖u x‖ ^ 2) (volume.restrict Ω) := hu.1.norm.integrable_sq
  have hgrad_bd : ∀ j ∈ s, Integrable
      (fun x => (∑ i : Fin d, (fderiv ℝ (χ j) x (stdBasis i)) ^ 2) * ‖u x‖ ^ 2)
      (volume.restrict Ω) := by
    intro j hj
    obtain ⟨M₀, M₁, _, hM₁⟩ := hχ_bd j hj
    have hcont : Continuous (fun x => ∑ i : Fin d, (fderiv ℝ (χ j) x (stdBasis i)) ^ 2) :=
      continuous_finsetSum _ fun i _ =>
        (((hχ j hj).continuous_fderiv (by simp)).clm_apply continuous_const).pow 2
    refine (hu2_int.const_mul (d * (max M₁ 0) ^ 2)).mono'
      (hcont.aestronglyMeasurable.mul hu2_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    calc ∑ i : Fin d, (fderiv ℝ (χ j) x (stdBasis i)) ^ 2
        ≤ ∑ _i : Fin d, (max M₁ 0) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 : |fderiv ℝ (χ j) x (stdBasis i)| ≤ max M₁ 0 := by
            have hop := (fderiv ℝ (χ j) x).le_opNorm (stdBasis i)
            rw [norm_stdBasis, mul_one, Real.norm_eq_abs] at hop
            exact hop.trans ((hM₁ x hx).trans (le_max_left _ _))
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = d * (max M₁ 0) ^ 2 := by simp [Finset.sum_const]
  have htot_err_int : Integrable
      (fun x => (∑ j ∈ s, ∑ i : Fin d, (fderiv ℝ (χ j) x (stdBasis i)) ^ 2) * ‖u x‖ ^ 2)
      (volume.restrict Ω) := by
    have heq : (fun x => (∑ j ∈ s, ∑ i : Fin d, (fderiv ℝ (χ j) x (stdBasis i)) ^ 2) * ‖u x‖ ^ 2) =
        fun x => ∑ j ∈ s, (∑ i : Fin d, (fderiv ℝ (χ j) x (stdBasis i)) ^ 2) * ‖u x‖ ^ 2 := by
      ext x; rw [Finset.sum_mul]
    rw [heq]
    exact integrable_finsetSum s hgrad_bd
  have hterm_int : ∀ j ∈ s, Integrable
      (fun x => magGradSq A (fun y => (χ j y : ℂ) * u y)
        (fun y => (χ j y : ℂ) • g y + u y • gradC (χ j) y) x) (volume.restrict Ω) := by
    intro j hj
    obtain ⟨M₀, M₁, hM₀, _⟩ := hχ_bd j hj
    have hmaj : Integrable (fun x => 2 * (max M₀ 0) ^ 2 * magGradSq A u g x +
        2 * ((∑ i : Fin d, (fderiv ℝ (χ j) x (stdBasis i)) ^ 2) * ‖u x‖ ^ 2))
        (volume.restrict Ω) :=
      (hmag_int.const_mul _).add ((hgrad_bd j hj).const_mul 2)
    have hmeas : AEStronglyMeasurable
        (fun x => magGradSq A (fun y => (χ j y : ℂ) * u y)
          (fun y => (χ j y : ℂ) • g y + u y • gradC (χ j) y) x) (volume.restrict Ω) := by
      have hfn : (fun x => magGradSq A (fun y => (χ j y : ℂ) * u y)
            (fun y => (χ j y : ℂ) • g y + u y • gradC (χ j) y) x) =
          ∑ i : Fin d, fun x =>
            ‖((χ j x : ℂ) • g x + u x • gradC (χ j) x) i +
              Complex.I * (A x i : ℂ) * ((χ j x : ℂ) * u x)‖ ^ 2 := by
        ext x; simp [magGradSq]
      rw [hfn]
      refine Finset.aestronglyMeasurable_sum _ fun i _ => ?_
      have hgi : AEStronglyMeasurable (fun x => g x i) (volume.restrict Ω) :=
        (EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable hu.2.1.aestronglyMeasurable
      have hAi : AEStronglyMeasurable (fun x => (A x i : ℂ)) (volume.restrict Ω) :=
        (Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).comp_aestronglyMeasurable hA_meas
      have hχc : AEStronglyMeasurable (fun x => (χ j x : ℂ)) (volume.restrict Ω) :=
        (Complex.continuous_ofReal.comp (hχ j hj).continuous).aestronglyMeasurable
      have hdχc : AEStronglyMeasurable (fun x => (fderiv ℝ (χ j) x (stdBasis i) : ℂ)) (volume.restrict Ω) :=
        (Complex.continuous_ofReal.comp
          (((hχ j hj).continuous_fderiv (by simp)).clm_apply continuous_const)).aestronglyMeasurable
      have hinner : AEStronglyMeasurable
          (fun x => ((χ j x : ℂ) • g x + u x • gradC (χ j) x) i +
            Complex.I * (A x i : ℂ) * ((χ j x : ℂ) * u x)) (volume.restrict Ω) := by
        have heq : (fun x => ((χ j x : ℂ) • g x + u x • gradC (χ j) x) i +
              Complex.I * (A x i : ℂ) * ((χ j x : ℂ) * u x)) =
            fun x => (χ j x : ℂ) * g x i + u x * (fderiv ℝ (χ j) x (stdBasis i) : ℂ) +
              Complex.I * (A x i : ℂ) * ((χ j x : ℂ) * u x) := by
          ext x; simp [PiLp.add_apply, PiLp.smul_apply, gradC_apply]
        rw [heq]
        exact ((hχc.mul hgi).add (hu.1.aestronglyMeasurable.mul hdχc)).add
          ((aestronglyMeasurable_const.mul hAi).mul (hχc.mul hu.1.aestronglyMeasurable))
      exact hinner.norm.pow 2
    refine hmaj.mono' hmeas ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hpt_le : ∀ i : Fin d,
        ‖((χ j x : ℂ) • g x + u x • gradC (χ j) x) i +
          Complex.I * (A x i : ℂ) * ((χ j x : ℂ) * u x)‖ ^ 2 ≤
        2 * (max M₀ 0) ^ 2 * ‖g x i + Complex.I * (A x i : ℂ) * u x‖ ^ 2 +
          2 * (fderiv ℝ (χ j) x (stdBasis i)) ^ 2 * ‖u x‖ ^ 2 := by
      intro i
      have hre : ((χ j x : ℂ) • g x + u x • gradC (χ j) x) i +
            Complex.I * (A x i : ℂ) * ((χ j x : ℂ) * u x) =
          (χ j x : ℂ) * (g x i + Complex.I * (A x i : ℂ) * u x) +
          (fderiv ℝ (χ j) x (stdBasis i) : ℂ) * u x := by
        simp only [PiLp.add_apply, PiLp.smul_apply, gradC_apply, smul_eq_mul]; ring
      rw [hre]
      have htri : ‖(χ j x : ℂ) * (g x i + Complex.I * (A x i : ℂ) * u x) +
            (fderiv ℝ (χ j) x (stdBasis i) : ℂ) * u x‖ ≤
          |χ j x| * ‖g x i + Complex.I * (A x i : ℂ) * u x‖ +
            |fderiv ℝ (χ j) x (stdBasis i)| * ‖u x‖ := by
        refine (norm_add_le _ _).trans ?_
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, le_rfl]
      have hsq2 : (|χ j x| * ‖g x i + Complex.I * (A x i : ℂ) * u x‖ +
            |fderiv ℝ (χ j) x (stdBasis i)| * ‖u x‖) ^ 2 ≤
          2 * (|χ j x| * ‖g x i + Complex.I * (A x i : ℂ) * u x‖) ^ 2 +
            2 * (|fderiv ℝ (χ j) x (stdBasis i)| * ‖u x‖) ^ 2 := by
        nlinarith [sq_nonneg (|χ j x| * ‖g x i + Complex.I * (A x i : ℂ) * u x‖ -
          |fderiv ℝ (χ j) x (stdBasis i)| * ‖u x‖)]
      have hχ_sq : χ j x ^ 2 ≤ (max M₀ 0) ^ 2 := by
        rw [← sq_abs (χ j x)]
        exact pow_le_pow_left₀ (abs_nonneg _) ((hM₀ x hx).trans (le_max_left _ _)) 2
      calc ‖(χ j x : ℂ) * (g x i + Complex.I * (A x i : ℂ) * u x) +
              (fderiv ℝ (χ j) x (stdBasis i) : ℂ) * u x‖ ^ 2
          ≤ (|χ j x| * ‖g x i + Complex.I * (A x i : ℂ) * u x‖ +
              |fderiv ℝ (χ j) x (stdBasis i)| * ‖u x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ 2 * (|χ j x| * ‖g x i + Complex.I * (A x i : ℂ) * u x‖) ^ 2 +
              2 * (|fderiv ℝ (χ j) x (stdBasis i)| * ‖u x‖) ^ 2 := hsq2
        _ = 2 * χ j x ^ 2 * ‖g x i + Complex.I * (A x i : ℂ) * u x‖ ^ 2 +
              2 * (fderiv ℝ (χ j) x (stdBasis i)) ^ 2 * ‖u x‖ ^ 2 := by
            simp only [mul_pow, sq_abs]; ring
        _ ≤ 2 * (max M₀ 0) ^ 2 * ‖g x i + Complex.I * (A x i : ℂ) * u x‖ ^ 2 +
              2 * (fderiv ℝ (χ j) x (stdBasis i)) ^ 2 * ‖u x‖ ^ 2 := by
            gcongr
    calc magGradSq A (fun y => (χ j y : ℂ) * u y)
            (fun y => (χ j y : ℂ) • g y + u y • gradC (χ j) y) x
        ≤ ∑ i : Fin d, (2 * (max M₀ 0) ^ 2 * ‖g x i + Complex.I * (A x i : ℂ) * u x‖ ^ 2 +
            2 * (fderiv ℝ (χ j) x (stdBasis i)) ^ 2 * ‖u x‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => hpt_le i
      _ = 2 * (max M₀ 0) ^ 2 * magGradSq A u g x +
            2 * ((∑ i : Fin d, (fderiv ℝ (χ j) x (stdBasis i)) ^ 2) * ‖u x‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
  rw [← integral_finsetSum s hterm_int, ← integral_add hmag_int htot_err_int]
  exact setIntegral_congr_fun hΩ.measurableSet hpt

/-! ### 4. Continuous Magnetic IMS Localization on `ℝ^d` -/

/-- The involutive shear `(y, x) ↦ (x - y, x)` on `Vec d × Vec d`. -/
private def imsShear (d : ℕ) : Vec d × Vec d ≃ᵐ Vec d × Vec d where
  toFun := fun p => (p.2 - p.1, p.2)
  invFun := fun p => (p.2 - p.1, p.2)
  left_inv := fun ⟨y, x⟩ => by ext <;> simp
  right_inv := fun ⟨z, x⟩ => by ext <;> simp
  measurable_toFun := (measurable_snd.sub measurable_fst).prodMk measurable_snd
  measurable_invFun := (measurable_snd.sub measurable_fst).prodMk measurable_snd

private lemma imsShear_apply (d : ℕ) (p : Vec d × Vec d) :
    imsShear d p = (p.2 - p.1, p.2) := rfl

private lemma measurePreserving_imsShear (d : ℕ) :
    MeasurePreserving (imsShear d) (volume.prod volume) (volume.prod volume) := by
  refine ⟨(imsShear d).measurable, ?_⟩
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply (imsShear d).measurable hs,
    ← lintegral_indicator_one hs, ← lintegral_indicator_one ((imsShear d).measurable hs),
    lintegral_prod_symm _ (measurable_one.indicator ((imsShear d).measurable hs)).aemeasurable,
    lintegral_prod_symm _ (measurable_one.indicator hs).aemeasurable]
  refine lintegral_congr fun x => ?_
  have hcomp : (fun y => ((imsShear d) ⁻¹' s).indicator (1 : Vec d × Vec d → ENNReal) (y, x)) =
      fun y => s.indicator (1 : Vec d × Vec d → ENNReal) (x - y, x) := by
    ext y
    by_cases h : (x - y, x) ∈ s
    · rw [Set.indicator_of_mem (show (y, x) ∈ (imsShear d) ⁻¹' s from h), Set.indicator_of_mem h]; rfl
    · rw [Set.indicator_of_notMem (show (y, x) ∉ (imsShear d) ⁻¹' s from h), Set.indicator_of_notMem h]
  rw [hcomp]
  exact lintegral_sub_left_eq_self (fun z => s.indicator (1 : Vec d × Vec d → ENNReal) (z, x)) x

private lemma hasCompactSupport_sq {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (fun x => f x ^ 2) := by
  have heq : (fun x => f x ^ 2) = fun x => f x * f x := funext fun x => sq (f x)
  rw [heq]
  exact hf.mul_right

private lemma fderiv_shift_sub {d : ℕ} {j : Vec d → ℝ} (hj : ContDiff ℝ ∞ j) (y x : Vec d) :
    fderiv ℝ (fun z => j (z - y)) x = fderiv ℝ j (x - y) := by
  have h1 : HasFDerivAt (fun z : Vec d => z - y) (ContinuousLinearMap.id ℝ (Vec d)) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).sub_const y
  have h2 := ((hj.differentiable (by simp)).differentiableAt (x := x - y)).hasFDerivAt.comp x h1
  have hcomp : (fun z => j (z - y)) = j ∘ fun z => z - y := rfl
  rw [hcomp, h2.fderiv]
  simp

private lemma ims_continuous_integrand_eq {d : ℕ}
    {j : Vec d → ℝ} (hj : ContDiff ℝ ∞ j)
    (A : Vec d → Vec d) (u : Vec d → ℂ) (g : Vec d → VecC d) (y x : Vec d) :
    magGradSq A (fun z => (j (z - y) : ℂ) * u z)
        (fun z => (j (z - y) : ℂ) • g z + u z • gradC (fun w => j (w - y)) z) x =
      ∑ i : Fin d,
        ‖(j (x - y) : ℂ) • (g x i + Complex.I * (A x i : ℂ) * u x) +
          (fderiv ℝ j (x - y) (stdBasis i) : ℂ) • u x‖ ^ 2 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  simp only [PiLp.add_apply, PiLp.smul_apply, gradC_apply, fderiv_shift_sub hj y x, smul_eq_mul]
  ring

private lemma ims_continuous_pointwise_bound {d : ℕ}
    (j : Vec d → ℝ) (A : Vec d → Vec d) (u : Vec d → ℂ) (g : Vec d → VecC d) (y x : Vec d) :
    ∑ i : Fin d,
        ‖(j (x - y) : ℂ) • (g x i + Complex.I * (A x i : ℂ) * u x) +
          (fderiv ℝ j (x - y) (stdBasis i) : ℂ) • u x‖ ^ 2 ≤
      2 * (j (x - y) ^ 2 * magGradSq A u g x) +
      2 * ((∑ i : Fin d, (fderiv ℝ j (x - y) (stdBasis i)) ^ 2) * ‖u x‖ ^ 2) := by
  have hpt_le : ∀ i : Fin d,
      ‖(j (x - y) : ℂ) • (g x i + Complex.I * (A x i : ℂ) * u x) +
          (fderiv ℝ j (x - y) (stdBasis i) : ℂ) • u x‖ ^ 2 ≤
        2 * (j (x - y) ^ 2 * ‖g x i + Complex.I * (A x i : ℂ) * u x‖ ^ 2) +
        2 * ((fderiv ℝ j (x - y) (stdBasis i)) ^ 2 * ‖u x‖ ^ 2) := by
    intro i
    have htri : ‖(j (x - y) : ℂ) • (g x i + Complex.I * (A x i : ℂ) * u x) +
          (fderiv ℝ j (x - y) (stdBasis i) : ℂ) • u x‖ ≤
        |j (x - y)| * ‖g x i + Complex.I * (A x i : ℂ) * u x‖ +
        |fderiv ℝ j (x - y) (stdBasis i)| * ‖u x‖ := by
      refine (norm_add_le _ _).trans ?_
      simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, le_rfl]
    have hsq2 : (|j (x - y)| * ‖g x i + Complex.I * (A x i : ℂ) * u x‖ +
          |fderiv ℝ j (x - y) (stdBasis i)| * ‖u x‖) ^ 2 ≤
        2 * (|j (x - y)| * ‖g x i + Complex.I * (A x i : ℂ) * u x‖) ^ 2 +
        2 * (|fderiv ℝ j (x - y) (stdBasis i)| * ‖u x‖) ^ 2 := by
      nlinarith [sq_nonneg (|j (x - y)| * ‖g x i + Complex.I * (A x i : ℂ) * u x‖ -
        |fderiv ℝ j (x - y) (stdBasis i)| * ‖u x‖)]
    calc ‖(j (x - y) : ℂ) • (g x i + Complex.I * (A x i : ℂ) * u x) +
            (fderiv ℝ j (x - y) (stdBasis i) : ℂ) • u x‖ ^ 2
        ≤ (|j (x - y)| * ‖g x i + Complex.I * (A x i : ℂ) * u x‖ +
            |fderiv ℝ j (x - y) (stdBasis i)| * ‖u x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ 2 * (|j (x - y)| * ‖g x i + Complex.I * (A x i : ℂ) * u x‖) ^ 2 +
            2 * (|fderiv ℝ j (x - y) (stdBasis i)| * ‖u x‖) ^ 2 := hsq2
      _ = 2 * (j (x - y) ^ 2 * ‖g x i + Complex.I * (A x i : ℂ) * u x‖ ^ 2) +
            2 * ((fderiv ℝ j (x - y) (stdBasis i)) ^ 2 * ‖u x‖ ^ 2) := by
          simp only [mul_pow, sq_abs]
  calc ∑ i : Fin d, ‖(j (x - y) : ℂ) • (g x i + Complex.I * (A x i : ℂ) * u x) +
          (fderiv ℝ j (x - y) (stdBasis i) : ℂ) • u x‖ ^ 2
      ≤ ∑ i : Fin d, (2 * (j (x - y) ^ 2 * ‖g x i + Complex.I * (A x i : ℂ) * u x‖ ^ 2) +
          2 * ((fderiv ℝ j (x - y) (stdBasis i)) ^ 2 * ‖u x‖ ^ 2)) :=
        Finset.sum_le_sum fun i _ => hpt_le i
    _ = 2 * (j (x - y) ^ 2 * magGradSq A u g x) +
          2 * ((∑ i : Fin d, (fderiv ℝ j (x - y) (stdBasis i)) ^ 2) * ‖u x‖ ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.sum_mul]
        rfl

private lemma ims_continuous_integrable {d : ℕ}
    {j : Vec d → ℝ} (hj : ContDiff ℝ ∞ j) (hc : HasCompactSupport j)
    {u : Vec d → ℂ} {g : Vec d → VecC d} (hu : HasWeakGradOn Set.univ u g)
    (A : Vec d → Vec d) (hA_meas : AEStronglyMeasurable A volume)
    (hmag_int : Integrable (magGradSq A u g) volume) :
    Integrable (fun p : Vec d × Vec d =>
      ∑ i : Fin d,
        ‖(j (p.2 - p.1) : ℂ) • (g p.2 i + Complex.I * (A p.2 i : ℂ) * u p.2) +
          (fderiv ℝ j (p.2 - p.1) (stdBasis i) : ℂ) • u p.2‖ ^ 2) (volume.prod volume) := by
  have hu2_int : Integrable (fun x => ‖u x‖ ^ 2) volume := by
    simpa [Measure.restrict_univ] using hu.1.norm.integrable_sq
  have hj2_int : Integrable (fun y : Vec d => j y ^ 2) volume :=
    (hj.continuous.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq hc)
  have hdj_cont : ∀ i : Fin d, Continuous (fun y : Vec d => fderiv ℝ j y (stdBasis i)) := fun i =>
    (hj.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdj_cs : ∀ i : Fin d, HasCompactSupport (fun y : Vec d => fderiv ℝ j y (stdBasis i)) := fun i =>
    (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℝ => L (stdBasis i)) (by simp)
  have hdj2_int : ∀ i : Fin d, Integrable (fun y : Vec d => (fderiv ℝ j y (stdBasis i)) ^ 2) volume :=
    fun i => ((hdj_cont i).pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq (hdj_cs i))
  have hdj_sum_int : Integrable (fun y : Vec d => ∑ i : Fin d, (fderiv ℝ j y (stdBasis i)) ^ 2) volume :=
    integrable_finsetSum _ fun i _ => hdj2_int i
  have hsub_c : Continuous (fun p : Vec d × Vec d => p.2 - p.1) := continuous_snd.sub continuous_fst
  have hu_m0 : AEStronglyMeasurable u volume := by
    simpa [Measure.restrict_univ] using hu.1.aestronglyMeasurable
  have hu_m : AEStronglyMeasurable (fun p : Vec d × Vec d => u p.2) (volume.prod volume) :=
    hu_m0.comp_snd
  have hg_m0 : AEStronglyMeasurable (fun x : Vec d => g x) volume := by
    simpa [Measure.restrict_univ] using hu.2.1.aestronglyMeasurable
  have hj_m : AEStronglyMeasurable (fun p : Vec d × Vec d => (j (p.2 - p.1) : ℂ)) (volume.prod volume) :=
    (Complex.continuous_ofReal.comp (hj.continuous.comp hsub_c)).aestronglyMeasurable
  have hF_meas : AEStronglyMeasurable (fun p : Vec d × Vec d =>
      ∑ i : Fin d,
        ‖(j (p.2 - p.1) : ℂ) • (g p.2 i + Complex.I * (A p.2 i : ℂ) * u p.2) +
          (fderiv ℝ j (p.2 - p.1) (stdBasis i) : ℂ) • u p.2‖ ^ 2) (volume.prod volume) := by
    have heq : (fun p : Vec d × Vec d => ∑ i : Fin d,
          ‖(j (p.2 - p.1) : ℂ) • (g p.2 i + Complex.I * (A p.2 i : ℂ) * u p.2) +
            (fderiv ℝ j (p.2 - p.1) (stdBasis i) : ℂ) • u p.2‖ ^ 2) =
        ∑ i : Fin d, fun p : Vec d × Vec d =>
          ‖(j (p.2 - p.1) : ℂ) • (g p.2 i + Complex.I * (A p.2 i : ℂ) * u p.2) +
            (fderiv ℝ j (p.2 - p.1) (stdBasis i) : ℂ) • u p.2‖ ^ 2 := by
      ext p; simp
    rw [heq]
    refine Finset.aestronglyMeasurable_sum _ fun i _ => ?_
    have hdj_m : AEStronglyMeasurable (fun p : Vec d × Vec d => (fderiv ℝ j (p.2 - p.1) (stdBasis i) : ℂ))
        (volume.prod volume) :=
      (Complex.continuous_ofReal.comp ((hdj_cont i).comp hsub_c)).aestronglyMeasurable
    have hg_m : AEStronglyMeasurable (fun p : Vec d × Vec d => g p.2 i) (volume.prod volume) :=
      ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable hg_m0).comp_snd
    have hA_m : AEStronglyMeasurable (fun p : Vec d × Vec d => (A p.2 i : ℂ)) (volume.prod volume) :=
      ((Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).comp_aestronglyMeasurable
        hA_meas).comp_snd
    have hterm : AEStronglyMeasurable (fun p : Vec d × Vec d =>
        (j (p.2 - p.1) : ℂ) • (g p.2 i + Complex.I * (A p.2 i : ℂ) * u p.2) +
          (fderiv ℝ j (p.2 - p.1) (stdBasis i) : ℂ) • u p.2) (volume.prod volume) :=
      (hj_m.smul (hg_m.add ((hA_m.const_mul Complex.I).mul hu_m))).add (hdj_m.smul hu_m)
    exact hterm.norm.pow 2
  have hG_int : Integrable (fun p : Vec d × Vec d =>
      2 * (j p.1 ^ 2 * magGradSq A u g p.2) +
      2 * ((∑ i : Fin d, (fderiv ℝ j p.1 (stdBasis i)) ^ 2) * ‖u p.2‖ ^ 2)) (volume.prod volume) :=
    ((hj2_int.mul_prod hmag_int).const_mul 2).add ((hdj_sum_int.mul_prod hu2_int).const_mul 2)
  have hG_comp : Integrable (fun p : Vec d × Vec d =>
      2 * (j (p.2 - p.1) ^ 2 * magGradSq A u g p.2) +
      2 * ((∑ i : Fin d, (fderiv ℝ j (p.2 - p.1) (stdBasis i)) ^ 2) * ‖u p.2‖ ^ 2))
      (volume.prod volume) := by
    have h := (measurePreserving_imsShear d).integrable_comp_emb (imsShear d).measurableEmbedding |>.mpr hG_int
    refine h.congr (Eventually.of_forall fun p => ?_)
    dsimp only [Function.comp_apply]
    rw [imsShear_apply]
  refine hG_comp.mono' hF_meas (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact ims_continuous_pointwise_bound j A u g p.1 p.2

private lemma ims_continuous_inner {d : ℕ}
    {j : Vec d → ℝ} (hj : ContDiff ℝ ∞ j) (hc : HasCompactSupport j)
    (hnorm : ∫ y : Vec d, j y ^ 2 = 1)
    (A : Vec d → Vec d) (u : Vec d → ℂ) (g : Vec d → VecC d) (x : Vec d) :
    (∫ y : Vec d, ∑ i : Fin d,
        ‖(j (x - y) : ℂ) • (g x i + Complex.I * (A x i : ℂ) * u x) +
          (fderiv ℝ j (x - y) (stdBasis i) : ℂ) • u x‖ ^ 2) =
      magGradSq A u g x +
      (∫ y : Vec d, ∑ i : Fin d, (fderiv ℝ j y (stdBasis i)) ^ 2) * ‖u x‖ ^ 2 := by
  have hj2_int : Integrable (fun y : Vec d => j y ^ 2) volume :=
    (hj.continuous.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq hc)
  have hdj_cont : ∀ i : Fin d, Continuous (fun y : Vec d => fderiv ℝ j y (stdBasis i)) := fun i =>
    (hj.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdj_cs : ∀ i : Fin d, HasCompactSupport (fun y : Vec d => fderiv ℝ j y (stdBasis i)) := fun i =>
    (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℝ => L (stdBasis i)) (by simp)
  have hdj2_int : ∀ i : Fin d, Integrable (fun y : Vec d => (fderiv ℝ j y (stdBasis i)) ^ 2) volume :=
    fun i => ((hdj_cont i).pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq (hdj_cs i))
  have hjdj_int : ∀ i : Fin d, Integrable (fun y : Vec d => j y * fderiv ℝ j y (stdBasis i)) volume :=
    fun i => (hj.continuous.mul (hdj_cont i)).integrable_of_hasCompactSupport hc.mul_right
  have hchange : (∫ y : Vec d, ∑ i : Fin d,
        ‖(j (x - y) : ℂ) • (g x i + Complex.I * (A x i : ℂ) * u x) +
          (fderiv ℝ j (x - y) (stdBasis i) : ℂ) • u x‖ ^ 2) =
      ∫ z : Vec d, ∑ i : Fin d,
        ‖(j z : ℂ) • (g x i + Complex.I * (A x i : ℂ) * u x) +
          (fderiv ℝ j z (stdBasis i) : ℂ) • u x‖ ^ 2 :=
    integral_sub_left_eq_self
      (fun z => ∑ i : Fin d, ‖(j z : ℂ) • (g x i + Complex.I * (A x i : ℂ) * u x) +
        (fderiv ℝ j z (stdBasis i) : ℂ) • u x‖ ^ 2) volume x
  rw [hchange]
  have hterm_z : ∀ i : Fin d, Integrable (fun z : Vec d =>
      ‖(j z : ℂ) • (g x i + Complex.I * (A x i : ℂ) * u x) +
        (fderiv ℝ j z (stdBasis i) : ℂ) • u x‖ ^ 2) volume := fun i => by
    have hcont : Continuous (fun z : Vec d =>
        ‖(j z : ℂ) • (g x i + Complex.I * (A x i : ℂ) * u x) +
          (fderiv ℝ j z (stdBasis i) : ℂ) • u x‖ ^ 2) :=
      (((Complex.continuous_ofReal.comp hj.continuous).smul continuous_const).add
        ((Complex.continuous_ofReal.comp (hdj_cont i)).smul continuous_const)).norm.pow 2
    have hcs : HasCompactSupport (fun z : Vec d =>
        ‖(j z : ℂ) • (g x i + Complex.I * (A x i : ℂ) * u x) +
          (fderiv ℝ j z (stdBasis i) : ℂ) • u x‖ ^ 2) := by
      refine (hc.union (hdj_cs i)).of_isClosed_subset (isClosed_tsupport _) ?_
      refine closure_minimal ?_ ((isClosed_tsupport _).union (isClosed_tsupport _))
      intro z hz
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      have h1 : j z = 0 := image_eq_zero_of_notMem_tsupport hnot.1
      have h2 : fderiv ℝ j z (stdBasis i) = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ j y (stdBasis i)) hnot.2
      exact hz (by simp [h1, h2])
    exact hcont.integrable_of_hasCompactSupport hcs
  rw [integral_finsetSum _ fun i _ => hterm_z i]
  have hcoord : ∀ i : Fin d,
      ∫ z : Vec d, ‖(j z : ℂ) • (g x i + Complex.I * (A x i : ℂ) * u x) +
          (fderiv ℝ j z (stdBasis i) : ℂ) • u x‖ ^ 2 =
        ‖g x i + Complex.I * (A x i : ℂ) * u x‖ ^ 2 +
        (∫ z : Vec d, (fderiv ℝ j z (stdBasis i)) ^ 2) * ‖u x‖ ^ 2 := fun i =>
    ims_pointwise_integral hj2_int (hdj2_int i) (hjdj_int i) hnorm
      (integral_mul_fderiv_self_eq_zero (hj.of_le (by simp)) hc (stdBasis i))
      (g x i + Complex.I * (A x i : ℂ) * u x) (u x)
  have hsum : ∑ i : Fin d, ∫ z : Vec d,
        ‖(j z : ℂ) • (g x i + Complex.I * (A x i : ℂ) * u x) +
          (fderiv ℝ j z (stdBasis i) : ℂ) • u x‖ ^ 2 =
      ∑ i : Fin d, (‖g x i + Complex.I * (A x i : ℂ) * u x‖ ^ 2 +
        (∫ z : Vec d, (fderiv ℝ j z (stdBasis i)) ^ 2) * ‖u x‖ ^ 2) :=
    Finset.sum_congr rfl fun i _ => hcoord i
  rw [hsum, Finset.sum_add_distrib, ← Finset.sum_mul, ← integral_finsetSum _ fun i _ => hdj2_int i]
  rfl

/-- **Continuous Magnetic IMS Localization Formula on `ℝ^d`**:
For any `j ∈ C_c^∞(ℝ^d; ℝ)` with `∫ j² = 1`, any `u ∈ H¹(ℝ^d)` with weak gradient `g`, and any
measurable magnetic potential `A : Vec d → Vec d` with `magGradSq A u g` integrable:
`∫_y ∫_x |(∇ + i A)(j(· - y) u)|² dx dy = ∫_x |(∇ + i A) u|² dx + (∫_y |∇j(y)|² dy) * ∫_x |u|² dx`. -/
theorem ims_continuous_magnetic {d : ℕ}
    {j : Vec d → ℝ} (hj : ContDiff ℝ ∞ j) (hc : HasCompactSupport j)
    (hnorm : ∫ y : Vec d, j y ^ 2 = 1)
    {u : Vec d → ℂ} {g : Vec d → VecC d} (hu : HasWeakGradOn Set.univ u g)
    (A : Vec d → Vec d) (hA_meas : AEStronglyMeasurable A volume)
    (hmag_int : Integrable (magGradSq A u g) volume) :
    ∫ y : Vec d, ∫ x : Vec d,
        magGradSq A (fun x => (j (x - y) : ℂ) * u x)
          (fun x => (j (x - y) : ℂ) • g x + u x • gradC (fun z => j (z - y)) x) x =
      (∫ x : Vec d, magGradSq A u g x) +
      (∫ y : Vec d, ∑ i : Fin d, (fderiv ℝ j y (stdBasis i)) ^ 2) * ∫ x : Vec d, ‖u x‖ ^ 2 := by
  have hu2_int : Integrable (fun x => ‖u x‖ ^ 2) volume := by
    simpa [Measure.restrict_univ] using hu.1.norm.integrable_sq
  have hF_int := ims_continuous_integrable hj hc hu A hA_meas hmag_int
  have hrew : (∫ y : Vec d, ∫ x : Vec d,
        magGradSq A (fun x => (j (x - y) : ℂ) * u x)
          (fun x => (j (x - y) : ℂ) • g x + u x • gradC (fun z => j (z - y)) x) x) =
      ∫ y : Vec d, ∫ x : Vec d, ∑ i : Fin d,
        ‖(j (x - y) : ℂ) • (g x i + Complex.I * (A x i : ℂ) * u x) +
          (fderiv ℝ j (x - y) (stdBasis i) : ℂ) • u x‖ ^ 2 :=
    integral_congr_ae (Eventually.of_forall fun y =>
      integral_congr_ae (Eventually.of_forall fun x =>
        ims_continuous_integrand_eq hj A u g y x))
  rw [hrew, integral_integral_swap hF_int,
    integral_congr_ae (Eventually.of_forall fun x => ims_continuous_inner hj hc hnorm A u g x),
    integral_add hmag_int (hu2_int.const_mul _), integral_const_mul]

/-! ### 5. Commuting-Multiplier Quadratic-Form Localization -/

/-- Any pointwise degree-2 homogeneous form `q(x, c • v) = c² q(x, v)` commutes with a
partition of unity `∑_{j ∈ s} χ_j(x)² = 1`: `∑_j ∫_Ω q(x, χ_j(x) • ψ(x)) = ∫_Ω q(x, ψ(x))`. -/
theorem ims_commuting_form_sum {d : ℕ} {ι : Type*} {ℋ : Type*}
    [AddCommMonoid ℋ] [Module ℝ ℋ] {Ω : Set (Vec d)} (hΩ : MeasurableSet Ω)
    (s : Finset ι) (χ : ι → Vec d → ℝ)
    (hsum : ∀ x ∈ Ω, ∑ j ∈ s, χ j x ^ 2 = 1)
    (q : Vec d → ℋ → ℝ) (ψ : Vec d → ℋ)
    (hhom : ∀ x (c : ℝ) v, q x (c • v) = c ^ 2 * q x v)
    (hint : ∀ j ∈ s, Integrable (fun x => q x (χ j x • ψ x)) (volume.restrict Ω)) :
    ∑ j ∈ s, ∫ x in Ω, q x (χ j x • ψ x) = ∫ x in Ω, q x (ψ x) := by
  rw [← integral_finsetSum s hint]
  refine setIntegral_congr_fun hΩ fun x hx => ?_
  simp_rw [hhom, ← Finset.sum_mul, hsum x hx, one_mul]

end PauliFierzUV.Foundations.Analysis.IMS
