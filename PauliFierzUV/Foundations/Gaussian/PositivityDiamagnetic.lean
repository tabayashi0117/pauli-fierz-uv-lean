import Mathlib.Analysis.Calculus.MeanValue
import PauliFierzUV.Foundations.Gaussian.ChernoffPF
import PauliFierzUV.Foundations.Gaussian.QSpaceAlgebra
import PauliFierzUV.Foundations.Operators.DirectIntegral

/-!
# Positivity Preservation, Diamagnetic Inequality, and Fiber Spectral Bottom

This module derives the positivity, diamagnetic, approximate ground-state, and ergodicity/uniqueness
properties of minimal-coupling Pauli–Fierz fiber Hamiltonians in the Fourier-rotated Gaussian
Q-space representation `qSpaceEquiv J b hb = wisEquiv J b hb ∘ fourierPhaseUnitary ℌ`:

1. **Q-Space Lattice Operations and Duality Pointwise Domination (`Section 1`)**:
   - Pointwise modulus `absLp`, real/imaginary parts `reLp`, `imLp` on `Lp ℂ 2 (qMeasure ι)`.
   - `IsPositivityPreservingQ` and its unit-phase inner-product domination bound.
   - `PointwiseDomQ A B`: pointwise domination `‖(A F) q‖ ≤ ((B (absLp F)) q).re` a.e.,
     characterized by inner-product duality (`pointwiseDomQ_iff_forall_inner`) and closed under
     unit phases, Gaussian Bochner integrals, compositions, powers, and strong operator limits.
2. **Fiber Semigroup Positivity and Diamagnetic Inequality (`Section 2`)**:
   - Conjugation invariance of heat semigroups (`expNegSemigroup_comm_conjugation`).
   - `RealChernoffData D J`: reality compatibility for `ω`, `shiftU`, and `u`.
   - Positivity preservation of `conjQ (expNegSemigroup H_0 t)` and pointwise domination
     `PointwiseDomQ (conjQ (expNegSemigroup H_P t)) (conjQ (expNegSemigroup H_0 t))`
     (`diamagnetic_semigroup_bound`).
   - Exact semigroup norm `‖expNegSemigroup T hB t‖ = exp(-t * infSpectrum T)` and the
     fiber diamagnetic inequality `infSpectrum H_0 ≤ infSpectrum H_P` (`fiber_diamagnetic_inequality`).
3. **Continuity at `P = 0` and Full Spectral Bottom Identity (`Section 3`)**:
   - Quadratic upper bound `infSpectrum H_P ≤ infSpectrum H_0 + c * ∑ μ, P μ ^ 2`, continuity of
     `P ↦ infSpectrum (H P)` at `P = 0`, and `infSpectrum (directIntegralOp μ H hH) = infSpectrum (H 0)`
     (`fiber_zero_eq_full_infSpectrum`).
4. **Heat-Semigroup Approximate Ground States (`Section 4`)**:
   - `L⁴`-truncation proof that `(log ‖e^{-t T} Ω‖² + 2 t E) / t → 0` whenever `e^{-t T}` is
     positivity-preserving and `T` admits an exponential-vector core.
   - Normalized heat states `heatApproxState` satisfy `‖(T - E) ψ_t‖ → 0` and `⟨ψ_t, T ψ_t⟩ → E`.
5. **Faris Ergodicity, Resolvent Positivity Improving, and Perron–Frobenius Uniqueness (`Section 5`)**:
   - Laplace-transform FTC connecting `e^{-t T}` and `resolvent T a`, preserving positivity and
     commutation with projections and yielding `e^{a t} S_t (R_a F) ≤ R_a F` a.e.
   - Single-coordinate Hermite slicing and `indicator_const_of_mem_annihilate1DDomain` proving
     `annihilate (b a) (1_A) = 0`, hence `1_A = const` a.e. (`ergodic_of_positivityPreserving_createDomain`).
   - Strict positivity improving of `conjQ (resolvent T a)` (`resolvent_positivityImproving`),
     simplicity of `ker(T - E)`, existence of a strictly positive Q-space ground state, and
     strictly positive vacuum overlap (`fiber_ground_state_unique`).
-/

noncomputable section

open scoped ENNReal NNReal Real Complex InnerProductSpace BigOperators ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Topology
open PauliFierzUV.Foundations.Fock
open PauliFierzUV.Foundations.Operators

namespace PauliFierzUV.Foundations.Gaussian

/-! ### Section 1: Q-Space Lattice Operations, `IsPositivityPreservingQ`, and `PointwiseDomQ` -/

section LatticeDuality

variable {ι : Type*}

private lemma memLp_absLp (F : Lp ℂ 2 (qMeasure ι)) :
    MemLp (fun q : QSpace ι => (‖(F : QSpace ι → ℂ) q‖ : ℂ)) 2 (qMeasure ι) :=
  (Lp.memLp F).mono
    (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable F).norm)
    (Eventually.of_forall fun q => by
      rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)])

/-- Pointwise modulus `q ↦ (‖F q‖ : ℂ)` as an element of `Lp ℂ 2 (qMeasure ι)`. -/
def absLp (F : Lp ℂ 2 (qMeasure ι)) : Lp ℂ 2 (qMeasure ι) :=
  (memLp_absLp F).toLp (fun q => (‖(F : QSpace ι → ℂ) q‖ : ℂ))

lemma absLp_coeFn (F : Lp ℂ 2 (qMeasure ι)) :
    (absLp F : QSpace ι → ℂ) =ᵐ[qMeasure ι] fun q => (‖(F : QSpace ι → ℂ) q‖ : ℂ) :=
  MemLp.coeFn_toLp (memLp_absLp F)

lemma isNonnegQ_absLp (F : Lp ℂ 2 (qMeasure ι)) : IsNonnegQ (absLp F) := by
  constructor
  · filter_upwards [absLp_coeFn F] with q hq
    rw [hq, Complex.ofReal_re]
    exact norm_nonneg _
  · filter_upwards [absLp_coeFn F] with q hq
    rw [hq, Complex.ofReal_im]

@[simp]
lemma norm_absLp (F : Lp ℂ 2 (qMeasure ι)) : ‖absLp F‖ = ‖F‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable (absLp F)) (Lp.aestronglyMeasurable F) ?_
  filter_upwards [absLp_coeFn F] with q hq
  rw [hq, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]

lemma absLp_smul (c : ℂ) (F : Lp ℂ 2 (qMeasure ι)) :
    absLp (c • F) = (‖c‖ : ℂ) • absLp F := by
  refine Lp.ext ?_
  filter_upwards [absLp_coeFn (c • F), Lp.coeFn_smul c F,
    Lp.coeFn_smul (‖c‖ : ℂ) (absLp F), absLp_coeFn F] with q h1 h2 h3 h4
  rw [h1, h2, h3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h4, norm_mul,
    Complex.ofReal_mul]

lemma absLp_eq_self_of_isNonnegQ {F : Lp ℂ 2 (qMeasure ι)} (hF : IsNonnegQ F) :
    absLp F = F := by
  refine Lp.ext ?_
  filter_upwards [absLp_coeFn F, hF.1, hF.2] with q hq hre him
  rw [hq]
  have hFq : (F : QSpace ι → ℂ) q = (((F : QSpace ι → ℂ) q).re : ℂ) :=
    Complex.ext rfl (by simp [him])
  rw [hFq, Complex.norm_real, Real.norm_of_nonneg hre]

private lemma memLp_reLp (F : Lp ℂ 2 (qMeasure ι)) :
    MemLp (fun q : QSpace ι => (((F : QSpace ι → ℂ) q).re : ℂ)) 2 (qMeasure ι) :=
  (Lp.memLp F).mono
    (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable F)))
    (Eventually.of_forall fun q => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact Complex.abs_re_le_norm _)

/-- Pointwise real part `q ↦ (((F q).re : ℝ) : ℂ)` in `Lp ℂ 2 (qMeasure ι)`. -/
def reLp (F : Lp ℂ 2 (qMeasure ι)) : Lp ℂ 2 (qMeasure ι) :=
  (memLp_reLp F).toLp (fun q => (((F : QSpace ι → ℂ) q).re : ℂ))

lemma reLp_coeFn (F : Lp ℂ 2 (qMeasure ι)) :
    (reLp F : QSpace ι → ℂ) =ᵐ[qMeasure ι] fun q => (((F : QSpace ι → ℂ) q).re : ℂ) :=
  MemLp.coeFn_toLp (memLp_reLp F)

private lemma memLp_imLp (F : Lp ℂ 2 (qMeasure ι)) :
    MemLp (fun q : QSpace ι => (((F : QSpace ι → ℂ) q).im : ℂ)) 2 (qMeasure ι) :=
  (Lp.memLp F).mono
    (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (Complex.continuous_im.comp_aestronglyMeasurable (Lp.aestronglyMeasurable F)))
    (Eventually.of_forall fun q => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact Complex.abs_im_le_norm _)

/-- Pointwise imaginary part `q ↦ (((F q).im : ℝ) : ℂ)` in `Lp ℂ 2 (qMeasure ι)`. -/
def imLp (F : Lp ℂ 2 (qMeasure ι)) : Lp ℂ 2 (qMeasure ι) :=
  (memLp_imLp F).toLp (fun q => (((F : QSpace ι → ℂ) q).im : ℂ))

lemma imLp_coeFn (F : Lp ℂ 2 (qMeasure ι)) :
    (imLp F : QSpace ι → ℂ) =ᵐ[qMeasure ι] fun q => (((F : QSpace ι → ℂ) q).im : ℂ) :=
  MemLp.coeFn_toLp (memLp_imLp F)

lemma reLp_add_I_smul_imLp (F : Lp ℂ 2 (qMeasure ι)) :
    reLp F + Complex.I • imLp F = F := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (reLp F) (Complex.I • imLp F),
    Lp.coeFn_smul Complex.I (imLp F), reLp_coeFn F, imLp_coeFn F] with q hadd hsm hre him
  rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hre, him]
  apply Complex.ext <;> simp

lemma isNonnegQ_absLp_sub_reLp (F : Lp ℂ 2 (qMeasure ι)) :
    IsNonnegQ (absLp F - reLp F) := by
  constructor
  · filter_upwards [Lp.coeFn_sub (absLp F) (reLp F), absLp_coeFn F, reLp_coeFn F] with q hs ha hr
    rw [hs, Pi.sub_apply, ha, hr, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re, sub_nonneg]
    exact Complex.re_le_norm _
  · filter_upwards [Lp.coeFn_sub (absLp F) (reLp F), absLp_coeFn F, reLp_coeFn F] with q hs ha hr
    rw [hs, Pi.sub_apply, ha, hr, Complex.sub_im, Complex.ofReal_im, Complex.ofReal_im, sub_self]

lemma isNonnegQ_absLp_add_reLp (F : Lp ℂ 2 (qMeasure ι)) :
    IsNonnegQ (absLp F + reLp F) := by
  constructor
  · filter_upwards [Lp.coeFn_add (absLp F) (reLp F), absLp_coeFn F, reLp_coeFn F] with q hs ha hr
    rw [hs, Pi.add_apply, ha, hr, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]
    have h1 : -((F : QSpace ι → ℂ) q).re ≤ ‖(F : QSpace ι → ℂ) q‖ := by
      have := Complex.abs_re_le_norm ((F : QSpace ι → ℂ) q)
      linarith [neg_abs_le ((F : QSpace ι → ℂ) q).re]
    linarith
  · filter_upwards [Lp.coeFn_add (absLp F) (reLp F), absLp_coeFn F, reLp_coeFn F] with q hs ha hr
    rw [hs, Pi.add_apply, ha, hr, Complex.add_im, Complex.ofReal_im, Complex.ofReal_im, add_zero]

lemma isNonnegQ_absLp_sub_imLp (F : Lp ℂ 2 (qMeasure ι)) :
    IsNonnegQ (absLp F - imLp F) := by
  constructor
  · filter_upwards [Lp.coeFn_sub (absLp F) (imLp F), absLp_coeFn F, imLp_coeFn F] with q hs ha hi
    rw [hs, Pi.sub_apply, ha, hi, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re, sub_nonneg]
    exact Complex.im_le_norm _
  · filter_upwards [Lp.coeFn_sub (absLp F) (imLp F), absLp_coeFn F, imLp_coeFn F] with q hs ha hi
    rw [hs, Pi.sub_apply, ha, hi, Complex.sub_im, Complex.ofReal_im, Complex.ofReal_im, sub_self]

lemma isNonnegQ_absLp_add_imLp (F : Lp ℂ 2 (qMeasure ι)) :
    IsNonnegQ (absLp F + imLp F) := by
  constructor
  · filter_upwards [Lp.coeFn_add (absLp F) (imLp F), absLp_coeFn F, imLp_coeFn F] with q hs ha hi
    rw [hs, Pi.add_apply, ha, hi, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]
    have h1 : -((F : QSpace ι → ℂ) q).im ≤ ‖(F : QSpace ι → ℂ) q‖ := by
      have := Complex.abs_im_le_norm ((F : QSpace ι → ℂ) q)
      linarith [neg_abs_le ((F : QSpace ι → ℂ) q).im]
    linarith
  · filter_upwards [Lp.coeFn_add (absLp F) (imLp F), absLp_coeFn F, imLp_coeFn F] with q hs ha hi
    rw [hs, Pi.add_apply, ha, hi, Complex.add_im, Complex.ofReal_im, Complex.ofReal_im, add_zero]

/-- A bounded operator on `Lp ℂ 2 (qMeasure ι)` is positivity preserving if it maps the cone
`IsNonnegQ` into itself. -/
def IsPositivityPreservingQ (T : Lp ℂ 2 (qMeasure ι) →L[ℂ] Lp ℂ 2 (qMeasure ι)) : Prop :=
  ∀ F : Lp ℂ 2 (qMeasure ι), IsNonnegQ F → IsNonnegQ (T F)

lemma isPositivityPreservingQ_one :
    IsPositivityPreservingQ (1 : Lp ℂ 2 (qMeasure ι) →L[ℂ] Lp ℂ 2 (qMeasure ι)) :=
  fun _ hF => hF

lemma IsPositivityPreservingQ.comp
    {T₁ T₂ : Lp ℂ 2 (qMeasure ι) →L[ℂ] Lp ℂ 2 (qMeasure ι)}
    (h₁ : IsPositivityPreservingQ T₁) (h₂ : IsPositivityPreservingQ T₂) :
    IsPositivityPreservingQ (T₁.comp T₂) :=
  fun F hF => h₁ (T₂ F) (h₂ F hF)

lemma IsPositivityPreservingQ.pow
    {T : Lp ℂ 2 (qMeasure ι) →L[ℂ] Lp ℂ 2 (qMeasure ι)}
    (hT : IsPositivityPreservingQ T) (n : ℕ) :
    IsPositivityPreservingQ (T ^ n) := by
  induction n with
  | zero => exact isPositivityPreservingQ_one
  | succ n ih =>
    rw [pow_succ']
    exact hT.comp ih

lemma IsPositivityPreservingQ.of_tendsto
    {T_n : ℕ → (Lp ℂ 2 (qMeasure ι) →L[ℂ] Lp ℂ 2 (qMeasure ι))}
    {T : Lp ℂ 2 (qMeasure ι) →L[ℂ] Lp ℂ 2 (qMeasure ι)}
    (h_pos : ∀ n, IsPositivityPreservingQ (T_n n))
    (h_tend : ∀ F, Tendsto (fun n => T_n n F) atTop (nhds (T F))) :
    IsPositivityPreservingQ T := fun F hF =>
  (isClosed_isNonnegQ ι).mem_of_tendsto (h_tend F) (Eventually.of_forall fun n => h_pos n F hF)

/-- Any positivity-preserving operator maps `imLp F` to a function whose inner product against
any `G ≥ 0` is real. -/
lemma IsPositivityPreservingQ.inner_imLp_im_zero
    {T : Lp ℂ 2 (qMeasure ι) →L[ℂ] Lp ℂ 2 (qMeasure ι)}
    (hT : IsPositivityPreservingQ T) (F G : Lp ℂ 2 (qMeasure ι)) (hG : IsNonnegQ G) :
    (⟪G, T (imLp F)⟫_ℂ).im = 0 := by
  have hsplit : imLp F = (2⁻¹ : ℂ) • ((absLp F + imLp F) - (absLp F - imLp F)) := by
    have h1 : (absLp F + imLp F) - (absLp F - imLp F) = (2 : ℂ) • imLp F := by module
    rw [h1, smul_smul]; norm_num
  rw [hsplit, map_smul, map_sub, inner_smul_right, inner_sub_right]
  have hplus := ((isNonnegQ_iff_forall_inner _).mp (hT _ (isNonnegQ_absLp_add_imLp F)) G hG).2
  have hminus := ((isNonnegQ_iff_forall_inner _).mp (hT _ (isNonnegQ_absLp_sub_imLp F)) G hG).2
  have hdiff_im : (⟪G, T (absLp F + imLp F)⟫_ℂ - ⟪G, T (absLp F - imLp F)⟫_ℂ).im = 0 := by
    rw [Complex.sub_im, hplus, hminus, sub_self]
  have hhalf_im : ((2⁻¹ : ℂ)).im = 0 := by norm_num
  rw [Complex.mul_im, hhalf_im, hdiff_im]; ring

/-- **Core positivity-preserving inner-product bound**: if `T` preserves `IsNonnegQ`, then
`‖⟪G, T F⟫‖ ≤ (⟪G, T (absLp F)⟫).re` for every `F` and every `G ≥ 0`. -/
theorem IsPositivityPreservingQ.norm_inner_le
    {T : Lp ℂ 2 (qMeasure ι) →L[ℂ] Lp ℂ 2 (qMeasure ι)}
    (hT : IsPositivityPreservingQ T) (F G : Lp ℂ 2 (qMeasure ι)) (hG : IsNonnegQ G) :
    ‖⟪G, T F⟫_ℂ‖ ≤ (⟪G, T (absLp F)⟫_ℂ).re := by
  by_cases h0 : ⟪G, T F⟫_ℂ = 0
  · rw [h0, norm_zero]
    exact ((isNonnegQ_iff_forall_inner _).mp (hT _ (isNonnegQ_absLp F)) G hG).1
  · let ζ : ℂ := ((‖⟪G, T F⟫_ℂ‖ : ℝ) : ℂ) / ⟪G, T F⟫_ℂ
    have hζ_norm : ‖ζ‖ = 1 := by
      dsimp only [ζ]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h0)]
    have hζ_inner : ⟪G, T (ζ • F)⟫_ℂ = ((‖⟪G, T F⟫_ℂ‖ : ℝ) : ℂ) := by
      rw [map_smul, inner_smul_right]
      dsimp only [ζ]
      exact div_mul_cancel₀ _ h0
    have hdecomp := reLp_add_I_smul_imLp (ζ • F)
    have hre_eq : ‖⟪G, T F⟫_ℂ‖ = (⟪G, T (reLp (ζ • F))⟫_ℂ).re := by
      have h1 : ((‖⟪G, T F⟫_ℂ‖ : ℝ) : ℂ) =
          ⟪G, T (reLp (ζ • F))⟫_ℂ + Complex.I * ⟪G, T (imLp (ζ • F))⟫_ℂ := by
        conv_lhs => rw [← hζ_inner, ← hdecomp]
        rw [map_add, map_smul, inner_add_right, inner_smul_right]
      have h2 := congrArg Complex.re h1
      simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, one_mul, zero_sub] at h2
      rw [hT.inner_imLp_im_zero (ζ • F) G hG, neg_zero, add_zero] at h2
      exact h2
    have hdiff_nn := ((isNonnegQ_iff_forall_inner _).mp
      (hT _ (isNonnegQ_absLp_sub_reLp (ζ • F))) G hG).1
    rw [map_sub, inner_sub_right, Complex.sub_re, sub_nonneg] at hdiff_nn
    have habs_eq : absLp (ζ • F) = absLp F := by
      rw [absLp_smul, hζ_norm, Complex.ofReal_one, one_smul]
    rw [habs_eq] at hdiff_nn
    linarith

/-- Pointwise domination `|A F| ≤ B |F|` a.e. on `QSpace ι`. -/
def PointwiseDomQ (A B : Lp ℂ 2 (qMeasure ι) →L[ℂ] Lp ℂ 2 (qMeasure ι)) : Prop :=
  ∀ F : Lp ℂ 2 (qMeasure ι),
    ∀ᵐ q ∂qMeasure ι, ‖(A F : QSpace ι → ℂ) q‖ ≤ ((B (absLp F) : QSpace ι → ℂ) q).re

/-- **Duality characterization of pointwise domination**: assuming `B` preserves `IsNonnegQ`,
`PointwiseDomQ A B` holds iff `‖⟪G, A F⟫‖ ≤ (⟪G, B (absLp F)⟫).re` for all `F` and all `G ≥ 0`. -/
theorem pointwiseDomQ_iff_forall_inner
    {A B : Lp ℂ 2 (qMeasure ι) →L[ℂ] Lp ℂ 2 (qMeasure ι)}
    (hB : IsPositivityPreservingQ B) :
    PointwiseDomQ A B ↔
      ∀ F G : Lp ℂ 2 (qMeasure ι), IsNonnegQ G → ‖⟪G, A F⟫_ℂ‖ ≤ (⟪G, B (absLp F)⟫_ℂ).re := by
  constructor
  · intro hdom F G hG
    rw [L2.inner_def, L2.inner_def]
    have hB_nn := hB (absLp F) (isNonnegQ_absLp F)
    have hre_B : (∫ q, ⟪(G : QSpace ι → ℂ) q, (B (absLp F) : QSpace ι → ℂ) q⟫_ℂ ∂qMeasure ι).re =
        ∫ q, ((G : QSpace ι → ℂ) q).re * ((B (absLp F) : QSpace ι → ℂ) q).re ∂qMeasure ι := by
      have h1 := (Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) G (B (absLp F)))).symm
      change Complex.reCLM (∫ q, ⟪(G : QSpace ι → ℂ) q, (B (absLp F) : QSpace ι → ℂ) q⟫_ℂ ∂qMeasure ι) = _
      rw [h1]
      refine integral_congr_ae ?_
      filter_upwards [hG.2, hB_nn.2] with q hGim hBim
      simp [RCLike.inner_apply, hGim, hBim, mul_comm]
    rw [hre_B]
    calc ‖∫ q, ⟪(G : QSpace ι → ℂ) q, (A F : QSpace ι → ℂ) q⟫_ℂ ∂qMeasure ι‖
        ≤ ∫ q, ‖⟪(G : QSpace ι → ℂ) q, (A F : QSpace ι → ℂ) q⟫_ℂ‖ ∂qMeasure ι :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ q, ((G : QSpace ι → ℂ) q).re * ((B (absLp F) : QSpace ι → ℂ) q).re ∂qMeasure ι := by
          have hintL : Integrable (fun q => ‖⟪(G : QSpace ι → ℂ) q, (A F : QSpace ι → ℂ) q⟫_ℂ‖) (qMeasure ι) :=
            (L2.integrable_inner (𝕜 := ℂ) G (A F)).norm
          have hintR : Integrable (fun q => ((G : QSpace ι → ℂ) q).re *
              ((B (absLp F) : QSpace ι → ℂ) q).re) (qMeasure ι) := by
            refine (Complex.reCLM.integrable_comp (L2.integrable_inner (𝕜 := ℂ) G (B (absLp F)))).congr ?_
            filter_upwards [hG.2, hB_nn.2] with q hGim hBim
            simp [RCLike.inner_apply, hGim, hBim, mul_comm]
          refine integral_mono_ae hintL hintR ?_
          filter_upwards [hG.1, hG.2, hdom F] with q hGre hGim hq
          have hGq : ‖(G : QSpace ι → ℂ) q‖ = ((G : QSpace ι → ℂ) q).re := by
            have hEq : (G : QSpace ι → ℂ) q = (((G : QSpace ι → ℂ) q).re : ℂ) :=
              Complex.ext rfl (by simp [hGim])
            conv_lhs => rw [hEq]
            rw [Complex.norm_real, Real.norm_of_nonneg hGre]
          rw [RCLike.inner_apply, norm_mul, Complex.norm_conj, hGq, mul_comm]
          exact mul_le_mul_of_nonneg_left hq hGre
  · intro hall F
    have hB_nn := hB (absLp F) (isNonnegQ_absLp F)
    have hAF_int : Integrable (A F : QSpace ι → ℂ) (qMeasure ι) :=
      (Lp.memLp (A F)).integrable one_le_two
    have hBF_int : Integrable (B (absLp F) : QSpace ι → ℂ) (qMeasure ι) :=
      (Lp.memLp (B (absLp F))).integrable one_le_two
    have hrat : ∀ r : ℚ, ∀ᵐ q ∂qMeasure ι,
        (Complex.exp (Complex.I * ((r : ℝ) : ℂ)) * (A F : QSpace ι → ℂ) q).re ≤
          ((B (absLp F) : QSpace ι → ℂ) q).re := by
      intro r
      let ζ : ℂ := Complex.exp (Complex.I * ((r : ℝ) : ℂ))
      have hζ_norm : ‖ζ‖ = 1 := by
        dsimp only [ζ]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      have hBF_re_int : Integrable (fun q => ((B (absLp F) : QSpace ι → ℂ) q).re) (qMeasure ι) :=
        Complex.reCLM.integrable_comp hBF_int
      have hAF_re_int : Integrable (fun q => (ζ * (A F : QSpace ι → ℂ) q).re) (qMeasure ι) :=
        Complex.reCLM.integrable_comp (hAF_int.const_mul ζ)
      have hdiff_int : Integrable
          (fun q => ((B (absLp F) : QSpace ι → ℂ) q).re - (ζ * (A F : QSpace ι → ℂ) q).re)
          (qMeasure ι) :=
        hBF_re_int.sub hAF_re_int
      have hae_nn : ∀ᵐ q ∂qMeasure ι,
          0 ≤ ((B (absLp F) : QSpace ι → ℂ) q).re - (ζ * (A F : QSpace ι → ℂ) q).re := by
        refine ae_nonneg_of_forall_setIntegral_nonneg hdiff_int fun S hS _ => ?_
        let G : Lp ℂ 2 (qMeasure ι) :=
          (MemLp.indicator hS.nullMeasurableSet (memLp_const (1 : ℂ) (μ := qMeasure ι))).toLp
            (S.indicator fun _ => (1 : ℂ))
        have hG_nn : IsNonnegQ G := isNonnegQ_indicator hS
        have hG_A : ⟪G, A F⟫_ℂ = ∫ q in S, (A F : QSpace ι → ℂ) q ∂qMeasure ι := by
          rw [L2.inner_def, ← integral_indicator hS]
          refine integral_congr_ae ?_
          filter_upwards [MemLp.coeFn_toLp
            (MemLp.indicator hS.nullMeasurableSet (memLp_const (1 : ℂ) (μ := qMeasure ι)))] with q hq
          rw [hq, RCLike.inner_apply]
          by_cases hmem : q ∈ S <;> simp [hmem]
        have hG_B : ⟪G, B (absLp F)⟫_ℂ = ∫ q in S, (B (absLp F) : QSpace ι → ℂ) q ∂qMeasure ι := by
          rw [L2.inner_def, ← integral_indicator hS]
          refine integral_congr_ae ?_
          filter_upwards [MemLp.coeFn_toLp
            (MemLp.indicator hS.nullMeasurableSet (memLp_const (1 : ℂ) (μ := qMeasure ι)))] with q hq
          rw [hq, RCLike.inner_apply]
          by_cases hmem : q ∈ S <;> simp [hmem]
        have h1 : ∫ q in S, (ζ * (A F : QSpace ι → ℂ) q).re ∂qMeasure ι =
            (ζ * ⟪G, A F⟫_ℂ).re := by
          rw [hG_A, ← integral_const_mul]
          exact Complex.reCLM.integral_comp_comm (hAF_int.const_mul ζ).integrableOn
        have h2 : ∫ q in S, ((B (absLp F) : QSpace ι → ℂ) q).re ∂qMeasure ι =
            (⟪G, B (absLp F)⟫_ℂ).re := by
          rw [hG_B]
          exact Complex.reCLM.integral_comp_comm hBF_int.integrableOn
        rw [integral_sub hBF_re_int.integrableOn hAF_re_int.integrableOn, h1, h2, sub_nonneg]
        calc (ζ * ⟪G, A F⟫_ℂ).re ≤ ‖ζ * ⟪G, A F⟫_ℂ‖ := Complex.re_le_norm _
          _ = ‖⟪G, A F⟫_ℂ‖ := by rw [norm_mul, hζ_norm, one_mul]
          _ ≤ (⟪G, B (absLp F)⟫_ℂ).re := hall F G hG_nn
      filter_upwards [hae_nn] with q hq
      exact sub_nonneg.mp hq
    filter_upwards [ae_all_iff.mpr hrat, hB_nn.1] with q hq_rat hq_nn
    by_cases hqz : (A F : QSpace ι → ℂ) q = 0
    · rw [hqz, norm_zero]; exact hq_nn
    · have hcont : Continuous (fun θ : ℝ =>
          (Complex.exp (Complex.I * (θ : ℂ)) * (A F : QSpace ι → ℂ) q).re) :=
        Complex.continuous_re.comp
          ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
            continuous_const)
      have hall_real : ∀ θ : ℝ,
          (Complex.exp (Complex.I * (θ : ℂ)) * (A F : QSpace ι → ℂ) q).re ≤
            ((B (absLp F) : QSpace ι → ℂ) q).re := by
        intro θ
        have hcl : IsClosed {t : ℝ | (Complex.exp (Complex.I * (t : ℂ)) * (A F : QSpace ι → ℂ) q).re ≤
            ((B (absLp F) : QSpace ι → ℂ) q).re} :=
          isClosed_le hcont continuous_const
        have hsub : Set.range ((↑) : ℚ → ℝ) ⊆
            {t : ℝ | (Complex.exp (Complex.I * (t : ℂ)) * (A F : QSpace ι → ℂ) q).re ≤
              ((B (absLp F) : QSpace ι → ℂ) q).re} := by
          rintro _ ⟨r, rfl⟩; exact hq_rat r
        have hmem := hcl.closure_subset_iff.mpr hsub
        rw [Rat.denseRange_cast.closure_eq] at hmem
        exact hmem (Set.mem_univ θ)
      set z : ℂ := (A F : QSpace ι → ℂ) q
      have hspec := hall_real (-Complex.arg z)
      have hrot : Complex.exp (Complex.I * ((-Complex.arg z : ℝ) : ℂ)) * z = (‖z‖ : ℂ) := by
        have h1 : Complex.exp (Complex.I * ((-Complex.arg z : ℝ) : ℂ)) *
            ((‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I)) = (‖z‖ : ℂ) := by
          rw [mul_left_comm, ← Complex.exp_add]
          have hzero : Complex.I * ((-Complex.arg z : ℝ) : ℂ) +
              (Complex.arg z : ℂ) * Complex.I = 0 := by
            push_cast; ring
          rw [hzero, Complex.exp_zero, mul_one]
        rwa [Complex.norm_mul_exp_arg_mul_I] at h1
      rw [hrot, Complex.ofReal_re] at hspec
      exact hspec

lemma pointwiseDomQ_self
    {B : Lp ℂ 2 (qMeasure ι) →L[ℂ] Lp ℂ 2 (qMeasure ι)}
    (hB : IsPositivityPreservingQ B) :
    PointwiseDomQ B B :=
  (pointwiseDomQ_iff_forall_inner hB).mpr fun F G hG => hB.norm_inner_le F G hG

lemma pointwiseDomQ_smul_phase
    {A B : Lp ℂ 2 (qMeasure ι) →L[ℂ] Lp ℂ 2 (qMeasure ι)}
    (hB : IsPositivityPreservingQ B) (hAB : PointwiseDomQ A B)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    PointwiseDomQ (ζ • A) B := by
  rw [pointwiseDomQ_iff_forall_inner hB] at hAB ⊢
  intro F G hG
  rw [smul_apply, inner_smul_right, norm_mul, hζ, one_mul]
  exact hAB F G hG

lemma pointwiseDomQ_comp
    {A₁ B₁ A₂ B₂ : Lp ℂ 2 (qMeasure ι) →L[ℂ] Lp ℂ 2 (qMeasure ι)}
    (hB₁ : IsPositivityPreservingQ B₁) (hB₂ : IsPositivityPreservingQ B₂)
    (h₁ : PointwiseDomQ A₁ B₁) (h₂ : PointwiseDomQ A₂ B₂) :
    PointwiseDomQ (A₁.comp A₂) (B₁.comp B₂) := by
  rw [pointwiseDomQ_iff_forall_inner (hB₁.comp hB₂)]
  intro F G hG
  have h1 := (pointwiseDomQ_iff_forall_inner hB₁).mp h₁ (A₂ F) G hG
  have hdiff_nn : IsNonnegQ (B₂ (absLp F) - absLp (A₂ F)) := by
    have hB2_nn := hB₂ (absLp F) (isNonnegQ_absLp F)
    constructor
    · filter_upwards [Lp.coeFn_sub (B₂ (absLp F)) (absLp (A₂ F)),
        absLp_coeFn (A₂ F), h₂ F] with q hs ha hdom
      rw [hs, Pi.sub_apply, ha, Complex.sub_re, Complex.ofReal_re, sub_nonneg]
      exact hdom
    · filter_upwards [Lp.coeFn_sub (B₂ (absLp F)) (absLp (A₂ F)),
        hB2_nn.2, absLp_coeFn (A₂ F)] with q hs hBi ha
      rw [hs, Pi.sub_apply, ha, Complex.sub_im, hBi, Complex.ofReal_im, sub_self]
  have hB1_diff := ((isNonnegQ_iff_forall_inner _).mp (hB₁ _ hdiff_nn) G hG).1
  rw [map_sub, inner_sub_right, Complex.sub_re, sub_nonneg] at hB1_diff
  exact h1.trans hB1_diff

lemma pointwiseDomQ_pow
    {A B : Lp ℂ 2 (qMeasure ι) →L[ℂ] Lp ℂ 2 (qMeasure ι)}
    (hB : IsPositivityPreservingQ B) (hAB : PointwiseDomQ A B) (n : ℕ) :
    PointwiseDomQ (A ^ n) (B ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact pointwiseDomQ_self isPositivityPreservingQ_one
  | succ n ih =>
    rw [pow_succ', pow_succ']
    exact pointwiseDomQ_comp hB (hB.pow n) hAB ih

lemma pointwiseDomQ_of_tendsto
    {A_n B_n : ℕ → (Lp ℂ 2 (qMeasure ι) →L[ℂ] Lp ℂ 2 (qMeasure ι))}
    {A B : Lp ℂ 2 (qMeasure ι) →L[ℂ] Lp ℂ 2 (qMeasure ι)}
    (hB_n : ∀ n, IsPositivityPreservingQ (B_n n))
    (hAB_n : ∀ n, PointwiseDomQ (A_n n) (B_n n))
    (hA_tend : ∀ F, Tendsto (fun n => A_n n F) atTop (nhds (A F)))
    (hB_tend : ∀ F, Tendsto (fun n => B_n n F) atTop (nhds (B F))) :
    PointwiseDomQ A B := by
  have hB : IsPositivityPreservingQ B := IsPositivityPreservingQ.of_tendsto hB_n hB_tend
  rw [pointwiseDomQ_iff_forall_inner hB]
  intro F G hG
  have hL : Tendsto (fun n => ‖⟪G, A_n n F⟫_ℂ‖) atTop (nhds ‖⟪G, A F⟫_ℂ‖) :=
    (tendsto_const_nhds.inner (hA_tend F)).norm
  have hR : Tendsto (fun n => (⟪G, B_n n (absLp F)⟫_ℂ).re) atTop (nhds (⟪G, B (absLp F)⟫_ℂ).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp (tendsto_const_nhds.inner (hB_tend (absLp F)))
  exact le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun n =>
    (pointwiseDomQ_iff_forall_inner (hB_n n)).mp (hAB_n n) F G hG)

/-- Pointwise domination implies operator-norm domination `‖A‖ ≤ ‖B‖`. -/
theorem pointwiseDomQ_opNorm_le
    {A B : Lp ℂ 2 (qMeasure ι) →L[ℂ] Lp ℂ 2 (qMeasure ι)}
    (_hB : IsPositivityPreservingQ B) (hAB : PointwiseDomQ A B) :
    ‖A‖ ≤ ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound A (norm_nonneg B) fun F => ?_
  have hAF_le : ‖A F‖ ≤ ‖B (absLp F)‖ := by
    have hsq : ‖A F‖ ^ 2 ≤ ‖B (absLp F)‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
        L2.inner_def, L2.inner_def]
      have hre1 : (∫ q, ⟪(A F : QSpace ι → ℂ) q, (A F : QSpace ι → ℂ) q⟫_ℂ ∂qMeasure ι).re =
          ∫ q, ‖(A F : QSpace ι → ℂ) q‖ ^ 2 ∂qMeasure ι := by
        have hc := (Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) (A F) (A F))).symm
        change Complex.reCLM (∫ q, _ ∂qMeasure ι) = _
        rw [hc]
        refine integral_congr_ae (Eventually.of_forall fun q => ?_)
        exact inner_self_eq_norm_sq (𝕜 := ℂ) ((A F : QSpace ι → ℂ) q)
      have hre2 : (∫ q, ⟪(B (absLp F) : QSpace ι → ℂ) q, (B (absLp F) : QSpace ι → ℂ) q⟫_ℂ ∂qMeasure ι).re =
          ∫ q, ‖(B (absLp F) : QSpace ι → ℂ) q‖ ^ 2 ∂qMeasure ι := by
        have hc := (Complex.reCLM.integral_comp_comm
          (L2.integrable_inner (𝕜 := ℂ) (B (absLp F)) (B (absLp F)))).symm
        change Complex.reCLM (∫ q, _ ∂qMeasure ι) = _
        rw [hc]
        refine integral_congr_ae (Eventually.of_forall fun q => ?_)
        exact inner_self_eq_norm_sq (𝕜 := ℂ) ((B (absLp F) : QSpace ι → ℂ) q)
      simp only [RCLike.re_to_complex]
      rw [hre1, hre2]
      have hint1 : Integrable (fun q => ‖(A F : QSpace ι → ℂ) q‖ ^ 2) (qMeasure ι) := by
        refine (Complex.reCLM.integrable_comp (L2.integrable_inner (𝕜 := ℂ) (A F) (A F))).congr
          (Eventually.of_forall fun q => ?_)
        exact inner_self_eq_norm_sq (𝕜 := ℂ) ((A F : QSpace ι → ℂ) q)
      have hint2 : Integrable (fun q => ‖(B (absLp F) : QSpace ι → ℂ) q‖ ^ 2) (qMeasure ι) := by
        refine (Complex.reCLM.integrable_comp
          (L2.integrable_inner (𝕜 := ℂ) (B (absLp F)) (B (absLp F)))).congr
          (Eventually.of_forall fun q => ?_)
        exact inner_self_eq_norm_sq (𝕜 := ℂ) ((B (absLp F) : QSpace ι → ℂ) q)
      refine integral_mono_ae hint1 hint2 ?_
      filter_upwards [hAB F] with q hq
      exact pow_le_pow_left₀ (norm_nonneg _) (hq.trans (Complex.re_le_norm _)) 2
    nlinarith [norm_nonneg (A F), norm_nonneg (B (absLp F))]
  calc ‖A F‖ ≤ ‖B (absLp F)‖ := hAF_le
    _ ≤ ‖B‖ * ‖absLp F‖ := B.le_opNorm (absLp F)
    _ = ‖B‖ * ‖F‖ := by rw [norm_absLp]

end LatticeDuality

/-! ### Section 2: `qSpaceEquiv`, Conjugation-Invariant Semigroups, and Diamagnetic Inequality -/

section FiberPositivityDiamagnetic

variable {ι ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]

/-- Fourier-rotated Wiener–Itô–Segal unitary equivalence
`qSpaceEquiv J b hb = wisEquiv J b hb ∘ fourierPhaseUnitary ℌ : FockSpace ℌ ≃ₗᵢ[ℂ] L²(QSpace ι)`.
In this representation, `e^{-i Φ(g)}` (`J.IsReal g`), `Γ(U)` (`U` commuting with `J`), and
`Γ(e^{-t ω})` (`ω` commuting with `J`) are all positivity preserving. -/
def qSpaceEquiv (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i) :
    FockSpace ℌ ≃ₗᵢ[ℂ] Lp ℂ 2 (qMeasure ι) :=
  (fourierPhaseUnitary ℌ).trans (wisEquiv J b hb)

/-- Conjugation of a bounded operator on `FockSpace ℌ` to `Lp ℂ 2 (qMeasure ι)` via `qSpaceEquiv`. -/
def conjQ (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (T : FockSpace ℌ →L[ℂ] FockSpace ℌ) :
    Lp ℂ 2 (qMeasure ι) →L[ℂ] Lp ℂ 2 (qMeasure ι) :=
  ((qSpaceEquiv J b hb).toLinearIsometry.toContinuousLinearMap.comp T).comp
    (qSpaceEquiv J b hb).symm.toLinearIsometry.toContinuousLinearMap

lemma conjQ_apply (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (T : FockSpace ℌ →L[ℂ] FockSpace ℌ) (F : Lp ℂ 2 (qMeasure ι)) :
    conjQ J b hb T F = qSpaceEquiv J b hb (T ((qSpaceEquiv J b hb).symm F)) := rfl

lemma conjQ_one (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i) :
    conjQ J b hb 1 = 1 := by
  ext1 F; simp [conjQ_apply]

lemma conjQ_comp (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (T₁ T₂ : FockSpace ℌ →L[ℂ] FockSpace ℌ) :
    conjQ J b hb (T₁.comp T₂) = (conjQ J b hb T₁).comp (conjQ J b hb T₂) := by
  ext1 F; simp [conjQ_apply]

lemma conjQ_pow (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (T : FockSpace ℌ →L[ℂ] FockSpace ℌ) (n : ℕ) :
    conjQ J b hb (T ^ n) = (conjQ J b hb T) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, conjQ_one]
  | succ n ih =>
    rw [pow_succ', pow_succ', ← ih]
    exact conjQ_comp J b hb T (T ^ n)

lemma conjQ_smul (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (c : ℂ) (T : FockSpace ℌ →L[ℂ] FockSpace ℌ) :
    conjQ J b hb (c • T) = c • conjQ J b hb T := by
  ext1 F; simp [conjQ_apply]

lemma norm_conjQ (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (T : FockSpace ℌ →L[ℂ] FockSpace ℌ) :
    ‖conjQ J b hb T‖ = ‖T‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun F => ?_
    rw [conjQ_apply, (qSpaceEquiv J b hb).norm_map]
    calc ‖T ((qSpaceEquiv J b hb).symm F)‖
        ≤ ‖T‖ * ‖(qSpaceEquiv J b hb).symm F‖ := T.le_opNorm _
      _ = ‖T‖ * ‖F‖ := by rw [(qSpaceEquiv J b hb).symm.norm_map]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (conjQ J b hb T)) fun ψ => ?_
    have h1 : ‖T ψ‖ = ‖conjQ J b hb T (qSpaceEquiv J b hb ψ)‖ := by
      rw [conjQ_apply, LinearIsometryEquiv.symm_apply_apply, (qSpaceEquiv J b hb).norm_map]
    rw [h1]
    calc ‖conjQ J b hb T (qSpaceEquiv J b hb ψ)‖
        ≤ ‖conjQ J b hb T‖ * ‖qSpaceEquiv J b hb ψ‖ := (conjQ J b hb T).le_opNorm _
      _ = ‖conjQ J b hb T‖ * ‖ψ‖ := by rw [(qSpaceEquiv J b hb).norm_map]

lemma qSpaceEquiv_vacuum (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ)
    (hb : ∀ i, J.toEquiv (b i) = b i) :
    qSpaceEquiv J b hb (vacuum ℌ) = wickExpFin (0 : ι →₀ ℂ) := by
  change wisEquiv J b hb (fourierPhaseUnitary ℌ (vacuum ℌ)) = _
  have hfv : fourierPhaseUnitary ℌ (vacuum ℌ) = vacuum ℌ := by
    rw [← expVec_zero, fourierPhaseUnitary, expVec_apply_secondQuantUnitary, map_zero]
  rw [hfv, wisEquiv_vacuum]

lemma qSpaceEquiv_vacuum_coeFn (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ)
    (hb : ∀ i, J.toEquiv (b i) = b i) :
    (qSpaceEquiv J b hb (vacuum ℌ) : QSpace ι → ℂ) =ᵐ[qMeasure ι] fun _ => 1 := by
  rw [qSpaceEquiv_vacuum]
  filter_upwards [wickExpFin_coeFn (0 : ι →₀ ℂ)] with q hq
  simp [hq, wickExpFinFun]

lemma isNonnegQ_qSpaceEquiv_vacuum (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ)
    (hb : ∀ i, J.toEquiv (b i) = b i) :
    IsNonnegQ (qSpaceEquiv J b hb (vacuum ℌ)) := by
  rw [qSpaceEquiv_vacuum, ← wisEquiv_vacuum J b hb]
  exact isNonnegQ_wisEquiv_vacuum J b hb

omit [CompleteSpace ℌ] in
/-- `fourierPhaseUnitary ℌ = Γ(i)` commutes with every second-quantized contraction `Γ(C)`. -/
lemma fourierPhaseUnitary_comm_secondQuantContraction
    (C : ℌ →L[ℂ] ℌ) (hC : ‖C‖ ≤ 1) (ψ : FockSpace ℌ) :
    fourierPhaseUnitary ℌ (secondQuantContraction C hC ψ) =
      secondQuantContraction C hC (fourierPhaseUnitary ℌ ψ) := by
  have hclm :
      (fourierPhaseUnitary ℌ).toLinearIsometry.toContinuousLinearMap.comp
        (secondQuantContraction C hC) =
      (secondQuantContraction C hC).comp
        (fourierPhaseUnitary ℌ).toLinearIsometry.toContinuousLinearMap := by
    refine ext_expVec fun f => ?_
    change fourierPhaseUnitary ℌ (secondQuantContraction C hC (expVec f)) =
      secondQuantContraction C hC (fourierPhaseUnitary ℌ (expVec f))
    rw [expVec_apply_secondQuantContraction, fourierPhaseUnitary,
      expVec_apply_secondQuantUnitary, expVec_apply_secondQuantUnitary,
      expVec_apply_secondQuantContraction, phaseUnitary_apply, phaseUnitary_apply, map_smul]
  exact congrArg (fun L => L ψ) hclm

/-- In `qSpaceEquiv`, `Γ(C)` preserves `IsNonnegQ` whenever `C` is a contraction commuting with `J`. -/
lemma isPositivityPreservingQ_conjQ_secondQuantContraction
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    {C : ℌ →L[ℂ] ℌ} (hC : ‖C‖ ≤ 1) (hC_real : ∀ x, C (J.toEquiv x) = J.toEquiv (C x)) :
    IsPositivityPreservingQ (conjQ J b hb (secondQuantContraction C hC)) := by
  intro F hF
  change IsNonnegQ (wisEquiv J b hb (fourierPhaseUnitary ℌ
    (secondQuantContraction C hC ((fourierPhaseUnitary ℌ).symm ((wisEquiv J b hb).symm F)))))
  rw [fourierPhaseUnitary_comm_secondQuantContraction, LinearIsometryEquiv.apply_symm_apply]
  exact wisEquiv_secondQuantContraction_positivityPreserving J b hb J b hb hC hC_real F hF

/-- In `qSpaceEquiv`, `Γ(U)` preserves `IsNonnegQ` whenever `U` is a unitary commuting with `J`. -/
lemma isPositivityPreservingQ_conjQ_secondQuantUnitary
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    {U : ℌ ≃ₗᵢ[ℂ] ℌ} (hU_real : ∀ x, U (J.toEquiv x) = J.toEquiv (U x)) :
    IsPositivityPreservingQ (conjQ J b hb (secondQuantUnitary U).toLinearIsometry.toContinuousLinearMap) := by
  have hU_norm : ‖U.toLinearIsometry.toContinuousLinearMap‖ ≤ 1 :=
    U.toLinearIsometry.norm_toContinuousLinearMap_le
  have hEq : (secondQuantUnitary U).toLinearIsometry.toContinuousLinearMap =
      secondQuantContraction U.toLinearIsometry.toContinuousLinearMap hU_norm := by
    refine ext_expVec fun f => ?_
    change secondQuantUnitary U (expVec f) =
      secondQuantContraction U.toLinearIsometry.toContinuousLinearMap hU_norm (expVec f)
    rw [expVec_apply_secondQuantUnitary, expVec_apply_secondQuantContraction]
    rfl
  rw [hEq]
  exact isPositivityPreservingQ_conjQ_secondQuantContraction J b hb hU_norm hU_real

/-- In `qSpaceEquiv`, `e^{-i Φ(g)}` preserves `IsNonnegQ` for every `J`-real `g : ℌ`. -/
lemma isPositivityPreservingQ_conjQ_expField_neg_one
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    {g : ℌ} (hg : J.IsReal g) :
    IsPositivityPreservingQ (conjQ J b hb (expField (-1) g).toLinearIsometry.toContinuousLinearMap) := by
  intro F hF
  exact wisEquiv_fourierPhase_expField_positivityPreserving J b hb 1 hg F hF

/-- View a conjugation `J : Conjugation ℌ` as an `ℝ`-linear continuous operator `ℌ →L[ℝ] ℌ`. -/
def conjugationRealCLM (J : Conjugation ℌ) : ℌ →L[ℝ] ℌ :=
  LinearMap.mkContinuous
    { toFun := J.toEquiv
      map_add' := J.toEquiv.map_add
      map_smul' := fun r x => by
        change J.toEquiv (r • x) = r • J.toEquiv x
        rw [← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal, Complex.coe_smul] }
    1 (fun x => by simp)

/-- **Conjugation invariance of heat semigroups**: if a semibounded self-adjoint operator `T`
commutes with an antiunitary involution `J`, then `expNegSemigroup T hB t` commutes with `J`
for every `t ≥ 0`. -/
theorem expNegSemigroup_comm_conjugation
    (T : SelfAdjointOperator ℌ) (hB : T.toPMap.BddBelow) (J : Conjugation ℌ)
    (hdom : ∀ x ∈ T.toPMap.domain, J.toEquiv x ∈ T.toPMap.domain)
    (hcomm : ∀ x : T.toPMap.domain,
      T.toPMap ⟨J.toEquiv x.1, hdom x.1 x.2⟩ = J.toEquiv (T.toPMap x))
    {t : ℝ} (ht : 0 ≤ t) (x : ℌ) :
    expNegSemigroup T hB t (J.toEquiv x) = J.toEquiv (expNegSemigroup T hB t x) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [expNegSemigroup_zero]
  · refine ext_inner_left ℂ fun z => ?_
    let u : ℝ → ℌ := fun s => expNegSemigroup T hB (t - s) z
    let v : ℝ → ℌ := fun s => J.toEquiv (expNegSemigroup T hB s x)
    let φ : ℝ → ℂ := fun s => ⟪u s, v s⟫_ℂ
    have hcont_u : ContinuousOn u (Set.Icc 0 t) :=
      (expNegSemigroup_continuousOn T hB z).comp
        (continuous_const.sub continuous_id).continuousOn
        (fun s hs => Set.mem_Ici.mpr (sub_nonneg.mpr hs.2))
    have hcont_v : ContinuousOn v (Set.Icc 0 t) :=
      (conjugationRealCLM J).continuous.comp_continuousOn
        ((expNegSemigroup_continuousOn T hB x).mono fun s hs => Set.mem_Ici.mpr hs.1)
    have hcont_φ : ContinuousOn φ (Set.Icc 0 t) := hcont_u.inner hcont_v
    -- Define the continuous `ℝ`-bilinear form `(a, b) ↦ ⟪a, b⟫_ℂ` for the product rule.
    let B_inner : ℌ →L[ℝ] ℌ →L[ℝ] ℂ :=
      LinearMap.mkContinuous₂
        { toFun := fun a =>
            { toFun := fun b => ⟪a, b⟫_ℂ
              map_add' := fun b₁ b₂ => inner_add_right a b₁ b₂
              map_smul' := fun r b => by
                change ⟪a, r • b⟫_ℂ = r • ⟪a, b⟫_ℂ
                rw [← Complex.coe_smul, inner_smul_right, Complex.real_smul] }
          map_add' := fun a₁ a₂ => by ext b; exact inner_add_left a₁ a₂ b
          map_smul' := fun r a => by
            ext b
            change ⟪r • a, b⟫_ℂ = r • ⟪a, b⟫_ℂ
            rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, Complex.real_smul] }
        1 (fun a b => by simpa using norm_inner_le_norm a b)
    have hderiv0 : ∀ s ∈ Set.Ioo 0 t, HasDerivAt φ 0 s := by
      intro s hs
      have hts : 0 < t - s := sub_pos.mpr hs.2
      have hu_deriv : HasDerivAt u (T.toPMap ⟨u s, expNegSemigroup_maps_into_domain T hB hts z⟩) s := by
        have h1 := expNegSemigroup_hasDerivAt_of_pos T hB hts z
        have h2 : HasDerivAt (fun r : ℝ => t - r) (-1) s := by
          simpa using (hasDerivAt_const s t).fun_sub (hasDerivAt_id s)
        have h3 := HasDerivAt.scomp s h1 h2
        have h3' : HasDerivAt u ((-1 : ℝ) • (-T.toPMap ⟨u s, expNegSemigroup_maps_into_domain T hB hts z⟩)) s :=
          h3
        simpa [neg_smul, one_smul] using h3'
      have hv_deriv : HasDerivAt v
          (-T.toPMap ⟨v s, hdom _ (expNegSemigroup_maps_into_domain T hB hs.1 x)⟩) s := by
        have h1 := expNegSemigroup_hasDerivAt_of_pos T hB hs.1 x
        have h2 : HasDerivAt v
            (conjugationRealCLM J (-T.toPMap ⟨expNegSemigroup T hB s x,
              expNegSemigroup_maps_into_domain T hB hs.1 x⟩)) s :=
          (conjugationRealCLM J).hasFDerivAt.comp_hasDerivAt s h1
        have hval : conjugationRealCLM J (-T.toPMap ⟨expNegSemigroup T hB s x,
              expNegSemigroup_maps_into_domain T hB hs.1 x⟩) =
            -T.toPMap ⟨v s, hdom _ (expNegSemigroup_maps_into_domain T hB hs.1 x)⟩ := by
          change J.toEquiv (-T.toPMap ⟨expNegSemigroup T hB s x, _⟩) =
            -T.toPMap ⟨J.toEquiv (expNegSemigroup T hB s x), _⟩
          rw [map_neg, ← hcomm]
        rwa [hval] at h2
      have hprod : HasDerivAt φ
          (B_inner (T.toPMap ⟨u s, expNegSemigroup_maps_into_domain T hB hts z⟩) (v s) +
            B_inner (u s) (-T.toPMap ⟨v s, hdom _ (expNegSemigroup_maps_into_domain T hB hs.1 x)⟩)) s :=
        (B_inner.hasFDerivAt.comp_hasDerivAt s hu_deriv).clm_apply hv_deriv
      have hzero : B_inner (T.toPMap ⟨u s, expNegSemigroup_maps_into_domain T hB hts z⟩) (v s) +
          B_inner (u s) (-T.toPMap ⟨v s, hdom _ (expNegSemigroup_maps_into_domain T hB hs.1 x)⟩) = 0 := by
        change ⟪T.toPMap ⟨u s, expNegSemigroup_maps_into_domain T hB hts z⟩, v s⟫_ℂ +
          ⟪u s, -T.toPMap ⟨v s, hdom _ (expNegSemigroup_maps_into_domain T hB hs.1 x)⟩⟫_ℂ = 0
        rw [inner_neg_right,
          isSelfAdjoint_isSymmetric T.isSelfAdjoint
            ⟨u s, expNegSemigroup_maps_into_domain T hB hts z⟩
            ⟨v s, hdom _ (expNegSemigroup_maps_into_domain T hB hs.1 x)⟩,
          add_neg_cancel]
      rwa [hzero] at hprod
    have hconst_Ioo : ∀ s ∈ Set.Ioo 0 t, φ s = φ (t / 2) := fun s hs =>
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun r hr => (hderiv0 r hr).differentiableAt.differentiableWithinAt)
        (fun r hr => (hderiv0 r hr).deriv) hs ⟨by linarith, by linarith⟩
    have h0_eq_mid : φ 0 = φ (t / 2) := by
      have hlim1 : Tendsto φ (nhdsWithin 0 (Set.Ioo 0 t)) (nhds (φ 0)) :=
        (hcont_φ 0 (Set.left_mem_Icc.mpr ht)).mono_left
          (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)
      have hlim2 : Tendsto φ (nhdsWithin 0 (Set.Ioo 0 t)) (nhds (φ (t / 2))) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with s hs
          exact (hconst_Ioo s hs).symm)
      have : (nhdsWithin (0 : ℝ) (Set.Ioo 0 t)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo ht_pos.ne]; exact Set.left_mem_Icc.mpr ht)
      exact tendsto_nhds_unique hlim1 hlim2
    have ht_eq_mid : φ t = φ (t / 2) := by
      have hlim1 : Tendsto φ (nhdsWithin t (Set.Ioo 0 t)) (nhds (φ t)) :=
        (hcont_φ t (Set.right_mem_Icc.mpr ht)).mono_left
          (nhdsWithin_mono t Set.Ioo_subset_Icc_self)
      have hlim2 : Tendsto φ (nhdsWithin t (Set.Ioo 0 t)) (nhds (φ (t / 2))) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with s hs
          exact (hconst_Ioo s hs).symm)
      have : (nhdsWithin t (Set.Ioo 0 t)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo ht_pos.ne]; exact Set.right_mem_Icc.mpr ht)
      exact tendsto_nhds_unique hlim1 hlim2
    have hconst : φ 0 = φ t := h0_eq_mid.trans ht_eq_mid.symm
    have h0_eq : φ 0 = ⟪z, expNegSemigroup T hB t (J.toEquiv x)⟫_ℂ := by
      dsimp only [φ, u, v]
      rw [sub_zero, expNegSemigroup_zero, one_apply_eq_self]
      have hsa := expNegSemigroup_isSelfAdjoint T hB t
      exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa z (J.toEquiv x)
    have ht_eq : φ t = ⟪z, J.toEquiv (expNegSemigroup T hB t x)⟫_ℂ := by
      dsimp only [φ, u, v]
      rw [sub_self, expNegSemigroup_zero, one_apply_eq_self]
    rw [← h0_eq, ← ht_eq]
    exact hconst

/-- Reality compatibility of `ChernoffFiberData D` with respect to an antiunitary involution `J`. -/
structure RealChernoffData {d : ℕ} (D : ChernoffFiberData d ℌ) (J : Conjugation ℌ) where
  ω_dom_conj : ∀ x ∈ D.ω.toPMap.domain, J.toEquiv x ∈ D.ω.toPMap.domain
  ω_comm_conj : ∀ x : D.ω.toPMap.domain,
    D.ω.toPMap ⟨J.toEquiv x.1, ω_dom_conj x.1 x.2⟩ = J.toEquiv (D.ω.toPMap x)
  shiftU_comm_conj : ∀ (z : Fin d → ℝ) (x : ℌ),
    D.shiftU z (J.toEquiv x) = J.toEquiv (D.shiftU z x)
  u_real : ∀ μ : Fin d, J.IsReal (D.u μ)

namespace RealChernoffData

variable {d : ℕ} {D : ChernoffFiberData d ℌ} {J : Conjugation ℌ}

lemma chernoffCoupling_isReal (hR : RealChernoffData D J) (z : Fin d → ℝ) :
    J.IsReal (D.chernoffCoupling z) := by
  change J.toEquiv (D.chernoffCoupling z) = D.chernoffCoupling z
  simp only [ChernoffFiberData.chernoffCoupling, map_smulₛₗ, Complex.conj_ofReal, map_sum,
    map_add]
  congr 1
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [hR.u_real μ, ← hR.shiftU_comm_conj z (D.u μ), hR.u_real μ]

lemma isPositivityPreservingQ_chernoffKernel_zero (hR : RealChernoffData D J)
    (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i) (z : Fin d → ℝ) :
    IsPositivityPreservingQ
      (conjQ J b hb (D.chernoffKernel 0 z).toLinearIsometry.toContinuousLinearMap) := by
  have hK0 : (D.chernoffKernel 0 z).toLinearIsometry.toContinuousLinearMap =
      (expField (-1) (D.chernoffCoupling z)).toLinearIsometry.toContinuousLinearMap.comp
        (secondQuantUnitary (D.shiftU z)).toLinearIsometry.toContinuousLinearMap := by
    ext1 ψ
    change D.chernoffKernel 0 z ψ =
      expField (-1) (D.chernoffCoupling z) (secondQuantUnitary (D.shiftU z) ψ)
    rw [D.chernoffKernel_apply]
    simp
  rw [hK0, conjQ_comp]
  exact (isPositivityPreservingQ_conjQ_expField_neg_one J b hb (hR.chernoffCoupling_isReal z)).comp
    (isPositivityPreservingQ_conjQ_secondQuantUnitary J b hb (hR.shiftU_comm_conj z))

lemma pointwiseDomQ_chernoffKernel (hR : RealChernoffData D J)
    (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i) (P z : Fin d → ℝ) :
    PointwiseDomQ
      (conjQ J b hb (D.chernoffKernel P z).toLinearIsometry.toContinuousLinearMap)
      (conjQ J b hb (D.chernoffKernel 0 z).toLinearIsometry.toContinuousLinearMap) := by
  let ζ : ℂ := Complex.exp (Complex.I * ((∑ μ : Fin d, P μ * z μ : ℝ) : ℂ))
  have hζ : ‖ζ‖ = 1 := by
    dsimp only [ζ]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hKP : (D.chernoffKernel P z).toLinearIsometry.toContinuousLinearMap =
      ζ • (D.chernoffKernel 0 z).toLinearIsometry.toContinuousLinearMap := by
    ext1 ψ
    change D.chernoffKernel P z ψ = ζ • D.chernoffKernel 0 z ψ
    rw [D.chernoffKernel_apply, D.chernoffKernel_apply]
    simp [ζ]
  rw [hKP, conjQ_smul]
  exact pointwiseDomQ_smul_phase (hR.isPositivityPreservingQ_chernoffKernel_zero b hb z)
    (pointwiseDomQ_self (hR.isPositivityPreservingQ_chernoffKernel_zero b hb z)) hζ

lemma isPositivityPreservingQ_chernoffQOp_zero (hR : RealChernoffData D J)
    (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i) (τ : ℝ) :
    IsPositivityPreservingQ (conjQ J b hb (D.chernoffQOp 0 τ)) := by
  intro F hF
  rw [isNonnegQ_iff_forall_inner]
  intro G hG
  rw [conjQ_apply, D.chernoffQOp_apply]
  have hInt := D.integrable_chernoffKernel_apply 0 τ ((qSpaceEquiv J b hb).symm F)
  have hcomm : qSpaceEquiv J b hb
      (∫ w, D.chernoffKernel 0 (fun μ => Real.sqrt (D.c * max τ 0) * w μ)
        ((qSpaceEquiv J b hb).symm F) ∂stdGaussPi d) =
      ∫ w, conjQ J b hb
        (D.chernoffKernel 0 (fun μ => Real.sqrt (D.c * max τ 0) * w μ)).toLinearIsometry.toContinuousLinearMap F
        ∂stdGaussPi d :=
    ((qSpaceEquiv J b hb).toLinearIsometry.toContinuousLinearMap.integral_comp_comm hInt).symm
  rw [hcomm]
  have hIntQ : Integrable (fun w => conjQ J b hb
      (D.chernoffKernel 0 (fun μ => Real.sqrt (D.c * max τ 0) * w μ)).toLinearIsometry.toContinuousLinearMap F)
      (stdGaussPi d) :=
    (qSpaceEquiv J b hb).toLinearIsometry.toContinuousLinearMap.integrable_comp hInt
  have hinner : ⟪G, ∫ w, conjQ J b hb
      (D.chernoffKernel 0 (fun μ => Real.sqrt (D.c * max τ 0) * w μ)).toLinearIsometry.toContinuousLinearMap F
      ∂stdGaussPi d⟫_ℂ =
      ∫ w, ⟪G, conjQ J b hb
        (D.chernoffKernel 0 (fun μ => Real.sqrt (D.c * max τ 0) * w μ)).toLinearIsometry.toContinuousLinearMap F⟫_ℂ
        ∂stdGaussPi d :=
    ((innerSL ℂ G).integral_comp_comm hIntQ).symm
  rw [hinner]
  have hpt : ∀ w : Fin d → ℝ, 0 ≤ (⟪G, conjQ J b hb
      (D.chernoffKernel 0 (fun μ => Real.sqrt (D.c * max τ 0) * w μ)).toLinearIsometry.toContinuousLinearMap F⟫_ℂ).re ∧
      (⟪G, conjQ J b hb
      (D.chernoffKernel 0 (fun μ => Real.sqrt (D.c * max τ 0) * w μ)).toLinearIsometry.toContinuousLinearMap F⟫_ℂ).im = 0 :=
    fun w => (isNonnegQ_iff_forall_inner _).mp
      (hR.isPositivityPreservingQ_chernoffKernel_zero b hb _ F hF) G hG
  have hIntIn : Integrable (fun w => ⟪G, conjQ J b hb
      (D.chernoffKernel 0 (fun μ => Real.sqrt (D.c * max τ 0) * w μ)).toLinearIsometry.toContinuousLinearMap F⟫_ℂ)
      (stdGaussPi d) :=
    (innerSL ℂ G).integrable_comp hIntQ
  constructor
  · have hre := (Complex.reCLM.integral_comp_comm hIntIn).symm
    change 0 ≤ Complex.reCLM (∫ w, _ ∂stdGaussPi d)
    rw [hre]
    exact integral_nonneg fun w => (hpt w).1
  · have him := (Complex.imCLM.integral_comp_comm hIntIn).symm
    change Complex.imCLM (∫ w, _ ∂stdGaussPi d) = 0
    rw [him]
    have h0 : (fun w : Fin d → ℝ => (⟪G, conjQ J b hb
      (D.chernoffKernel 0 (fun μ => Real.sqrt (D.c * max τ 0) * w μ)).toLinearIsometry.toContinuousLinearMap F⟫_ℂ).im) =
      fun _ => 0 := funext fun w => (hpt w).2
    change ∫ w : Fin d → ℝ, (⟪G, conjQ J b hb
      (D.chernoffKernel 0 (fun μ => Real.sqrt (D.c * max τ 0) * w μ)).toLinearIsometry.toContinuousLinearMap F⟫_ℂ).im
      ∂stdGaussPi d = 0
    rw [h0]
    simp

lemma pointwiseDomQ_chernoffQOp (hR : RealChernoffData D J)
    (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i) (P : Fin d → ℝ) (τ : ℝ) :
    PointwiseDomQ (conjQ J b hb (D.chernoffQOp P τ)) (conjQ J b hb (D.chernoffQOp 0 τ)) := by
  rw [pointwiseDomQ_iff_forall_inner (hR.isPositivityPreservingQ_chernoffQOp_zero b hb τ)]
  intro F G hG
  have hIntP := D.integrable_chernoffKernel_apply P τ ((qSpaceEquiv J b hb).symm F)
  have hInt0 := D.integrable_chernoffKernel_apply 0 τ ((qSpaceEquiv J b hb).symm (absLp F))
  have hIntQP : Integrable (fun w => conjQ J b hb
      (D.chernoffKernel P (fun μ => Real.sqrt (D.c * max τ 0) * w μ)).toLinearIsometry.toContinuousLinearMap F)
      (stdGaussPi d) :=
    (qSpaceEquiv J b hb).toLinearIsometry.toContinuousLinearMap.integrable_comp hIntP
  have hIntQ0 : Integrable (fun w => conjQ J b hb
      (D.chernoffKernel 0 (fun μ => Real.sqrt (D.c * max τ 0) * w μ)).toLinearIsometry.toContinuousLinearMap (absLp F))
      (stdGaussPi d) :=
    (qSpaceEquiv J b hb).toLinearIsometry.toContinuousLinearMap.integrable_comp hInt0
  have hLP : ⟪G, conjQ J b hb (D.chernoffQOp P τ) F⟫_ℂ =
      ∫ w, ⟪G, conjQ J b hb
        (D.chernoffKernel P (fun μ => Real.sqrt (D.c * max τ 0) * w μ)).toLinearIsometry.toContinuousLinearMap F⟫_ℂ
        ∂stdGaussPi d := by
    rw [conjQ_apply, D.chernoffQOp_apply]
    have hc : qSpaceEquiv J b hb (∫ w, D.chernoffKernel P
        (fun μ => Real.sqrt (D.c * max τ 0) * w μ) ((qSpaceEquiv J b hb).symm F) ∂stdGaussPi d) =
        ∫ w, conjQ J b hb
          (D.chernoffKernel P (fun μ => Real.sqrt (D.c * max τ 0) * w μ)).toLinearIsometry.toContinuousLinearMap F
          ∂stdGaussPi d :=
      ((qSpaceEquiv J b hb).toLinearIsometry.toContinuousLinearMap.integral_comp_comm hIntP).symm
    rw [hc]
    exact ((innerSL ℂ G).integral_comp_comm hIntQP).symm
  have hL0 : (⟪G, conjQ J b hb (D.chernoffQOp 0 τ) (absLp F)⟫_ℂ).re =
      ∫ w, (⟪G, conjQ J b hb
        (D.chernoffKernel 0 (fun μ => Real.sqrt (D.c * max τ 0) * w μ)).toLinearIsometry.toContinuousLinearMap
          (absLp F)⟫_ℂ).re ∂stdGaussPi d := by
    rw [conjQ_apply, D.chernoffQOp_apply]
    have hc : qSpaceEquiv J b hb (∫ w, D.chernoffKernel 0
        (fun μ => Real.sqrt (D.c * max τ 0) * w μ) ((qSpaceEquiv J b hb).symm (absLp F)) ∂stdGaussPi d) =
        ∫ w, conjQ J b hb
          (D.chernoffKernel 0 (fun μ => Real.sqrt (D.c * max τ 0) * w μ)).toLinearIsometry.toContinuousLinearMap
            (absLp F) ∂stdGaussPi d :=
      ((qSpaceEquiv J b hb).toLinearIsometry.toContinuousLinearMap.integral_comp_comm hInt0).symm
    have hinner0 : ⟪G, ∫ w, conjQ J b hb
        (D.chernoffKernel 0 (fun μ => Real.sqrt (D.c * max τ 0) * w μ)).toLinearIsometry.toContinuousLinearMap
          (absLp F) ∂stdGaussPi d⟫_ℂ =
        ∫ w, ⟪G, conjQ J b hb
          (D.chernoffKernel 0 (fun μ => Real.sqrt (D.c * max τ 0) * w μ)).toLinearIsometry.toContinuousLinearMap
            (absLp F)⟫_ℂ ∂stdGaussPi d :=
      ((innerSL ℂ G).integral_comp_comm hIntQ0).symm
    rw [hc, hinner0]
    exact (Complex.reCLM.integral_comp_comm ((innerSL ℂ G).integrable_comp hIntQ0)).symm
  rw [hLP, hL0]
  calc ‖∫ w, ⟪G, conjQ J b hb
          (D.chernoffKernel P (fun μ => Real.sqrt (D.c * max τ 0) * w μ)).toLinearIsometry.toContinuousLinearMap F⟫_ℂ
          ∂stdGaussPi d‖
      ≤ ∫ w, ‖⟪G, conjQ J b hb
          (D.chernoffKernel P (fun μ => Real.sqrt (D.c * max τ 0) * w μ)).toLinearIsometry.toContinuousLinearMap F⟫_ℂ‖
          ∂stdGaussPi d := norm_integral_le_integral_norm _
    _ ≤ ∫ w, (⟪G, conjQ J b hb
          (D.chernoffKernel 0 (fun μ => Real.sqrt (D.c * max τ 0) * w μ)).toLinearIsometry.toContinuousLinearMap
            (absLp F)⟫_ℂ).re ∂stdGaussPi d := by
        refine integral_mono ((innerSL ℂ G).integrable_comp hIntQP).norm
          (Complex.reCLM.integrable_comp ((innerSL ℂ G).integrable_comp hIntQ0)) fun w => ?_
        exact (pointwiseDomQ_iff_forall_inner
          (hR.isPositivityPreservingQ_chernoffKernel_zero b hb _)).mp
          (hR.pointwiseDomQ_chernoffKernel b hb P _) F G hG

lemma isPositivityPreservingQ_chernoffHalfHeat (hR : RealChernoffData D J)
    (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i) (τ : ℝ) :
    IsPositivityPreservingQ (conjQ J b hb (D.chernoffHalfHeat τ)) := by
  dsimp only [ChernoffFiberData.chernoffHalfHeat]
  refine isPositivityPreservingQ_conjQ_secondQuantContraction J b hb _ fun x => ?_
  exact expNegSemigroup_comm_conjugation D.ω ⟨0, D.hω_nonneg⟩ J hR.ω_dom_conj hR.ω_comm_conj
    (by positivity) x

lemma isPositivityPreservingQ_chernoffStep_zero (hR : RealChernoffData D J)
    (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i) (τ : ℝ) :
    IsPositivityPreservingQ (conjQ J b hb (D.chernoffStep 0 τ)) := by
  dsimp only [ChernoffFiberData.chernoffStep]
  rw [conjQ_comp, conjQ_comp]
  exact (hR.isPositivityPreservingQ_chernoffHalfHeat b hb τ).comp
    ((hR.isPositivityPreservingQ_chernoffQOp_zero b hb τ).comp
      (hR.isPositivityPreservingQ_chernoffHalfHeat b hb τ))

lemma pointwiseDomQ_chernoffStep (hR : RealChernoffData D J)
    (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i) (P : Fin d → ℝ) (τ : ℝ) :
    PointwiseDomQ (conjQ J b hb (D.chernoffStep P τ)) (conjQ J b hb (D.chernoffStep 0 τ)) := by
  dsimp only [ChernoffFiberData.chernoffStep]
  rw [conjQ_comp, conjQ_comp, conjQ_comp, conjQ_comp]
  have hH := hR.isPositivityPreservingQ_chernoffHalfHeat b hb τ
  have hQ0 := hR.isPositivityPreservingQ_chernoffQOp_zero b hb τ
  exact pointwiseDomQ_comp hH (hQ0.comp hH) (pointwiseDomQ_self hH)
    (pointwiseDomQ_comp hQ0 hH (hR.pointwiseDomQ_chernoffQOp b hb P τ) (pointwiseDomQ_self hH))

/-- **Positivity preservation of the `P = 0` fiber heat semigroup**:
`e^{-t H_0}` is positivity preserving in the Fourier-rotated Q-space representation `qSpaceEquiv`. -/
theorem isPositivityPreservingQ_expNegSemigroup_fiber_zero
    (hR : RealChernoffData D J) (hku : D.HasChernoffCouplingDeriv)
    (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (H_0 : SelfAdjointOperator (FockSpace ℌ)) (hH0_nn : H_0.toPMap.IsSemiboundedBelow 0)
    (V : Submodule ℂ ℌ)
    (hcore0 : H_0.toPMap.HasCore (Submodule.span ℂ {ψ : FockSpace ℌ | ∃ h : V, ψ = expVec (h : ℌ)}))
    (hv : ∀ h : V, D.SmoothChernoffVec hku (h : ℌ))
    (hH0_apply : ∀ h : V,
      H_0.toPMap ⟨expVec (h : ℌ), hcore0.1 (Submodule.subset_span ⟨h, rfl⟩)⟩ =
        D.fiberGeneratorExpVec hku 0 (hv h))
    {t : ℝ} (ht : 0 ≤ t) :
    IsPositivityPreservingQ (conjQ J b hb (expNegSemigroup H_0 ⟨0, hH0_nn⟩ t)) := by
  have hch := D.tendsto_chernoff_fiber hku 0 H_0 hH0_nn V hcore0 hv hH0_apply t ht
  refine IsPositivityPreservingQ.of_tendsto
    (T_n := fun n => conjQ J b hb ((D.chernoffStep 0 (t / (n : ℝ))) ^ n))
    (fun n => by rw [conjQ_pow]; exact (hR.isPositivityPreservingQ_chernoffStep_zero b hb _).pow n)
    fun F => ?_
  have h1 := (qSpaceEquiv J b hb).continuous.continuousAt.tendsto.comp
    (hch ((qSpaceEquiv J b hb).symm F))
  exact h1

/-- **Pointwise Diamagnetic Semigroup Domination**:
for every `P : Fin d → ℝ` and `t ≥ 0`, `|e^{-t H_P} F| ≤ e^{-t H_0} |F|` a.e. in Q-space. -/
theorem diamagnetic_semigroup_bound
    (hR : RealChernoffData D J) (hku : D.HasChernoffCouplingDeriv)
    (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (P : Fin d → ℝ)
    (H_P H_0 : SelfAdjointOperator (FockSpace ℌ))
    (hHP_nn : H_P.toPMap.IsSemiboundedBelow 0) (hH0_nn : H_0.toPMap.IsSemiboundedBelow 0)
    (V : Submodule ℂ ℌ)
    (hcoreP : H_P.toPMap.HasCore (Submodule.span ℂ {ψ : FockSpace ℌ | ∃ h : V, ψ = expVec (h : ℌ)}))
    (hcore0 : H_0.toPMap.HasCore (Submodule.span ℂ {ψ : FockSpace ℌ | ∃ h : V, ψ = expVec (h : ℌ)}))
    (hv : ∀ h : V, D.SmoothChernoffVec hku (h : ℌ))
    (hHP_apply : ∀ h : V,
      H_P.toPMap ⟨expVec (h : ℌ), hcoreP.1 (Submodule.subset_span ⟨h, rfl⟩)⟩ =
        D.fiberGeneratorExpVec hku P (hv h))
    (hH0_apply : ∀ h : V,
      H_0.toPMap ⟨expVec (h : ℌ), hcore0.1 (Submodule.subset_span ⟨h, rfl⟩)⟩ =
        D.fiberGeneratorExpVec hku 0 (hv h))
    {t : ℝ} (ht : 0 ≤ t) :
    PointwiseDomQ
      (conjQ J b hb (expNegSemigroup H_P ⟨0, hHP_nn⟩ t))
      (conjQ J b hb (expNegSemigroup H_0 ⟨0, hH0_nn⟩ t)) := by
  have hchP := D.tendsto_chernoff_fiber hku P H_P hHP_nn V hcoreP hv hHP_apply t ht
  have hch0 := D.tendsto_chernoff_fiber hku 0 H_0 hH0_nn V hcore0 hv hH0_apply t ht
  refine pointwiseDomQ_of_tendsto
    (A_n := fun n => conjQ J b hb ((D.chernoffStep P (t / (n : ℝ))) ^ n))
    (B_n := fun n => conjQ J b hb ((D.chernoffStep 0 (t / (n : ℝ))) ^ n))
    (fun n => by rw [conjQ_pow]; exact (hR.isPositivityPreservingQ_chernoffStep_zero b hb _).pow n)
    (fun n => by
      rw [conjQ_pow, conjQ_pow]
      exact pointwiseDomQ_pow (hR.isPositivityPreservingQ_chernoffStep_zero b hb _)
        (hR.pointwiseDomQ_chernoffStep b hb P _) n)
    (fun F => (qSpaceEquiv J b hb).continuous.continuousAt.tendsto.comp
      (hchP ((qSpaceEquiv J b hb).symm F)))
    (fun F => (qSpaceEquiv J b hb).continuous.continuousAt.tendsto.comp
      (hch0 ((qSpaceEquiv J b hb).symm F)))

/-- Operator-norm diamagnetic semigroup bound `‖e^{-t H_P}‖ ≤ ‖e^{-t H_0}‖`. -/
theorem opNorm_expNegSemigroup_fiber_le_zero
    (hR : RealChernoffData D J) (hku : D.HasChernoffCouplingDeriv)
    (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (P : Fin d → ℝ)
    (H_P H_0 : SelfAdjointOperator (FockSpace ℌ))
    (hHP_nn : H_P.toPMap.IsSemiboundedBelow 0) (hH0_nn : H_0.toPMap.IsSemiboundedBelow 0)
    (V : Submodule ℂ ℌ)
    (hcoreP : H_P.toPMap.HasCore (Submodule.span ℂ {ψ : FockSpace ℌ | ∃ h : V, ψ = expVec (h : ℌ)}))
    (hcore0 : H_0.toPMap.HasCore (Submodule.span ℂ {ψ : FockSpace ℌ | ∃ h : V, ψ = expVec (h : ℌ)}))
    (hv : ∀ h : V, D.SmoothChernoffVec hku (h : ℌ))
    (hHP_apply : ∀ h : V,
      H_P.toPMap ⟨expVec (h : ℌ), hcoreP.1 (Submodule.subset_span ⟨h, rfl⟩)⟩ =
        D.fiberGeneratorExpVec hku P (hv h))
    (hH0_apply : ∀ h : V,
      H_0.toPMap ⟨expVec (h : ℌ), hcore0.1 (Submodule.subset_span ⟨h, rfl⟩)⟩ =
        D.fiberGeneratorExpVec hku 0 (hv h))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖expNegSemigroup H_P ⟨0, hHP_nn⟩ t‖ ≤ ‖expNegSemigroup H_0 ⟨0, hH0_nn⟩ t‖ := by
  rw [← norm_conjQ J b hb (expNegSemigroup H_P ⟨0, hHP_nn⟩ t),
    ← norm_conjQ J b hb (expNegSemigroup H_0 ⟨0, hH0_nn⟩ t)]
  exact pointwiseDomQ_opNorm_le
    (hR.isPositivityPreservingQ_expNegSemigroup_fiber_zero hku b hb H_0 hH0_nn V hcore0 hv hH0_apply ht)
    (hR.diamagnetic_semigroup_bound hku b hb P H_P H_0 hHP_nn hH0_nn V hcoreP hcore0 hv hHP_apply hH0_apply ht)

end RealChernoffData

private lemma continuous_expNegFun_aux {a t : ℝ} (ht : 0 < t) :
    Continuous (expNegFun a t) := by
  refine continuous_iff_continuousAt.mpr fun r => ?_
  by_cases hr : 0 < r
  · have hopen : Set.Ioi (0 : ℝ) ∈ nhds r := isOpen_Ioi.mem_nhds hr
    have hcont : ContinuousAt (fun x : ℝ => Real.exp (-t * (a + x⁻¹))) r :=
      (Real.continuous_exp.continuousAt).comp
        (continuousAt_const.mul (continuousAt_const.add (continuousAt_inv₀ hr.ne')))
    refine hcont.congr ?_
    filter_upwards [hopen] with x hx
    simp [expNegFun, not_le.mpr (Set.mem_Ioi.mp hx)]
  · push Not at hr
    rcases hr.lt_or_eq with hr_neg | rfl
    · have hopen : Set.Iio (0 : ℝ) ∈ nhds r := isOpen_Iio.mem_nhds hr_neg
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hopen] with x hx
      simp [expNegFun, le_of_lt (Set.mem_Iio.mp hx)]
    · rw [ContinuousAt]
      simp only [expNegFun, le_rfl, ↓reduceIte]
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hpos : 0 < Real.exp (-t * a) := Real.exp_pos _
      set δ : ℝ := min 1 (t / (Real.exp (-t * a) / ε + 1))
      have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with x hx
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
      rw [Real.dist_eq, sub_zero]
      by_cases hx0 : x ≤ 0
      · simp [expNegFun, hx0, hε]
      · push Not at hx0
        simp only [expNegFun, not_le.mpr hx0, ↓reduceIte, abs_of_pos (Real.exp_pos _)]
        have hxlt : x < t / (Real.exp (-t * a) / ε + 1) :=
          (abs_of_pos hx0 ▸ hx).trans_le (min_le_right _ _)
        have htx : Real.exp (-t * a) / ε + 1 < t * x⁻¹ := by
          rw [← div_eq_mul_inv, lt_div_iff₀ hx0]
          have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < Real.exp (-t * a) / ε + 1)).mp hxlt
          linarith
        have hstep : Real.exp (-t * x⁻¹) ≤ (t * x⁻¹)⁻¹ := by
          have h1 : t * x⁻¹ ≤ Real.exp (t * x⁻¹) := by linarith [Real.add_one_le_exp (t * x⁻¹)]
          have h2 : 0 < t * x⁻¹ := by positivity
          rw [show -t * x⁻¹ = -(t * x⁻¹) by ring, Real.exp_neg]
          exact (inv_le_inv₀ (Real.exp_pos _) h2).mpr h1
        have hprod : Real.exp (-t * (a + x⁻¹)) = Real.exp (-t * a) * Real.exp (-t * x⁻¹) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hprod]
        calc Real.exp (-t * a) * Real.exp (-t * x⁻¹)
            ≤ Real.exp (-t * a) * (t * x⁻¹)⁻¹ := mul_le_mul_of_nonneg_left hstep hpos.le
          _ < Real.exp (-t * a) * (Real.exp (-t * a) / ε + 1)⁻¹ :=
              mul_lt_mul_of_pos_left
                ((inv_lt_inv₀ (by positivity) (by positivity)).mpr htx) hpos
          _ ≤ Real.exp (-t * a) * (Real.exp (-t * a) / ε)⁻¹ :=
              mul_le_mul_of_nonneg_left
                ((inv_le_inv₀ (by positivity) (by positivity)).mpr (by linarith)) hpos.le
          _ = ε := by field_simp [hpos.ne', hε.ne']

/-- **Exact Heat Semigroup Norm**: for every semibounded self-adjoint operator `T` on a nontrivial
Hilbert space `H` and every `t ≥ 0`, `‖expNegSemigroup T hB t‖ = Real.exp (-t * infSpectrum T)`. -/
theorem opNorm_expNegSemigroup_eq_exp_neg_infSpectrum
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (T : SelfAdjointOperator H) (hB : T.toPMap.BddBelow) {t : ℝ} (ht : 0 ≤ t) :
    ‖expNegSemigroup T hB t‖ = Real.exp (-t * infSpectrum T.toPMap) := by
  have hE : T.toPMap.IsSemiboundedBelow (infSpectrum T.toPMap) :=
    isSemiboundedBelow_infSpectrum T.isSelfAdjoint hB
  refine le_antisymm (norm_expNegSemigroup_le T hB hE ht) ?_
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [expNegSemigroup_zero]
  · set E := infSpectrum T.toPMap
    set a := E - 1
    have ha : a < E := by dsimp [a]; linarith
    have hres : (a : ℂ) ∈ operatorResolventSet T.toPMap :=
      (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint hE ha).1
    have hRsa : IsSelfAdjoint (resolvent T.toPMap (a : ℂ)) :=
      resolvent_real_isSelfAdjoint T.isSelfAdjoint hres
    have hE_mem : E ∈ realSpectrum T.toPMap := infSpectrum_mem_realSpectrum T.isSelfAdjoint hB
    have h1_mem : (1 : ℝ) ∈ spectrum ℝ (resolvent T.toPMap (a : ℂ)) := by
      have h := (mem_realSpectrum_iff_inv_mem_real_spectrum_resolvent hres ha.ne').mp hE_mem
      have hEa : (E - a)⁻¹ = 1 := by dsimp [a]; norm_num
      rwa [hEa] at h
    rw [expNegSemigroup_eq_at hB hE ha t]
    simp only [expNegSemigroupAt, not_le.mpr ht_pos, ↓reduceIte]
    have hmap : spectrum ℝ (cfc (expNegFun a t) (resolvent T.toPMap (a : ℂ))) =
        expNegFun a t '' spectrum ℝ (resolvent T.toPMap (a : ℂ)) :=
      cfc_map_spectrum (expNegFun a t) (resolvent T.toPMap (a : ℂ)) hRsa
        (continuous_expNegFun_aux ht_pos).continuousOn
    have hexp_mem : Real.exp (-t * E) ∈
        spectrum ℝ (cfc (expNegFun a t) (resolvent T.toPMap (a : ℂ))) := by
      rw [hmap]
      refine ⟨1, h1_mem, ?_⟩
      simp [expNegFun, a]
    have hle := spectrum.norm_le_norm_of_mem hexp_mem
    rwa [Real.norm_of_nonneg (Real.exp_pos _).le] at hle

omit [CompleteSpace ℌ] in
/-- Every bosonic Fock space is nontrivial (since `vacuum ℌ ≠ 0`). -/
lemma nontrivial_fockSpace : Nontrivial (FockSpace ℌ) :=
  ⟨⟨vacuum ℌ, 0, fun h => by have := congrArg norm h; simp [norm_vacuum] at this⟩⟩

/-- **Fiber Diamagnetic Inequality**: `infSpectrum H_0 ≤ infSpectrum H_P` for every `P : Fin d → ℝ`. -/
theorem fiber_diamagnetic_inequality
    {d : ℕ} {D : ChernoffFiberData d ℌ} {J : Conjugation ℌ}
    (hR : RealChernoffData D J) (hku : D.HasChernoffCouplingDeriv)
    (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (P : Fin d → ℝ)
    (H_P H_0 : SelfAdjointOperator (FockSpace ℌ))
    (hHP_nn : H_P.toPMap.IsSemiboundedBelow 0) (hH0_nn : H_0.toPMap.IsSemiboundedBelow 0)
    (V : Submodule ℂ ℌ)
    (hcoreP : H_P.toPMap.HasCore (Submodule.span ℂ {ψ : FockSpace ℌ | ∃ h : V, ψ = expVec (h : ℌ)}))
    (hcore0 : H_0.toPMap.HasCore (Submodule.span ℂ {ψ : FockSpace ℌ | ∃ h : V, ψ = expVec (h : ℌ)}))
    (hv : ∀ h : V, D.SmoothChernoffVec hku (h : ℌ))
    (hHP_apply : ∀ h : V,
      H_P.toPMap ⟨expVec (h : ℌ), hcoreP.1 (Submodule.subset_span ⟨h, rfl⟩)⟩ =
        D.fiberGeneratorExpVec hku P (hv h))
    (hH0_apply : ∀ h : V,
      H_0.toPMap ⟨expVec (h : ℌ), hcore0.1 (Submodule.subset_span ⟨h, rfl⟩)⟩ =
        D.fiberGeneratorExpVec hku 0 (hv h)) :
    infSpectrum H_0.toPMap ≤ infSpectrum H_P.toPMap := by
  have : Nontrivial (FockSpace ℌ) := nontrivial_fockSpace
  have hnorm := hR.opNorm_expNegSemigroup_fiber_le_zero hku b hb P H_P H_0 hHP_nn hH0_nn V
    hcoreP hcore0 hv hHP_apply hH0_apply zero_le_one
  rw [opNorm_expNegSemigroup_eq_exp_neg_infSpectrum H_P ⟨0, hHP_nn⟩ zero_le_one,
    opNorm_expNegSemigroup_eq_exp_neg_infSpectrum H_0 ⟨0, hH0_nn⟩ zero_le_one] at hnorm
  have hneg := Real.exp_le_exp.mp hnorm
  linarith

end FiberPositivityDiamagnetic

/-! ### Section 3: Continuity at `P = 0` and Full Direct-Integral Spectral Bottom -/

section DirectIntegralBottom

variable {d : ℕ} {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]

/-- Exact symmetrization identity for the fiber generator at `+P` and `-P` on exponential vectors:
`H(P) Exp(h) + H(-P) Exp(h) = 2 H(0) Exp(h) + (c ∑_μ P_μ²) Exp(h)`. -/
lemma fiberGeneratorExpVec_add_neg_P (D : ChernoffFiberData d ℌ)
    (hku : D.HasChernoffCouplingDeriv) (P : Fin d → ℝ) {h : ℌ}
    (hv : D.SmoothChernoffVec hku h) :
    D.fiberGeneratorExpVec hku P hv + D.fiberGeneratorExpVec hku (-P) hv =
      (2 : ℂ) • D.fiberGeneratorExpVec hku 0 hv +
        ((D.c * ∑ μ : Fin d, (P μ) ^ 2 : ℝ) : ℂ) • expVec h := by
  dsimp only [ChernoffFiberData.fiberGeneratorExpVec, ChernoffFiberData.kineticGeneratorExpVec]
  have hsum_add :
      (∑ μ : Fin d,
        ((((P μ : ℂ) - (D.e : ℂ) * ⟪D.u μ, h⟫_ℂ) ^ 2 +
            (D.e : ℂ) * ⟪D.u μ, hv.kh μ + (D.e : ℂ) • D.u μ⟫_ℂ) • expVec h +
          (-2 * ((P μ : ℂ) - (D.e : ℂ) * ⟪D.u μ, h⟫_ℂ)) •
            createExpVec (hv.kh μ + (D.e : ℂ) • D.u μ) h +
          createExpVec (hv.k2h μ μ + (D.e : ℂ) • hku.ku μ μ) h +
          create2ExpVec (hv.kh μ + (D.e : ℂ) • D.u μ) (hv.kh μ + (D.e : ℂ) • D.u μ) h)) +
      (∑ μ : Fin d,
        (((((-P) μ : ℂ) - (D.e : ℂ) * ⟪D.u μ, h⟫_ℂ) ^ 2 +
            (D.e : ℂ) * ⟪D.u μ, hv.kh μ + (D.e : ℂ) • D.u μ⟫_ℂ) • expVec h +
          (-2 * (((-P) μ : ℂ) - (D.e : ℂ) * ⟪D.u μ, h⟫_ℂ)) •
            createExpVec (hv.kh μ + (D.e : ℂ) • D.u μ) h +
          createExpVec (hv.k2h μ μ + (D.e : ℂ) • hku.ku μ μ) h +
          create2ExpVec (hv.kh μ + (D.e : ℂ) • D.u μ) (hv.kh μ + (D.e : ℂ) • D.u μ) h)) =
      (2 : ℂ) • (∑ μ : Fin d,
        ((((0 : ℂ) - (D.e : ℂ) * ⟪D.u μ, h⟫_ℂ) ^ 2 +
            (D.e : ℂ) * ⟪D.u μ, hv.kh μ + (D.e : ℂ) • D.u μ⟫_ℂ) • expVec h +
          (-2 * ((0 : ℂ) - (D.e : ℂ) * ⟪D.u μ, h⟫_ℂ)) •
            createExpVec (hv.kh μ + (D.e : ℂ) • D.u μ) h +
          createExpVec (hv.k2h μ μ + (D.e : ℂ) • hku.ku μ μ) h +
          create2ExpVec (hv.kh μ + (D.e : ℂ) • D.u μ) (hv.kh μ + (D.e : ℂ) • D.u μ) h)) +
      ((2 * ∑ μ : Fin d, (P μ) ^ 2 : ℝ) : ℂ) • expVec h := by
    have hPsum : ((2 * ∑ μ : Fin d, (P μ) ^ 2 : ℝ) : ℂ) • expVec h =
        ∑ μ : Fin d, (2 * (P μ : ℂ) ^ 2) • expVec h := by
      push_cast
      rw [Finset.mul_sum, Finset.sum_smul]
    rw [hPsum, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [Pi.neg_apply, Complex.ofReal_neg]
    module
  have hzero_μ : ∀ μ : Fin d, ((0 : Fin d → ℝ) μ : ℂ) = 0 := fun _ => by simp
  simp_rw [hzero_μ]
  have h1 :
      (createExpVec (D.ω.toPMap ⟨h, hv.hω⟩) h + ((D.c / 2 : ℝ) : ℂ) • ∑ μ : Fin d,
        ((((P μ : ℂ) - (D.e : ℂ) * ⟪D.u μ, h⟫_ℂ) ^ 2 +
            (D.e : ℂ) * ⟪D.u μ, hv.kh μ + (D.e : ℂ) • D.u μ⟫_ℂ) • expVec h +
          (-2 * ((P μ : ℂ) - (D.e : ℂ) * ⟪D.u μ, h⟫_ℂ)) •
            createExpVec (hv.kh μ + (D.e : ℂ) • D.u μ) h +
          createExpVec (hv.k2h μ μ + (D.e : ℂ) • hku.ku μ μ) h +
          create2ExpVec (hv.kh μ + (D.e : ℂ) • D.u μ) (hv.kh μ + (D.e : ℂ) • D.u μ) h)) +
      (createExpVec (D.ω.toPMap ⟨h, hv.hω⟩) h + ((D.c / 2 : ℝ) : ℂ) • ∑ μ : Fin d,
        (((((-P) μ : ℂ) - (D.e : ℂ) * ⟪D.u μ, h⟫_ℂ) ^ 2 +
            (D.e : ℂ) * ⟪D.u μ, hv.kh μ + (D.e : ℂ) • D.u μ⟫_ℂ) • expVec h +
          (-2 * (((-P) μ : ℂ) - (D.e : ℂ) * ⟪D.u μ, h⟫_ℂ)) •
            createExpVec (hv.kh μ + (D.e : ℂ) • D.u μ) h +
          createExpVec (hv.k2h μ μ + (D.e : ℂ) • hku.ku μ μ) h +
          create2ExpVec (hv.kh μ + (D.e : ℂ) • D.u μ) (hv.kh μ + (D.e : ℂ) • D.u μ) h)) =
      (2 : ℂ) • createExpVec (D.ω.toPMap ⟨h, hv.hω⟩) h +
        ((D.c / 2 : ℝ) : ℂ) •
          ((2 : ℂ) • (∑ μ : Fin d,
            ((((0 : ℂ) - (D.e : ℂ) * ⟪D.u μ, h⟫_ℂ) ^ 2 +
                (D.e : ℂ) * ⟪D.u μ, hv.kh μ + (D.e : ℂ) • D.u μ⟫_ℂ) • expVec h +
              (-2 * ((0 : ℂ) - (D.e : ℂ) * ⟪D.u μ, h⟫_ℂ)) •
                createExpVec (hv.kh μ + (D.e : ℂ) • D.u μ) h +
              createExpVec (hv.k2h μ μ + (D.e : ℂ) • hku.ku μ μ) h +
              create2ExpVec (hv.kh μ + (D.e : ℂ) • D.u μ) (hv.kh μ + (D.e : ℂ) • D.u μ) h)) +
          ((2 * ∑ μ : Fin d, (P μ) ^ 2 : ℝ) : ℂ) • expVec h) := by
    rw [← hsum_add]
    module
  rw [h1, smul_add, smul_smul, smul_smul]
  have hc2 : ((D.c / 2 : ℝ) : ℂ) * ((2 * ∑ μ : Fin d, (P μ) ^ 2 : ℝ) : ℂ) =
      ((D.c * ∑ μ : Fin d, (P μ) ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hc2]
  module

/-- If a self-adjoint operator `T` has core `E` and satisfies `c * ‖x‖² ≤ Re ⟪x, T x⟫` on `E`,
then `T.toPMap.IsSemiboundedBelow c`. -/
lemma isSemiboundedBelow_of_core
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : SelfAdjointOperator H) (E : Submodule ℂ H) (hcore : T.toPMap.HasCore E) (c : ℝ)
    (hc : ∀ x (hx : x ∈ E), c * ‖x‖ ^ 2 ≤ (⟪x, T.toPMap ⟨x, hcore.1 hx⟩⟫_ℂ).re) :
    T.toPMap.IsSemiboundedBelow c := by
  have hclE : (T.toPMap.domRestrict E).IsClosable :=
    T.isClosed.isClosable.leIsClosable LinearPMap.domRestrict_le
  refine ⟨isSelfAdjoint_isSymmetric T.isSelfAdjoint, fun u => ?_⟩
  have hu_graph : ((u : H), T.toPMap u) ∈
      _root_.closure ((T.toPMap.domRestrict E).graph : Set (H × H)) := by
    have hmem : ((u : H), T.toPMap u) ∈ T.toPMap.graph := by
      rw [LinearPMap.mem_graph_iff]
      exact ⟨u, rfl, rfl⟩
    have hmem2 : ((u : H), T.toPMap u) ∈ (T.toPMap.domRestrict E).closure.graph := by
      rwa [hcore.2]
    rw [← hclE.graph_closure_eq_closure_graph, ← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hmem2
    exact hmem2
  have hclosed : IsClosed {p : H × H | c * ‖p.1‖ ^ 2 ≤ (⟪p.1, p.2⟫_ℂ).re} :=
    isClosed_le (continuous_const.mul ((continuous_norm.comp continuous_fst).pow 2))
      (Complex.continuous_re.comp (continuous_fst.inner continuous_snd))
  have hsub : ((T.toPMap.domRestrict E).graph : Set (H × H)) ⊆
      {p : H × H | c * ‖p.1‖ ^ 2 ≤ (⟪p.1, p.2⟫_ℂ).re} := by
    rintro ⟨x, y⟩ hxy
    change (x, y) ∈ (T.toPMap.domRestrict E).graph at hxy
    rw [LinearPMap.mem_graph_iff] at hxy
    rcases hxy with ⟨⟨x', hxE, hxdom⟩, hx_eq, hy_eq⟩
    dsimp at hx_eq hy_eq
    subst hx_eq; subst hy_eq
    exact hc x' hxE
  exact closure_minimal hsub hclosed hu_graph

/-- Unconditional symmetrized quadratic upper bound on fiber ground-state energies:
`E(P) + E(-P) ≤ 2 E(0) + c ∑_μ P_μ²`. -/
theorem infSpectrum_fiber_add_neg_le (D : ChernoffFiberData d ℌ)
    (hku : D.HasChernoffCouplingDeriv) (P : Fin d → ℝ)
    (H_P H_negP H_0 : SelfAdjointOperator (FockSpace ℌ))
    (hHP_nn : H_P.toPMap.IsSemiboundedBelow 0)
    (hHneg_nn : H_negP.toPMap.IsSemiboundedBelow 0)
    (hH0_nn : H_0.toPMap.IsSemiboundedBelow 0)
    (V : Submodule ℂ ℌ)
    (hcoreP : H_P.toPMap.HasCore (Submodule.span ℂ {ψ : FockSpace ℌ | ∃ h : V, ψ = expVec (h : ℌ)}))
    (hcoreNeg : H_negP.toPMap.HasCore (Submodule.span ℂ {ψ : FockSpace ℌ | ∃ h : V, ψ = expVec (h : ℌ)}))
    (hcore0 : H_0.toPMap.HasCore (Submodule.span ℂ {ψ : FockSpace ℌ | ∃ h : V, ψ = expVec (h : ℌ)}))
    (hv : ∀ h : V, D.SmoothChernoffVec hku (h : ℌ))
    (hHP_apply : ∀ h : V,
      H_P.toPMap ⟨expVec (h : ℌ), hcoreP.1 (Submodule.subset_span ⟨h, rfl⟩)⟩ =
        D.fiberGeneratorExpVec hku P (hv h))
    (hHneg_apply : ∀ h : V,
      H_negP.toPMap ⟨expVec (h : ℌ), hcoreNeg.1 (Submodule.subset_span ⟨h, rfl⟩)⟩ =
        D.fiberGeneratorExpVec hku (-P) (hv h))
    (hH0_apply : ∀ h : V,
      H_0.toPMap ⟨expVec (h : ℌ), hcore0.1 (Submodule.subset_span ⟨h, rfl⟩)⟩ =
        D.fiberGeneratorExpVec hku 0 (hv h)) :
    infSpectrum H_P.toPMap + infSpectrum H_negP.toPMap ≤
      2 * infSpectrum H_0.toPMap + D.c * ∑ μ : Fin d, (P μ) ^ 2 := by
  have : Nontrivial (FockSpace ℌ) := nontrivial_fockSpace
  let E_V : Submodule ℂ (FockSpace ℌ) :=
    Submodule.span ℂ {ψ : FockSpace ℌ | ∃ h : V, ψ = expVec (h : ℌ)}
  have hadd_core : ∀ x (hx : x ∈ E_V),
      H_P.toPMap ⟨x, hcoreP.1 hx⟩ + H_negP.toPMap ⟨x, hcoreNeg.1 hx⟩ =
        (2 : ℂ) • H_0.toPMap ⟨x, hcore0.1 hx⟩ +
          ((D.c * ∑ μ : Fin d, (P μ) ^ 2 : ℝ) : ℂ) • x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨h, rfl⟩
      rw [hHP_apply h, hHneg_apply h, hH0_apply h]
      exact fiberGeneratorExpVec_add_neg_P D hku P (hv h)
    | zero =>
      have h0P : H_P.toPMap ⟨0, hcoreP.1 (Submodule.zero_mem _)⟩ = 0 := H_P.toPMap.map_zero
      have h0N : H_negP.toPMap ⟨0, hcoreNeg.1 (Submodule.zero_mem _)⟩ = 0 := H_negP.toPMap.map_zero
      have h00 : H_0.toPMap ⟨0, hcore0.1 (Submodule.zero_mem _)⟩ = 0 := H_0.toPMap.map_zero
      rw [h0P, h0N, h00]
      simp
    | add a b ha hb iha ihb =>
      have h1 : H_P.toPMap ⟨a + b, hcoreP.1 (Submodule.add_mem _ ha hb)⟩ =
          H_P.toPMap ⟨a, hcoreP.1 ha⟩ + H_P.toPMap ⟨b, hcoreP.1 hb⟩ :=
        H_P.toPMap.map_add ⟨a, hcoreP.1 ha⟩ ⟨b, hcoreP.1 hb⟩
      have h2 : H_negP.toPMap ⟨a + b, hcoreNeg.1 (Submodule.add_mem _ ha hb)⟩ =
          H_negP.toPMap ⟨a, hcoreNeg.1 ha⟩ + H_negP.toPMap ⟨b, hcoreNeg.1 hb⟩ :=
        H_negP.toPMap.map_add ⟨a, hcoreNeg.1 ha⟩ ⟨b, hcoreNeg.1 hb⟩
      have h3 : H_0.toPMap ⟨a + b, hcore0.1 (Submodule.add_mem _ ha hb)⟩ =
          H_0.toPMap ⟨a, hcore0.1 ha⟩ + H_0.toPMap ⟨b, hcore0.1 hb⟩ :=
        H_0.toPMap.map_add ⟨a, hcore0.1 ha⟩ ⟨b, hcore0.1 hb⟩
      rw [h1, h2, h3, smul_add, smul_add]
      calc (H_P.toPMap ⟨a, hcoreP.1 ha⟩ + H_P.toPMap ⟨b, hcoreP.1 hb⟩) +
              (H_negP.toPMap ⟨a, hcoreNeg.1 ha⟩ + H_negP.toPMap ⟨b, hcoreNeg.1 hb⟩)
          = (H_P.toPMap ⟨a, hcoreP.1 ha⟩ + H_negP.toPMap ⟨a, hcoreNeg.1 ha⟩) +
            (H_P.toPMap ⟨b, hcoreP.1 hb⟩ + H_negP.toPMap ⟨b, hcoreNeg.1 hb⟩) := by abel
        _ = ((2 : ℂ) • H_0.toPMap ⟨a, hcore0.1 ha⟩ + ((D.c * ∑ μ : Fin d, (P μ) ^ 2 : ℝ) : ℂ) • a) +
            ((2 : ℂ) • H_0.toPMap ⟨b, hcore0.1 hb⟩ + ((D.c * ∑ μ : Fin d, (P μ) ^ 2 : ℝ) : ℂ) • b) := by
              rw [iha, ihb]
        _ = _ := by abel
    | smul c a ha iha =>
      have h1 : H_P.toPMap ⟨c • a, hcoreP.1 (Submodule.smul_mem _ c ha)⟩ =
          c • H_P.toPMap ⟨a, hcoreP.1 ha⟩ :=
        H_P.toPMap.map_smul c ⟨a, hcoreP.1 ha⟩
      have h2 : H_negP.toPMap ⟨c • a, hcoreNeg.1 (Submodule.smul_mem _ c ha)⟩ =
          c • H_negP.toPMap ⟨a, hcoreNeg.1 ha⟩ :=
        H_negP.toPMap.map_smul c ⟨a, hcoreNeg.1 ha⟩
      have h3 : H_0.toPMap ⟨c • a, hcore0.1 (Submodule.smul_mem _ c ha)⟩ =
          c • H_0.toPMap ⟨a, hcore0.1 ha⟩ :=
        H_0.toPMap.map_smul c ⟨a, hcore0.1 ha⟩
      rw [h1, h2, h3, ← smul_add, iha, smul_add, smul_comm c (2 : ℂ),
        smul_comm c ((D.c * ∑ μ : Fin d, (P μ) ^ 2 : ℝ) : ℂ)]
  set m_lb : ℝ := (infSpectrum H_P.toPMap + infSpectrum H_negP.toPMap -
    D.c * ∑ μ : Fin d, (P μ) ^ 2) / 2
  have hP_sb := isSemiboundedBelow_infSpectrum H_P.isSelfAdjoint ⟨0, hHP_nn⟩
  have hN_sb := isSemiboundedBelow_infSpectrum H_negP.isSelfAdjoint ⟨0, hHneg_nn⟩
  have hcore_ineq : ∀ x (hx : x ∈ E_V),
      m_lb * ‖x‖ ^ 2 ≤ (⟪x, H_0.toPMap ⟨x, hcore0.1 hx⟩⟫_ℂ).re := by
    intro x hx
    have h1 : infSpectrum H_P.toPMap * ‖x‖ ^ 2 ≤ (⟪x, H_P.toPMap ⟨x, hcoreP.1 hx⟩⟫_ℂ).re :=
      hP_sb.2 ⟨x, hcoreP.1 hx⟩
    have h2 : infSpectrum H_negP.toPMap * ‖x‖ ^ 2 ≤ (⟪x, H_negP.toPMap ⟨x, hcoreNeg.1 hx⟩⟫_ℂ).re :=
      hN_sb.2 ⟨x, hcoreNeg.1 hx⟩
    have hsum : (⟪x, H_P.toPMap ⟨x, hcoreP.1 hx⟩⟫_ℂ).re +
        (⟪x, H_negP.toPMap ⟨x, hcoreNeg.1 hx⟩⟫_ℂ).re =
        2 * (⟪x, H_0.toPMap ⟨x, hcore0.1 hx⟩⟫_ℂ).re +
          (D.c * ∑ μ : Fin d, (P μ) ^ 2) * ‖x‖ ^ 2 := by
      have hinner : ⟪x, H_P.toPMap ⟨x, hcoreP.1 hx⟩ + H_negP.toPMap ⟨x, hcoreNeg.1 hx⟩⟫_ℂ =
          2 * ⟪x, H_0.toPMap ⟨x, hcore0.1 hx⟩⟫_ℂ +
            ((D.c * ∑ μ : Fin d, (P μ) ^ 2 : ℝ) : ℂ) * ⟪x, x⟫_ℂ := by
        rw [hadd_core x hx, inner_add_right, inner_smul_right, inner_smul_right]
      rw [inner_add_right] at hinner
      have hre := congrArg Complex.re hinner
      have hxx : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
      simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
        sub_zero, Complex.ofReal_re, Complex.ofReal_im] at hre
      rw [hxx] at hre
      exact hre
    dsimp only [m_lb]
    linarith
  have hH0_lb : H_0.toPMap.IsSemiboundedBelow m_lb :=
    isSemiboundedBelow_of_core H_0 E_V hcore0 m_lb hcore_ineq
  have hle : m_lb ≤ infSpectrum H_0.toPMap :=
    (le_infSpectrum_iff H_0.isSelfAdjoint ⟨0, hH0_nn⟩ m_lb).mpr hH0_lb
  clear hadd_core hcore_ineq hH0_lb hP_sb hN_sb
  dsimp only [m_lb] at hle
  linarith

/-- Quadratic upper bound `E(P) ≤ E(0) + c ∑_μ P_μ²` and continuity of `P ↦ E(P)` at `P = 0`. -/
theorem continuousAt_infSpectrum_fiber_zero {ι : Type*}
    (D : ChernoffFiberData d ℌ) (J : Conjugation ℌ)
    (hR : RealChernoffData D J) (hku : D.HasChernoffCouplingDeriv)
    (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (H : (Fin d → ℝ) → SelfAdjointOperator (FockSpace ℌ))
    (hH_nn : ∀ P, (H P).toPMap.IsSemiboundedBelow 0)
    (V : Submodule ℂ ℌ)
    (hcore : ∀ P, (H P).toPMap.HasCore
      (Submodule.span ℂ {ψ : FockSpace ℌ | ∃ h : V, ψ = expVec (h : ℌ)}))
    (hv : ∀ h : V, D.SmoothChernoffVec hku (h : ℌ))
    (hH_apply : ∀ P (h : V),
      (H P).toPMap ⟨expVec (h : ℌ), (hcore P).1 (Submodule.subset_span ⟨h, rfl⟩)⟩ =
        D.fiberGeneratorExpVec hku P (hv h)) :
    (∀ P : Fin d → ℝ, infSpectrum (H 0).toPMap ≤ infSpectrum (H P).toPMap ∧
      infSpectrum (H P).toPMap ≤ infSpectrum (H 0).toPMap + D.c * ∑ μ : Fin d, (P μ) ^ 2) ∧
    ContinuousAt (fun P : Fin d → ℝ => infSpectrum (H P).toPMap) 0 := by
  have hbounds : ∀ P : Fin d → ℝ, infSpectrum (H 0).toPMap ≤ infSpectrum (H P).toPMap ∧
      infSpectrum (H P).toPMap ≤ infSpectrum (H 0).toPMap + D.c * ∑ μ : Fin d, (P μ) ^ 2 := by
    intro P
    have hdiamP : infSpectrum (H 0).toPMap ≤ infSpectrum (H P).toPMap :=
      fiber_diamagnetic_inequality hR hku b hb P (H P) (H 0) (hH_nn P) (hH_nn 0) V
        (hcore P) (hcore 0) hv (hH_apply P) (hH_apply 0)
    have hdiamNeg : infSpectrum (H 0).toPMap ≤ infSpectrum (H (-P)).toPMap :=
      fiber_diamagnetic_inequality hR hku b hb (-P) (H (-P)) (H 0) (hH_nn (-P)) (hH_nn 0) V
        (hcore (-P)) (hcore 0) hv (hH_apply (-P)) (hH_apply 0)
    have hsum := infSpectrum_fiber_add_neg_le D hku P (H P) (H (-P)) (H 0)
      (hH_nn P) (hH_nn (-P)) (hH_nn 0) V (hcore P) (hcore (-P)) (hcore 0) hv
      (hH_apply P) (hH_apply (-P)) (hH_apply 0)
    exact ⟨hdiamP, by linarith⟩
  refine ⟨hbounds, ?_⟩
  have hlim_upper : Tendsto (fun P : Fin d → ℝ =>
      infSpectrum (H 0).toPMap + D.c * ∑ μ : Fin d, (P μ) ^ 2)
      (nhds 0) (nhds (infSpectrum (H 0).toPMap)) := by
    have hcont : Continuous (fun P : Fin d → ℝ =>
        infSpectrum (H 0).toPMap + D.c * ∑ μ : Fin d, (P μ) ^ 2) :=
      continuous_const.add (continuous_const.mul
        (continuous_finsetSum _ fun μ _ => (continuous_apply μ).pow 2))
    simpa using (hcont.continuousAt (x := (0 : Fin d → ℝ))).tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_upper
    (fun P => (hbounds P).1) (fun P => (hbounds P).2)

/-- **Full Direct-Integral Spectral Bottom Identity**:
for any `σ`-finite open-positive measure `μ` on `Fin d → ℝ` (in particular Lebesgue measure)
and measurable minimal-coupling fiber family `H`,
`infSpectrum (directIntegralOp μ H hH) = infSpectrum (H 0)`. -/
theorem fiber_zero_eq_full_infSpectrum {ι : Type*}
    [TopologicalSpace.SeparableSpace (FockSpace ℌ)]
    (D : ChernoffFiberData d ℌ) (J : Conjugation ℌ)
    (hR : RealChernoffData D J) (hku : D.HasChernoffCouplingDeriv)
    (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (μ : Measure (Fin d → ℝ)) [SigmaFinite μ] [Measure.IsOpenPosMeasure μ]
    (H : (Fin d → ℝ) → SelfAdjointOperator (FockSpace ℌ))
    (hH_meas : IsMeasurableOperatorFamily μ H)
    (hH_nn : ∀ P, (H P).toPMap.IsSemiboundedBelow 0)
    (V : Submodule ℂ ℌ)
    (hcore : ∀ P, (H P).toPMap.HasCore
      (Submodule.span ℂ {ψ : FockSpace ℌ | ∃ h : V, ψ = expVec (h : ℌ)}))
    (hv : ∀ h : V, D.SmoothChernoffVec hku (h : ℌ))
    (hH_apply : ∀ P (h : V),
      (H P).toPMap ⟨expVec (h : ℌ), (hcore P).1 (Submodule.subset_span ⟨h, rfl⟩)⟩ =
        D.fiberGeneratorExpVec hku P (hv h)) :
    infSpectrum (directIntegralOp μ H hH_meas).toPMap = infSpectrum (H 0).toPMap := by
  have : Nontrivial (FockSpace ℌ) := nontrivial_fockSpace
  have hμ : μ ≠ 0 := by
    intro h0
    have hpos : 0 < μ Set.univ := isOpen_univ.measure_pos μ ⟨0, Set.mem_univ 0⟩
    rw [h0] at hpos; simp at hpos
  obtain ⟨hbounds, hcont⟩ := continuousAt_infSpectrum_fiber_zero D J hR hku b hb H hH_nn V hcore hv hH_apply
  refine le_antisymm ?_ ?_
  · exact infSpectrum_directIntegral_le_of_continuousAt H hH_meas
      (Eventually.of_forall hH_nn) hcont
  · exact infSpectrum_directIntegral_ge hμ H hH_meas
      (Eventually.of_forall hH_nn) (Eventually.of_forall fun P => (hbounds P).1)

end DirectIntegralBottom

/-! ### Section 4: Heat-Semigroup Approximate Ground States -/

section HeatApproxStates

/-- Normalized heat-semigroup approximate ground state
`ψ_t := ‖e^{-t T} g‖⁻¹ • e^{-t T} g`. -/
def heatApproxState {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : SelfAdjointOperator H) (hB : T.toPMap.BddBelow) (g : H) (t : ℝ) : H :=
  ((‖expNegSemigroup T hB t g‖⁻¹ : ℝ) : ℂ) • expNegSemigroup T hB t g

lemma expNegSemigroup_apply_ne_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : SelfAdjointOperator H) (hB : T.toPMap.BddBelow) {g : H} (hg : g ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    expNegSemigroup T hB t g ≠ 0 := fun h0 =>
  hg (expNegSemigroup_injective T hB ht (h0.trans (map_zero _).symm))

lemma norm_heatApproxState
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : SelfAdjointOperator H) (hB : T.toPMap.BddBelow) {g : H} (hg : g ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖heatApproxState T hB g t‖ = 1 := by
  have hne : expNegSemigroup T hB t g ≠ 0 := expNegSemigroup_apply_ne_zero T hB hg ht
  rw [heatApproxState, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]

lemma heatApproxState_mem_domain
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : SelfAdjointOperator H) (hB : T.toPMap.BddBelow) (g : H) {t : ℝ} (ht : 0 < t) :
    heatApproxState T hB g t ∈ T.toPMap.domain :=
  T.toPMap.domain.smul_mem _ (expNegSemigroup_maps_into_domain T hB ht g)

/-- Coordinatewise conjugation of `gaussField ι z` equals pointwise complex conjugation a.e. -/
lemma gaussField_conjLp_coeFn {ι : Type*} (z : lp (fun _ : ι => ℂ) 2) :
    (gaussField ι (conjLp z) : QSpace ι → ℂ) =ᵐ[qMeasure ι]
      fun q => starRingEnd ℂ ((gaussField ι z : QSpace ι → ℂ) q) := by
  let x : lp (fun _ : ι => ℂ) 2 := (2⁻¹ : ℂ) • (z + conjLp z)
  let y : lp (fun _ : ι => ℂ) 2 := (-(2⁻¹ : ℂ) * Complex.I) • (z - conjLp z)
  have hx_real : conjLp x = x := by
    ext i
    simp only [x, conjLp_apply, lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, map_mul, map_inv₀, map_ofNat, map_add, starRingEnd_self_apply]
    ring
  have hy_real : conjLp y = y := by
    ext i
    simp only [y, conjLp_apply, lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, map_mul, map_neg, map_inv₀, map_ofNat, Complex.conj_I, map_sub,
      starRingEnd_self_apply]
    ring
  have hz_eq : z = x + Complex.I • y := by
    ext i
    simp only [x, y, conjLp_apply, lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination ((2⁻¹ : ℂ) * (z i - starRingEnd ℂ (z i))) * Complex.I_sq
  have hzc_eq : conjLp z = x - Complex.I • y := by
    ext i
    simp only [x, y, conjLp_apply, lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-(2⁻¹ : ℂ) * (z i - starRingEnd ℂ (z i))) * Complex.I_sq
  have hgz : gaussField ι z = gaussField ι x + Complex.I • gaussField ι y := by
    conv_lhs => rw [hz_eq]
    rw [map_add, map_smul (gaussField ι) Complex.I y]
  have hgzc : gaussField ι (conjLp z) = gaussField ι x - Complex.I • gaussField ι y := by
    conv_lhs => rw [hzc_eq]
    rw [map_sub, map_smul (gaussField ι) Complex.I y]
  have hadd_ae := Lp.coeFn_add (gaussField ι x) (Complex.I • gaussField ι y)
  rw [← hgz] at hadd_ae
  have hsub_ae := Lp.coeFn_sub (gaussField ι x) (Complex.I • gaussField ι y)
  rw [← hgzc] at hsub_ae
  filter_upwards [hadd_ae, hsub_ae, Lp.coeFn_smul Complex.I (gaussField ι y),
    gaussField_real_im_zero hx_real, gaussField_real_im_zero hy_real] with q h1 h2 h3 hxim hyim
  rw [h1, h2, Pi.add_apply, Pi.sub_apply, h3, Pi.smul_apply, smul_eq_mul]
  have hx_c : starRingEnd ℂ ((gaussField ι x : QSpace ι → ℂ) q) = (gaussField ι x : QSpace ι → ℂ) q :=
    Complex.conj_eq_iff_im.mpr hxim
  have hy_c : starRingEnd ℂ ((gaussField ι y : QSpace ι → ℂ) q) = (gaussField ι y : QSpace ι → ℂ) q :=
    Complex.conj_eq_iff_im.mpr hyim
  rw [map_add, map_mul, Complex.conj_I, hx_c, hy_c]
  ring

/-- Every Wick exponential `wickExp z` lies in `L⁴(QSpace ι, qMeasure ι)`. -/
lemma integrable_norm_pow_four_wickExp {ι : Type*} (z : lp (fun _ : ι => ℂ) 2) :
    Integrable (fun q : QSpace ι => ‖(wickExp z : QSpace ι → ℂ) q‖ ^ 4) (qMeasure ι) := by
  let u : lp (fun _ : ι => ℂ) 2 := z + conjLp z
  have hu_real : conjLp u = u := by
    dsimp only [u]; rw [conjLp_add, conjLp_conjLp, add_comm]
  have hgu : (gaussField ι u : QSpace ι → ℂ) =ᵐ[qMeasure ι]
      fun q => ((2 * ((gaussField ι z : QSpace ι → ℂ) q).re : ℝ) : ℂ) := by
    have hmap : gaussField ι u = gaussField ι z + gaussField ι (conjLp z) := map_add _ _ _
    have hadd_ae := Lp.coeFn_add (gaussField ι z) (gaussField ι (conjLp z))
    rw [← hmap] at hadd_ae
    filter_upwards [hadd_ae, gaussField_conjLp_coeFn z] with q h1 h2
    rw [h1, Pi.add_apply, h2, Complex.add_conj]
  let C : ℝ := Real.exp (2 * ((⟪u, u⟫_ℂ).re / 2 - (⟪conjLp z, z⟫_ℂ).re))
  have hnorm_u2 : Integrable (fun q : QSpace ι => ‖(wickExp u : QSpace ι → ℂ) q‖ ^ 2) (qMeasure ι) := by
    refine (Complex.reCLM.integrable_comp (L2.integrable_inner (𝕜 := ℂ) (wickExp u) (wickExp u))).congr
      (Eventually.of_forall fun q => ?_)
    exact inner_self_eq_norm_sq (𝕜 := ℂ) ((wickExp u : QSpace ι → ℂ) q)
  refine (hnorm_u2.const_mul C).congr ?_
  filter_upwards [wickExp_coeFn z, wickExp_coeFn u, hgu] with q hqz hqu hqg
  dsimp only [C]
  rw [hqz, hqu, Complex.norm_exp, Complex.norm_exp, hqg, hu_real]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.div_ofNat_re]
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1; push_cast; ring

private lemma integrable_norm_pow_four_add {ι : Type*} {F G : Lp ℂ 2 (qMeasure ι)}
    (hF : Integrable (fun q : QSpace ι => ‖(F : QSpace ι → ℂ) q‖ ^ 4) (qMeasure ι))
    (hG : Integrable (fun q : QSpace ι => ‖(G : QSpace ι → ℂ) q‖ ^ 4) (qMeasure ι)) :
    Integrable (fun q : QSpace ι => ‖((F + G : Lp ℂ 2 (qMeasure ι)) : QSpace ι → ℂ) q‖ ^ 4)
      (qMeasure ι) := by
  have hmeas : AEStronglyMeasurable
      (fun q : QSpace ι => ‖((F + G : Lp ℂ 2 (qMeasure ι)) : QSpace ι → ℂ) q‖ ^ 4)
      (qMeasure ι) :=
    ((Lp.aestronglyMeasurable _).norm).pow 4
  refine ((hF.add hG).const_mul (8 : ℝ)).mono' hmeas ?_
  filter_upwards [Lp.coeFn_add F G] with q hq
  rw [hq, Pi.add_apply, Real.norm_of_nonneg (by positivity)]
  set a := ‖(F : QSpace ι → ℂ) q‖
  set c := ‖(G : QSpace ι → ℂ) q‖
  have htri : ‖(F : QSpace ι → ℂ) q + (G : QSpace ι → ℂ) q‖ ≤ a + c := norm_add_le _ _
  have h4 : (a + c) ^ 4 ≤ 8 * (a ^ 4 + c ^ 4) := by
    have hsq1 : (a + c) ^ 2 ≤ 2 * (a ^ 2 + c ^ 2) := by nlinarith [sq_nonneg (a - c)]
    have hsq2 : (a ^ 2 + c ^ 2) ^ 2 ≤ 2 * (a ^ 4 + c ^ 4) := by nlinarith [sq_nonneg (a ^ 2 - c ^ 2)]
    calc (a + c) ^ 4 = ((a + c) ^ 2) ^ 2 := by ring
      _ ≤ (2 * (a ^ 2 + c ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hsq1 2
      _ = 4 * (a ^ 2 + c ^ 2) ^ 2 := by ring
      _ ≤ 4 * (2 * (a ^ 4 + c ^ 4)) := by linarith
      _ = 8 * (a ^ 4 + c ^ 4) := by ring
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 4).trans h4

/-- Every finite linear combination of exponential vectors has `qSpaceEquiv ψ ∈ L⁴(QSpace ι)`. -/
lemma integrable_norm_pow_four_span_expVec {ι ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    {S : Set ℌ} {ψ : FockSpace ℌ}
    (hψ : ψ ∈ Submodule.span ℂ {φ : FockSpace ℌ | ∃ h ∈ S, φ = expVec h}) :
    Integrable (fun q : QSpace ι => ‖(qSpaceEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 4) (qMeasure ι) := by
  induction hψ using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨h, _, rfl⟩
    have hEq : qSpaceEquiv J b hb (expVec h) = wickExp (b.repr (Complex.I • h)) := by
      change wisEquiv J b hb (fourierPhaseUnitary ℌ (expVec h)) = _
      rw [fourierPhaseUnitary, expVec_apply_secondQuantUnitary, phaseUnitary_apply, wisEquiv_expVec]
    rw [hEq]
    exact integrable_norm_pow_four_wickExp _
  | zero =>
    rw [map_zero]
    refine (integrable_zero (QSpace ι) ℝ (qMeasure ι)).congr ?_
    filter_upwards [Lp.coeFn_zero ℂ 2 (qMeasure ι)] with q hq
    rw [hq]; simp
  | add x y _ _ ihx ihy =>
    rw [map_add]
    exact integrable_norm_pow_four_add ihx ihy
  | smul c x _ ihx =>
    rw [map_smul]
    refine (ihx.const_mul (‖c‖ ^ 4)).congr ?_
    filter_upwards [Lp.coeFn_smul c (qSpaceEquiv J b hb x)] with q hq
    rw [hq, Pi.smul_apply, norm_smul, mul_pow]

/-- **Jensen / Log-Convexity Lower Bound**: for every semibounded self-adjoint `T`, every unit
vector `u ∈ D(T)`, and every `t ≥ 0`,
`exp(-t * (Re ⟪u, T u⟫ - E)) ≤ ‖e^{t E} e^{-t T} u‖`. -/
theorem expNegSemigroup_norm_ge_exp_neg_inner
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : SelfAdjointOperator H) (hB : T.toPMap.BddBelow)
    (E : ℝ) (u : T.toPMap.domain) (hu : ‖(u : H)‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t * ((⟪(u : H), T.toPMap u⟫_ℂ).re - E)) ≤
      ‖Real.exp (t * E) • expNegSemigroup T hB t (u : H)‖ := by
  have hu_ne : (u : H) ≠ 0 := fun h0 => by rw [h0, norm_zero] at hu; norm_num at hu
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [expNegSemigroup_zero, hu]
  · let g : ℝ → ℝ := fun s => ‖expNegSemigroup T hB s (u : H)‖ ^ 2
    let φ : ℝ → ℝ := fun s => Real.log (g s) + 2 * s * E
    have hg_pos : ∀ s ≥ 0, 0 < g s := fun s hs =>
      sq_pos_of_pos (norm_pos_iff.mpr (expNegSemigroup_apply_ne_zero T hB hu_ne hs))
    have hg0 : g 0 = 1 := by simp [g, expNegSemigroup_zero, hu]
    have hφ0 : φ 0 = 0 := by simp [φ, hg0]
    have hφ_cont : ContinuousOn φ (Set.Ici 0) := by
      have hg_cont : ContinuousOn g (Set.Ici 0) :=
        ((expNegSemigroup_continuousOn T hB (u : H)).norm).pow 2
      exact (hg_cont.log fun s hs => (hg_pos s hs).ne').add
        ((continuous_const.mul continuous_id).mul continuous_const).continuousOn
    have hφ_conv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) φ := by
      have h1 := convexOn_log_norm_sq_expNegSemigroup T hB hu_ne
      have h2 : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun s : ℝ => 2 * s * E) :=
        ⟨convex_Ioi 0, fun x _ y _ a b _ _ hab => by simp only [smul_eq_mul]; linarith⟩
      exact h1.add h2
    -- Secant monotonicity from `0`: for `0 < s < t`, `(φ s - φ 0) / s ≤ (φ t - φ 0) / t`.
    have hsec : ∀ s : ℝ, 0 < s → s < t → φ s / s ≤ φ t / t := by
      intro s hs hst
      have hbound_eps : ∀ ε : ℝ, 0 < ε → ε < s →
          φ s ≤ ((t - s) / (t - ε)) * φ ε + ((s - ε) / (t - ε)) * φ t := by
        intro ε hε hεs
        have hte : 0 < t - ε := by linarith
        have ha : 0 ≤ (t - s) / (t - ε) := div_nonneg (by linarith) hte.le
        have hb : 0 ≤ (s - ε) / (t - ε) := div_nonneg (by linarith) hte.le
        have hab : (t - s) / (t - ε) + (s - ε) / (t - ε) = 1 := by field_simp [hte.ne']; ring
        have hcomb : ((t - s) / (t - ε)) • ε + ((s - ε) / (t - ε)) • t = s := by
          simp only [smul_eq_mul]; field_simp [hte.ne']; ring
        have hconv := hφ_conv.2 (Set.mem_Ioi.mpr hε) (Set.mem_Ioi.mpr ht_pos) ha hb hab
        rw [hcomb] at hconv
        simpa only [smul_eq_mul] using hconv
      have hlimR : Tendsto (fun ε : ℝ => ((t - s) / (t - ε)) * φ ε + ((s - ε) / (t - ε)) * φ t)
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (((t - s) / (t - 0)) * φ 0 + ((s - 0) / (t - 0)) * φ t)) := by
        have hφ_lim : Tendsto φ (nhdsWithin 0 (Set.Ioi 0)) (nhds (φ 0)) :=
          (hφ_cont 0 (Set.mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
        have h1 : Tendsto (fun ε : ℝ => (t - s) / (t - ε)) (nhdsWithin 0 (Set.Ioi 0))
            (nhds ((t - s) / (t - 0))) :=
          (continuousAt_const.div (continuousAt_const.sub continuousAt_id)
            (sub_ne_zero.mpr ht_pos.ne')).tendsto.mono_left nhdsWithin_le_nhds
        have h2 : Tendsto (fun ε : ℝ => (s - ε) / (t - ε)) (nhdsWithin 0 (Set.Ioi 0))
            (nhds ((s - 0) / (t - 0))) :=
          ((continuousAt_const.sub continuousAt_id).div (continuousAt_const.sub continuousAt_id)
            (sub_ne_zero.mpr ht_pos.ne')).tendsto.mono_left nhdsWithin_le_nhds
        exact (h1.mul hφ_lim).add (h2.mul tendsto_const_nhds)
      have hle_lim : φ s ≤ ((t - s) / (t - 0)) * φ 0 + ((s - 0) / (t - 0)) * φ t := by
        refine ge_of_tendsto hlimR ?_
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs)]
          with ε hε0 hεs
        exact hbound_eps ε hε0 hεs
      rw [hφ0, mul_zero, zero_add, sub_zero, sub_zero] at hle_lim
      rw [div_le_div_iff₀ hs ht_pos]
      have hmul := mul_le_mul_of_nonneg_right hle_lim ht_pos.le
      have hsimp : s / t * φ t * t = s * φ t := by field_simp [ht_pos.ne']
      linarith
    -- Right derivative of `g` at `0⁺` is `-2 * Re ⟪u, T u⟫`.
    have hg_slope : Tendsto (fun s : ℝ => s⁻¹ * (g s - g 0)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (-2 * (⟪(u : H), T.toPMap u⟫_ℂ).re)) := by
      have hself : Tendsto (fun s : ℝ => expNegSemigroup T hB s (u : H))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (u : H)) :=
        (expNegSemigroup_tendsto_self T hB (u : H)).mono_left
          (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
      have hderiv := expNegSemigroup_tendsto_deriv_zero T hB u
      have hsum : Tendsto (fun s : ℝ =>
          (⟪s⁻¹ • (expNegSemigroup T hB s (u : H) - (u : H)), expNegSemigroup T hB s (u : H)⟫_ℂ +
           ⟪(u : H), s⁻¹ • (expNegSemigroup T hB s (u : H) - (u : H))⟫_ℂ).re)
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds ((⟪-T.toPMap u, (u : H)⟫_ℂ + ⟪(u : H), -T.toPMap u⟫_ℂ).re)) :=
        Complex.continuous_re.continuousAt.tendsto.comp
          ((hderiv.inner hself).add (tendsto_const_nhds.inner hderiv))
      have hlim_val : (⟪-T.toPMap u, (u : H)⟫_ℂ + ⟪(u : H), -T.toPMap u⟫_ℂ).re =
          -2 * (⟪(u : H), T.toPMap u⟫_ℂ).re := by
        have hre : (⟪T.toPMap u, (u : H)⟫_ℂ).re = (⟪(u : H), T.toPMap u⟫_ℂ).re := by
          rw [← inner_conj_symm (u : H) (T.toPMap u), Complex.conj_re]
        simp only [inner_neg_left, inner_neg_right, Complex.add_re, Complex.neg_re, hre]
        ring
      rw [hlim_val] at hsum
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s _
      dsimp only [g]
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
        expNegSemigroup_zero, one_apply_eq_self]
      simp only [RCLike.re_to_complex]
      have hreal_smul : ∀ (r : ℝ) (v : H), r • v = (r : ℂ) • v := fun r v =>
        (Complex.coe_smul r v).symm
      rw [hreal_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        inner_sub_left, inner_sub_right, Complex.add_re, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul, Complex.sub_re, Complex.sub_re]
      ring
    have hdiff_set : Set.Ioi (0 : ℝ) \ {0} = Set.Ioi 0 := by
      ext r; simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_singleton_iff, and_iff_left_iff_imp]
      intro hr; exact hr.ne'
    have hlog_deriv : HasDerivWithinAt (fun s : ℝ => Real.log (g s))
        (-2 * (⟪(u : H), T.toPMap u⟫_ℂ).re) (Set.Ioi 0) 0 := by
      have hg_deriv : HasDerivWithinAt g (-2 * (⟪(u : H), T.toPMap u⟫_ℂ).re) (Set.Ioi 0) 0 := by
        rw [hasDerivWithinAt_iff_tendsto_slope, hdiff_set]
        refine hg_slope.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s _
        simp [slope, smul_eq_mul]
      have hlog : HasDerivWithinAt (Real.log ∘ g)
          ((g 0)⁻¹ * (-2 * (⟪(u : H), T.toPMap u⟫_ℂ).re)) (Set.Ioi 0) 0 :=
        (Real.hasDerivAt_log (by rw [hg0]; norm_num : g 0 ≠ 0)).comp_hasDerivWithinAt 0 hg_deriv
      rw [hg0, inv_one, one_mul] at hlog
      exact hlog
    have hφ_slope : Tendsto (fun s : ℝ => φ s / s) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (-2 * ((⟪(u : H), T.toPMap u⟫_ℂ).re - E))) := by
      have h1 := hasDerivWithinAt_iff_tendsto_slope.mp hlog_deriv
      rw [hdiff_set] at h1
      have h2 : Tendsto (fun s : ℝ => Real.log (g s) / s + 2 * E) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (-2 * (⟪(u : H), T.toPMap u⟫_ℂ).re + 2 * E)) := by
        refine (h1.congr' ?_).add tendsto_const_nhds
        filter_upwards [self_mem_nhdsWithin] with s _
        simp [slope, smul_eq_mul, hg0, div_eq_inv_mul]
      have hval : -2 * (⟪(u : H), T.toPMap u⟫_ℂ).re + 2 * E =
          -2 * ((⟪(u : H), T.toPMap u⟫_ℂ).re - E) := by ring
      rw [hval] at h2
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      dsimp only [φ]
      field_simp [hs.ne']
    have hineq : -2 * ((⟪(u : H), T.toPMap u⟫_ℂ).re - E) ≤ φ t / t := by
      refine le_of_tendsto hφ_slope ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht_pos)]
        with s hs0 hst
      exact hsec s hs0 hst
    have hlog_le : -2 * t * ((⟪(u : H), T.toPMap u⟫_ℂ).re - E) ≤ φ t := by
      have hmul := mul_le_mul_of_nonneg_right hineq ht_pos.le
      rw [div_mul_cancel₀ _ ht_pos.ne'] at hmul
      linarith
    have hnorm_sq : ‖Real.exp (t * E) • expNegSemigroup T hB t (u : H)‖ ^ 2 = Real.exp (φ t) := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul]
      dsimp only [φ, g]
      rw [Real.exp_add, Real.exp_log (hg_pos t ht_pos.le), mul_comm (‖expNegSemigroup T hB t (u : H)‖ ^ 2)]
      congr 1; congr 1; push_cast; ring
    have hexp_le : Real.exp (-2 * t * ((⟪(u : H), T.toPMap u⟫_ℂ).re - E)) ≤
        ‖Real.exp (t * E) • expNegSemigroup T hB t (u : H)‖ ^ 2 := by
      rw [hnorm_sq]; exact Real.exp_le_exp.mpr hlog_le
    have hsq_eq : (Real.exp (-t * ((⟪(u : H), T.toPMap u⟫_ℂ).re - E))) ^ 2 =
        Real.exp (-2 * t * ((⟪(u : H), T.toPMap u⟫_ℂ).re - E)) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [← hsq_eq] at hexp_le
    nlinarith [Real.exp_pos (-t * ((⟪(u : H), T.toPMap u⟫_ℂ).re - E)),
      norm_nonneg (Real.exp (t * E) • expNegSemigroup T hB t (u : H))]

/-- **Vacuum Log-Norm Asymptotic (`f(t) / t → 0`)**: if `e^{-t T}` is positivity preserving in
`qSpaceEquiv` and `T` admits `L⁴`-integrable near-ground-state vectors for every `ε > 0`, then
`(log ‖e^{-t T} Ω‖² + 2 t inf σ(T)) / t → 0` as `t → ∞`. -/
theorem tendsto_log_norm_sq_div_t_zero {ι ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (T : SelfAdjointOperator (FockSpace ℌ)) (hB : T.toPMap.BddBelow)
    (hpos : ∀ t ≥ 0, IsPositivityPreservingQ (conjQ J b hb (expNegSemigroup T hB t)))
    (hL4_approx : ∀ ε > 0, ∃ u : T.toPMap.domain,
      ‖(u : FockSpace ℌ)‖ = 1 ∧
      (⟪(u : FockSpace ℌ), T.toPMap u⟫_ℂ).re < infSpectrum T.toPMap + ε ∧
      Integrable (fun q : QSpace ι => ‖(qSpaceEquiv J b hb (u : FockSpace ℌ) : QSpace ι → ℂ) q‖ ^ 4)
        (qMeasure ι)) :
    Tendsto (fun t : ℝ =>
      (Real.log (‖expNegSemigroup T hB t (vacuum ℌ)‖ ^ 2) + 2 * t * infSpectrum T.toPMap) / t)
      atTop (nhds 0) := by
  have : Nontrivial (FockSpace ℌ) := nontrivial_fockSpace
  set E := infSpectrum T.toPMap
  have hE : T.toPMap.IsSemiboundedBelow E := isSemiboundedBelow_infSpectrum T.isSelfAdjoint hB
  have hvac_ne : vacuum ℌ ≠ 0 := fun h0 => by
    have := congrArg norm h0; simp [norm_vacuum] at this
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨u, hu1, huE, huL4⟩ := hL4_approx (ε / 8) (by positivity)
  set δ : ℝ := (⟪(u : FockSpace ℌ), T.toPMap u⟫_ℂ).re - E
  have hδ_nn : 0 ≤ δ := by
    have h1 := hE.2 u
    rw [hu1, one_pow, mul_one] at h1
    dsimp only [δ]; linarith
  have hδ_lt : δ < ε / 8 := by dsimp only [δ]; linarith
  let F : Lp ℂ 2 (qMeasure ι) := qSpaceEquiv J b hb (u : FockSpace ℌ)
  let f₀ : QSpace ι → ℂ := (Lp.aestronglyMeasurable F).mk F
  have hf₀_meas : Measurable f₀ := (Lp.aestronglyMeasurable F).measurable_mk
  have hf₀_ae : (F : QSpace ι → ℂ) =ᵐ[qMeasure ι] f₀ := (Lp.aestronglyMeasurable F).ae_eq_mk
  have hf₀_L4 : Integrable (fun q : QSpace ι => ‖f₀ q‖ ^ 4) (qMeasure ι) :=
    huL4.congr (hf₀_ae.mono fun q hq => by
      dsimp only; change ‖(F : QSpace ι → ℂ) q‖ ^ 4 = ‖f₀ q‖ ^ 4; rw [hq])
  set C4 : ℝ := ∫ q : QSpace ι, ‖f₀ q‖ ^ 4 ∂qMeasure ι
  have hC4_nn : 0 ≤ C4 := integral_nonneg fun _ => by positivity
  set K : ℝ := 4 * (Real.sqrt C4 + 1)
  have hK_gt1 : 1 < K := by
    have : 0 ≤ Real.sqrt C4 := Real.sqrt_nonneg C4
    dsimp only [K]; linarith
  have hlogK_pos : 0 < Real.log K := Real.log_pos hK_gt1
  refine ⟨max 1 (4 * Real.log K / ε + 1), fun t ht => ?_⟩
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have ht_large : 4 * Real.log K / ε < t := lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) ht)
  -- Upper bound: `(log ‖e^{-t T} Ω‖² + 2 t E) / t ≤ 0`.
  have hshift_norm_le : ∀ x : FockSpace ℌ,
      ‖Real.exp (t * E) • expNegSemigroup T hB t x‖ ≤ ‖x‖ := fun x => by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (t * E) * ‖expNegSemigroup T hB t x‖
        ≤ Real.exp (t * E) * (‖expNegSemigroup T hB t‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left ((expNegSemigroup T hB t).le_opNorm x) (Real.exp_pos _).le
      _ ≤ Real.exp (t * E) * (Real.exp (-t * E) * ‖x‖) := by
          gcongr; exact norm_expNegSemigroup_le T hB hE ht_pos.le
      _ = (Real.exp (t * E) * Real.exp (-t * E)) * ‖x‖ := by ring
      _ = ‖x‖ := by rw [← Real.exp_add]; simp
  have hval_eq : Real.log (‖expNegSemigroup T hB t (vacuum ℌ)‖ ^ 2) + 2 * t * E =
      Real.log (‖Real.exp (t * E) • expNegSemigroup T hB t (vacuum ℌ)‖ ^ 2) := by
    have hpos_v : 0 < ‖expNegSemigroup T hB t (vacuum ℌ)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (expNegSemigroup_apply_ne_zero T hB hvac_ne ht_pos.le))
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul,
      Real.log_mul (Real.exp_pos _).ne' hpos_v.ne', Real.log_exp]
    push_cast; ring
  have hupper : Real.log (‖Real.exp (t * E) • expNegSemigroup T hB t (vacuum ℌ)‖ ^ 2) ≤ 0 := by
    have hle1 : ‖Real.exp (t * E) • expNegSemigroup T hB t (vacuum ℌ)‖ ^ 2 ≤ 1 := by
      have h1 := hshift_norm_le (vacuum ℌ)
      rw [norm_vacuum] at h1
      nlinarith [norm_nonneg (Real.exp (t * E) • expNegSemigroup T hB t (vacuum ℌ))]
    exact Real.log_nonpos (sq_nonneg _) hle1
  -- Lower bound via `L⁴`-truncation at height `M = (K / 2) * exp(t * δ)`.
  set M : ℝ := (K / 2) * Real.exp (t * δ)
  have hM_pos : 0 < M := by positivity
  let S : Set (QSpace ι) := {q | ‖f₀ q‖ ≤ M}
  have hS : MeasurableSet S := measurableSet_le hf₀_meas.norm measurable_const
  let F_M : Lp ℂ 2 (qMeasure ι) :=
    qMulOp (S.indicator fun _ => (1 : ℂ)) (memLp_top_indicator_one hS) F
  have hFM_ae : (F_M : QSpace ι → ℂ) =ᵐ[qMeasure ι]
      fun q => S.indicator (fun _ => (1 : ℂ)) q * f₀ q := by
    filter_upwards [qMulOp_coeFn (S.indicator fun _ => (1 : ℂ)) (memLp_top_indicator_one hS) F,
      hf₀_ae] with q h1 h2
    rw [h1, h2]
  -- `‖F - F_M‖ ≤ Real.sqrt C4 / M ≤ (1 / 2) * exp(-t * δ)`.
  have htail : ‖F - F_M‖ ≤ (1 / 2) * Real.exp (-t * δ) := by
    have hsq : ‖F - F_M‖ ^ 2 ≤ C4 / M ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def]
      have hre : (∫ q, ⟪((F - F_M : Lp ℂ 2 (qMeasure ι)) : QSpace ι → ℂ) q,
          ((F - F_M : Lp ℂ 2 (qMeasure ι)) : QSpace ι → ℂ) q⟫_ℂ ∂qMeasure ι).re =
          ∫ q, ‖((F - F_M : Lp ℂ 2 (qMeasure ι)) : QSpace ι → ℂ) q‖ ^ 2 ∂qMeasure ι := by
        have hc := (Complex.reCLM.integral_comp_comm
          (L2.integrable_inner (𝕜 := ℂ) (F - F_M) (F - F_M))).symm
        change Complex.reCLM (∫ q, _ ∂qMeasure ι) = _
        rw [hc]
        refine integral_congr_ae (Eventually.of_forall fun q => ?_)
        exact inner_self_eq_norm_sq (𝕜 := ℂ) _
      have hintL : Integrable (fun q => ‖((F - F_M : Lp ℂ 2 (qMeasure ι)) : QSpace ι → ℂ) q‖ ^ 2)
          (qMeasure ι) := by
        refine (Complex.reCLM.integrable_comp
          (L2.integrable_inner (𝕜 := ℂ) (F - F_M) (F - F_M))).congr
          (Eventually.of_forall fun q => ?_)
        exact inner_self_eq_norm_sq (𝕜 := ℂ) _
      rw [RCLike.re_to_complex, hre]
      have hC4_eq : C4 / M ^ 2 = ∫ q, (M ^ 2)⁻¹ * ‖f₀ q‖ ^ 4 ∂qMeasure ι := by
        rw [integral_const_mul, div_eq_inv_mul]
      rw [hC4_eq]
      refine integral_mono_ae hintL (hf₀_L4.const_mul (M ^ 2)⁻¹) ?_
      filter_upwards [Lp.coeFn_sub F F_M, hf₀_ae, hFM_ae] with q hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2]
      by_cases hqS : q ∈ S
      · simp [Set.indicator_of_mem hqS]; positivity
      · rw [Set.indicator_of_notMem hqS, zero_mul, sub_zero]
        have hgt : M < ‖f₀ q‖ := not_le.mp hqS
        have hM2 : M ^ 2 ≤ ‖f₀ q‖ ^ 2 := pow_le_pow_left₀ hM_pos.le hgt.le 2
        have hmul : M ^ 2 * ‖f₀ q‖ ^ 2 ≤ ‖f₀ q‖ ^ 4 := by
          have : ‖f₀ q‖ ^ 4 = ‖f₀ q‖ ^ 2 * ‖f₀ q‖ ^ 2 := by ring
          rw [this]; exact mul_le_mul_of_nonneg_right hM2 (sq_nonneg _)
        calc ‖f₀ q‖ ^ 2 = (M ^ 2)⁻¹ * (M ^ 2 * ‖f₀ q‖ ^ 2) := by field_simp [hM_pos.ne']
          _ ≤ (M ^ 2)⁻¹ * ‖f₀ q‖ ^ 4 := mul_le_mul_of_nonneg_left hmul (by positivity)
    have hle_div : ‖F - F_M‖ ≤ Real.sqrt C4 / M := by
      have h1 : Real.sqrt C4 / M ≥ 0 := div_nonneg (Real.sqrt_nonneg C4) hM_pos.le
      have h2 : (Real.sqrt C4 / M) ^ 2 = C4 / M ^ 2 := by rw [div_pow, Real.sq_sqrt hC4_nn]
      nlinarith [norm_nonneg (F - F_M)]
    calc ‖F - F_M‖ ≤ Real.sqrt C4 / M := hle_div
      _ ≤ (Real.sqrt C4 + 1) / M := by gcongr; linarith
      _ = (1 / 2) * Real.exp (-t * δ) := by
          dsimp only [M, K]
          rw [show -t * δ = -(t * δ) by ring, Real.exp_neg]
          have h1 : 0 < Real.sqrt C4 + 1 := by linarith [Real.sqrt_nonneg C4]
          field_simp [h1.ne', (Real.exp_pos (t * δ)).ne']; ring
  -- Compare `B_t F_M` against `M • B_t (qSpaceEquiv Ω)` using positivity preservation!
  let B_t : Lp ℂ 2 (qMeasure ι) →L[ℂ] Lp ℂ 2 (qMeasure ι) :=
    ((Real.exp (t * E) : ℝ) : ℂ) • conjQ J b hb (expNegSemigroup T hB t)
  have hrsmul : ∀ (r : ℝ) (ψ : FockSpace ℌ), r • ψ = (r : ℂ) • ψ := fun r ψ =>
    (Complex.coe_smul r ψ).symm
  have hBt_pos : IsPositivityPreservingQ B_t := by
    intro G hG
    have h0 := hpos t ht_pos.le G hG
    dsimp only [B_t]
    rw [smul_apply]
    constructor
    · filter_upwards [Lp.coeFn_smul ((Real.exp (t * E) : ℝ) : ℂ)
        (conjQ J b hb (expNegSemigroup T hB t) G), h0.1, h0.2] with q hs hr _
      rw [hs, Pi.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]
      exact mul_nonneg (Real.exp_pos _).le hr
    · filter_upwards [Lp.coeFn_smul ((Real.exp (t * E) : ℝ) : ℂ)
        (conjQ J b hb (expNegSemigroup T hB t) G), h0.2] with q hs hi
      rw [hs, Pi.smul_apply, smul_eq_mul, Complex.im_ofReal_mul, hi, mul_zero]
  have hBt_norm : ∀ G : Lp ℂ 2 (qMeasure ι), ‖B_t G‖ ≤ ‖G‖ := fun G => by
    have h1 : B_t G = qSpaceEquiv J b hb
        (Real.exp (t * E) • expNegSemigroup T hB t ((qSpaceEquiv J b hb).symm G)) := by
      dsimp only [B_t]
      rw [smul_apply, conjQ_apply, ← map_smul, ← hrsmul]
    rw [h1, (qSpaceEquiv J b hb).norm_map]
    exact (hshift_norm_le _).trans (by rw [(qSpaceEquiv J b hb).symm.norm_map])
  have hBt_F_ge : Real.exp (-t * δ) ≤ ‖B_t F‖ := by
    have h1 : B_t F = qSpaceEquiv J b hb
        (Real.exp (t * E) • expNegSemigroup T hB t (u : FockSpace ℌ)) := by
      dsimp only [B_t, F]
      rw [smul_apply, conjQ_apply, LinearIsometryEquiv.symm_apply_apply, ← map_smul, ← hrsmul]
    rw [h1, (qSpaceEquiv J b hb).norm_map]
    exact expNegSemigroup_norm_ge_exp_neg_inner T hB E u hu1 ht_pos.le
  have hBt_FM_ge : (1 / 2) * Real.exp (-t * δ) ≤ ‖B_t F_M‖ := by
    have htri : ‖B_t F‖ ≤ ‖B_t F_M‖ + ‖B_t (F - F_M)‖ := by
      have heq : B_t F = B_t F_M + B_t (F - F_M) := by rw [← map_add]; congr 1; abel
      rw [heq]; exact norm_add_le _ _
    have h2 : ‖B_t (F - F_M)‖ ≤ (1 / 2) * Real.exp (-t * δ) := (hBt_norm (F - F_M)).trans htail
    linarith
  have hBt_FM_le : ‖B_t F_M‖ ≤ M * ‖Real.exp (t * E) • expNegSemigroup T hB t (vacuum ℌ)‖ := by
    have hdom_pt : ∀ᵐ q ∂qMeasure ι,
        ‖(B_t F_M : QSpace ι → ℂ) q‖ ≤
          ((B_t (((M : ℝ) : ℂ) • qSpaceEquiv J b hb (vacuum ℌ)) : QSpace ι → ℂ) q).re := by
      have h1 := pointwiseDomQ_self hBt_pos F_M
      have hdiff_nn : IsNonnegQ (((M : ℝ) : ℂ) • qSpaceEquiv J b hb (vacuum ℌ) - absLp F_M) := by
        constructor
        · filter_upwards [Lp.coeFn_sub (((M : ℝ) : ℂ) • qSpaceEquiv J b hb (vacuum ℌ)) (absLp F_M),
            Lp.coeFn_smul ((M : ℝ) : ℂ) (qSpaceEquiv J b hb (vacuum ℌ)),
            qSpaceEquiv_vacuum_coeFn J b hb, absLp_coeFn F_M, hFM_ae] with q hs hsm hv ha hfm
          rw [hs, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, hv, mul_one, ha,
            Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re, sub_nonneg, hfm]
          by_cases hqS : q ∈ S
          · rw [Set.indicator_of_mem hqS, one_mul]; exact hqS
          · rw [Set.indicator_of_notMem hqS, zero_mul, norm_zero]; exact hM_pos.le
        · filter_upwards [Lp.coeFn_sub (((M : ℝ) : ℂ) • qSpaceEquiv J b hb (vacuum ℌ)) (absLp F_M),
            Lp.coeFn_smul ((M : ℝ) : ℂ) (qSpaceEquiv J b hb (vacuum ℌ)),
            qSpaceEquiv_vacuum_coeFn J b hb, absLp_coeFn F_M] with q hs hsm hv ha
          rw [hs, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, hv, mul_one, ha,
            Complex.sub_im, Complex.ofReal_im, Complex.ofReal_im, sub_self]
      have hB_diff := hBt_pos _ hdiff_nn
      filter_upwards [h1, hB_diff.1, Lp.coeFn_sub (B_t (((M : ℝ) : ℂ) • qSpaceEquiv J b hb (vacuum ℌ)))
          (B_t (absLp F_M))] with q hq1 hq2 hsub
      rw [map_sub] at hq2
      rw [hsub, Pi.sub_apply, Complex.sub_re, sub_nonneg] at hq2
      exact hq1.trans hq2
    have hsq : ‖B_t F_M‖ ^ 2 ≤ ‖B_t (((M : ℝ) : ℂ) • qSpaceEquiv J b hb (vacuum ℌ))‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
        L2.inner_def, L2.inner_def]
      simp only [RCLike.re_to_complex]
      have hre1 : (∫ q, ⟪(B_t F_M : QSpace ι → ℂ) q, (B_t F_M : QSpace ι → ℂ) q⟫_ℂ ∂qMeasure ι).re =
          ∫ q, ‖(B_t F_M : QSpace ι → ℂ) q‖ ^ 2 ∂qMeasure ι := by
        have hc := (Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) (B_t F_M) (B_t F_M))).symm
        change Complex.reCLM (∫ q, _ ∂qMeasure ι) = _
        rw [hc]
        exact integral_congr_ae (Eventually.of_forall fun q => inner_self_eq_norm_sq (𝕜 := ℂ) _)
      have hre2 : (∫ q, ⟪(B_t (((M : ℝ) : ℂ) • qSpaceEquiv J b hb (vacuum ℌ)) : QSpace ι → ℂ) q,
          (B_t (((M : ℝ) : ℂ) • qSpaceEquiv J b hb (vacuum ℌ)) : QSpace ι → ℂ) q⟫_ℂ ∂qMeasure ι).re =
          ∫ q, ‖(B_t (((M : ℝ) : ℂ) • qSpaceEquiv J b hb (vacuum ℌ)) : QSpace ι → ℂ) q‖ ^ 2 ∂qMeasure ι := by
        have hc := (Complex.reCLM.integral_comp_comm
          (L2.integrable_inner (𝕜 := ℂ) (B_t (((M : ℝ) : ℂ) • qSpaceEquiv J b hb (vacuum ℌ)))
            (B_t (((M : ℝ) : ℂ) • qSpaceEquiv J b hb (vacuum ℌ))))).symm
        change Complex.reCLM (∫ q, _ ∂qMeasure ι) = _
        rw [hc]
        exact integral_congr_ae (Eventually.of_forall fun q => inner_self_eq_norm_sq (𝕜 := ℂ) _)
      rw [hre1, hre2]
      refine integral_mono_ae
        ((Complex.reCLM.integrable_comp (L2.integrable_inner (𝕜 := ℂ) (B_t F_M) (B_t F_M))).congr
          (Eventually.of_forall fun q => inner_self_eq_norm_sq (𝕜 := ℂ) _))
        ((Complex.reCLM.integrable_comp
          (L2.integrable_inner (𝕜 := ℂ) (B_t (((M : ℝ) : ℂ) • qSpaceEquiv J b hb (vacuum ℌ)))
            (B_t (((M : ℝ) : ℂ) • qSpaceEquiv J b hb (vacuum ℌ))))).congr
          (Eventually.of_forall fun q => inner_self_eq_norm_sq (𝕜 := ℂ) _)) ?_
      filter_upwards [hdom_pt] with q hq
      exact pow_le_pow_left₀ (norm_nonneg _) (hq.trans (Complex.re_le_norm _)) 2
    have hle_norm : ‖B_t F_M‖ ≤ ‖B_t (((M : ℝ) : ℂ) • qSpaceEquiv J b hb (vacuum ℌ))‖ := by
      nlinarith [norm_nonneg (B_t F_M), norm_nonneg (B_t (((M : ℝ) : ℂ) • qSpaceEquiv J b hb (vacuum ℌ)))]
    have hM_pull : ‖B_t (((M : ℝ) : ℂ) • qSpaceEquiv J b hb (vacuum ℌ))‖ =
        M * ‖Real.exp (t * E) • expNegSemigroup T hB t (vacuum ℌ)‖ := by
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
      congr 1
      have h1 : B_t (qSpaceEquiv J b hb (vacuum ℌ)) =
          qSpaceEquiv J b hb (Real.exp (t * E) • expNegSemigroup T hB t (vacuum ℌ)) := by
        dsimp only [B_t]
        rw [smul_apply, conjQ_apply, LinearIsometryEquiv.symm_apply_apply, ← map_smul, ← hrsmul]
      rw [h1, (qSpaceEquiv J b hb).norm_map]
    rwa [hM_pull] at hle_norm
  have hvac_ge : K⁻¹ * Real.exp (-2 * t * δ) ≤
      ‖Real.exp (t * E) • expNegSemigroup T hB t (vacuum ℌ)‖ := by
    have hmul : (1 / 2) * Real.exp (-t * δ) ≤
        M * ‖Real.exp (t * E) • expNegSemigroup T hB t (vacuum ℌ)‖ := hBt_FM_ge.trans hBt_FM_le
    have hdiv := (div_le_iff₀' hM_pos).mpr hmul
    have hsimp : (1 / 2) * Real.exp (-t * δ) / M = K⁻¹ * Real.exp (-2 * t * δ) := by
      dsimp only [M]
      rw [show -2 * t * δ = (-t * δ) + -(t * δ) by ring, Real.exp_add, Real.exp_neg]
      have hK_pos : 0 < K := by linarith
      field_simp [hK_pos.ne', (Real.exp_pos (t * δ)).ne']
    rwa [hsimp] at hdiv
  have hlog_ge : -2 * Real.log K - 4 * t * δ ≤
      Real.log (‖Real.exp (t * E) • expNegSemigroup T hB t (vacuum ℌ)‖ ^ 2) := by
    have hsq_ge : (K⁻¹ * Real.exp (-2 * t * δ)) ^ 2 ≤
        ‖Real.exp (t * E) • expNegSemigroup T hB t (vacuum ℌ)‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hvac_ge 2
    have hlog_mono := Real.log_le_log (by positivity) hsq_ge
    have hL : Real.log ((K⁻¹ * Real.exp (-2 * t * δ)) ^ 2) = -2 * Real.log K - 4 * t * δ := by
      rw [mul_pow, inv_pow, ← Real.exp_nat_mul,
        Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_inv, Real.log_pow, Real.log_exp]
      push_cast; ring
    rwa [hL] at hlog_mono
  rw [Real.dist_eq, sub_zero, hval_eq]
  have hdiv_nonpos : Real.log (‖Real.exp (t * E) • expNegSemigroup T hB t (vacuum ℌ)‖ ^ 2) / t ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hupper ht_pos.le
  rw [abs_of_nonpos hdiv_nonpos, ← neg_div]
  have h1 : -(Real.log (‖Real.exp (t * E) • expNegSemigroup T hB t (vacuum ℌ)‖ ^ 2)) / t ≤
      2 * Real.log K / t + 4 * δ := by
    rw [div_le_iff₀ ht_pos]
    have hmul : (2 * Real.log K / t + 4 * δ) * t = 2 * Real.log K + 4 * t * δ := by
      field_simp [ht_pos.ne']
    linarith
  have h2 : 2 * Real.log K / t < ε / 2 := by
    rw [div_lt_iff₀ ht_pos]
    have h3 := (div_lt_iff₀ hε).mp ht_large
    linarith
  linarith

/-- Core corollary: if `T` has core `span { expVec h | h ∈ V }` and `e^{-t T}` is positivity
preserving in `qSpaceEquiv`, then `(log ‖e^{-t T} Ω‖² + 2 t inf σ(T)) / t → 0`. -/
theorem tendsto_log_norm_sq_div_t_zero_of_expVecCore {ι ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (T : SelfAdjointOperator (FockSpace ℌ)) (hB : T.toPMap.BddBelow)
    (hpos : ∀ t ≥ 0, IsPositivityPreservingQ (conjQ J b hb (expNegSemigroup T hB t)))
    (V : Submodule ℂ ℌ)
    (hcore : T.toPMap.HasCore (Submodule.span ℂ {ψ : FockSpace ℌ | ∃ h : V, ψ = expVec (h : ℌ)})) :
    Tendsto (fun t : ℝ =>
      (Real.log (‖expNegSemigroup T hB t (vacuum ℌ)‖ ^ 2) + 2 * t * infSpectrum T.toPMap) / t)
      atTop (nhds 0) := by
  have : Nontrivial (FockSpace ℌ) := nontrivial_fockSpace
  refine tendsto_log_norm_sq_div_t_zero J b hb T hB hpos fun ε hε => ?_
  -- Find a unit vector `v ∈ D(T)` with `Re ⟪v, T v⟫ < E + ε / 2` via `infSpectrum_eq_rayleighInf`.
  have hray := infSpectrum_eq_rayleighInf T.isSelfAdjoint hB
  have hex_v : ∃ v : T.toPMap.domain, ‖(v : FockSpace ℌ)‖ = 1 ∧
      (⟪(v : FockSpace ℌ), T.toPMap v⟫_ℂ).re < infSpectrum T.toPMap + ε / 2 := by
    by_contra hnot
    push Not at hnot
    have hsb : T.toPMap.IsSemiboundedBelow (infSpectrum T.toPMap + ε / 2) := by
      refine ⟨isSelfAdjoint_isSymmetric T.isSelfAdjoint, fun x => ?_⟩
      by_cases hx0 : (x : FockSpace ℌ) = 0
      · have hx : x = 0 := Subtype.ext hx0
        simp [hx]
      · have hnx : 0 < ‖(x : FockSpace ℌ)‖ := norm_pos_iff.mpr hx0
        let v : T.toPMap.domain := ((‖(x : FockSpace ℌ)‖⁻¹ : ℝ) : ℂ) • x
        have hv1 : ‖(v : FockSpace ℌ)‖ = 1 := by
          change ‖((‖(x : FockSpace ℌ)‖⁻¹ : ℝ) : ℂ) • (x : FockSpace ℌ)‖ = 1
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le),
            inv_mul_cancel₀ hnx.ne']
        have hv := hnot v hv1
        have hscale : (⟪(v : FockSpace ℌ), T.toPMap v⟫_ℂ).re =
            (⟪(x : FockSpace ℌ), T.toPMap x⟫_ℂ).re / ‖(x : FockSpace ℌ)‖ ^ 2 := by
          have hTv : T.toPMap v = ((‖(x : FockSpace ℌ)‖⁻¹ : ℝ) : ℂ) • T.toPMap x :=
            T.toPMap.map_smul _ x
          change (⟪((‖(x : FockSpace ℌ)‖⁻¹ : ℝ) : ℂ) • (x : FockSpace ℌ), T.toPMap v⟫_ℂ).re = _
          rw [hTv, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
            ← Complex.ofReal_mul, Complex.re_ofReal_mul]
          field_simp [hnx.ne']
        rw [hscale, le_div_iff₀ (sq_pos_of_pos hnx)] at hv
        exact hv
    have hle := (le_infSpectrum_iff T.isSelfAdjoint hB _).mpr hsb
    linarith
  obtain ⟨v, hv1, hvE⟩ := hex_v
  let E_V : Submodule ℂ (FockSpace ℌ) :=
    Submodule.span ℂ {ψ : FockSpace ℌ | ∃ h : V, ψ = expVec (h : ℌ)}
  have hclE : (T.toPMap.domRestrict E_V).IsClosable :=
    T.isClosed.isClosable.leIsClosable LinearPMap.domRestrict_le
  have hv_cl : ((v : FockSpace ℌ), T.toPMap v) ∈
      _root_.closure ((T.toPMap.domRestrict E_V).graph : Set (FockSpace ℌ × FockSpace ℌ)) := by
    have hmem : ((v : FockSpace ℌ), T.toPMap v) ∈ T.toPMap.graph := by
      rw [LinearPMap.mem_graph_iff]; exact ⟨v, rfl, rfl⟩
    have hmem2 : ((v : FockSpace ℌ), T.toPMap v) ∈ (T.toPMap.domRestrict E_V).closure.graph := by
      rwa [hcore.2]
    rw [← hclE.graph_closure_eq_closure_graph, ← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hmem2
    exact hmem2
  -- Openness of `{p | p.1 ≠ 0 ∧ Φ p < infSpectrum T + ε}` around `(v, T v)`!
  let Φ : FockSpace ℌ × FockSpace ℌ → ℝ := fun p => (⟪p.1, p.2⟫_ℂ).re / ‖p.1‖ ^ 2
  have hΦ_val : Φ ((v : FockSpace ℌ), T.toPMap v) < infSpectrum T.toPMap + ε := by
    dsimp only [Φ]; rw [hv1, one_pow, div_one]; linarith
  have hopen : IsOpen {p : FockSpace ℌ × FockSpace ℌ | p.1 ≠ 0 ∧ Φ p < infSpectrum T.toPMap + ε} := by
    have h1 : IsOpen {p : FockSpace ℌ × FockSpace ℌ | p.1 ≠ 0} :=
      isOpen_ne.preimage continuous_fst
    have h2 : {p : FockSpace ℌ × FockSpace ℌ | p.1 ≠ 0 ∧ Φ p < infSpectrum T.toPMap + ε} =
        {p | p.1 ≠ 0} ∩ {p | (⟪p.1, p.2⟫_ℂ).re < (infSpectrum T.toPMap + ε) * ‖p.1‖ ^ 2} := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Φ]
      constructor
      · rintro ⟨hp0, hlt⟩
        exact ⟨hp0, (div_lt_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hp0))).mp hlt⟩
      · rintro ⟨hp0, hlt⟩
        exact ⟨hp0, (div_lt_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hp0))).mpr hlt⟩
    rw [h2]
    exact h1.inter (isOpen_lt (Complex.continuous_re.comp (continuous_fst.inner continuous_snd))
      (continuous_const.mul ((continuous_norm.comp continuous_fst).pow 2)))
  have hv_mem_open : ((v : FockSpace ℌ), T.toPMap v) ∈
      {p : FockSpace ℌ × FockSpace ℌ | p.1 ≠ 0 ∧ Φ p < infSpectrum T.toPMap + ε} :=
    ⟨fun h0 => by
      have hv0 : (v : FockSpace ℌ) = 0 := h0
      rw [hv0, norm_zero] at hv1; norm_num at hv1, hΦ_val⟩
  obtain ⟨⟨w, y⟩, ⟨hw0, hwlt⟩, hwy_graph⟩ := mem_closure_iff.mp hv_cl _ hopen hv_mem_open
  change (w, y) ∈ (T.toPMap.domRestrict E_V).graph at hwy_graph
  rw [LinearPMap.mem_graph_iff] at hwy_graph
  rcases hwy_graph with ⟨⟨w', hw'E, hw'dom⟩, hw_eq, hy_eq⟩
  dsimp at hw_eq hy_eq
  subst hw_eq; subst hy_eq
  have hnw : 0 < ‖w'‖ := norm_pos_iff.mpr hw0
  let u : T.toPMap.domain := ((‖w'‖⁻¹ : ℝ) : ℂ) • ⟨w', hw'dom⟩
  refine ⟨u, ?_, ?_, ?_⟩
  · change ‖((‖w'‖⁻¹ : ℝ) : ℂ) • w'‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnw.le),
      inv_mul_cancel₀ hnw.ne']
  · have hTu : T.toPMap u = ((‖w'‖⁻¹ : ℝ) : ℂ) • T.toPMap ⟨w', hw'dom⟩ := T.toPMap.map_smul _ _
    change (⟪((‖w'‖⁻¹ : ℝ) : ℂ) • w', T.toPMap u⟫_ℂ).re < infSpectrum T.toPMap + ε
    rw [hTu, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    have heq : (‖w'‖⁻¹ * ‖w'‖⁻¹) * (⟪w', T.toPMap ⟨w', hw'dom⟩⟫_ℂ).re =
        Φ (w', T.toPMap ⟨w', hw'dom⟩) := by
      dsimp only [Φ]; field_simp [hnw.ne']
    rw [heq]; exact hwlt
  · have hu_span : (u : FockSpace ℌ) ∈
        Submodule.span ℂ {φ : FockSpace ℌ | ∃ h ∈ (V : Set ℌ), φ = expVec h} := by
      change ((‖w'‖⁻¹ : ℝ) : ℂ) • w' ∈ _
      refine Submodule.smul_mem _ _ ?_
      have hset : {ψ : FockSpace ℌ | ∃ h : V, ψ = expVec (h : ℌ)} =
          {φ : FockSpace ℌ | ∃ h ∈ (V : Set ℌ), φ = expVec h} := by
        ext φ; simp
      rwa [← hset]
    exact integrable_norm_pow_four_span_expVec J b hb hu_span

private lemma pow_mul_exp_neg_le_aux {k : ℕ} {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) :
    s ^ k * Real.exp (-t * s) ≤ ((k : ℝ) / (Real.exp 1 * t)) ^ k := by
  cases k with
  | zero =>
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_div]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  | succ n =>
    set m : ℝ := ((n + 1 : ℕ) : ℝ)
    have hm : 0 < m := by positivity
    have h1 : t * s / m ≤ Real.exp (t * s / m - 1) := by linarith [Real.add_one_le_exp (t * s / m - 1)]
    have hpow : (t * s / m) ^ (n + 1) ≤ (Real.exp (t * s / m - 1)) ^ (n + 1) :=
      pow_le_pow_left₀ (by positivity) h1 (n + 1)
    rw [← Real.exp_nat_mul] at hpow
    have hexp_eq : ((n + 1 : ℕ) : ℝ) * (t * s / m - 1) = t * s - m := by
      dsimp [m]; field_simp [hm.ne']
    rw [hexp_eq] at hpow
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

private lemma continuous_pow_mul_expNegFun_aux {a E t : ℝ} (ht : 0 < t) (k : ℕ) :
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
  · rw [ContinuousAt]
    simp only [le_rfl, ↓reduceIte]
    rw [Metric.tendsto_nhds_nhds]
    intro ε hε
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
        dsimp [s]; linarith
      have hs_pos : 0 < s := by linarith [div_nonneg hC hε.le]
      have hbound := pow_mul_exp_neg_le_aux (k := k + 1) ht hs_pos.le
      have hpow : s ^ (k + 1) * Real.exp (-t * s) = s * (s ^ k * Real.exp (-t * s)) := by
        rw [pow_succ']; ring
      rw [hpow] at hbound
      rw [abs_of_nonneg (by positivity)]
      have hdiv : s ^ k * Real.exp (-t * s) ≤ C / s := (le_div_iff₀' hs_pos).mpr hbound
      have hlt : C / s < ε := by
        rw [div_lt_iff₀ hs_pos]
        have h1 : C < ε * (C / ε + 1) := by rw [mul_add, mul_div_cancel₀ _ hε.ne', mul_one]; linarith
        nlinarith
      exact lt_of_le_of_lt hdiv hlt
  · have hev : (fun r : ℝ =>
        if r ≤ 0 then 0 else (a + r⁻¹ - E) ^ k * Real.exp (-t * (a + r⁻¹ - E))) =ᶠ[nhds r₀]
        fun r => (a + r⁻¹ - E) ^ k * Real.exp (-t * (a + r⁻¹ - E)) := by
      filter_upwards [lt_mem_nhds hr] with r hr'
      simp [not_le.mpr hr']
    refine ContinuousAt.congr ?_ hev.symm
    have hlin : ContinuousAt (fun r : ℝ => a + r⁻¹ - E) r₀ :=
      (continuousAt_const.add (continuousAt_inv₀ hr.ne')).sub continuousAt_const
    exact (hlin.pow k).mul (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul hlin))

private lemma powSubExpNeg_zero_eq_aux
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : SelfAdjointOperator H) (hB : T.toPMap.BddBelow)
    {E : ℝ} (hE : T.toPMap.IsSemiboundedBelow E) {t : ℝ} (ht : 0 < t) :
    powSubExpNeg T hB E 0 t = Real.exp (t * E) • expNegSemigroup T hB t := by
  set a := min hB.choose E - 1
  have ha : a < E := by dsimp [a]; linarith [min_le_right hB.choose E]
  rw [expNegSemigroup_eq_at hB hE ha t]
  simp only [powSubExpNeg, expNegSemigroupAt, not_le.mpr ht, ↓reduceIte, pow_zero, one_mul]
  rw [← cfc_const_mul (Real.exp (t * E)) (expNegFun a t) (resolvent T.toPMap (a : ℂ))
    (continuous_expNegFun_aux ht).continuousOn]
  refine cfc_congr fun r _ => ?_
  unfold expNegFun
  split_ifs
  · simp
  · rw [← Real.exp_add]; congr 1; ring

/-- **All-Order Moment Decay for Heat-Semigroup Approximate Ground States**:
if `g ≠ 0` satisfies `(log ‖e^{-t T} g‖² + 2 t E) / t → 0` (where `E = infSpectrum T`), then
for every `k ≥ 1`, `‖(T - E)^k ψ_t‖ = ‖powSubExpNeg T hB E k t g‖ / ‖powSubExpNeg T hB E 0 t g‖ → 0`. -/
theorem tendsto_powSubExpNeg_heatApproxState_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (T : SelfAdjointOperator H) (hB : T.toPMap.BddBelow)
    {g : H} (hg : g ≠ 0)
    (hlog : Tendsto (fun t : ℝ =>
      (Real.log (‖expNegSemigroup T hB t g‖ ^ 2) + 2 * t * infSpectrum T.toPMap) / t)
      atTop (nhds 0))
    {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun t : ℝ =>
      ‖powSubExpNeg T hB (infSpectrum T.toPMap) k t g‖ /
        ‖powSubExpNeg T hB (infSpectrum T.toPMap) 0 t g‖)
      atTop (nhds 0) := by
  set E := infSpectrum T.toPMap
  have hE : T.toPMap.IsSemiboundedBelow E := isSemiboundedBelow_infSpectrum T.isSelfAdjoint hB
  set a := min hB.choose E - 1
  have ha : a < E := by dsimp [a]; linarith [min_le_right hB.choose E]
  have hres : (a : ℂ) ∈ operatorResolventSet T.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint hE ha).1
  set R := resolvent T.toPMap (a : ℂ)
  have hRsa : IsSelfAdjoint R := resolvent_real_isSelfAdjoint T.isSelfAdjoint hres
  have hspec : spectrum ℝ R ⊆ Set.Icc 0 (E - a)⁻¹ := spectrum_resolvent_subset_Icc hE ha
  -- Core `cfc_mono` moment estimate for any `δ > 0` and `t > 0`.
  have hmoment_le : ∀ {δ t : ℝ}, 0 < δ → 0 < t →
      ‖powSubExpNeg T hB E k t g‖ ^ 2 ≤
        δ ^ (2 * k) * ‖powSubExpNeg T hB E 0 t g‖ ^ 2 +
        (((2 * k : ℕ) : ℝ) / (Real.exp 1 * t)) ^ (2 * k) * Real.exp (-t * δ) * ‖g‖ ^ 2 := by
    intro δ t hδ ht
    have h2t : 0 < 2 * t := by linarith
    set C_k : ℝ := (((2 * k : ℕ) : ℝ) / (Real.exp 1 * t)) ^ (2 * k) * Real.exp (-t * δ)
    have hcfc_le :
        powSubExpNeg T hB E (2 * k) (2 * t) ≤
          δ ^ (2 * k) • powSubExpNeg T hB E 0 (2 * t) + C_k • (1 : H →L[ℂ] H) := by
      have hcont0 : Continuous (fun r : ℝ => if r ≤ 0 then 0 else Real.exp (-(2 * t) * (a + r⁻¹ - E))) := by
        simpa only [pow_zero, one_mul] using continuous_pow_mul_expNegFun_aux (a := a) (E := E) h2t 0
      have hcont_mul : ContinuousOn
          (fun r : ℝ => δ ^ (2 * k) * (if r ≤ 0 then 0 else Real.exp (-(2 * t) * (a + r⁻¹ - E))))
          (spectrum ℝ R) :=
        (continuous_const.mul hcont0).continuousOn
      simp only [powSubExpNeg, not_le.mpr h2t, ↓reduceIte, pow_zero, one_mul]
      rw [← Algebra.algebraMap_eq_smul_one C_k,
          ← cfc_const_mul (δ ^ (2 * k))
            (fun r : ℝ => if r ≤ 0 then 0 else Real.exp (-(2 * t) * (a + r⁻¹ - E))) R hcont0.continuousOn,
          ← cfc_const (R := ℝ) C_k R hRsa,
          ← cfc_add R _ _ hcont_mul continuousOn_const]
      refine cfc_mono (hf := (continuous_pow_mul_expNegFun_aux (a := a) (E := E) h2t (2 * k)).continuousOn)
        (hg := hcont_mul.add continuousOn_const) fun r hr => ?_
      have ⟨hr0, hr1⟩ := hspec hr
      split_ifs with hle
      · simp; positivity
      · push Not at hle
        have hEa : 0 < E - a := sub_pos.mpr ha
        have hinv : E - a ≤ r⁻¹ := (le_inv_comm₀ hEa hle).mpr hr1
        set s : ℝ := a + r⁻¹ - E
        have hs : 0 ≤ s := by dsimp [s]; linarith
        by_cases hsd : s ≤ δ
        · have hpow : s ^ (2 * k) ≤ δ ^ (2 * k) := pow_le_pow_left₀ hs hsd (2 * k)
          have h1 : s ^ (2 * k) * Real.exp (-(2 * t) * s) ≤
              δ ^ (2 * k) * Real.exp (-(2 * t) * s) :=
            mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
          have hCk_nn : 0 ≤ C_k := by positivity
          linarith
        · push Not at hsd
          have h1 := pow_mul_exp_neg_le_aux (k := 2 * k) ht hs
          have h2 : Real.exp (-t * s) ≤ Real.exp (-t * δ) :=
            Real.exp_le_exp.mpr (by nlinarith)
          have hsplit : Real.exp (-(2 * t) * s) = Real.exp (-t * s) * Real.exp (-t * s) := by
            rw [← Real.exp_add]; congr 1; ring
          have hprod : s ^ (2 * k) * Real.exp (-(2 * t) * s) ≤ C_k := by
            rw [hsplit, ← mul_assoc]
            dsimp only [C_k]
            exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
          have hnn : 0 ≤ δ ^ (2 * k) * Real.exp (-(2 * t) * s) := by positivity
          linarith
    have hpos_diff := (ContinuousLinearMap.le_def.mp hcfc_le).re_inner_nonneg_left g
    simp only [sub_apply, add_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_add_left,
      map_sub, map_add, sub_nonneg] at hpos_diff
    -- Identify `Re ⟪P_{2k}(2t) g, g⟫ = ‖P_k(t) g‖²` and `Re ⟪P_0(2t) g, g⟫ = ‖P_0(t) g‖²`.
    have hsq_P : ∀ j : ℕ, (⟪powSubExpNeg T hB E (2 * j) (2 * t) g, g⟫_ℂ).re =
        ‖powSubExpNeg T hB E j t g‖ ^ 2 := fun j => by
      have hmul : powSubExpNeg T hB E j t * powSubExpNeg T hB E j t =
          powSubExpNeg T hB E (2 * j) (2 * t) := by
        simp only [powSubExpNeg, not_le.mpr ht, not_le.mpr h2t, ↓reduceIte]
        rw [← cfc_mul _ _ R (continuous_pow_mul_expNegFun_aux ht j).continuousOn
          (continuous_pow_mul_expNegFun_aux ht j).continuousOn]
        refine cfc_congr fun r _ => ?_
        split_ifs
        · simp
        · calc (a + r⁻¹ - E) ^ j * Real.exp (-t * (a + r⁻¹ - E)) *
                ((a + r⁻¹ - E) ^ j * Real.exp (-t * (a + r⁻¹ - E)))
              = ((a + r⁻¹ - E) ^ j * (a + r⁻¹ - E) ^ j) *
                (Real.exp (-t * (a + r⁻¹ - E)) * Real.exp (-t * (a + r⁻¹ - E))) := by ring
            _ = (a + r⁻¹ - E) ^ (2 * j) * Real.exp (-(2 * t) * (a + r⁻¹ - E)) := by
                rw [← pow_add, ← Real.exp_add, two_mul]; congr 2; ring
      have hsa : IsSelfAdjoint (powSubExpNeg T hB E j t) := by
        simp only [powSubExpNeg, not_le.mpr ht, ↓reduceIte]; exact isSelfAdjoint_cfc_real _
      rw [← hmul]
      change (⟪powSubExpNeg T hB E j t (powSubExpNeg T hB E j t g), g⟫_ℂ).re = _
      rw [← ContinuousLinearMap.adjoint_inner_right,
        show (powSubExpNeg T hB E j t).adjoint = powSubExpNeg T hB E j t from hsa]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) _
    have hsmul_re : ∀ (r : ℝ) (v : H), (⟪r • v, g⟫_ℂ).re = r * (⟪v, g⟫_ℂ).re := fun r v => by
      rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
    simp only [RCLike.re_to_complex] at hpos_diff
    rw [hsq_P k, hsmul_re, hsq_P 0, hsmul_re] at hpos_diff
    have hgg : (⟪g, g⟫_ℂ).re = ‖g‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) g
    rw [hgg] at hpos_diff
    exact hpos_diff
  -- Pass to `t → ∞` using `f(t) / t → 0`!
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := min 1 (ε ^ 2 / 2)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ_pow : δ ^ (2 * k) ≤ ε ^ 2 / 2 := by
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have h2k : 1 ≤ 2 * k := by omega
    calc δ ^ (2 * k) ≤ δ ^ 1 := pow_le_pow_of_le_one hδ_pos.le hδ1 h2k
      _ = δ := pow_one _
      _ ≤ ε ^ 2 / 2 := min_le_right _ _
  -- Eventually `f(t) / t > -δ / 2`, so `exp(-t * δ - f(t)) ≤ exp(-(δ / 2) * t) → 0`!
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hlog (δ / 2) (by positivity)
  set A_k : ℝ := (((2 * k : ℕ) : ℝ) / Real.exp 1) ^ (2 * k) * ‖g‖ ^ 2
  have hA_nn : 0 ≤ A_k := by positivity
  -- Use `exp(-(δ/2) t) ≤ ((δ/2) t)⁻¹` for `t > 0` to give an explicit `T₂`!
  refine ⟨max (max 1 T₁) (2 * (A_k + 1) / (δ * (ε ^ 2 / 2)) + 1), fun t ht => ?_⟩
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) ht)
  have htT1 : T₁ ≤ t := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) ht)
  have htT2 : 2 * (A_k + 1) / (δ * (ε ^ 2 / 2)) < t :=
    lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) ht)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hP0_eq := powSubExpNeg_zero_eq_aux T hB hE ht_pos
  have hP0_pos : 0 < ‖powSubExpNeg T hB E 0 t g‖ ^ 2 := by
    rw [hP0_eq, smul_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hne := expNegSemigroup_apply_ne_zero T hB hg ht_pos.le
    positivity
  have hlog_bd : -(δ / 2) * t ≤ Real.log (‖powSubExpNeg T hB E 0 t g‖ ^ 2) := by
    have h1 := hT₁ t htT1
    rw [Real.dist_eq, sub_zero, abs_lt] at h1
    have hval : Real.log (‖expNegSemigroup T hB t g‖ ^ 2) + 2 * t * E =
        Real.log (‖powSubExpNeg T hB E 0 t g‖ ^ 2) := by
      have hne := expNegSemigroup_apply_ne_zero T hB hg ht_pos.le
      rw [hP0_eq, smul_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
        ← Real.exp_nat_mul, Real.log_mul (Real.exp_pos _).ne' (sq_pos_of_pos (norm_pos_iff.mpr hne)).ne',
        Real.log_exp]
      push_cast; ring
    rw [hval] at h1
    have h2 := (lt_div_iff₀ ht_pos).mp h1.1
    linarith
  have hP0_ge : Real.exp (-(δ / 2) * t) ≤ ‖powSubExpNeg T hB E 0 t g‖ ^ 2 := by
    have h1 := Real.exp_le_exp.mpr hlog_bd
    rwa [Real.exp_log hP0_pos] at h1
  have hbound := hmoment_le hδ_pos ht_pos
  have hdiv : (‖powSubExpNeg T hB E k t g‖ / ‖powSubExpNeg T hB E 0 t g‖) ^ 2 ≤
      δ ^ (2 * k) +
      (((2 * k : ℕ) : ℝ) / (Real.exp 1 * t)) ^ (2 * k) * Real.exp (-t * δ) * ‖g‖ ^ 2 /
        ‖powSubExpNeg T hB E 0 t g‖ ^ 2 := by
    rw [div_pow, div_le_iff₀ hP0_pos]
    have hmul : (δ ^ (2 * k) +
        (((2 * k : ℕ) : ℝ) / (Real.exp 1 * t)) ^ (2 * k) * Real.exp (-t * δ) * ‖g‖ ^ 2 /
          ‖powSubExpNeg T hB E 0 t g‖ ^ 2) * ‖powSubExpNeg T hB E 0 t g‖ ^ 2 =
        δ ^ (2 * k) * ‖powSubExpNeg T hB E 0 t g‖ ^ 2 +
        (((2 * k : ℕ) : ℝ) / (Real.exp 1 * t)) ^ (2 * k) * Real.exp (-t * δ) * ‖g‖ ^ 2 := by
      rw [add_mul, div_mul_cancel₀ _ hP0_pos.ne']
    linarith
  have hterm2_lt : (((2 * k : ℕ) : ℝ) / (Real.exp 1 * t)) ^ (2 * k) * Real.exp (-t * δ) * ‖g‖ ^ 2 /
      ‖powSubExpNeg T hB E 0 t g‖ ^ 2 < ε ^ 2 / 2 := by
    have ht_pow : (((2 * k : ℕ) : ℝ) / (Real.exp 1 * t)) ^ (2 * k) ≤
        (((2 * k : ℕ) : ℝ) / Real.exp 1) ^ (2 * k) := by
      refine pow_le_pow_left₀ (by positivity) ?_ (2 * k)
      have h1 : Real.exp 1 ≤ Real.exp 1 * t := by nlinarith [Real.exp_pos 1]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.exp_pos 1) h1
    have hexp_ratio : Real.exp (-t * δ) / ‖powSubExpNeg T hB E 0 t g‖ ^ 2 ≤
        Real.exp (-(δ / 2 * t)) := by
      calc Real.exp (-t * δ) / ‖powSubExpNeg T hB E 0 t g‖ ^ 2
          ≤ Real.exp (-t * δ) / Real.exp (-(δ / 2) * t) :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hP0_ge
        _ = Real.exp (-(δ / 2 * t)) := by rw [← Real.exp_sub]; congr 1; ring
    have hexp_inv : Real.exp (-(δ / 2 * t)) ≤ (δ / 2 * t)⁻¹ := by
      have h1 : δ / 2 * t ≤ Real.exp (δ / 2 * t) := by linarith [Real.add_one_le_exp (δ / 2 * t)]
      rw [Real.exp_neg]
      exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr h1
    calc (((2 * k : ℕ) : ℝ) / (Real.exp 1 * t)) ^ (2 * k) * Real.exp (-t * δ) * ‖g‖ ^ 2 /
            ‖powSubExpNeg T hB E 0 t g‖ ^ 2
        = ((((2 * k : ℕ) : ℝ) / (Real.exp 1 * t)) ^ (2 * k) * ‖g‖ ^ 2) *
            (Real.exp (-t * δ) / ‖powSubExpNeg T hB E 0 t g‖ ^ 2) := by ring
      _ ≤ A_k * Real.exp (-(δ / 2 * t)) := by
            refine mul_le_mul ?_ hexp_ratio (by positivity) hA_nn
            dsimp only [A_k]; exact mul_le_mul_of_nonneg_right ht_pow (sq_nonneg _)
      _ ≤ A_k * (δ / 2 * t)⁻¹ := mul_le_mul_of_nonneg_left hexp_inv hA_nn
      _ < (A_k + 1) * (δ / 2 * t)⁻¹ := by
            have : 0 < (δ / 2 * t)⁻¹ := by positivity
            linarith
      _ < ε ^ 2 / 2 := by
            rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
            have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < δ * (ε ^ 2 / 2))).mp htT2
            linarith
  have hsq_lt : (‖powSubExpNeg T hB E k t g‖ / ‖powSubExpNeg T hB E 0 t g‖) ^ 2 < ε ^ 2 := by
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
  nlinarith [div_nonneg (norm_nonneg (powSubExpNeg T hB E k t g))
    (norm_nonneg (powSubExpNeg T hB E 0 t g))]

/-- **Residual & Energy-Defect Convergence for Heat-Semigroup Approximate Ground States**:
under the same log-norm asymptotic hypothesis, `‖(T - E) ψ_t‖ → 0` and
`Re ⟪ψ_t, T ψ_t⟫ - E → 0` as `t → ∞`. -/
theorem tendsto_heatApproxState_residual_and_energy_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (T : SelfAdjointOperator H) (hB : T.toPMap.BddBelow)
    {g : H} (hg : g ≠ 0)
    (hlog : Tendsto (fun t : ℝ =>
      (Real.log (‖expNegSemigroup T hB t g‖ ^ 2) + 2 * t * infSpectrum T.toPMap) / t)
      atTop (nhds 0)) :
    Tendsto (fun t : ℝ =>
      if ht : 0 < t then
        ‖T.toPMap ⟨heatApproxState T hB g t, heatApproxState_mem_domain T hB g ht⟩ -
          (infSpectrum T.toPMap : ℂ) • heatApproxState T hB g t‖
      else 0) atTop (nhds 0) ∧
    Tendsto (fun t : ℝ =>
      if ht : 0 < t then
        (⟪heatApproxState T hB g t,
          T.toPMap ⟨heatApproxState T hB g t, heatApproxState_mem_domain T hB g ht⟩⟫_ℂ).re -
          infSpectrum T.toPMap
      else 0) atTop (nhds 0) := by
  set E := infSpectrum T.toPMap
  have hE : T.toPMap.IsSemiboundedBelow E := isSemiboundedBelow_infSpectrum T.isSelfAdjoint hB
  set a := min hB.choose E - 1
  have ha : a < E := by dsimp [a]; linarith [min_le_right hB.choose E]
  have hres_lim := tendsto_powSubExpNeg_heatApproxState_zero T hB hg hlog (k := 1) le_rfl
  have hres_eq : ∀ t : ℝ, (ht : 0 < t) →
      ‖T.toPMap ⟨heatApproxState T hB g t, heatApproxState_mem_domain T hB g ht⟩ -
        (E : ℂ) • heatApproxState T hB g t‖ =
      ‖powSubExpNeg T hB E 1 t g‖ / ‖powSubExpNeg T hB E 0 t g‖ := by
    intro t ht
    have hP0 := powSubExpNeg_zero_eq_aux T hB hE ht
    have hP1 : powSubExpNeg T hB E 1 t g =
        Real.exp (t * E) • (T.toPMap ⟨expNegSemigroup T hB t g, expNegSemigroup_maps_into_domain T hB ht g⟩ -
          (E : ℂ) • expNegSemigroup T hB t g) := by
      have happly := apply_expNegSemigroup_eq_cfc T hB hE ha ht g
      rw [happly, expNegSemigroup_eq_at hB hE ha t]
      simp only [powSubExpNeg, expNegSemigroupAt, not_le.mpr ht, ↓reduceIte, pow_one]
      have hsub_cfc : cfc (fun r : ℝ => if r ≤ 0 then 0 else (a + r⁻¹) * Real.exp (-t * (a + r⁻¹)))
            (resolvent T.toPMap (a : ℂ)) -
          E • cfc (expNegFun a t) (resolvent T.toPMap (a : ℂ)) =
          cfc (fun r : ℝ => if r ≤ 0 then 0 else (a + r⁻¹ - E) * Real.exp (-t * (a + r⁻¹)))
            (resolvent T.toPMap (a : ℂ)) := by
        have hcont1 : ContinuousOn
            (fun r : ℝ => if r ≤ 0 then 0 else (a + r⁻¹) * Real.exp (-t * (a + r⁻¹)))
            (spectrum ℝ (resolvent T.toPMap (a : ℂ))) := by
          have h' : ContinuousOn
              (fun r : ℝ => if r ≤ 0 then 0 else (a + r⁻¹ - 0) ^ 1 * Real.exp (-t * (a + r⁻¹ - 0)))
              (spectrum ℝ (resolvent T.toPMap (a : ℂ))) :=
            (continuous_pow_mul_expNegFun_aux (a := a) (E := 0) ht 1).continuousOn
          simpa only [sub_zero, pow_one] using h'
        have hcontE : ContinuousOn (fun r : ℝ => E * expNegFun a t r)
            (spectrum ℝ (resolvent T.toPMap (a : ℂ))) :=
          (continuous_const.mul (continuous_expNegFun_aux ht)).continuousOn
        rw [← cfc_const_mul E (expNegFun a t) _ (continuous_expNegFun_aux ht).continuousOn,
          ← cfc_sub _ _ _ hcont1 hcontE]
        refine cfc_congr fun r _ => ?_
        unfold expNegFun
        split_ifs
        · simp
        · ring
      have hscale_cfc : Real.exp (t * E) •
            cfc (fun r : ℝ => if r ≤ 0 then 0 else (a + r⁻¹ - E) * Real.exp (-t * (a + r⁻¹)))
              (resolvent T.toPMap (a : ℂ)) =
          cfc (fun r : ℝ => if r ≤ 0 then 0 else (a + r⁻¹ - E) * Real.exp (-t * (a + r⁻¹ - E)))
            (resolvent T.toPMap (a : ℂ)) := by
        have hcont2 : ContinuousOn
            (fun r : ℝ => if r ≤ 0 then 0 else (a + r⁻¹ - E) * Real.exp (-t * (a + r⁻¹)))
            (spectrum ℝ (resolvent T.toPMap (a : ℂ))) := by
          have h1 : ContinuousOn
              (fun r : ℝ => if r ≤ 0 then 0 else (a + r⁻¹) * Real.exp (-t * (a + r⁻¹)))
              (spectrum ℝ (resolvent T.toPMap (a : ℂ))) := by
            have h' : ContinuousOn
                (fun r : ℝ => if r ≤ 0 then 0 else (a + r⁻¹ - 0) ^ 1 * Real.exp (-t * (a + r⁻¹ - 0)))
                (spectrum ℝ (resolvent T.toPMap (a : ℂ))) :=
              (continuous_pow_mul_expNegFun_aux (a := a) (E := 0) ht 1).continuousOn
            simpa only [sub_zero, pow_one] using h'
          have h2 : ContinuousOn (fun r : ℝ => E * expNegFun a t r)
              (spectrum ℝ (resolvent T.toPMap (a : ℂ))) :=
            (continuous_const.mul (continuous_expNegFun_aux ht)).continuousOn
          refine (h1.sub h2).congr fun r _ => ?_
          unfold expNegFun
          by_cases hr : r ≤ 0 <;> simp [hr, sub_mul]
        rw [← cfc_const_mul (Real.exp (t * E)) _ _ hcont2]
        refine cfc_congr fun r _ => ?_
        split_ifs
        · simp
        · rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      have hEq := congrArg (fun L : H →L[ℂ] H => L g)
        (hscale_cfc.symm.trans (congrArg (Real.exp (t * E) • ·) hsub_cfc.symm))
      rw [smul_apply, sub_apply, smul_apply, ← Complex.coe_smul E] at hEq
      exact hEq
    have hT_heat : T.toPMap ⟨heatApproxState T hB g t, heatApproxState_mem_domain T hB g ht⟩ -
        (E : ℂ) • heatApproxState T hB g t =
        ((‖expNegSemigroup T hB t g‖⁻¹ : ℝ) : ℂ) •
          (T.toPMap ⟨expNegSemigroup T hB t g, expNegSemigroup_maps_into_domain T hB ht g⟩ -
            (E : ℂ) • expNegSemigroup T hB t g) := by
      have hmap : T.toPMap ⟨heatApproxState T hB g t, heatApproxState_mem_domain T hB g ht⟩ =
          ((‖expNegSemigroup T hB t g‖⁻¹ : ℝ) : ℂ) •
            T.toPMap ⟨expNegSemigroup T hB t g, expNegSemigroup_maps_into_domain T hB ht g⟩ :=
        T.toPMap.map_smul _ ⟨expNegSemigroup T hB t g, expNegSemigroup_maps_into_domain T hB ht g⟩
      rw [hmap, heatApproxState, smul_sub, smul_comm ((‖expNegSemigroup T hB t g‖⁻¹ : ℝ) : ℂ) (E : ℂ)]
    rw [hT_heat, hP1, hP0, smul_apply, norm_smul, norm_smul, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      Real.norm_of_nonneg (Real.exp_pos _).le,
      mul_div_mul_left _ _ (Real.exp_pos _).ne', div_eq_inv_mul]
  have hres_tend : Tendsto (fun t : ℝ =>
      if ht : 0 < t then
        ‖T.toPMap ⟨heatApproxState T hB g t, heatApproxState_mem_domain T hB g ht⟩ -
          (E : ℂ) • heatApproxState T hB g t‖
      else 0) atTop (nhds 0) := by
    refine hres_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [dite_eq_left ht, hres_eq t ht]
  refine ⟨hres_tend, ?_⟩
  refine squeeze_zero' ?_ ?_ hres_tend
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [dite_eq_left ht]
    have h1 := hE.2 ⟨heatApproxState T hB g t, heatApproxState_mem_domain T hB g ht⟩
    rw [norm_heatApproxState T hB hg ht.le, one_pow, mul_one] at h1
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [dite_eq_left ht, dite_eq_left ht]
    set ψ := heatApproxState T hB g t
    have hψ1 : ‖ψ‖ = 1 := norm_heatApproxState T hB hg ht.le
    have hψψ : (⟪ψ, ψ⟫_ℂ).re = ‖ψ‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) ψ
    have hdiff : (⟪ψ, T.toPMap ⟨ψ, heatApproxState_mem_domain T hB g ht⟩⟫_ℂ).re - E =
        (⟪ψ, T.toPMap ⟨ψ, heatApproxState_mem_domain T hB g ht⟩ - (E : ℂ) • ψ⟫_ℂ).re := by
      rw [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul,
        hψψ, hψ1, one_pow, mul_one]
    rw [hdiff]
    calc (⟪ψ, T.toPMap ⟨ψ, heatApproxState_mem_domain T hB g ht⟩ - (E : ℂ) • ψ⟫_ℂ).re
        ≤ ‖⟪ψ, T.toPMap ⟨ψ, heatApproxState_mem_domain T hB g ht⟩ - (E : ℂ) • ψ⟫_ℂ‖ :=
          Complex.re_le_norm _
      _ ≤ ‖ψ‖ * ‖T.toPMap ⟨ψ, heatApproxState_mem_domain T hB g ht⟩ - (E : ℂ) • ψ‖ :=
          norm_inner_le_norm _ _
      _ = ‖T.toPMap ⟨ψ, heatApproxState_mem_domain T hB g ht⟩ - (E : ℂ) • ψ‖ := by
          rw [hψ1, one_mul]

end HeatApproxStates

/-! ### Section 5: Faris Ergodicity, Resolvent Positivity Improving, and Perron–Frobenius -/

section ErgodicityPerronFrobenius

/-! #### 5a. Laplace Transform FTC and Resolvent Positivity -/

section LaplaceTransform

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Finite-horizon Laplace transform FTC**: for `T ≥ m`, `a < m`, and `M ≥ 0`,
`∫ t in 0..M, e^{a t} e^{-t T} x = R_a x - e^{a M} e^{-M T} (R_a x)`. -/
theorem integral_expNegSemigroup_eq_sub_resolvent (T : SelfAdjointOperator H)
    (hB : T.toPMap.BddBelow) {m a : ℝ} (hm : T.toPMap.IsSemiboundedBelow m) (ha : a < m)
    {M : ℝ} (hM : 0 ≤ M) (x : H) :
    ∫ t in (0 : ℝ)..M, Real.exp (a * t) • expNegSemigroup T hB t x =
      resolvent T.toPMap (a : ℂ) x -
        Real.exp (a * M) • expNegSemigroup T hB M (resolvent T.toPMap (a : ℂ) x) := by
  have hres : (a : ℂ) ∈ operatorResolventSet T.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint hm ha).1
  set R : H →L[ℂ] H := resolvent T.toPMap (a : ℂ)
  let f : ℝ → H := fun t => -(Real.exp (a * t) • expNegSemigroup T hB t (R x))
  have hf_cont : ContinuousOn f (Set.Icc 0 M) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
      ((expNegSemigroup_continuousOn T hB (R x)).mono Set.Icc_subset_Ici_self)).neg
  have hf'_cont : ContinuousOn (fun t : ℝ => Real.exp (a * t) • expNegSemigroup T hB t x)
      (Set.Icc 0 M) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
      ((expNegSemigroup_continuousOn T hB x).mono Set.Icc_subset_Ici_self)
  have hf_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) M,
      HasDerivAt f (Real.exp (a * t) • expNegSemigroup T hB t x) t := by
    intro t ht
    have hd_exp : HasDerivAt (fun s : ℝ => Real.exp (a * s)) (a * Real.exp (a * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ => a * s) a t := by
        simpa using (hasDerivAt_id t).const_mul a
      convert hlin.exp using 1
      ring
    have hd_S := expNegSemigroup_hasDerivAt_of_pos T hB ht.1 (R x)
    have hd_neg := (hd_exp.smul hd_S).neg
    convert hd_neg using 1
    -- Identify `-(a e^{a t} S_t(R x) + e^{a t} (-T S_t(R x))) = e^{a t} S_t x`
    have hcomm := expNegSemigroup_comm_resolvent T hB hm ha t
    have hSR : expNegSemigroup T hB t (R x) = R (expNegSemigroup T hB t x) :=
      congrArg (fun L : H →L[ℂ] H => L x) hcomm
    have hsub := subScalar_resolvent_apply hres (expNegSemigroup T hB t x)
    have hmk : (⟨R (expNegSemigroup T hB t x),
        resolvent_mem_domain hres (expNegSemigroup T hB t x)⟩ : T.toPMap.domain) =
        ⟨expNegSemigroup T hB t (R x), expNegSemigroup_maps_into_domain T hB ht.1 (R x)⟩ :=
      Subtype.ext hSR.symm
    rw [hmk, ← hSR] at hsub
    have hTe : T.toPMap ⟨expNegSemigroup T hB t (R x),
        expNegSemigroup_maps_into_domain T hB ht.1 (R x)⟩ =
        expNegSemigroup T hB t x + a • expNegSemigroup T hB t (R x) := by
      have h1 := eq_add_of_sub_eq hsub
      simpa [Complex.coe_smul] using h1
    rw [hTe, smul_neg, neg_add, neg_neg, smul_add, smul_smul, mul_comm (Real.exp (a * t)) a]
    abel
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hM hf_cont hf_deriv
    (hf'_cont.intervalIntegrable_of_Icc hM)
  rw [hftc]
  simp only [f, mul_zero, Real.exp_zero, one_smul, expNegSemigroup_zero,
    one_apply_eq_self, sub_neg_eq_add]
  abel

/-- **Laplace transform limit**: for `T ≥ m` and `a < m`,
`∫ t in 0..M, e^{a t} e^{-t T} x → (T - a)⁻¹ x` in norm as `M → ∞`. -/
theorem tendsto_integral_expNegSemigroup_resolvent (T : SelfAdjointOperator H)
    (hB : T.toPMap.BddBelow) {m a : ℝ} (hm : T.toPMap.IsSemiboundedBelow m) (ha : a < m)
    (x : H) :
    Tendsto (fun M : ℝ => ∫ t in (0 : ℝ)..M, Real.exp (a * t) • expNegSemigroup T hB t x)
      atTop (𝓝 (resolvent T.toPMap (a : ℂ) x)) := by
  set R : H →L[ℂ] H := resolvent T.toPMap (a : ℂ)
  have htail : Tendsto (fun M : ℝ => Real.exp (a * M) • expNegSemigroup T hB M (R x))
      atTop (𝓝 (0 : H)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdom : Tendsto (fun M : ℝ => Real.exp ((a - m) * M) * ‖R x‖) atTop (𝓝 0) := by
      have hneg : Tendsto (fun M : ℝ => (a - m) * M) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (sub_neg.mpr ha) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp hneg).mul_const ‖R x‖
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hdom
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (a * M) * ‖expNegSemigroup T hB M (R x)‖
        ≤ Real.exp (a * M) * (‖expNegSemigroup T hB M‖ * ‖R x‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (Real.exp_pos _).le
      _ ≤ Real.exp (a * M) * (Real.exp (-M * m) * ‖R x‖) := by
          gcongr; exact norm_expNegSemigroup_le T hB hm hM
      _ = Real.exp ((a - m) * M) * ‖R x‖ := by
          rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hsub : Tendsto (fun M : ℝ => R x - Real.exp (a * M) • expNegSemigroup T hB M (R x))
      atTop (𝓝 (R x)) := by
    simpa using tendsto_const_nhds.sub htail
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
  exact (integral_expNegSemigroup_eq_sub_resolvent T hB hm ha hM x).symm

end LaplaceTransform

section ResolventPositivity

variable {ι ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]

/-- Finite-horizon Laplace integral of a positivity-preserving heat semigroup preserves `IsNonnegQ`. -/
private lemma isNonnegQ_integral_conjQ_expNegSemigroup
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (T : SelfAdjointOperator (FockSpace ℌ)) (hB : T.toPMap.BddBelow)
    (hpos : ∀ t : ℝ, 0 ≤ t → IsPositivityPreservingQ (conjQ J b hb (expNegSemigroup T hB t)))
    (a : ℝ) {M : ℝ} (hM : 0 ≤ M) {F : Lp ℂ 2 (qMeasure ι)} (hF : IsNonnegQ F) :
    IsNonnegQ (qSpaceEquiv J b hb
      (∫ t in (0 : ℝ)..M, Real.exp (a * t) •
        expNegSemigroup T hB t ((qSpaceEquiv J b hb).symm F))) := by
  have hcont_x : ContinuousOn
      (fun t : ℝ => Real.exp (a * t) • expNegSemigroup T hB t ((qSpaceEquiv J b hb).symm F))
      (Set.Icc 0 M) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
      ((expNegSemigroup_continuousOn T hB ((qSpaceEquiv J b hb).symm F)).mono
        Set.Icc_subset_Ici_self)
  have hint_x : IntervalIntegrable
      (fun t : ℝ => Real.exp (a * t) • expNegSemigroup T hB t ((qSpaceEquiv J b hb).symm F))
      volume 0 M :=
    hcont_x.intervalIntegrable_of_Icc hM
  rw [isNonnegQ_iff_forall_inner]
  intro G hG
  let L : FockSpace ℌ →L[ℝ] ℂ :=
    ((innerSL ℂ G).comp (qSpaceEquiv J b hb).toLinearIsometry.toContinuousLinearMap).restrictScalars ℝ
  have hL_eq : ∀ t : ℝ,
      L (Real.exp (a * t) • expNegSemigroup T hB t ((qSpaceEquiv J b hb).symm F)) =
        Real.exp (a * t) • ⟪G, conjQ J b hb (expNegSemigroup T hB t) F⟫_ℂ := fun t => by
    change ⟪G, qSpaceEquiv J b hb
      (Real.exp (a * t) • expNegSemigroup T hB t ((qSpaceEquiv J b hb).symm F))⟫_ℂ = _
    have hrsmul : ∀ (r : ℝ) (v : FockSpace ℌ), r • v = (r : ℂ) • v := fun r v =>
      (Complex.coe_smul r v).symm
    rw [hrsmul, map_smul, inner_smul_right, ← Complex.real_smul]
    rfl
  have hcomm : ⟪G, qSpaceEquiv J b hb
      (∫ t in (0 : ℝ)..M, Real.exp (a * t) •
        expNegSemigroup T hB t ((qSpaceEquiv J b hb).symm F))⟫_ℂ =
      ∫ t in (0 : ℝ)..M, Real.exp (a * t) •
        ⟪G, conjQ J b hb (expNegSemigroup T hB t) F⟫_ℂ := by
    have h1 := L.intervalIntegral_comp_comm hint_x
    change L (∫ t in (0 : ℝ)..M, _) = _
    rw [← h1]
    exact intervalIntegral.integral_congr fun t _ => hL_eq t
  rw [hcomm]
  have hint_c : IntervalIntegrable
      (fun t : ℝ => Real.exp (a * t) • ⟪G, conjQ J b hb (expNegSemigroup T hB t) F⟫_ℂ)
      volume 0 M := by
    have hcont_c : ContinuousOn
        (fun t : ℝ => Real.exp (a * t) • ⟪G, conjQ J b hb (expNegSemigroup T hB t) F⟫_ℂ)
        (Set.Icc 0 M) :=
      (L.continuous.comp_continuousOn hcont_x).congr fun t _ => (hL_eq t).symm
    exact hcont_c.intervalIntegrable_of_Icc hM
  have hre : (∫ t in (0 : ℝ)..M, Real.exp (a * t) •
      ⟪G, conjQ J b hb (expNegSemigroup T hB t) F⟫_ℂ).re =
      ∫ t in (0 : ℝ)..M, (Real.exp (a * t) •
        ⟪G, conjQ J b hb (expNegSemigroup T hB t) F⟫_ℂ).re := by
    change Complex.reCLM (∫ t in (0 : ℝ)..M, _) = _
    exact (Complex.reCLM.intervalIntegral_comp_comm hint_c).symm
  have him : (∫ t in (0 : ℝ)..M, Real.exp (a * t) •
      ⟪G, conjQ J b hb (expNegSemigroup T hB t) F⟫_ℂ).im =
      ∫ t in (0 : ℝ)..M, (Real.exp (a * t) •
        ⟪G, conjQ J b hb (expNegSemigroup T hB t) F⟫_ℂ).im := by
    change Complex.imCLM (∫ t in (0 : ℝ)..M, _) = _
    exact (Complex.imCLM.intervalIntegral_comp_comm hint_c).symm
  rw [hre, him]
  constructor
  · refine intervalIntegral.integral_nonneg hM fun t ht => ?_
    have hnn := (isNonnegQ_iff_forall_inner _).mp (hpos t ht.1 F hF) G hG
    rw [Complex.real_smul, Complex.re_ofReal_mul]
    exact mul_nonneg (Real.exp_pos _).le hnn.1
  · have hzero : ∫ t in (0 : ℝ)..M, (Real.exp (a * t) •
        ⟪G, conjQ J b hb (expNegSemigroup T hB t) F⟫_ℂ).im =
        ∫ _t in (0 : ℝ)..M, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      have ht0 : 0 ≤ t := by
        rw [Set.uIcc_of_le hM] at ht; exact ht.1
      have hnn := (isNonnegQ_iff_forall_inner _).mp (hpos t ht0 F hF) G hG
      rw [Complex.real_smul, Complex.im_ofReal_mul, hnn.2, mul_zero]
    rw [hzero, intervalIntegral.integral_zero]

/-- If `conjQ (expNegSemigroup T hB t)` is positivity-preserving for all `t ≥ 0`, then so is
`conjQ (resolvent T.toPMap a)` for every `a < m` (with `T ≥ m`). -/
theorem isPositivityPreservingQ_conjQ_resolvent
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (T : SelfAdjointOperator (FockSpace ℌ)) (hB : T.toPMap.BddBelow)
    {m a : ℝ} (hm : T.toPMap.IsSemiboundedBelow m) (ha : a < m)
    (hpos : ∀ t : ℝ, 0 ≤ t → IsPositivityPreservingQ (conjQ J b hb (expNegSemigroup T hB t))) :
    IsPositivityPreservingQ (conjQ J b hb (resolvent T.toPMap (a : ℂ))) := by
  intro F hF
  have hlim : Tendsto (fun M : ℝ => qSpaceEquiv J b hb
      (∫ t in (0 : ℝ)..M, Real.exp (a * t) •
        expNegSemigroup T hB t ((qSpaceEquiv J b hb).symm F)))
      atTop (𝓝 (conjQ J b hb (resolvent T.toPMap (a : ℂ)) F)) :=
    (qSpaceEquiv J b hb).continuous.tendsto _ |>.comp
      (tendsto_integral_expNegSemigroup_resolvent T hB hm ha ((qSpaceEquiv J b hb).symm F))
  exact (isClosed_isNonnegQ ι).mem_of_tendsto hlim
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
        exact isNonnegQ_integral_conjQ_expNegSemigroup J b hb T hB hpos a hM hF)

/-- **Key Resolvent–Semigroup Domination**: for `F ≥ 0` and `t ≥ 0`,
`e^{a t} S_t (R_a F) ≤ R_a F` in the Q-space order cone `IsNonnegQ`. -/
theorem conjQ_expNegSemigroup_le_resolvent
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (T : SelfAdjointOperator (FockSpace ℌ)) (hB : T.toPMap.BddBelow)
    {m a : ℝ} (hm : T.toPMap.IsSemiboundedBelow m) (ha : a < m)
    (hpos : ∀ t : ℝ, 0 ≤ t → IsPositivityPreservingQ (conjQ J b hb (expNegSemigroup T hB t)))
    {t : ℝ} (ht : 0 ≤ t) {F : Lp ℂ 2 (qMeasure ι)} (hF : IsNonnegQ F) :
    IsNonnegQ (conjQ J b hb (resolvent T.toPMap (a : ℂ)) F -
      ((Real.exp (a * t) : ℝ) : ℂ) •
        conjQ J b hb (expNegSemigroup T hB t)
          (conjQ J b hb (resolvent T.toPMap (a : ℂ)) F)) := by
  have h1 := isNonnegQ_integral_conjQ_expNegSemigroup J b hb T hB hpos a ht hF
  have hftc := integral_expNegSemigroup_eq_sub_resolvent T hB hm ha ht ((qSpaceEquiv J b hb).symm F)
  have h2 : IsNonnegQ (qSpaceEquiv J b hb
      (resolvent T.toPMap (a : ℂ) ((qSpaceEquiv J b hb).symm F) -
        Real.exp (a * t) • expNegSemigroup T hB t
          (resolvent T.toPMap (a : ℂ) ((qSpaceEquiv J b hb).symm F)))) :=
    hftc ▸ h1
  rw [map_sub] at h2
  have hrsmul : ∀ (r : ℝ) (v : FockSpace ℌ), r • v = (r : ℂ) • v := fun r v =>
    (Complex.coe_smul r v).symm
  rw [hrsmul, map_smul] at h2
  simpa only [conjQ_apply, LinearIsometryEquiv.symm_apply_apply] using h2

/-- Any bounded operator `P` commuting with `conjQ (expNegSemigroup T hB t)` for all `t ≥ 0`
also commutes with `conjQ (resolvent T.toPMap a)` for `a < m`. -/
theorem comm_resolvent_of_comm_expNegSemigroup
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (T : SelfAdjointOperator (FockSpace ℌ)) (hB : T.toPMap.BddBelow)
    {m a : ℝ} (hm : T.toPMap.IsSemiboundedBelow m) (ha : a < m)
    (P : Lp ℂ 2 (qMeasure ι) →L[ℂ] Lp ℂ 2 (qMeasure ι))
    (hcomm : ∀ t : ℝ, 0 ≤ t →
      P.comp (conjQ J b hb (expNegSemigroup T hB t)) =
        (conjQ J b hb (expNegSemigroup T hB t)).comp P) :
    P.comp (conjQ J b hb (resolvent T.toPMap (a : ℂ))) =
      (conjQ J b hb (resolvent T.toPMap (a : ℂ))).comp P := by
  ext1 F
  have hlimL : Tendsto (fun M : ℝ => P (qSpaceEquiv J b hb
      (∫ t in (0 : ℝ)..M, Real.exp (a * t) •
        expNegSemigroup T hB t ((qSpaceEquiv J b hb).symm F))))
      atTop (𝓝 (P (conjQ J b hb (resolvent T.toPMap (a : ℂ)) F))) :=
    P.continuous.tendsto _ |>.comp
      ((qSpaceEquiv J b hb).continuous.tendsto _ |>.comp
        (tendsto_integral_expNegSemigroup_resolvent T hB hm ha ((qSpaceEquiv J b hb).symm F)))
  have hlimR : Tendsto (fun M : ℝ => qSpaceEquiv J b hb
      (∫ t in (0 : ℝ)..M, Real.exp (a * t) •
        expNegSemigroup T hB t ((qSpaceEquiv J b hb).symm (P F))))
      atTop (𝓝 (conjQ J b hb (resolvent T.toPMap (a : ℂ)) (P F))) :=
    (qSpaceEquiv J b hb).continuous.tendsto _ |>.comp
      (tendsto_integral_expNegSemigroup_resolvent T hB hm ha ((qSpaceEquiv J b hb).symm (P F)))
  have heq : ∀ M : ℝ, 0 ≤ M →
      P (qSpaceEquiv J b hb
        (∫ t in (0 : ℝ)..M, Real.exp (a * t) •
          expNegSemigroup T hB t ((qSpaceEquiv J b hb).symm F))) =
      qSpaceEquiv J b hb
        (∫ t in (0 : ℝ)..M, Real.exp (a * t) •
          expNegSemigroup T hB t ((qSpaceEquiv J b hb).symm (P F))) := by
    intro M hM
    have hint1 : IntervalIntegrable
        (fun t : ℝ => Real.exp (a * t) • expNegSemigroup T hB t ((qSpaceEquiv J b hb).symm F))
        volume 0 M :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
        ((expNegSemigroup_continuousOn T hB ((qSpaceEquiv J b hb).symm F)).mono
          Set.Icc_subset_Ici_self)).intervalIntegrable_of_Icc hM
    have hint2 : IntervalIntegrable
        (fun t : ℝ => Real.exp (a * t) • expNegSemigroup T hB t ((qSpaceEquiv J b hb).symm (P F)))
        volume 0 M :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
        ((expNegSemigroup_continuousOn T hB ((qSpaceEquiv J b hb).symm (P F))).mono
          Set.Icc_subset_Ici_self)).intervalIntegrable_of_Icc hM
    let L1 : FockSpace ℌ →L[ℝ] Lp ℂ 2 (qMeasure ι) :=
      (P.comp (qSpaceEquiv J b hb).toLinearIsometry.toContinuousLinearMap).restrictScalars ℝ
    let L2 : FockSpace ℌ →L[ℝ] Lp ℂ 2 (qMeasure ι) :=
      (qSpaceEquiv J b hb).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
    change L1 (∫ t in (0 : ℝ)..M, _) = L2 (∫ t in (0 : ℝ)..M, _)
    rw [← L1.intervalIntegral_comp_comm hint1, ← L2.intervalIntegral_comp_comm hint2]
    refine intervalIntegral.integral_congr fun t ht => ?_
    have ht0 : 0 ≤ t := by rw [Set.uIcc_of_le hM] at ht; exact ht.1
    change P (qSpaceEquiv J b hb (Real.exp (a * t) •
        expNegSemigroup T hB t ((qSpaceEquiv J b hb).symm F))) =
      qSpaceEquiv J b hb (Real.exp (a * t) •
        expNegSemigroup T hB t ((qSpaceEquiv J b hb).symm (P F)))
    have hrsmul : ∀ (r : ℝ) (v : FockSpace ℌ), r • v = (r : ℂ) • v := fun r v =>
      (Complex.coe_smul r v).symm
    rw [hrsmul, hrsmul, map_smul, map_smul, map_smul]
    congr 1
    exact congrArg (fun K : Lp ℂ 2 (qMeasure ι) →L[ℂ] Lp ℂ 2 (qMeasure ι) => K F) (hcomm t ht0)
  exact tendsto_nhds_unique hlimL (hlimR.congr' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
    exact (heq M hM).symm))

end ResolventPositivity

/-! #### 5b. Annihilation of Q-Space Indicators and Vacuum Characterization -/

section IndicatorAnnihilation

variable {ι ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]

omit [CompleteSpace ℌ] in
/-- The Fourier phase unitary `Γ(i)` preserves `createDomain f`. -/
lemma fourierPhaseUnitary_mem_createDomain (f : ℌ) {ψ : FockSpace ℌ} :
    fourierPhaseUnitary ℌ ψ ∈ createDomain f ↔ ψ ∈ createDomain f := by
  rw [mem_createDomain_iff_summable, mem_createDomain_iff_summable]
  refine summable_congr fun n => ?_
  rw [fourierPhaseUnitary_apply, map_smul, norm_smul, norm_pow, Complex.norm_I, one_pow, one_mul]

omit [CompleteSpace ℌ] in
/-- Exact intertwining `a(f) (Γ(i) ψ) = i · Γ(i) (a(f) ψ)`. -/
lemma annihilate_fourierPhaseUnitary (f : ℌ) (ψ : createDomain f) :
    annihilate f ⟨fourierPhaseUnitary ℌ ψ.1,
        (fourierPhaseUnitary_mem_createDomain f).mpr ψ.2⟩ =
      Complex.I • fourierPhaseUnitary ℌ (annihilate f ψ) := by
  refine lp.ext (funext fun n => ?_)
  rw [lp.coeFn_smul, Pi.smul_apply]
  change annihilateSector n f ((fourierPhaseUnitary ℌ ψ.1) (n + 1)) =
    Complex.I • ((fourierPhaseUnitary ℌ (annihilate f ψ)) n)
  rw [fourierPhaseUnitary_apply, fourierPhaseUnitary_apply, map_smul, pow_succ', mul_smul]
  rfl

/-- Elementary real power-series uniqueness: if `‖c n‖ ≤ B` uniformly and `∑' n, r^n * c n = 0`
for all `r ∈ (0, 1/2]`, then `c n = 0` for all `n`. -/
private lemma eq_zero_of_tsum_pow_mul_eq_zero {c : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hbd : ∀ n : ℕ, ‖c n‖ ≤ B)
    (hsum : ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → ∑' n : ℕ, ((r ^ n : ℝ) : ℂ) * c n = 0) :
    ∀ n : ℕ, c n = 0 := by
  have hsummable : ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
      Summable (fun n : ℕ => ((r ^ n : ℝ) : ℂ) * c n) := by
    intro r hr0 hr1
    refine Summable.of_norm_bounded (g := fun n : ℕ => B * (1 / 2 : ℝ) ^ n)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left B) fun n => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr0.le n)]
    calc r ^ n * ‖c n‖ ≤ (1 / 2 : ℝ) ^ n * B :=
          mul_le_mul (pow_le_pow_left₀ hr0.le hr1 n) (hbd n) (norm_nonneg _) (by positivity)
      _ = B * (1 / 2 : ℝ) ^ n := mul_comm _ _
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_contra hne
    have hpos : 0 < ‖c N‖ := norm_pos_iff.mpr hne
    set r : ℝ := min (1 / 2) (‖c N‖ / (4 * B + 1))
    have hr0 : 0 < r := lt_min (by norm_num) (div_pos hpos (by positivity))
    have hr1 : r ≤ 1 / 2 := min_le_left _ _
    have hr2 : r ≤ ‖c N‖ / (4 * B + 1) := min_le_right _ _
    have h0 := hsum r hr0 hr1
    have hhs := hsummable r hr0 hr1
    rw [← Summable.sum_add_tsum_nat_add N hhs] at h0
    have hpre : ∑ i ∈ Finset.range N, ((r ^ i : ℝ) : ℂ) * c i = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [ih i (Finset.mem_range.mp hi), mul_zero]
    rw [hpre, zero_add] at h0
    have hhs_shift : Summable (fun k : ℕ => ((r ^ (k + N) : ℝ) : ℂ) * c (k + N)) :=
      (summable_nat_add_iff N).mpr hhs
    rw [← Summable.sum_add_tsum_nat_add 1 hhs_shift, Finset.sum_range_one, zero_add] at h0
    -- Factor out `r^N` from `r^N * c N + ∑' k, r^{k + 1 + N} * c (k + 1 + N) = 0`
    have htail_eq : ∑' k : ℕ, ((r ^ (k + 1 + N) : ℝ) : ℂ) * c (k + 1 + N) =
        ((r ^ N : ℝ) : ℂ) * (((r : ℂ) * ∑' k : ℕ, ((r ^ k : ℝ) : ℂ) * c (k + 1 + N))) := by
      rw [← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      have hexp : r ^ (k + 1 + N) = r ^ N * (r * r ^ k) := by
        rw [pow_add, pow_add, pow_one]; ring
      rw [hexp]; push_cast; ring
    rw [htail_eq, ← mul_add] at h0
    have hrN_ne : ((r ^ N : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero N hr0.ne')
    have hcN_eq : c N = -((r : ℂ) * ∑' k : ℕ, ((r ^ k : ℝ) : ℂ) * c (k + 1 + N)) :=
      eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h0).resolve_left hrN_ne)
    have htail_bd : ‖∑' k : ℕ, ((r ^ k : ℝ) : ℂ) * c (k + 1 + N)‖ ≤ 2 * B := by
      have hts_norm : Summable (fun k : ℕ => B * (1 / 2 : ℝ) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left B
      have hsum_k : Summable (fun k : ℕ => ‖((r ^ k : ℝ) : ℂ) * c (k + 1 + N)‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr0.le k)]
          calc r ^ k * ‖c (k + 1 + N)‖ ≤ (1 / 2 : ℝ) ^ k * B :=
                mul_le_mul (pow_le_pow_left₀ hr0.le hr1 k) (hbd _) (norm_nonneg _) (by positivity)
            _ = B * (1 / 2 : ℝ) ^ k := mul_comm _ _) hts_norm
      calc ‖∑' k : ℕ, ((r ^ k : ℝ) : ℂ) * c (k + 1 + N)‖
          ≤ ∑' k : ℕ, ‖((r ^ k : ℝ) : ℂ) * c (k + 1 + N)‖ := norm_tsum_le_tsum_norm hsum_k
        _ ≤ ∑' k : ℕ, B * (1 / 2 : ℝ) ^ k := by
            refine Summable.tsum_le_tsum (fun k => ?_) hsum_k hts_norm
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr0.le k)]
            calc r ^ k * ‖c (k + 1 + N)‖ ≤ (1 / 2 : ℝ) ^ k * B :=
                  mul_le_mul (pow_le_pow_left₀ hr0.le hr1 k) (hbd _) (norm_nonneg _) (by positivity)
              _ = B * (1 / 2 : ℝ) ^ k := mul_comm _ _
        _ = B * (1 - (1 / 2 : ℝ))⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        _ = 2 * B := by ring
    have hle : ‖c N‖ ≤ r * (2 * B) := by
      rw [hcN_eq, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact mul_le_mul_of_nonneg_left htail_bd hr0.le
    have hlt : r * (2 * B) < ‖c N‖ := by
      have h1 : r * (4 * B + 1) ≤ ‖c N‖ := (le_div_iff₀ (by positivity)).mp hr2
      nlinarith
    linarith

private lemma nat_succ_le_two_mul_factorial (n : ℕ) : n + 1 ≤ 2 * n.factorial := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rcases k with _ | _ | m
    · norm_num
    · norm_num
    · rw [Nat.factorial_succ]
      have hge : 2 ≤ (m + 2).factorial := by
        rw [Nat.factorial_succ]
        have := Nat.factorial_pos (m + 1)
        nlinarith
      nlinarith

/-- **Q-Space Indicator Annihilation Vanishing**: if `φ ∈ createDomain (b a)` maps under
`wisEquiv J b hb` to a measurable indicator `1_A`, then `a(b a) φ = 0`. -/
theorem annihilate_indicator_eq_zero
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (a : ι) {A : Set (QSpace ι)} (hA : MeasurableSet A)
    {φ : FockSpace ℌ} (hφ : φ ∈ createDomain (b a))
    (hφ_ind : (wisEquiv J b hb φ : QSpace ι → ℂ) =ᵐ[qMeasure ι] A.indicator (fun _ => (1 : ℂ))) :
    annihilate (b a) ⟨φ, hφ⟩ = 0 := by
  classical
  let F : Lp ℂ 2 (qMeasure ι) := wisEquiv J b hb φ
  let G : Lp ℂ 2 (qMeasure ι) := wisEquiv J b hb (annihilate (b a) ⟨φ, hφ⟩)
  -- Helper: tensor product `v n c'` of `hermiteBasis n` at coord `a` and `wickExpFin c'` elsewhere.
  let emb : {j : ι // j ≠ a} ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  let sOf : ({j : ι // j ≠ a} →₀ ℂ) → Finset ι := fun c' => insert a (c'.support.map emb)
  let v : ℕ → ({j : ι // j ≠ a} →₀ ℂ) → Lp ℂ 2 (qMeasure ι) := fun n c' =>
    prodLp (sOf c') (fun i => if h : i = a then hermiteBasis n else wickExp1D (c' ⟨i, h⟩))
  -- Step 1: Prove the Hermite recursion `⟪v n c', G⟫ = √(n + 1) * ⟪v (n + 1) c', F⟫` for all `n, c'`.
  have hrec : ∀ (c' : {j : ι // j ≠ a} →₀ ℂ) (n : ℕ),
      ⟪v n c', G⟫_ℂ = (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) * ⟪v (n + 1) c', F⟫_ℂ := by
    intro c'
    let s : Finset ι := sOf c'
    have ha_not_map : a ∉ c'.support.map emb := by
      simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk, not_exists, not_and]
      intro j _ hj; exact j.2 hj
    let c'_ext : ι →₀ ℂ := c'.mapDomain Subtype.val
    have hc'_ext_a : c'_ext a = 0 := by
      rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨j, hj⟩; exact j.2 hj
    have hc'_ext_ne : ∀ {i : ι} (hi : i ≠ a), c'_ext i = c' ⟨i, hi⟩ := fun {i} hi =>
      Finsupp.mapDomain_apply_of_injective Subtype.val_injective c' ⟨i, hi⟩
    let g : ℌ := b.repr.symm (ofFinsuppLp c'_ext)
    have hrepr_g : b.repr g = ofFinsuppLp c'_ext := b.repr.apply_symm_apply _
    have hbg_a : ⟪b a, g⟫_ℂ = 0 := by
      rw [← HilbertBasis.repr_apply_apply, hrepr_g, ofFinsuppLp_apply, hc'_ext_a]
    let u : ℕ → FockSpace ℌ := fun n => (wisEquiv J b hb).symm (v n c')
    have hC_prod_def : ∀ n : ℕ,
        ‖v n c'‖ = ∏ j ∈ c'.support, ‖wickExp1D (c' j)‖ := by
      intro n
      dsimp only [v, sOf]
      rw [norm_prodLp, Finset.prod_insert ha_not_map, dite_eq_left rfl,
        hermiteBasis.orthonormal.1 n, one_mul, Finset.prod_map]
      refine Finset.prod_congr rfl fun j _ => ?_
      change ‖if h : j.1 = a then hermiteBasis n else wickExp1D (c' ⟨j.1, h⟩)‖ = _
      rw [dite_eq_right j.2]
    set C_v : ℝ := ‖v 0 c'‖
    have hnorm_v : ∀ n : ℕ, ‖v n c'‖ = C_v := fun n => by
      dsimp only [C_v]
      rw [hC_prod_def n, hC_prod_def 0]
    -- Inner product of `v m c'` with any `wickExp (b.repr h)`:
    have hinner_v_wickExp : ∀ (m : ℕ) (h : ℌ),
        ⟪v m c', wickExp (b.repr h)⟫_ℂ =
          (⟪b a, h⟫_ℂ ^ m / (Real.sqrt (m.factorial : ℝ) : ℂ)) * Complex.exp ⟪g, h⟫_ℂ := by
      intro m h
      let S_eq : Set ℌ := {h' : ℌ | ⟪v m c', wickExp (b.repr h')⟫_ℂ =
          (⟪b a, h'⟫_ℂ ^ m / (Real.sqrt (m.factorial : ℝ) : ℂ)) * Complex.exp ⟪g, h'⟫_ℂ}
      have hcl : IsClosed S_eq :=
        isClosed_eq
          (continuous_const.inner ((continuous_wickExp ι).comp b.repr.continuous))
          ((((continuous_const.inner continuous_id).pow m).div_const _).mul
            (Complex.continuous_exp.comp (continuous_const.inner continuous_id)))
      have hmem_cl : h ∈ closure (Set.range (fun d : ι →₀ ℂ => b.repr.symm (ofFinsuppLp d))) := by
        have himg : h ∈ b.repr.symm '' closure (Set.range (ofFinsuppLp (ι := ι))) :=
          ⟨b.repr h, dense_range_ofFinsuppLp ι (b.repr h), b.repr.symm_apply_apply h⟩
        have hsub_im := image_closure_subset_closure_image b.repr.symm.continuous himg
        rwa [← Set.range_comp] at hsub_im
      refine closure_minimal ?_ hcl hmem_cl
      rintro _ ⟨d, rfl⟩
      change ⟪v m c', wickExp (b.repr (b.repr.symm (ofFinsuppLp d)))⟫_ℂ = _
      have hrepr_d : b.repr (b.repr.symm (ofFinsuppLp d)) = ofFinsuppLp d :=
        b.repr.apply_symm_apply _
      rw [hrepr_d, wickExp_ofFinsuppLp]
      let s' : Finset ι := s ∪ d.support
      have hs_sub : s ⊆ s' := Finset.subset_union_left
      have hd_sub : d.support ⊆ s' := Finset.subset_union_right
      have hvm_eq : v m c' = prodLp s'
          (fun i => if h : i = a then hermiteBasis m else wickExp1D (c' ⟨i, h⟩)) := by
        apply Lp.ext
        have hzero_ae : ∀ᵐ q ∂qMeasure ι, ∀ i ∈ ((s' \ s : Finset ι) : Set ι),
            (wickExp1D (0 : ℂ) : ℝ → ℂ) (q i) = 1 := by
          rw [ae_ball_iff (Finset.countable_toSet (s' \ s))]
          intro i _
          have h1 := (measurePreserving_eval_qMeasure i).quasiMeasurePreserving.ae (wickExp1D_coeFn (0 : ℂ))
          filter_upwards [h1] with q hq
          simpa [wickExp1DFun] using hq
        filter_upwards [prodLp_coeFn s _, prodLp_coeFn s' _, hzero_ae] with q h1 h2 h3
        rw [h1, h2]
        refine Finset.prod_subset hs_sub fun i his' hi_ns => ?_
        have hne : i ≠ a := fun h => hi_ns (h ▸ Finset.mem_insert_self a _)
        have hc0 : c' ⟨i, hne⟩ = 0 := by
          by_contra hnz
          apply hi_ns
          refine Finset.mem_insert_of_mem ?_
          exact Finset.mem_map.mpr ⟨⟨i, hne⟩, Finsupp.mem_support_iff.mpr hnz, rfl⟩
        simp only [dite_eq_right hne, hc0]
        exact h3 i (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨his', hi_ns⟩))
      have hwd_eq : wickExpFin d = prodLp s' (fun i => wickExp1D (d i)) := by
        apply Lp.ext
        have h1d_ae : ∀ᵐ q ∂qMeasure ι, ∀ i ∈ (s' : Set ι),
            (wickExp1D (d i) : ℝ → ℂ) (q i) = wickExp1DFun (d i) (q i) := by
          rw [ae_ball_iff (Finset.countable_toSet s')]
          intro i _
          exact (measurePreserving_eval_qMeasure i).quasiMeasurePreserving.ae (wickExp1D_coeFn (d i))
        filter_upwards [wickExpFin_coeFn d, prodLp_coeFn s' _, h1d_ae] with q h1 h2 h3
        rw [h1, h2, wickExpFinFun_eq_prod_of_subset hd_sub]
        exact Finset.prod_congr rfl fun i hi => (h3 i (Finset.mem_coe.mpr hi)).symm
      rw [hvm_eq, hwd_eq, inner_prodLp]
      have ha_s' : a ∈ s' := hs_sub (Finset.mem_insert_self a _)
      rw [← Finset.mul_prod_erase s' _ ha_s']
      simp only [↓reduceDIte, inner_hermiteBasis_wickExp1D]
      have hda : d a = ⟪b a, b.repr.symm (ofFinsuppLp d)⟫_ℂ := by
        rw [← HilbertBasis.repr_apply_apply, hrepr_d, ofFinsuppLp_apply]
      rw [hda]
      congr 1
      have hprod_rest : ∏ i ∈ s'.erase a,
          ⟪if h : i = a then hermiteBasis m else wickExp1D (c' ⟨i, h⟩), wickExp1D (d i)⟫_ℂ =
          ∏ i ∈ s'.erase a, Complex.exp (starRingEnd ℂ (c'_ext i) * d i) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ a := (Finset.mem_erase.mp hi).1
        rw [dite_eq_right hne, inner_wickExp1D, hc'_ext_ne hne]
      rw [hprod_rest, ← Complex.exp_sum]
      congr 1
      have hinner_gd : ⟪g, b.repr.symm (ofFinsuppLp d)⟫_ℂ =
          ∑ i ∈ s'.erase a, starRingEnd ℂ (c'_ext i) * d i := by
        rw [← b.repr.inner_map_map, hrepr_g, hrepr_d, inner_ofFinsuppLp]
        have hsub_c : c'_ext.support ⊆ s'.erase a := by
          intro i hi
          have hne : i ≠ a := fun h => by
            rw [h] at hi
            exact Finsupp.mem_support_iff.mp hi hc'_ext_a
          refine Finset.mem_erase.mpr ⟨hne, hs_sub (Finset.mem_insert_of_mem ?_)⟩
          have hnz : c' ⟨i, hne⟩ ≠ 0 := by
            rw [← hc'_ext_ne hne]
            exact Finsupp.mem_support_iff.mp hi
          exact Finset.mem_map.mpr ⟨⟨i, hne⟩, Finsupp.mem_support_iff.mpr hnz, rfl⟩
        rw [← Finset.sum_subset Finset.subset_union_left (fun i _ hi_ns => by
              have h0 : c'_ext i = 0 := Finsupp.notMem_support_iff.mp hi_ns
              simp [h0]),
            Finset.sum_subset hsub_c (fun i _ hi_ns => by
              have h0 : c'_ext i = 0 := Finsupp.notMem_support_iff.mp hi_ns
              simp [h0])]
      exact hinner_gd.symm
    -- Step 1a: For any real `r ∈ (0, 1/2]`, expand `expVec ((r : ℂ) • b a + g)` and its creation image.
    have hpow_zero : ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
        ∑' n : ℕ, ((r ^ n : ℝ) : ℂ) *
          (((Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹) *
            (⟪v n c', G⟫_ℂ - (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) * ⟪v (n + 1) c', F⟫_ℂ)) = 0 := by
      intro r hr0 hr1
      let w_r : FockSpace ℌ := expVec ((r : ℂ) • b a + g)
      have hw_r_dom : w_r ∈ createDomain (b a) := expVec_mem_createDomain (b a) _
      -- Expansion 1: `HasSum (fun n => ((r^n / √(n!)) : ℂ) • u n) w_r`
      have hhasSum_w : HasSum (fun n : ℕ =>
          (((r ^ n / Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) • u n) w_r := by
        have hsum_v : HasSum (fun n : ℕ =>
            (((r ^ n / Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) • v n c') (wisEquiv J b hb w_r) := by
          -- Bounded linear map `h ↦ prodLp s (Function.update ... a h)` from `L²(stdGauss1D)` to `L²(qMeasure ι)`.
          let base : ι → Lp ℂ 2 stdGauss1D := fun i =>
            if h : i = a then 0 else wickExp1D (c' ⟨i, h⟩)
          let M_prod : ℝ := ∏ i ∈ c'.support.map emb, ‖base i‖
          have hM_nn : 0 ≤ M_prod := Finset.prod_nonneg fun _ _ => norm_nonneg _
          let L : Lp ℂ 2 stdGauss1D →L[ℂ] Lp ℂ 2 (qMeasure ι) :=
            LinearMap.mkContinuous
              { toFun := fun h => prodLp s (Function.update base a h)
                map_add' := fun h₁ h₂ => by
                  apply Lp.ext
                  have hae_add : (fun q : QSpace ι => ((h₁ + h₂ : Lp ℂ 2 stdGauss1D) : ℝ → ℂ) (q a)) =ᵐ[qMeasure ι]
                      fun q => (h₁ : ℝ → ℂ) (q a) + (h₂ : ℝ → ℂ) (q a) :=
                    (measurePreserving_eval_qMeasure a).quasiMeasurePreserving.ae (Lp.coeFn_add h₁ h₂)
                  filter_upwards [prodLp_coeFn s _, Lp.coeFn_add (prodLp s _) (prodLp s _),
                    prodLp_coeFn s _, prodLp_coeFn s _, hae_add] with q hq1 hq2 hq3 hq4 hq5
                  rw [hq1, hq2, Pi.add_apply, hq3, hq4, Finset.prod_insert ha_not_map,
                    Finset.prod_insert ha_not_map, Finset.prod_insert ha_not_map]
                  simp only [Function.update_self, hq5]
                  have hrest : ∀ x : Lp ℂ 2 stdGauss1D,
                      ∏ i ∈ c'.support.map emb, (Function.update base a x i : ℝ → ℂ) (q i) =
                      ∏ i ∈ c'.support.map emb, (base i : ℝ → ℂ) (q i) := fun x =>
                    Finset.prod_congr rfl fun i hi => by
                      have hne : i ≠ a := fun h => ha_not_map (h ▸ hi)
                      rw [Function.update_of_ne hne]
                  rw [hrest (h₁ + h₂), hrest h₁, hrest h₂, add_mul]
                map_smul' := fun α h => by
                  apply Lp.ext
                  have hae_smul : (fun q : QSpace ι => ((α • h : Lp ℂ 2 stdGauss1D) : ℝ → ℂ) (q a)) =ᵐ[qMeasure ι]
                      fun q => α * (h : ℝ → ℂ) (q a) :=
                    (measurePreserving_eval_qMeasure a).quasiMeasurePreserving.ae (Lp.coeFn_smul α h)
                  filter_upwards [prodLp_coeFn s _, Lp.coeFn_smul α (prodLp s _),
                    prodLp_coeFn s _, hae_smul] with q hq1 hq2 hq3 hq4
                  simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at hq2 ⊢
                  rw [hq1, hq2, hq3, Finset.prod_insert ha_not_map, Finset.prod_insert ha_not_map]
                  simp only [Function.update_self, hq4]
                  have hrest : ∀ x : Lp ℂ 2 stdGauss1D,
                      ∏ i ∈ c'.support.map emb, (Function.update base a x i : ℝ → ℂ) (q i) =
                      ∏ i ∈ c'.support.map emb, (base i : ℝ → ℂ) (q i) := fun x =>
                    Finset.prod_congr rfl fun i hi => by
                      have hne : i ≠ a := fun h => ha_not_map (h ▸ hi)
                      rw [Function.update_of_ne hne]
                  rw [hrest (α • h), hrest h, mul_assoc] }
              M_prod
              (fun h => by
                change ‖prodLp s (Function.update base a h)‖ ≤ M_prod * ‖h‖
                rw [norm_prodLp, Finset.prod_insert ha_not_map, Function.update_self, mul_comm]
                have hrest : ∏ i ∈ c'.support.map emb, ‖Function.update base a h i‖ = M_prod :=
                  Finset.prod_congr rfl fun i hi => by
                    have hne : i ≠ a := fun h => ha_not_map (h ▸ hi)
                    rw [Function.update_of_ne hne]
                rw [hrest])
          have hL_hermite : ∀ n : ℕ, L (hermiteBasis n) = v n c' := fun n => by
            apply Lp.ext
            filter_upwards [prodLp_coeFn s _, prodLp_coeFn s _] with q h1 h2
            change (prodLp s (Function.update base a (hermiteBasis n)) : QSpace ι → ℂ) q = _
            rw [h1, h2]
            refine Finset.prod_congr rfl fun i _ => ?_
            by_cases hi : i = a
            · subst hi; simp
            · simp [hi, base]
          have hL_wick : L (wickExp1D (r : ℂ)) = wisEquiv J b hb w_r := by
            let d_r : ι →₀ ℂ := Finsupp.single a (r : ℂ) + c'_ext
            have hrepr_wr : b.repr ((r : ℂ) • b a + g) = ofFinsuppLp d_r := by
              ext i
              rw [map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
                smul_eq_mul, hrepr_g, ofFinsuppLp_apply, ofFinsuppLp_apply]
              dsimp only [d_r]
              rw [Finsupp.add_apply]
              by_cases hi : i = a
              · subst hi
                rw [HilbertBasis.repr_self, lp.single_apply_self, Finsupp.single_eq_same, mul_one]
              · rw [HilbertBasis.repr_self, lp.single_apply, Pi.single_eq_of_ne hi,
                  Finsupp.single_eq_of_ne hi, mul_zero]
            rw [wisEquiv_expVec, hrepr_wr, wickExp_ofFinsuppLp]
            have hdr_sub : d_r.support ⊆ s := by
              refine Finsupp.support_add.trans (Finset.union_subset ?_ ?_)
              · exact Finsupp.support_single_subset.trans
                  (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a _))
              · intro i hi
                have hne : i ≠ a := fun h => by
                  rw [h] at hi
                  exact Finsupp.mem_support_iff.mp hi hc'_ext_a
                refine Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨i, hne⟩, ?_, rfl⟩)
                rw [Finsupp.mem_support_iff, ← hc'_ext_ne hne]
                exact Finsupp.mem_support_iff.mp hi
            apply Lp.ext
            have h1d_ae : ∀ᵐ q ∂qMeasure ι, ∀ i ∈ (s : Set ι),
                (Function.update base a (wickExp1D (r : ℂ)) i : ℝ → ℂ) (q i) =
                  wickExp1DFun (d_r i) (q i) := by
              rw [ae_ball_iff (Finset.countable_toSet s)]
              intro i _
              by_cases hi : i = a
              · subst hi
                have h1 := (measurePreserving_eval_qMeasure i).quasiMeasurePreserving.ae (wickExp1D_coeFn (r : ℂ))
                filter_upwards [h1] with q hq
                simp only [Function.update_self, d_r, Finsupp.add_apply, Finsupp.single_eq_same,
                  hc'_ext_a, add_zero]
                exact hq
              · have h1 := (measurePreserving_eval_qMeasure i).quasiMeasurePreserving.ae (wickExp1D_coeFn (c' ⟨i, hi⟩))
                filter_upwards [h1] with q hq
                simp only [Function.update_of_ne hi, base, dite_eq_right hi, d_r, Finsupp.add_apply,
                  Finsupp.single_eq_of_ne hi, zero_add, hc'_ext_ne hi]
                exact hq
            filter_upwards [prodLp_coeFn s _, wickExpFin_coeFn d_r, h1d_ae] with q h1 h2 h3
            change (prodLp s (Function.update base a (wickExp1D (r : ℂ))) : QSpace ι → ℂ) q = _
            rw [h1, h2, wickExpFinFun_eq_prod_of_subset hdr_sub]
            exact Finset.prod_congr rfl fun i hi => h3 i (Finset.mem_coe.mpr hi)
          have h1d_sum := hermiteBasis.hasSum_repr (wickExp1D (r : ℂ))
          have h1d_sum' : HasSum (fun n : ℕ =>
              (((r ^ n / Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) • hermiteBasis n)
              (wickExp1D (r : ℂ)) := by
            refine h1d_sum.congr_fun fun n => ?_
            rw [HilbertBasis.repr_apply_apply, inner_hermiteBasis_wickExp1D]
            push_cast; rfl
          have hmapped := h1d_sum'.map L L.continuous
          rw [hL_wick] at hmapped
          refine hmapped.congr_fun fun n => ?_
          symm
          change L ((((r ^ n / Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) • hermiteBasis n) = _
          rw [map_smul, hL_hermite n]
        have hmapped := hsum_v.map (wisEquiv J b hb).symm.toLinearMap (wisEquiv J b hb).symm.continuous
        have htarget : (wisEquiv J b hb).symm.toLinearMap (wisEquiv J b hb w_r) = w_r :=
          (wisEquiv J b hb).symm_apply_apply w_r
        rw [htarget] at hmapped
        refine hmapped.congr_fun fun n => ?_
        symm
        change (wisEquiv J b hb).symm _ = _
        rw [map_smul]
      -- Expansion 2: `HasSum (fun n => ((r^n * √(n + 1) / √(n!)) : ℂ) • u (n + 1)) (create (b a) w_r)`
      have hhasSum_cr : HasSum (fun n : ℕ =>
          (((r ^ n * Real.sqrt ((n + 1 : ℕ) : ℝ) / Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) • u (n + 1))
          (create (b a) ⟨w_r, hw_r_dom⟩) := by
        have hsumm_cr : Summable (fun n : ℕ =>
            (((r ^ n * Real.sqrt ((n + 1 : ℕ) : ℝ) / Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) • u (n + 1)) := by
          refine Summable.of_norm_bounded (g := fun n : ℕ => (Real.sqrt 2 * C_v) * (1 / 2 : ℝ) ^ n)
            ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _) fun n => ?_
          have hu_norm : ‖u (n + 1)‖ = C_v := by
            dsimp only [u]; rw [(wisEquiv J b hb).symm.norm_map, hnorm_v]
          have hfac_le : Real.sqrt ((n + 1 : ℕ) : ℝ) / Real.sqrt (n.factorial : ℝ) ≤ Real.sqrt 2 := by
            rw [div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n)))]
            rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
            exact Real.sqrt_le_sqrt (by exact_mod_cast nat_succ_le_two_mul_factorial n)
          rw [norm_smul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), hu_norm, mul_div_assoc]
          have hr_pow : r ^ n ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ hr0.le hr1 n
          have hC_nn : 0 ≤ C_v := norm_nonneg _
          have hstep : r ^ n * (Real.sqrt ((n + 1 : ℕ) : ℝ) / Real.sqrt (n.factorial : ℝ)) * C_v ≤
              (1 / 2 : ℝ) ^ n * Real.sqrt 2 * C_v := by
            gcongr
          linarith
        obtain ⟨S_cr, hS_cr⟩ := hsumm_cr
        suffices hSeq : S_cr = create (b a) ⟨w_r, hw_r_dom⟩ by rwa [← hSeq]
        -- Identify `S_cr = create (b a) w_r` by inner products with the dense set `expVec h`.
        have hinner_eq : ∀ h : ℌ, ⟪S_cr, expVec h⟫_ℂ = ⟪create (b a) ⟨w_r, hw_r_dom⟩, expVec h⟫_ℂ := by
          intro h
          have hL : HasSum (fun n : ℕ =>
              (((r ^ n * Real.sqrt ((n + 1 : ℕ) : ℝ) / Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) *
                ⟪u (n + 1), expVec h⟫_ℂ) ⟪S_cr, expVec h⟫_ℂ := by
            have hcont : Continuous (fun x : FockSpace ℌ => ⟪x, expVec h⟫_ℂ) :=
              continuous_id.inner continuous_const
            have hadd : ∀ x y : FockSpace ℌ, ⟪x + y, expVec h⟫_ℂ = ⟪x, expVec h⟫_ℂ + ⟪y, expVec h⟫_ℂ :=
              fun x y => inner_add_left x y (expVec h)
            let f_add : FockSpace ℌ →+ ℂ := ⟨⟨fun x => ⟪x, expVec h⟫_ℂ, inner_zero_left _⟩, hadd⟩
            have hm := hS_cr.map f_add hcont
            refine hm.congr_fun fun n => ?_
            symm
            change ⟪(((r ^ n * Real.sqrt ((n + 1 : ℕ) : ℝ) / Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) • u (n + 1),
              expVec h⟫_ℂ = _
            rw [inner_smul_left, Complex.conj_ofReal]
          have hterm : ∀ n : ℕ,
              (((r ^ n * Real.sqrt ((n + 1 : ℕ) : ℝ) / Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) *
                ⟪u (n + 1), expVec h⟫_ℂ =
              (⟪b a, h⟫_ℂ * Complex.exp ⟪g, h⟫_ℂ) *
                (((r : ℂ) * ⟪b a, h⟫_ℂ) ^ n / (n.factorial : ℂ)) := fun n => by
            have hu_in : ⟪u (n + 1), expVec h⟫_ℂ =
                (⟪b a, h⟫_ℂ ^ (n + 1) / (Real.sqrt ((n + 1).factorial : ℝ) : ℂ)) *
                  Complex.exp ⟪g, h⟫_ℂ := by
              dsimp only [u]
              have h1 : ⟪(wisEquiv J b hb).symm (v (n + 1) c'), expVec h⟫_ℂ =
                  ⟪v (n + 1) c', wisEquiv J b hb (expVec h)⟫_ℂ := by
                conv_rhs => rw [← (wisEquiv J b hb).apply_symm_apply (v (n + 1) c')]
                exact ((wisEquiv J b hb).inner_map_map _ _).symm
              rw [h1, wisEquiv_expVec, hinner_v_wickExp]
            rw [hu_in]
            have hfac_sqrt : (Real.sqrt ((n + 1).factorial : ℝ) : ℂ) =
                (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) * (Real.sqrt (n.factorial : ℝ) : ℂ) := by
              rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul]
            have hsq_fac : (Real.sqrt (n.factorial : ℝ) : ℂ) * (Real.sqrt (n.factorial : ℝ) : ℂ) =
                (n.factorial : ℂ) := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
            have hne1 : (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))).ne'
            have hne2 : (Real.sqrt (n.factorial : ℝ) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))).ne'
            have hne3 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
            rw [hfac_sqrt, pow_succ, mul_pow]
            push_cast
            field_simp [hne1, hne2, hne3]
            rw [← hsq_fac]
            ring
          have hExp : HasSum (fun n : ℕ =>
              (⟪b a, h⟫_ℂ * Complex.exp ⟪g, h⟫_ℂ) *
                (((r : ℂ) * ⟪b a, h⟫_ℂ) ^ n / (n.factorial : ℂ)))
              ((⟪b a, h⟫_ℂ * Complex.exp ⟪g, h⟫_ℂ) * Complex.exp ((r : ℂ) * ⟪b a, h⟫_ℂ)) := by
            have he := (NormedSpace.expSeries_div_hasSum_exp ((r : ℂ) * ⟪b a, h⟫_ℂ)).mul_left
              (⟪b a, h⟫_ℂ * Complex.exp ⟪g, h⟫_ℂ)
            rw [← Complex.exp_eq_exp_ℂ] at he
            simpa [div_eq_mul_inv] using he
          have hL_val : ⟪S_cr, expVec h⟫_ℂ =
              (⟪b a, h⟫_ℂ * Complex.exp ⟪g, h⟫_ℂ) * Complex.exp ((r : ℂ) * ⟪b a, h⟫_ℂ) :=
            (hL.congr_fun fun n => (hterm n).symm).unique hExp
          have hR_val : ⟪create (b a) ⟨w_r, hw_r_dom⟩, expVec h⟫_ℂ =
              (⟪b a, h⟫_ℂ * Complex.exp ⟪g, h⟫_ℂ) * Complex.exp ((r : ℂ) * ⟪b a, h⟫_ℂ) := by
            have hpair_h : ⟪create (b a) ⟨w_r, hw_r_dom⟩, expVec h⟫_ℂ =
                ⟪w_r, annihilate (b a) ⟨expVec h, expVec_mem_createDomain _ _⟩⟫_ℂ :=
              inner_create_eq_inner_annihilate (b a) ⟨w_r, hw_r_dom⟩
                ⟨expVec h, expVec_mem_createDomain _ _⟩
            rw [hpair_h, annihilate_expVec, inner_smul_right, inner_expVec, inner_add_left,
              inner_smul_left, Complex.conj_ofReal, Complex.exp_add]
            ring
          rw [hL_val, hR_val]
        -- Conclude `S_cr = create (b a) w_r` from density of `span (range expVec)`
        have horth : S_cr - create (b a) ⟨w_r, hw_r_dom⟩ ∈
            (Submodule.span ℂ (Set.range (expVec (ℌ := ℌ))))ᗮ := by
          rw [Submodule.mem_orthogonal]
          intro y hy
          induction hy using Submodule.span_induction with
          | mem x hx =>
            rcases hx with ⟨h, rfl⟩
            have h1 := hinner_eq h
            rw [inner_sub_right]
            have hconj := congrArg (starRingEnd ℂ) h1
            rw [inner_conj_symm, inner_conj_symm] at hconj
            exact sub_eq_zero.mpr hconj
          | zero => simp
          | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
          | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
        have hzero : S_cr - create (b a) ⟨w_r, hw_r_dom⟩ = 0 := by
          have hmem_cl : S_cr - create (b a) ⟨w_r, hw_r_dom⟩ ∈
              ((Submodule.span ℂ (Set.range (expVec (ℌ := ℌ)))).topologicalClosure : Set (FockSpace ℌ)) := by
            rw [dense_span_expVec ℌ]; trivial
          have hcl_orth : IsClosed {y : FockSpace ℌ | ⟪y, S_cr - create (b a) ⟨w_r, hw_r_dom⟩⟫_ℂ = 0} :=
            isClosed_eq (continuous_id.inner continuous_const) continuous_const
          have hself0 : ⟪S_cr - create (b a) ⟨w_r, hw_r_dom⟩, S_cr - create (b a) ⟨w_r, hw_r_dom⟩⟫_ℂ = 0 :=
            closure_minimal (fun y hy => (Submodule.mem_orthogonal _ _).mp horth y hy) hcl_orth hmem_cl
          exact inner_self_eq_zero.mp hself0
        exact sub_eq_zero.mp hzero
      -- Pair both expansions with `annihilate (b a) φ` and `φ` via `inner_create_eq_inner_annihilate`!
      have hpair : ⟪create (b a) ⟨w_r, hw_r_dom⟩, φ⟫_ℂ = ⟪w_r, annihilate (b a) ⟨φ, hφ⟩⟫_ℂ :=
        inner_create_eq_inner_annihilate (b a) ⟨w_r, hw_r_dom⟩ ⟨φ, hφ⟩
      have hsum1 : HasSum (fun n : ℕ =>
          (((r ^ n / Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) * ⟪v n c', G⟫_ℂ)
          ⟪w_r, annihilate (b a) ⟨φ, hφ⟩⟫_ℂ := by
        let f_add : FockSpace ℌ →+ ℂ :=
          ⟨⟨fun x => ⟪x, annihilate (b a) ⟨φ, hφ⟩⟫_ℂ, inner_zero_left _⟩,
            fun x y => inner_add_left x y _⟩
        have hm := hhasSum_w.map f_add (continuous_id.inner continuous_const)
        refine hm.congr_fun fun n => ?_
        symm
        change ⟪(((r ^ n / Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) • u n,
          annihilate (b a) ⟨φ, hφ⟩⟫_ℂ = _
        rw [inner_smul_left, Complex.conj_ofReal]
        congr 1
        dsimp only [u, G]
        conv_rhs => rw [← (wisEquiv J b hb).apply_symm_apply (v n c')]
        exact ((wisEquiv J b hb).inner_map_map _ _).symm
      have hsum2 : HasSum (fun n : ℕ =>
          (((r ^ n * Real.sqrt ((n + 1 : ℕ) : ℝ) / Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) *
            ⟪v (n + 1) c', F⟫_ℂ)
          ⟪create (b a) ⟨w_r, hw_r_dom⟩, φ⟫_ℂ := by
        let f_add : FockSpace ℌ →+ ℂ :=
          ⟨⟨fun x => ⟪x, φ⟫_ℂ, inner_zero_left _⟩, fun x y => inner_add_left x y _⟩
        have hm := hhasSum_cr.map f_add (continuous_id.inner continuous_const)
        refine hm.congr_fun fun n => ?_
        symm
        change ⟪(((r ^ n * Real.sqrt ((n + 1 : ℕ) : ℝ) / Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) • u (n + 1),
          φ⟫_ℂ = _
        rw [inner_smul_left, Complex.conj_ofReal]
        congr 1
        dsimp only [u, F]
        conv_rhs => rw [← (wisEquiv J b hb).apply_symm_apply (v (n + 1) c')]
        exact ((wisEquiv J b hb).inner_map_map _ _).symm
      have hdiff := hsum1.sub hsum2
      rw [hpair, sub_self] at hdiff
      have hdiff_congr : HasSum (fun n : ℕ => ((r ^ n : ℝ) : ℂ) *
          (((Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹) *
            (⟪v n c', G⟫_ℂ - (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) * ⟪v (n + 1) c', F⟫_ℂ))) 0 := by
        refine hdiff.congr_fun fun n => ?_
        push_cast; ring
      exact hdiff_congr.tsum_eq
    -- Step 1b: Apply `eq_zero_of_tsum_pow_mul_eq_zero` to conclude `hrec c' n`!
    let c_seq : ℕ → ℂ := fun n =>
      ((Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹) *
        (⟪v n c', G⟫_ℂ - (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) * ⟪v (n + 1) c', F⟫_ℂ)
    set B_c : ℝ := C_v * ‖G‖ + Real.sqrt 2 * C_v * ‖F‖
    have hB_nn : 0 ≤ B_c := by positivity
    have hbd_c : ∀ n : ℕ, ‖c_seq n‖ ≤ B_c := fun n => by
      dsimp only [c_seq, B_c]
      have hfac_ge : (1 : ℝ) ≤ Real.sqrt (n.factorial : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.factorial_pos n)
      have hfac_inv_le : (Real.sqrt (n.factorial : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hfac_ge
      have hfac_ratio : Real.sqrt ((n + 1 : ℕ) : ℝ) / Real.sqrt (n.factorial : ℝ) ≤ Real.sqrt 2 := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n)))]
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by exact_mod_cast nat_succ_le_two_mul_factorial n)
      have h1 : ‖⟪v n c', G⟫_ℂ‖ ≤ C_v * ‖G‖ := by
        calc ‖⟪v n c', G⟫_ℂ‖ ≤ ‖v n c'‖ * ‖G‖ := norm_inner_le_norm _ _
          _ = C_v * ‖G‖ := by rw [hnorm_v]
      have h2 : ‖⟪v (n + 1) c', F⟫_ℂ‖ ≤ C_v * ‖F‖ := by
        calc ‖⟪v (n + 1) c', F⟫_ℂ‖ ≤ ‖v (n + 1) c'‖ * ‖F‖ := norm_inner_le_norm _ _
          _ = C_v * ‖F‖ := by rw [hnorm_v]
      calc ‖((Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹) *
              (⟪v n c', G⟫_ℂ - (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) * ⟪v (n + 1) c', F⟫_ℂ)‖
          = (Real.sqrt (n.factorial : ℝ))⁻¹ *
              ‖⟪v n c', G⟫_ℂ - (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) * ⟪v (n + 1) c', F⟫_ℂ‖ := by
            rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        _ ≤ (Real.sqrt (n.factorial : ℝ))⁻¹ *
              (‖⟪v n c', G⟫_ℂ‖ + Real.sqrt ((n + 1 : ℕ) : ℝ) * ‖⟪v (n + 1) c', F⟫_ℂ‖) := by
            gcongr
            calc ‖⟪v n c', G⟫_ℂ - (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) * ⟪v (n + 1) c', F⟫_ℂ‖
                ≤ ‖⟪v n c', G⟫_ℂ‖ + ‖(Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) * ⟪v (n + 1) c', F⟫_ℂ‖ :=
                  norm_sub_le _ _
              _ = ‖⟪v n c', G⟫_ℂ‖ + Real.sqrt ((n + 1 : ℕ) : ℝ) * ‖⟪v (n + 1) c', F⟫_ℂ‖ := by
                  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        _ = (Real.sqrt (n.factorial : ℝ))⁻¹ * ‖⟪v n c', G⟫_ℂ‖ +
              (Real.sqrt ((n + 1 : ℕ) : ℝ) / Real.sqrt (n.factorial : ℝ)) * ‖⟪v (n + 1) c', F⟫_ℂ‖ := by
            ring
        _ ≤ 1 * (C_v * ‖G‖) + Real.sqrt 2 * (C_v * ‖F‖) := by
            gcongr
        _ = C_v * ‖G‖ + Real.sqrt 2 * C_v * ‖F‖ := by ring
    intro n
    have hcn0 := eq_zero_of_tsum_pow_mul_eq_zero hB_nn hbd_c hpow_zero n
    have hfac_ne : ((Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹) ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))).ne')
    exact sub_eq_zero.mp ((mul_eq_zero.mp hcn0).resolve_left hfac_ne)
  -- Step 2: Slice `F` and `G` along `splitCoordEquiv a` and apply `indicator_const_of_mem_annihilate1DDomain`!
  let e := splitCoordEquiv a
  let μ' : Measure (QSpace {j : ι // j ≠ a}) := qMeasure {j : ι // j ≠ a}
  let ν : Measure (ℝ × QSpace {j : ι // j ≠ a}) := stdGauss1D.prod μ'
  have hmp : MeasurePreserving e (qMeasure ι) ν := measurePreserving_splitCoordEquiv a
  let F₀ : QSpace ι → ℂ := (Lp.aestronglyMeasurable F).mk F
  have hF₀_meas : StronglyMeasurable F₀ := (Lp.aestronglyMeasurable F).stronglyMeasurable_mk
  have hF₀_ae : (F : QSpace ι → ℂ) =ᵐ[qMeasure ι] F₀ := (Lp.aestronglyMeasurable F).ae_eq_mk
  let G₀ : QSpace ι → ℂ := (Lp.aestronglyMeasurable G).mk G
  have hG₀_meas : StronglyMeasurable G₀ := (Lp.aestronglyMeasurable G).stronglyMeasurable_mk
  have hG₀_ae : (G : QSpace ι → ℂ) =ᵐ[qMeasure ι] G₀ := (Lp.aestronglyMeasurable G).ae_eq_mk
  let F' : ℝ × QSpace {j : ι // j ≠ a} → ℂ := fun p => F₀ (e.symm p)
  let G' : ℝ × QSpace {j : ι // j ≠ a} → ℂ := fun p => G₀ (e.symm p)
  have hF'_meas : StronglyMeasurable F' := hF₀_meas.comp_measurable e.symm.measurable
  have hG'_meas : StronglyMeasurable G' := hG₀_meas.comp_measurable e.symm.measurable
  have hF'_lp : MemLp F' 2 ν := ((Lp.memLp F).ae_eq hF₀_ae).comp_measurePreserving hmp.symm
  have hG'_lp : MemLp G' 2 ν := ((Lp.memLp G).ae_eq hG₀_ae).comp_measurePreserving hmp.symm
  have hF'_sq_int : Integrable (fun p => ‖F' p‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hF'_meas.aestronglyMeasurable).mp hF'_lp
  have hG'_sq_int : Integrable (fun p => ‖G' p‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hG'_meas.aestronglyMeasurable).mp hG'_lp
  -- Almost every slice `x ↦ F' (x, q')` and `x ↦ G' (x, q')` lies in `L²(stdGauss1D)`.
  have hF'_slice_lp : ∀ᵐ q' ∂μ', MemLp (fun x : ℝ => F' (x, q')) 2 stdGauss1D := by
    filter_upwards [hF'_sq_int.prod_left_ae] with q' hq'
    exact (memLp_two_iff_integrable_sq_norm
      (hF'_meas.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable).mpr hq'
  have hG'_slice_lp : ∀ᵐ q' ∂μ', MemLp (fun x : ℝ => G' (x, q')) 2 stdGauss1D := by
    filter_upwards [hG'_sq_int.prod_left_ae] with q' hq'
    exact (memLp_two_iff_integrable_sq_norm
      (hG'_meas.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable).mpr hq'
  -- Almost every slice of `F'` is a.e. equal to the indicator of `{x | e.symm (x, q') ∈ A}`!
  have hF'_slice_ind : ∀ᵐ q' ∂μ',
      (fun x : ℝ => F' (x, q')) =ᵐ[stdGauss1D]
        {x : ℝ | e.symm (x, q') ∈ A}.indicator (fun _ => (1 : ℂ)) := by
    have hprod_ae : ∀ᵐ p ∂ν, F' p = A.indicator (fun _ => (1 : ℂ)) (e.symm p) :=
      hmp.symm.quasiMeasurePreserving.ae (hF₀_ae.symm.trans hφ_ind)
    have hswap_ae : ∀ᵐ p ∂(μ'.prod stdGauss1D),
        F' (p.2, p.1) = A.indicator (fun _ => (1 : ℂ)) (e.symm (p.2, p.1)) :=
      (Measure.measurePreserving_swap (μ := μ') (ν := stdGauss1D)).quasiMeasurePreserving.ae hprod_ae
    filter_upwards [Measure.ae_ae_of_ae_prod hswap_ae] with q' hq'
    filter_upwards [hq'] with x hx
    rw [hx]
    by_cases hmem : e.symm (x, q') ∈ A <;> simp [hmem]
  -- Hermite slice coefficient functions `α n, β n ∈ L²(μ')` for every `n : ℕ`.
  let e_rep : ℕ → ℝ → ℂ := fun n => (Lp.aestronglyMeasurable (hermiteBasis n)).mk (hermiteBasis n)
  have he_meas : ∀ n, StronglyMeasurable (e_rep n) := fun n =>
    (Lp.aestronglyMeasurable (hermiteBasis n)).stronglyMeasurable_mk
  have he_ae : ∀ n, (hermiteBasis n : ℝ → ℂ) =ᵐ[stdGauss1D] e_rep n := fun n =>
    (Lp.aestronglyMeasurable (hermiteBasis n)).ae_eq_mk
  let α_fun : ℕ → QSpace {j : ι // j ≠ a} → ℂ := fun n q' =>
    ∫ x : ℝ, starRingEnd ℂ (e_rep n x) * F' (x, q') ∂stdGauss1D
  let β_fun : ℕ → QSpace {j : ι // j ≠ a} → ℂ := fun n q' =>
    ∫ x : ℝ, starRingEnd ℂ (e_rep n x) * G' (x, q') ∂stdGauss1D
  have hα_lp : ∀ n : ℕ, MemLp (α_fun n) 2 μ' := fun n => by
    have haesm : AEStronglyMeasurable (α_fun n) μ' :=
      ((Complex.continuous_conj.comp_stronglyMeasurable ((he_meas n).comp_measurable measurable_fst)).mul
        hF'_meas).integral_prod_left'.aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm haesm).mpr ?_
    refine hF'_sq_int.integral_norm_prod_right.mono' (haesm.norm.pow 2) ?_
    filter_upwards [hF'_slice_lp] with q' hq'
    have hinner_eq : α_fun n q' = ⟪hermiteBasis n, hq'.toLp (fun x => F' (x, q'))⟫_ℂ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [he_ae n, hq'.coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, mul_comm]
    have hle : ‖α_fun n q'‖ ≤ ‖hq'.toLp (fun x => F' (x, q'))‖ := by
      rw [hinner_eq]
      calc ‖⟪hermiteBasis n, hq'.toLp (fun x => F' (x, q'))⟫_ℂ‖
          ≤ ‖hermiteBasis n‖ * ‖hq'.toLp (fun x => F' (x, q'))‖ := norm_inner_le_norm _ _
        _ = ‖hq'.toLp (fun x => F' (x, q'))‖ := by rw [hermiteBasis.orthonormal.1 n, one_mul]
    have hnorm_sq : ‖hq'.toLp (fun x => F' (x, q'))‖ ^ 2 = ∫ x : ℝ, ‖‖F' (x, q')‖ ^ 2‖ ∂stdGauss1D := by
      have hre : ‖hq'.toLp (fun x => F' (x, q'))‖ ^ 2 =
          (⟪hq'.toLp (fun x => F' (x, q')), hq'.toLp (fun x => F' (x, q'))⟫_ℂ).re :=
        (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
      rw [hre, L2.inner_def, ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm
          (L2.integrable_inner (hq'.toLp (fun x => F' (x, q'))) (hq'.toLp (fun x => F' (x, q'))))]
      refine integral_congr_ae ?_
      filter_upwards [hq'.coeFn_toLp] with x hx
      change (⟪(hq'.toLp (fun x => F' (x, q')) : ℝ → ℂ) x,
        (hq'.toLp (fun x => F' (x, q')) : ℝ → ℂ) x⟫_ℂ).re = ‖‖F' (x, q')‖ ^ 2‖
      rw [hx, ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ),
        Real.norm_of_nonneg (sq_nonneg _)]
    change ‖‖α_fun n q'‖ ^ 2‖ ≤ ∫ x : ℝ, ‖‖F' (x, q')‖ ^ 2‖ ∂stdGauss1D
    rw [Real.norm_of_nonneg (sq_nonneg _), ← hnorm_sq]
    exact sq_le_sq' (by linarith [norm_nonneg (α_fun n q'), norm_nonneg (hq'.toLp (fun x => F' (x, q')))]) hle
  have hβ_lp : ∀ n : ℕ, MemLp (β_fun n) 2 μ' := fun n => by
    have haesm : AEStronglyMeasurable (β_fun n) μ' :=
      ((Complex.continuous_conj.comp_stronglyMeasurable ((he_meas n).comp_measurable measurable_fst)).mul
        hG'_meas).integral_prod_left'.aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm haesm).mpr ?_
    refine hG'_sq_int.integral_norm_prod_right.mono' (haesm.norm.pow 2) ?_
    filter_upwards [hG'_slice_lp] with q' hq'
    have hinner_eq : β_fun n q' = ⟪hermiteBasis n, hq'.toLp (fun x => G' (x, q'))⟫_ℂ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [he_ae n, hq'.coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, mul_comm]
    have hle : ‖β_fun n q'‖ ≤ ‖hq'.toLp (fun x => G' (x, q'))‖ := by
      rw [hinner_eq]
      calc ‖⟪hermiteBasis n, hq'.toLp (fun x => G' (x, q'))⟫_ℂ‖
          ≤ ‖hermiteBasis n‖ * ‖hq'.toLp (fun x => G' (x, q'))‖ := norm_inner_le_norm _ _
        _ = ‖hq'.toLp (fun x => G' (x, q'))‖ := by rw [hermiteBasis.orthonormal.1 n, one_mul]
    have hnorm_sq : ‖hq'.toLp (fun x => G' (x, q'))‖ ^ 2 = ∫ x : ℝ, ‖‖G' (x, q')‖ ^ 2‖ ∂stdGauss1D := by
      have hre : ‖hq'.toLp (fun x => G' (x, q'))‖ ^ 2 =
          (⟪hq'.toLp (fun x => G' (x, q')), hq'.toLp (fun x => G' (x, q'))⟫_ℂ).re :=
        (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
      rw [hre, L2.inner_def, ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm
          (L2.integrable_inner (hq'.toLp (fun x => G' (x, q'))) (hq'.toLp (fun x => G' (x, q'))))]
      refine integral_congr_ae ?_
      filter_upwards [hq'.coeFn_toLp] with x hx
      change (⟪(hq'.toLp (fun x => G' (x, q')) : ℝ → ℂ) x,
        (hq'.toLp (fun x => G' (x, q')) : ℝ → ℂ) x⟫_ℂ).re = ‖‖G' (x, q')‖ ^ 2‖
      rw [hx, ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ),
        Real.norm_of_nonneg (sq_nonneg _)]
    change ‖‖β_fun n q'‖ ^ 2‖ ≤ ∫ x : ℝ, ‖‖G' (x, q')‖ ^ 2‖ ∂stdGauss1D
    rw [Real.norm_of_nonneg (sq_nonneg _), ← hnorm_sq]
    exact sq_le_sq' (by linarith [norm_nonneg (β_fun n q'), norm_nonneg (hq'.toLp (fun x => G' (x, q')))]) hle
  -- Fubini identification: `⟪wickExpFin c', α_lp n⟫ = ⟪v n c', F⟫` and `⟪wickExpFin c', β_lp n⟫ = ⟪v n c', G⟫`.
  have hfubini : ∀ (n : ℕ) (c' : {j : ι // j ≠ a} →₀ ℂ)
      (H : Lp ℂ 2 (qMeasure ι)) (H₀ : QSpace ι → ℂ) (hH₀_meas : StronglyMeasurable H₀)
      (hH₀_ae : (H : QSpace ι → ℂ) =ᵐ[qMeasure ι] H₀)
      (γ_lp : MemLp (fun q' => ∫ x : ℝ, starRingEnd ℂ (e_rep n x) * H₀ (e.symm (x, q')) ∂stdGauss1D) 2 μ'),
      ⟪wickExpFin c', γ_lp.toLp _⟫_ℂ = ⟪v n c', H⟫_ℂ := by
    intro n c' H H₀ hH₀_meas hH₀_ae γ_lp
    have hv_ae : (v n c' : QSpace ι → ℂ) =ᵐ[qMeasure ι]
        fun q => e_rep n (e q).1 * wickExpFinFun c' (e q).2 := by
      have ha_not_map : a ∉ c'.support.map emb := by
        simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk, not_exists, not_and]
        intro j _ hj; exact j.2 hj
      have h1d_a := (measurePreserving_eval_qMeasure a).quasiMeasurePreserving.ae (he_ae n)
      have h1d_rest : ∀ᵐ q ∂qMeasure ι, ∀ j ∈ (c'.support : Set {j : ι // j ≠ a}),
          (wickExp1D (c' j) : ℝ → ℂ) (q j.1) = wickExp1DFun (c' j) (q j.1) := by
        rw [ae_ball_iff (Finset.countable_toSet c'.support)]
        intro j _
        exact (measurePreserving_eval_qMeasure j.1).quasiMeasurePreserving.ae (wickExp1D_coeFn (c' j))
      filter_upwards [prodLp_coeFn (sOf c') _, h1d_a, h1d_rest] with q hq1 hqa hqr
      rw [hq1]
      dsimp only [sOf]
      rw [Finset.prod_insert ha_not_map, dite_eq_left rfl, hqa]
      change e_rep n (q a) * _ = e_rep n (q a) * wickExpFinFun c' (fun j => q j.1)
      congr 1
      rw [wickExpFinFun, Finset.prod_map]
      refine Finset.prod_congr rfl fun j hj => ?_
      dsimp only [emb, Function.Embedding.coeFn_mk]
      rw [dite_eq_right j.2]
      exact hqr j (Finset.mem_coe.mpr hj)
    have hprod_int : Integrable (fun p : ℝ × QSpace {j : ι // j ≠ a} =>
        starRingEnd ℂ (e_rep n p.1 * wickExpFinFun c' p.2) * H₀ (e.symm p)) ν := by
      have hint_q : Integrable (fun q : QSpace ι =>
          starRingEnd ℂ ((v n c' : QSpace ι → ℂ) q) * (H : QSpace ι → ℂ) q) (qMeasure ι) := by
        refine (L2.integrable_inner (v n c') H).congr (Eventually.of_forall fun q => ?_)
        dsimp only
        rw [RCLike.inner_apply, mul_comm]
      have hint_q' : Integrable (fun q : QSpace ι =>
          starRingEnd ℂ (e_rep n (e q).1 * wickExpFinFun c' (e q).2) * H₀ q) (qMeasure ι) := by
        refine hint_q.congr ?_
        filter_upwards [hv_ae, hH₀_ae] with q h1 h2
        rw [h1, h2]
      have hcomp := (memLp_one_iff_integrable.mpr hint_q').comp_measurePreserving hmp.symm
      rw [memLp_one_iff_integrable] at hcomp
      refine hcomp.congr (Eventually.of_forall fun p => ?_)
      simp only [Function.comp_apply, MeasurableEquiv.apply_symm_apply]
    have hR : ⟪v n c', H⟫_ℂ =
        ∫ p : ℝ × QSpace {j : ι // j ≠ a},
          starRingEnd ℂ (e_rep n p.1 * wickExpFinFun c' p.2) * H₀ (e.symm p) ∂ν := by
      rw [L2.inner_def]
      have hcongr : (fun q : QSpace ι => ⟪(v n c' : QSpace ι → ℂ) q, (H : QSpace ι → ℂ) q⟫_ℂ) =ᵐ[qMeasure ι]
          fun q => starRingEnd ℂ (e_rep n (e q).1 * wickExpFinFun c' (e q).2) * H₀ (e.symm (e q)) := by
        filter_upwards [hv_ae, hH₀_ae] with q h1 h2
        rw [h1, h2, RCLike.inner_apply, mul_comm, MeasurableEquiv.symm_apply_apply]
      rw [integral_congr_ae hcongr, ← hmp.map_eq,
        integral_map hmp.aemeasurable (hmp.map_eq.symm ▸ hprod_int.aestronglyMeasurable)]
    rw [hR, integral_prod_symm _ hprod_int, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [wickExpFin_coeFn c', γ_lp.coeFn_toLp] with q' hq1 hq2
    rw [hq1, hq2, RCLike.inner_apply, mul_comm, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [map_mul]; ring
  -- Deduce `β_lp n = √(n + 1) • α_lp (n + 1)` in `L²(μ')` for every `n : ℕ`!
  have hβ_eq_α : ∀ n : ℕ,
      (hβ_lp n).toLp (β_fun n) =
        (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) • (hα_lp (n + 1)).toLp (α_fun (n + 1)) := by
    intro n
    have horth : (hβ_lp n).toLp (β_fun n) -
        (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) • (hα_lp (n + 1)).toLp (α_fun (n + 1)) ∈
        (Submodule.span ℂ (Set.range (wickExpFin (ι := {j : ι // j ≠ a}))))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      induction hy using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨c', rfl⟩
        rw [inner_sub_right, inner_smul_right,
          hfubini n c' G G₀ hG₀_meas hG₀_ae (hβ_lp n),
          hfubini (n + 1) c' F F₀ hF₀_meas hF₀_ae (hα_lp (n + 1)),
          hrec c' n, sub_self]
      | zero => simp
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
    have hzero : (hβ_lp n).toLp (β_fun n) -
        (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) • (hα_lp (n + 1)).toLp (α_fun (n + 1)) = 0 := by
      set diff := (hβ_lp n).toLp (β_fun n) -
        (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) • (hα_lp (n + 1)).toLp (α_fun (n + 1))
      have hmem_cl : diff ∈
          ((Submodule.span ℂ (Set.range (wickExpFin (ι := {j : ι // j ≠ a})))).topologicalClosure :
            Set (Lp ℂ 2 μ')) := by
        rw [dense_span_wickExpFin]; trivial
      have hcl_orth : IsClosed {y : Lp ℂ 2 μ' | ⟪y, diff⟫_ℂ = 0} :=
        isClosed_eq (continuous_id.inner continuous_const) continuous_const
      exact inner_self_eq_zero.mp
        (closure_minimal (fun y hy => (Submodule.mem_orthogonal _ _).mp horth y hy) hcl_orth hmem_cl)
    exact sub_eq_zero.mp hzero
  have hcoeff_ae : ∀ᵐ q' ∂μ', ∀ n : ℕ,
      β_fun n q' = (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) * α_fun (n + 1) q' := by
    rw [ae_all_iff]
    intro n
    have heq_n := hβ_eq_α n
    filter_upwards [(hβ_lp n).coeFn_toLp,
      Lp.coeFn_smul (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) ((hα_lp (n + 1)).toLp (α_fun (n + 1))),
      (hα_lp (n + 1)).coeFn_toLp] with q' h1 h2 h3
    rw [← h1, heq_n, h2, Pi.smul_apply, smul_eq_mul, h3]
  -- For `μ'`-a.e. `q'`, apply `indicator_const_of_mem_annihilate1DDomain` to show `G'(·, q') = 0`!
  have hG'_slice_zero : ∀ᵐ q' ∂μ', ∫ x : ℝ, ‖G' (x, q')‖ ^ 2 ∂stdGauss1D = 0 := by
    filter_upwards [hF'_slice_lp, hG'_slice_lp, hF'_slice_ind, hcoeff_ae] with q' hFq' hGq' hFind hcoeff
    let f_lp : Lp ℂ 2 stdGauss1D := hFq'.toLp (fun x => F' (x, q'))
    let g_lp : Lp ℂ 2 stdGauss1D := hGq'.toLp (fun x => G' (x, q'))
    have hα_in : ∀ n : ℕ, ⟪hermiteBasis n, f_lp⟫_ℂ = α_fun n q' := fun n => by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [he_ae n, hFq'.coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, mul_comm]
    have hβ_in : ∀ n : ℕ, ⟪hermiteBasis n, g_lp⟫_ℂ = β_fun n q' := fun n => by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [he_ae n, hGq'.coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, mul_comm]
    have hdom_f : InAnnihilate1DDomain f_lp := by
      rw [InAnnihilate1DDomain, ← summable_nat_add_iff 1]
      have hparseval : Summable (fun n : ℕ => ‖⟪hermiteBasis n, g_lp⟫_ℂ‖ ^ 2) := by
        have hmem : Memℓp (hermiteBasis.repr g_lp) 2 := (hermiteBasis.repr g_lp).2
        rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hmem
        simpa [HilbertBasis.repr_apply_apply] using hmem
      refine hparseval.congr fun n => ?_
      rw [hβ_in n, hcoeff n, ← hα_in (n + 1), norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hS_meas : MeasurableSet {x : ℝ | e.symm (x, q') ∈ A} :=
      hA.preimage (e.symm.measurable.comp (measurable_id.prodMk measurable_const))
    have hf_ind : (f_lp : ℝ → ℂ) =ᵐ[stdGauss1D]
        {x : ℝ | e.symm (x, q') ∈ A}.indicator (fun _ => (1 : ℂ)) :=
      hFq'.coeFn_toLp.trans hFind
    have hann0 : annihilate1D f_lp = 0 :=
      (indicator_const_of_mem_annihilate1DDomain hS_meas hf_ind hdom_f).2
    have hg0 : g_lp = 0 := by
      apply hermiteBasis.repr.injective
      ext n
      rw [map_zero, lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply,
        hβ_in n, hcoeff n, ← hα_in (n + 1), ← inner_hermiteBasis_annihilate1D hdom_f n,
        hann0, inner_zero_right]
    have hnorm0 : ‖g_lp‖ ^ 2 = 0 := by rw [hg0, norm_zero, zero_pow two_ne_zero]
    have hre_g : ‖g_lp‖ ^ 2 = ∫ x : ℝ, ‖G' (x, q')‖ ^ 2 ∂stdGauss1D := by
      have h1 : ‖g_lp‖ ^ 2 = (⟪g_lp, g_lp⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) g_lp).symm
      rw [h1, L2.inner_def, ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm (L2.integrable_inner g_lp g_lp)]
      refine integral_congr_ae ?_
      filter_upwards [hGq'.coeFn_toLp] with x hx
      change (⟪(g_lp : ℝ → ℂ) x, (g_lp : ℝ → ℂ) x⟫_ℂ).re = ‖G' (x, q')‖ ^ 2
      rw [hx, ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]
    linarith
  -- Step 3: Conclude `‖G‖² = 0`, hence `G = 0`, hence `annihilate (b a) φ = 0`!
  have hG_sq : ‖G‖ ^ 2 = 0 := by
    have h1 : ‖G‖ ^ 2 = ∫ q : QSpace ι, ‖G₀ q‖ ^ 2 ∂qMeasure ι := by
      have hre : ‖G‖ ^ 2 = (⟪G, G⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) G).symm
      rw [hre, L2.inner_def, ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm (L2.integrable_inner G G)]
      refine integral_congr_ae ?_
      filter_upwards [hG₀_ae] with q hq
      change (⟪(G : QSpace ι → ℂ) q, (G : QSpace ι → ℂ) q⟫_ℂ).re = ‖G₀ q‖ ^ 2
      rw [hq, ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]
    rw [h1]
    have h2 : ∫ q : QSpace ι, ‖G₀ q‖ ^ 2 ∂qMeasure ι = ∫ p, ‖G' p‖ ^ 2 ∂ν := by
      rw [← hmp.map_eq, integral_map hmp.aemeasurable
        (hmp.map_eq.symm ▸ hG'_sq_int.aestronglyMeasurable)]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      simp only [G', MeasurableEquiv.symm_apply_apply]
    rw [h2, integral_prod_symm _ hG'_sq_int, integral_congr_ae hG'_slice_zero, integral_zero]
  have hG0 : G = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hG_sq)
  exact (wisEquiv J b hb).injective (by simpa [G] using hG0)

omit [CompleteSpace ℌ] in
/-- **Vacuum Characterization by Basis Annihilation**: if `a(b i) ψ = 0` for every element `b i`
of a Hilbert basis `b : HilbertBasis ι ℂ ℌ`, then `ψ` is a scalar multiple of the Fock vacuum
`vacuum ℌ`. -/
theorem eq_smul_vacuum_of_forall_annihilate_eq_zero
    (b : HilbertBasis ι ℂ ℌ) {ψ : FockSpace ℌ}
    (hdom : ∀ i : ι, ψ ∈ createDomain (b i))
    (hann : ∀ i : ι, annihilate (b i) ⟨ψ, hdom i⟩ = 0) :
    ψ = ⟪vacuum ℌ, ψ⟫_ℂ • vacuum ℌ := by
  -- Step 1: Every sector `n + 1` vanishes!
  have hsucc : ∀ n : ℕ, ψ (n + 1) = 0 := by
    intro n
    have hann_all : ∀ f : ℌ, annihilateSector n f (ψ (n + 1)) = 0 := by
      let S : Submodule ℂ ℌ :=
        { carrier := {f : ℌ | annihilateSector n f (ψ (n + 1)) = 0}
          zero_mem' := by
            have h0 : annihilateSector n (0 : ℌ) = 0 := by
              have h1 := annihilateSector_smul (ℌ := ℌ) n 0 (0 : ℌ)
              simpa using h1
            simp [h0]
          add_mem' := fun {f₁ f₂} h1 h2 => by
            change annihilateSector n (f₁ + f₂) (ψ (n + 1)) = 0
            rw [annihilateSector_add, add_apply, h1, h2, add_zero]
          smul_mem' := fun c {f} hf => by
            change annihilateSector n (c • f) (ψ (n + 1)) = 0
            rw [annihilateSector_smul, smul_apply, hf, smul_zero] }
      have hS_cl : IsClosed (S : Set ℌ) := by
        have hcont : Continuous (fun f : ℌ => annihilateSector n f (ψ (n + 1))) := by
          rw [Metric.continuous_iff]
          intro f ε hε
          refine ⟨ε / (Real.sqrt (n + 1 : ℝ) * ‖ψ (n + 1)‖ + 1), by positivity, fun g hg => ?_⟩
          rw [dist_eq_norm, ← sub_apply]
          have hsub : annihilateSector n g - annihilateSector n f = annihilateSector n (g - f) := by
            have h1 := annihilateSector_add n (g - f) f
            rw [sub_add_cancel] at h1
            exact (eq_sub_of_add_eq h1.symm).symm
          rw [hsub]
          calc ‖annihilateSector n (g - f) (ψ (n + 1))‖
              ≤ ‖annihilateSector n (g - f)‖ * ‖ψ (n + 1)‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ (Real.sqrt (n + 1 : ℝ) * ‖g - f‖) * ‖ψ (n + 1)‖ :=
                mul_le_mul_of_nonneg_right (norm_annihilateSector_le n (g - f)) (norm_nonneg _)
            _ = (Real.sqrt (n + 1 : ℝ) * ‖ψ (n + 1)‖) * dist g f := by rw [dist_eq_norm]; ring
            _ ≤ (Real.sqrt (n + 1 : ℝ) * ‖ψ (n + 1)‖ + 1) * dist g f := by
                nlinarith [dist_nonneg (x := g) (y := f)]
            _ < (Real.sqrt (n + 1 : ℝ) * ‖ψ (n + 1)‖ + 1) *
                  (ε / (Real.sqrt (n + 1 : ℝ) * ‖ψ (n + 1)‖ + 1)) := by
                gcongr
            _ = ε := mul_div_cancel₀ ε (by positivity)
        exact isClosed_eq hcont continuous_const
      have hspan_le : Submodule.span ℂ (Set.range b) ≤ S := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        change annihilateSector n (b i) (ψ (n + 1)) = 0
        have h0 := congrArg (fun x : FockSpace ℌ => x n) (hann i)
        exact h0
      have hS_top : S = ⊤ := by
        rw [eq_top_iff, ← b.dense_span]
        exact closure_minimal hspan_le hS_cl
      intro f
      have hf : f ∈ S := by rw [hS_top]; trivial
      exact hf
    refine eq_of_inner_symPow_right fun f => ?_
    rw [inner_zero_left]
    have hcr := createSector_symPow n f
    have hne : (Real.sqrt (n + 1 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    have h1 : (Real.sqrt (n + 1 : ℝ) : ℂ) * ⟪ψ (n + 1), SymHilbert.symPow (n + 1) f⟫_ℂ = 0 := by
      rw [← inner_smul_right, ← hcr, inner_createSector_right, hann_all f, inner_zero_left]
    exact (mul_eq_zero.mp h1).resolve_left hne
  -- Step 2: Match sector `0` via `SymHilbert.equivZero`!
  refine lp.ext (funext fun n => ?_)
  cases n with
  | zero =>
    rw [lp.coeFn_smul, Pi.smul_apply, vacuum_apply_zero]
    apply (SymHilbert.equivZero ℌ).injective
    rw [map_smul, SymHilbert.equivZero_vacuumZero, smul_eq_mul, mul_one]
    have h1 : ⟪vacuum ℌ, ψ⟫_ℂ = ⟪SymHilbert.vacuumZero ℌ, ψ 0⟫_ℂ := by
      rw [vacuum, inner_sectorIncl_left]
    rw [h1, ← (SymHilbert.equivZero ℌ).inner_map_map, SymHilbert.equivZero_vacuumZero,
      RCLike.inner_apply]
    simp
  | succ k =>
    rw [lp.coeFn_smul, Pi.smul_apply, vacuum_apply_succ, smul_zero, hsucc k]

end IndicatorAnnihilation

/-! #### 5c. Faris Ergodicity, Resolvent Positivity Improving, and Perron–Frobenius Uniqueness -/

section FarisPerronFrobenius

variable {ι ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]

/-- **Faris Ergodicity Theorem**: if `e^{-t T}` is positivity-preserving in `qSpaceEquiv J b hb`,
`vacuum ℌ ∈ D(T)`, and `D(T) ⊆ createDomain (b i)` for every `i : ι`, then any measurable set
`A ⊆ QSpace ι` whose indicator multiplier `P_A` commutes with `conjQ (e^{-t T})` for all `t ≥ 0`
has Gaussian measure `0` or `1`. -/
theorem ergodic_of_positivityPreserving_createDomain
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (T : SelfAdjointOperator (FockSpace ℌ)) (hB : T.toPMap.BddBelow)
    (hvac : vacuum ℌ ∈ T.toPMap.domain)
    (hdom : ∀ i : ι, T.toPMap.domain ≤ createDomain (b i))
    {A : Set (QSpace ι)} (hA : MeasurableSet A)
    (hcomm : ∀ t : ℝ, 0 ≤ t →
      (qMulOp (A.indicator (fun _ => (1 : ℂ))) (memLp_top_indicator_one hA)).comp
        (conjQ J b hb (expNegSemigroup T hB t)) =
      (conjQ J b hb (expNegSemigroup T hB t)).comp
        (qMulOp (A.indicator (fun _ => (1 : ℂ))) (memLp_top_indicator_one hA))) :
    qMeasure ι A = 0 ∨ qMeasure ι A = 1 := by
  let P_A := qMulOp (A.indicator (fun _ => (1 : ℂ))) (memLp_top_indicator_one hA)
  set m := hB.choose
  have hm := hB.choose_spec
  set a := m - 1
  have ha : a < m := by dsimp [a]; linarith
  have hres : (a : ℂ) ∈ operatorResolventSet T.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint hm ha).1
  set R := resolvent T.toPMap (a : ℂ)
  have hcomm_R := comm_resolvent_of_comm_expNegSemigroup J b hb T hB hm ha P_A hcomm
  -- Pull `1_A = P_A (qSpaceEquiv Ω)` into `D(T)` via `P_A ∘ R_Q = R_Q ∘ P_A`!
  let x₀ : FockSpace ℌ := T.toPMap ⟨vacuum ℌ, hvac⟩ - (a : ℂ) • vacuum ℌ
  have hRx₀ : R x₀ = vacuum ℌ := resolvent_subScalar_apply hres ⟨vacuum ℌ, hvac⟩
  let indA : Lp ℂ 2 (qMeasure ι) := P_A (qSpaceEquiv J b hb (vacuum ℌ))
  have hindA_coe : (indA : QSpace ι → ℂ) =ᵐ[qMeasure ι] A.indicator (fun _ => (1 : ℂ)) := by
    filter_upwards [qMulOp_coeFn (A.indicator (fun _ => (1 : ℂ))) (memLp_top_indicator_one hA)
      (qSpaceEquiv J b hb (vacuum ℌ)), qSpaceEquiv_vacuum_coeFn J b hb] with q h1 h2
    rw [h1, h2, mul_one]
  let ψ : FockSpace ℌ := (qSpaceEquiv J b hb).symm indA
  have hψ_dom : ψ ∈ T.toPMap.domain := by
    have h1 : indA = conjQ J b hb R (P_A (qSpaceEquiv J b hb x₀)) := by
      dsimp only [indA]
      rw [← hRx₀]
      have h2 : qSpaceEquiv J b hb (R x₀) = conjQ J b hb R (qSpaceEquiv J b hb x₀) := by
        simp [conjQ_apply]
      rw [h2]
      exact congrArg (fun L : Lp ℂ 2 (qMeasure ι) →L[ℂ] Lp ℂ 2 (qMeasure ι) =>
        L (qSpaceEquiv J b hb x₀)) hcomm_R
    have hψ_eq : ψ = R ((qSpaceEquiv J b hb).symm (P_A (qSpaceEquiv J b hb x₀))) := by
      dsimp only [ψ]
      rw [h1, conjQ_apply, LinearIsometryEquiv.symm_apply_apply]
    rw [hψ_eq]
    exact resolvent_mem_domain hres _
  -- Apply `annihilate_indicator_eq_zero` to `φ = fourierPhaseUnitary ℌ ψ` for every `i : ι`!
  let φ : FockSpace ℌ := fourierPhaseUnitary ℌ ψ
  have hφ_wis : wisEquiv J b hb φ = indA := by
    change qSpaceEquiv J b hb ψ = indA
    exact (qSpaceEquiv J b hb).apply_symm_apply indA
  have hφ_dom : ∀ i : ι, φ ∈ createDomain (b i) := fun i =>
    (fourierPhaseUnitary_mem_createDomain (b i)).mpr (hdom i hψ_dom)
  have hφ_ann : ∀ i : ι, annihilate (b i) ⟨φ, hφ_dom i⟩ = 0 := fun i =>
    annihilate_indicator_eq_zero J b hb i hA (hφ_dom i) (hφ_wis.symm ▸ hindA_coe)
  have hφ_vac : φ = ⟪vacuum ℌ, φ⟫_ℂ • vacuum ℌ :=
    eq_smul_vacuum_of_forall_annihilate_eq_zero b hφ_dom hφ_ann
  -- Hence `1_A = c` a.e., so `c ∈ {0, 1}`, so `qMeasure ι A ∈ {0, 1}`!
  set c : ℂ := ⟪vacuum ℌ, φ⟫_ℂ
  have hind_const : A.indicator (fun _ => (1 : ℂ)) =ᵐ[qMeasure ι] fun _ => c := by
    have h1 : wisEquiv J b hb φ = c • wisEquiv J b hb (vacuum ℌ) := by
      rw [hφ_vac, map_smul]
    rw [hφ_wis] at h1
    filter_upwards [hindA_coe, h1 ▸ Lp.coeFn_smul c (wisEquiv J b hb (vacuum ℌ)),
      wisEquiv_vacuum_coeFn J b hb] with q hq1 hq2 hq3
    rw [← hq1, hq2, Pi.smul_apply, smul_eq_mul, hq3, mul_one]
  by_cases hc : c = 0
  · left
    have hzero : ∀ᵐ q ∂qMeasure ι, q ∉ A := by
      filter_upwards [hind_const] with q hq
      intro hmem
      rw [Set.indicator_of_mem hmem, hc] at hq
      exact one_ne_zero hq
    exact (ae_iff.mp hzero) |> fun h => by simpa using h
  · right
    have hall : ∀ᵐ q ∂qMeasure ι, q ∈ A := by
      filter_upwards [hind_const] with q hq
      by_contra hnot
      rw [Set.indicator_of_notMem hnot] at hq
      exact hc hq.symm
    have hcompl0 : qMeasure ι Aᶜ = 0 := ae_iff.mp hall
    have htot := measure_add_measure_compl hA (μ := qMeasure ι)
    rw [hcompl0, add_zero, measure_univ] at htot
    exact htot

/-- **Resolvent Positivity Improving**: under the hypotheses of Faris ergodicity plus
semigroup positivity preservation, for any `a < m` (with `T ≥ m`), `R_Q := conjQ (resolvent T a)`
maps every nonzero `F ≥ 0` to a strictly positive function a.e. -/
theorem resolvent_positivityImproving
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (T : SelfAdjointOperator (FockSpace ℌ)) (hB : T.toPMap.BddBelow)
    {m a : ℝ} (hm : T.toPMap.IsSemiboundedBelow m) (ha : a < m)
    (hvac : vacuum ℌ ∈ T.toPMap.domain)
    (hdom : ∀ i : ι, T.toPMap.domain ≤ createDomain (b i))
    (hpos : ∀ t : ℝ, 0 ≤ t → IsPositivityPreservingQ (conjQ J b hb (expNegSemigroup T hB t)))
    {F : Lp ℂ 2 (qMeasure ι)} (hF : IsNonnegQ F) (hF_ne : F ≠ 0) :
    ∀ᵐ q ∂qMeasure ι, 0 < ((conjQ J b hb (resolvent T.toPMap (a : ℂ)) F : QSpace ι → ℂ) q).re := by
  have hres : (a : ℂ) ∈ operatorResolventSet T.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint hm ha).1
  set R := resolvent T.toPMap (a : ℂ)
  let H₀ : Lp ℂ 2 (qMeasure ι) := conjQ J b hb R F
  have hH₀_nn : IsNonnegQ H₀ :=
    isPositivityPreservingQ_conjQ_resolvent J b hb T hB hm ha hpos F hF
  have hH₀_ne : H₀ ≠ 0 := by
    intro h0
    have hRx : R ((qSpaceEquiv J b hb).symm F) = 0 :=
      (qSpaceEquiv J b hb).injective (by simpa [H₀, conjQ_apply] using h0)
    have hsub := subScalar_resolvent_apply hres ((qSpaceEquiv J b hb).symm F)
    have hmk : (⟨R ((qSpaceEquiv J b hb).symm F),
        resolvent_mem_domain hres ((qSpaceEquiv J b hb).symm F)⟩ : T.toPMap.domain) = 0 :=
      Subtype.ext hRx
    rw [hmk, T.toPMap.map_zero, hRx, smul_zero, sub_zero] at hsub
    exact hF_ne ((qSpaceEquiv J b hb).symm.injective (by simpa using hsub.symm))
  let h₀ : QSpace ι → ℂ := (Lp.aestronglyMeasurable H₀).mk H₀
  have hh₀_meas : StronglyMeasurable h₀ := (Lp.aestronglyMeasurable H₀).stronglyMeasurable_mk
  have hh₀_ae : (H₀ : QSpace ι → ℂ) =ᵐ[qMeasure ι] h₀ := (Lp.aestronglyMeasurable H₀).ae_eq_mk
  let A : Set (QSpace ι) := {q | 0 < (h₀ q).re}
  have hA : MeasurableSet A :=
    measurableSet_lt measurable_const (Complex.continuous_re.measurable.comp hh₀_meas.measurable)
  have hμA_ne0 : qMeasure ι A ≠ 0 := by
    intro h0
    have hle0 : ∀ᵐ q ∂qMeasure ι, (h₀ q).re ≤ 0 := by
      have hnotA : ∀ᵐ q ∂qMeasure ι, q ∉ A := by
        rw [ae_iff]; simpa [A] using h0
      filter_upwards [hnotA] with q hq
      exact le_of_not_gt hq
    have hH₀_zero : H₀ = 0 := by
      apply Lp.ext
      filter_upwards [hh₀_ae, hle0, hH₀_nn.1, hH₀_nn.2, Lp.coeFn_zero ℂ 2 (qMeasure ι)] with q h1 h2 h3 h4 h5
      rw [h5, Pi.zero_apply]
      apply Complex.ext
      · rw [Complex.zero_re]; rw [h1] at h3 ⊢; linarith
      · rw [Complex.zero_im]; exact h4
    exact hH₀_ne hH₀_zero
  -- Show `P_A` commutes with `S_t := conjQ (expNegSemigroup T hB t)` for every `t ≥ 0`!
  let P_A := qMulOp (A.indicator (fun _ => (1 : ℂ))) (memLp_top_indicator_one hA)
  let P_Ac := qMulOp (Aᶜ.indicator (fun _ => (1 : ℂ))) (memLp_top_indicator_one hA.compl)
  have hPA_sa : ContinuousLinearMap.adjoint P_A = P_A := by
    refine qMulOp_isSelfAdjoint_of_real _ (Eventually.of_forall fun q => ?_)
    by_cases hq : q ∈ A <;> simp [hq]
  have hcomm_A : ∀ t : ℝ, 0 ≤ t →
      P_A.comp (conjQ J b hb (expNegSemigroup T hB t)) =
        (conjQ J b hb (expNegSemigroup T hB t)).comp P_A := by
    intro t ht
    set S_t := conjQ J b hb (expNegSemigroup T hB t)
    have hSt_sa : ContinuousLinearMap.adjoint S_t = S_t := by
      refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
      rw [ContinuousLinearMap.adjoint_inner_right]
      dsimp only [S_t]
      simp only [conjQ_apply]
      have h1 : ⟪x, qSpaceEquiv J b hb (expNegSemigroup T hB t ((qSpaceEquiv J b hb).symm y))⟫_ℂ =
          ⟪(qSpaceEquiv J b hb).symm x, expNegSemigroup T hB t ((qSpaceEquiv J b hb).symm y)⟫_ℂ := by
        conv_lhs => rw [← (qSpaceEquiv J b hb).apply_symm_apply x]
        exact (qSpaceEquiv J b hb).inner_map_map _ _
      have h2 : ⟪qSpaceEquiv J b hb (expNegSemigroup T hB t ((qSpaceEquiv J b hb).symm x)), y⟫_ℂ =
          ⟪expNegSemigroup T hB t ((qSpaceEquiv J b hb).symm x), (qSpaceEquiv J b hb).symm y⟫_ℂ := by
        conv_lhs => rw [← (qSpaceEquiv J b hb).apply_symm_apply y]
        exact (qSpaceEquiv J b hb).inner_map_map _ _
      rw [h1, h2]
      have hsa_S : ContinuousLinearMap.adjoint (expNegSemigroup T hB t) = expNegSemigroup T hB t :=
        expNegSemigroup_isSelfAdjoint T hB t
      rw [← ContinuousLinearMap.adjoint_inner_right, hsa_S]
    -- Show `P_Ac (S_t (P_A ψ)) = 0` for all `ψ ∈ L²`!
    have hvanish : ∀ ψ : Lp ℂ 2 (qMeasure ι), P_Ac (S_t (P_A ψ)) = 0 := by
      -- First for bounded `φ` (`∀ᵐ q, ‖φ q‖ ≤ M`)!
      have hbdd : ∀ (φ : Lp ℂ 2 (qMeasure ι)) (M : ℝ), 0 ≤ M →
          (∀ᵐ q ∂qMeasure ι, ‖(φ : QSpace ι → ℂ) q‖ ≤ M) → P_Ac (S_t (P_A φ)) = 0 := by
        intro φ M hM hφM
        let A_n : ℕ → Set (QSpace ι) := fun n => {q | ((n + 1 : ℕ) : ℝ)⁻¹ ≤ (h₀ q).re}
        have hAn_meas : ∀ n, MeasurableSet (A_n n) := fun n =>
          measurableSet_le measurable_const
            (Complex.continuous_re.measurable.comp hh₀_meas.measurable)
        let P_An : ℕ → Lp ℂ 2 (qMeasure ι) →L[ℂ] Lp ℂ 2 (qMeasure ι) := fun n =>
          qMulOp ((A_n n).indicator (fun _ => (1 : ℂ))) (memLp_top_indicator_one (hAn_meas n))
        have hstep_n : ∀ n : ℕ, P_Ac (S_t (P_An n φ)) = 0 := by
          intro n
          let G := P_An n φ
          set K : ℝ := M * ((n + 1 : ℕ) : ℝ)
          have hK_nn : 0 ≤ K := by positivity
          have hdom_G : IsNonnegQ ((K : ℂ) • H₀ - absLp G) := by
            constructor
            · filter_upwards [Lp.coeFn_sub ((K : ℂ) • H₀) (absLp G), Lp.coeFn_smul (K : ℂ) H₀,
                absLp_coeFn G, qMulOp_coeFn ((A_n n).indicator (fun _ => (1 : ℂ)))
                  (memLp_top_indicator_one (hAn_meas n)) φ, hh₀_ae, hH₀_nn.1, hφM] with q hs hsm ha hqG hh0 hre hM_q
              rw [hs, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, ha, Complex.sub_re,
                Complex.re_ofReal_mul, Complex.ofReal_re, sub_nonneg, hqG]
              by_cases hqn : q ∈ A_n n
              · rw [Set.indicator_of_mem hqn, one_mul]
                have hinv : 1 ≤ ((n + 1 : ℕ) : ℝ) * (h₀ q).re := by
                  have hpos_n : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
                  have h1 : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ (h₀ q).re := hqn
                  have h2 := mul_le_mul_of_nonneg_left h1 hpos_n.le
                  rwa [mul_inv_cancel₀ hpos_n.ne'] at h2
                rw [hh0]
                calc ‖(φ : QSpace ι → ℂ) q‖ ≤ M := hM_q
                  _ = M * 1 := (mul_one M).symm
                  _ ≤ M * (((n + 1 : ℕ) : ℝ) * (h₀ q).re) := mul_le_mul_of_nonneg_left hinv hM
                  _ = K * (h₀ q).re := by dsimp only [K]; ring
              · rw [Set.indicator_of_notMem hqn, zero_mul, norm_zero]
                exact mul_nonneg hK_nn hre
            · filter_upwards [Lp.coeFn_sub ((K : ℂ) • H₀) (absLp G), Lp.coeFn_smul (K : ℂ) H₀,
                absLp_coeFn G, hH₀_nn.2] with q hs hsm ha him
              rw [hs, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, ha, Complex.sub_im,
                Complex.im_ofReal_mul, Complex.ofReal_im, him, mul_zero, sub_self]
          have hSt_dom : ∀ᵐ q ∂qMeasure ι,
              ‖(S_t G : QSpace ι → ℂ) q‖ ≤
                (K * Real.exp (-a * t)) * ((H₀ : QSpace ι → ℂ) q).re := by
            have h1 := pointwiseDomQ_self (hpos t ht) G
            have h2 := hpos t ht _ hdom_G
            have h3 := conjQ_expNegSemigroup_le_resolvent J b hb T hB hm ha hpos ht hF
            rw [map_sub, map_smul] at h2
            filter_upwards [h1, h2.1, Lp.coeFn_sub ((K : ℂ) • S_t H₀) (S_t (absLp G)),
              Lp.coeFn_smul (K : ℂ) (S_t H₀), h3.1,
              Lp.coeFn_sub H₀ (((Real.exp (a * t) : ℝ) : ℂ) • S_t H₀),
              Lp.coeFn_smul ((Real.exp (a * t) : ℝ) : ℂ) (S_t H₀)] with q hq1 hq2 hsub1 hsm1 hq3 hsub2 hsm2
            rw [hsub1, Pi.sub_apply, hsm1, Pi.smul_apply, smul_eq_mul, Complex.sub_re,
              Complex.re_ofReal_mul, sub_nonneg] at hq2
            rw [hsub2, Pi.sub_apply, hsm2, Pi.smul_apply, smul_eq_mul, Complex.sub_re,
              Complex.re_ofReal_mul, sub_nonneg] at hq3
            have hStH0_le : ((S_t H₀ : QSpace ι → ℂ) q).re ≤ Real.exp (-a * t) * ((H₀ : QSpace ι → ℂ) q).re := by
              have h4 := mul_le_mul_of_nonneg_left hq3 (Real.exp_pos (-a * t)).le
              rw [← mul_assoc, ← Real.exp_add] at h4
              have hzero : -a * t + a * t = 0 := by ring
              rw [hzero, Real.exp_zero, one_mul] at h4
              exact h4
            calc ‖(S_t G : QSpace ι → ℂ) q‖ ≤ ((S_t (absLp G) : QSpace ι → ℂ) q).re := hq1
              _ ≤ K * ((S_t H₀ : QSpace ι → ℂ) q).re := hq2
              _ ≤ K * (Real.exp (-a * t) * ((H₀ : QSpace ι → ℂ) q).re) :=
                  mul_le_mul_of_nonneg_left hStH0_le hK_nn
              _ = (K * Real.exp (-a * t)) * ((H₀ : QSpace ι → ℂ) q).re := by ring
          apply Lp.ext
          filter_upwards [qMulOp_coeFn (Aᶜ.indicator (fun _ => (1 : ℂ)))
              (memLp_top_indicator_one hA.compl) (S_t G),
            Lp.coeFn_zero ℂ 2 (qMeasure ι), hSt_dom, hh₀_ae, hH₀_nn.1] with q hq1 hq0 hdomq hh0 hre
          rw [hq1, hq0, Pi.zero_apply]
          by_cases hqA : q ∈ A
          · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hqA), zero_mul]
          · rw [Set.indicator_of_mem hqA, one_mul]
            have hH0_0 : ((H₀ : QSpace ι → ℂ) q).re = 0 := by
              have hle : (h₀ q).re ≤ 0 := le_of_not_gt hqA
              rw [hh0] at hre ⊢; linarith
            rw [hH0_0, mul_zero] at hdomq
            exact norm_eq_zero.mp (le_antisymm hdomq (norm_nonneg _))
        -- Pass `n → ∞` using `qMulOp_tendsto_strong`!
        have hPAn_lim : Tendsto (fun n => P_An n φ) atTop (𝓝 (P_A φ)) := by
          refine qMulOp_tendsto_strong (fun n => memLp_top_indicator_one (hAn_meas n))
            (memLp_top_indicator_one hA) (C := 1) zero_le_one
            (fun n => Eventually.of_forall fun q => by
              by_cases hq : q ∈ A_n n <;> simp [hq])
            (Eventually.of_forall fun q => ?_) φ
          by_cases hq : q ∈ A
          · rw [Set.indicator_of_mem hq]
            obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show (0 : ℝ) < (h₀ q).re from hq)
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [eventually_ge_atTop N] with n hn
            have hmem : q ∈ A_n n := by
              change ((n + 1 : ℕ) : ℝ)⁻¹ ≤ (h₀ q).re
              have hle : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ ((N + 1 : ℕ) : ℝ)⁻¹ := by
                have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
                exact inv_anti₀ hN1 (by exact_mod_cast Nat.succ_le_succ hn)
              have h1 : 1 / ((N : ℝ) + 1) = ((N + 1 : ℕ) : ℝ)⁻¹ := by push_cast; rw [one_div]
              linarith
            simp [Set.indicator_of_mem hmem]
          · rw [Set.indicator_of_notMem hq]
            refine tendsto_const_nhds.congr fun n => ?_
            have hnot : q ∉ A_n n := by
              intro hmem
              have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
              exact hq (lt_of_lt_of_le hpos hmem)
            simp [Set.indicator_of_notMem hnot]
        have hlim0 : Tendsto (fun n => P_Ac (S_t (P_An n φ))) atTop (𝓝 (P_Ac (S_t (P_A φ)))) :=
          (P_Ac.comp S_t).continuous.tendsto _ |>.comp hPAn_lim
        exact tendsto_nhds_unique hlim0 (by simp [hstep_n])
      -- Approximate arbitrary `ψ ∈ L²` by truncations `ψ_N := 1_{‖ψ‖ ≤ N} ψ`!
      intro ψ
      let ψ₀ : QSpace ι → ℂ := (Lp.aestronglyMeasurable ψ).mk ψ
      have hψ₀_meas : StronglyMeasurable ψ₀ := (Lp.aestronglyMeasurable ψ).stronglyMeasurable_mk
      have hψ₀_ae : (ψ : QSpace ι → ℂ) =ᵐ[qMeasure ι] ψ₀ := (Lp.aestronglyMeasurable ψ).ae_eq_mk
      let B_n : ℕ → Set (QSpace ι) := fun n => {q | ‖ψ₀ q‖ ≤ (n : ℝ)}
      have hBn_meas : ∀ n, MeasurableSet (B_n n) := fun n =>
        measurableSet_le hψ₀_meas.norm.measurable measurable_const
      let ψ_n : ℕ → Lp ℂ 2 (qMeasure ι) := fun n =>
        qMulOp ((B_n n).indicator (fun _ => (1 : ℂ))) (memLp_top_indicator_one (hBn_meas n)) ψ
      have hψn_zero : ∀ n, P_Ac (S_t (P_A (ψ_n n))) = 0 := fun n => by
        refine hbdd (ψ_n n) (n : ℝ) (Nat.cast_nonneg n) ?_
        filter_upwards [qMulOp_coeFn ((B_n n).indicator (fun _ => (1 : ℂ)))
            (memLp_top_indicator_one (hBn_meas n)) ψ, hψ₀_ae] with q h1 h2
        rw [h1]
        by_cases hq : q ∈ B_n n
        · rw [Set.indicator_of_mem hq, one_mul, h2]; exact hq
        · rw [Set.indicator_of_notMem hq, zero_mul, norm_zero]; exact Nat.cast_nonneg n
      have hψn_lim : Tendsto ψ_n atTop (𝓝 ψ) := by
        have h1 := qMulOp_tendsto_strong (fun n => memLp_top_indicator_one (hBn_meas n))
          (memLp_const (1 : ℂ)) (C := 1) zero_le_one
          (fun n => Eventually.of_forall fun q => by
            by_cases hq : q ∈ B_n n <;> simp [hq])
          (Eventually.of_forall fun q => by
            obtain ⟨N, hN⟩ := exists_nat_ge ‖ψ₀ q‖
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [eventually_ge_atTop N] with n hn
            have hmem : q ∈ B_n n := hN.trans (Nat.cast_le.mpr hn)
            simp [Set.indicator_of_mem hmem]) ψ
        simpa [qMulOp_one] using h1
      have hlim : Tendsto (fun n => P_Ac (S_t (P_A (ψ_n n)))) atTop (𝓝 (P_Ac (S_t (P_A ψ)))) :=
        ((P_Ac.comp S_t).comp P_A).continuous.tendsto _ |>.comp hψn_lim
      exact tendsto_nhds_unique hlim (by simp [hψn_zero])
    -- Deduce `S_t ∘ P_A = P_A ∘ S_t ∘ P_A` and take adjoints!
    have hPsum : P_A + P_Ac = ContinuousLinearMap.id ℂ (Lp ℂ 2 (qMeasure ι)) := by
      rw [← qMulOp_add, ← qMulOp_one]
      refine qMulOp_congr_ae _ _ (Eventually.of_forall fun q => ?_)
      by_cases hq : q ∈ A <;> simp [hq]
    have hSP : S_t.comp P_A = (P_A.comp S_t).comp P_A := by
      ext1 ψ
      have hsum := congrArg (fun L : Lp ℂ 2 (qMeasure ι) →L[ℂ] Lp ℂ 2 (qMeasure ι) =>
        L (S_t (P_A ψ))) hPsum
      simp only [add_apply, ContinuousLinearMap.id_apply, hvanish ψ, add_zero] at hsum
      exact hsum.symm
    have hadj := congrArg ContinuousLinearMap.adjoint hSP
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_comp, hPA_sa, hSt_sa] at hadj
    rw [hadj, ← ContinuousLinearMap.comp_assoc, ← hSP]
  -- Apply Faris ergodicity (`ergodic_of_positivityPreserving_createDomain`)!
  rcases ergodic_of_positivityPreserving_createDomain J b hb T hB hvac hdom hA hcomm_A with h0 | h1
  · exact absurd h0 hμA_ne0
  · have hcompl0 : qMeasure ι Aᶜ = 0 := by
      have htot := measure_add_measure_compl hA (μ := qMeasure ι)
      rw [h1, measure_univ] at htot
      have hfin : (1 : ℝ≥0∞) ≠ ⊤ := by simp
      exact (ENNReal.add_right_inj hfin).mp (by simpa using htot)
    have hallA : ∀ᵐ q ∂qMeasure ι, q ∈ A := by
      rw [ae_iff]; exact hcompl0
    filter_upwards [hallA, hh₀_ae] with q hq hh0
    rw [hh0]; exact hq

/-- Inner-product form of resolvent positivity improving: `0 < Re ⟪G, conjQ R F⟫` and `Im = 0`
for all nonzero `F, G ≥ 0`. -/
theorem inner_resolvent_pos_of_positivityImproving
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (T : SelfAdjointOperator (FockSpace ℌ)) (hB : T.toPMap.BddBelow)
    {m a : ℝ} (hm : T.toPMap.IsSemiboundedBelow m) (ha : a < m)
    (hvac : vacuum ℌ ∈ T.toPMap.domain)
    (hdom : ∀ i : ι, T.toPMap.domain ≤ createDomain (b i))
    (hpos : ∀ t : ℝ, 0 ≤ t → IsPositivityPreservingQ (conjQ J b hb (expNegSemigroup T hB t)))
    {F G : Lp ℂ 2 (qMeasure ι)} (hF : IsNonnegQ F) (hF_ne : F ≠ 0)
    (hG : IsNonnegQ G) (hG_ne : G ≠ 0) :
    0 < (⟪G, conjQ J b hb (resolvent T.toPMap (a : ℂ)) F⟫_ℂ).re ∧
      (⟪G, conjQ J b hb (resolvent T.toPMap (a : ℂ)) F⟫_ℂ).im = 0 := by
  set R_Q := conjQ J b hb (resolvent T.toPMap (a : ℂ))
  have hRF_nn : IsNonnegQ (R_Q F) :=
    isPositivityPreservingQ_conjQ_resolvent J b hb T hB hm ha hpos F hF
  have hRF_pos := resolvent_positivityImproving J b hb T hB hm ha hvac hdom hpos hF hF_ne
  have hnn := (isNonnegQ_iff_forall_inner (R_Q F)).mp hRF_nn G hG
  refine ⟨lt_of_le_of_ne hnn.1 ?_, hnn.2⟩
  intro hzero
  have hint_prod : Integrable (fun q : QSpace ι =>
      ((G : QSpace ι → ℂ) q).re * ((R_Q F : QSpace ι → ℂ) q).re) (qMeasure ι) := by
    refine (Complex.reCLM.integrable_comp (L2.integrable_inner G (R_Q F))).congr ?_
    filter_upwards [hG.2, hRF_nn.2] with q hgi hrfi
    change (⟪(G : QSpace ι → ℂ) q, (R_Q F : QSpace ι → ℂ) q⟫_ℂ).re = _
    rw [RCLike.inner_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im, hgi, hrfi]
    ring
  have hint_eq0 : ∫ q : QSpace ι,
      ((G : QSpace ι → ℂ) q).re * ((R_Q F : QSpace ι → ℂ) q).re ∂qMeasure ι = 0 := by
    have hre : (⟪G, R_Q F⟫_ℂ).re =
        ∫ q : QSpace ι, ((G : QSpace ι → ℂ) q).re * ((R_Q F : QSpace ι → ℂ) q).re ∂qMeasure ι := by
      rw [L2.inner_def, ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm (L2.integrable_inner G (R_Q F))]
      refine integral_congr_ae ?_
      filter_upwards [hG.2, hRF_nn.2] with q hgi hrfi
      change (⟪(G : QSpace ι → ℂ) q, (R_Q F : QSpace ι → ℂ) q⟫_ℂ).re = _
      rw [RCLike.inner_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im, hgi, hrfi]
      ring
    linarith
  have hae_nonneg : 0 ≤ᵐ[qMeasure ι] fun q : QSpace ι =>
      ((G : QSpace ι → ℂ) q).re * ((R_Q F : QSpace ι → ℂ) q).re := by
    filter_upwards [hG.1, hRF_nn.1] with q h1 h2
    exact mul_nonneg h1 h2
  have hae_zero := (integral_eq_zero_iff_of_nonneg_ae hae_nonneg hint_prod).mp hint_eq0
  have hG0 : G = 0 := by
    apply Lp.ext
    filter_upwards [hae_zero, hRF_pos, hG.2, Lp.coeFn_zero ℂ 2 (qMeasure ι)] with q hprod hposq hgi hz
    rw [hz, Pi.zero_apply]
    have hre0 : ((G : QSpace ι → ℂ) q).re = 0 :=
      (mul_eq_zero.mp hprod).resolve_right hposq.ne'
    exact Complex.ext hre0 hgi
  exact hG_ne hG0

/-- Helper: a positivity-preserving bounded operator on `L²(qMeasure ι)` preserves `reLp` and `imLp`. -/
private lemma isPositivityPreservingQ_comm_reLp_imLp
    {A : Lp ℂ 2 (qMeasure ι) →L[ℂ] Lp ℂ 2 (qMeasure ι)}
    (hA : IsPositivityPreservingQ A) (F : Lp ℂ 2 (qMeasure ι)) :
    A (reLp F) = reLp (A F) ∧ A (imLp F) = imLp (A F) := by
  have hreal_pres : ∀ G : Lp ℂ 2 (qMeasure ι),
      (∀ᵐ q ∂qMeasure ι, ((G : QSpace ι → ℂ) q).im = 0) →
      ∀ᵐ q ∂qMeasure ι, ((A G : QSpace ι → ℂ) q).im = 0 := by
    intro G hG_real
    let Gp : Lp ℂ 2 (qMeasure ι) := ((1 / 2 : ℝ) : ℂ) • (absLp G + G)
    let Gm : Lp ℂ 2 (qMeasure ι) := ((1 / 2 : ℝ) : ℂ) • (absLp G - G)
    have hGp_nn : IsNonnegQ Gp := by
      constructor
      · filter_upwards [Lp.coeFn_smul ((1 / 2 : ℝ) : ℂ) (absLp G + G),
          Lp.coeFn_add (absLp G) G, absLp_coeFn G, hG_real] with q h1 h2 h3 h4
        rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.add_apply, h3, Complex.re_ofReal_mul,
          Complex.add_re, Complex.ofReal_re]
        have habs : -‖(G : QSpace ι → ℂ) q‖ ≤ ((G : QSpace ι → ℂ) q).re := by
          have := Complex.abs_re_le_norm ((G : QSpace ι → ℂ) q)
          linarith [neg_abs_le ((G : QSpace ι → ℂ) q).re]
        linarith
      · filter_upwards [Lp.coeFn_smul ((1 / 2 : ℝ) : ℂ) (absLp G + G),
          Lp.coeFn_add (absLp G) G, absLp_coeFn G, hG_real] with q h1 h2 h3 h4
        rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.add_apply, h3, Complex.im_ofReal_mul,
          Complex.add_im, Complex.ofReal_im, h4, add_zero, mul_zero]
    have hGm_nn : IsNonnegQ Gm := by
      constructor
      · filter_upwards [Lp.coeFn_smul ((1 / 2 : ℝ) : ℂ) (absLp G - G),
          Lp.coeFn_sub (absLp G) G, absLp_coeFn G, hG_real] with q h1 h2 h3 h4
        rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.sub_apply, h3, Complex.re_ofReal_mul,
          Complex.sub_re, Complex.ofReal_re]
        have habs : ((G : QSpace ι → ℂ) q).re ≤ ‖(G : QSpace ι → ℂ) q‖ :=
          Complex.re_le_norm _
        linarith
      · filter_upwards [Lp.coeFn_smul ((1 / 2 : ℝ) : ℂ) (absLp G - G),
          Lp.coeFn_sub (absLp G) G, absLp_coeFn G, hG_real] with q h1 h2 h3 h4
        rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.sub_apply, h3, Complex.im_ofReal_mul,
          Complex.sub_im, Complex.ofReal_im, h4, sub_self, mul_zero]
    have hG_eq : G = Gp - Gm := by
      dsimp only [Gp, Gm]
      rw [← smul_sub]
      have hsub : absLp G + G - (absLp G - G) = (2 : ℂ) • G := by
        rw [two_smul]; abel
      rw [hsub, smul_smul]
      have h1 : ((1 / 2 : ℝ) : ℂ) * (2 : ℂ) = 1 := by push_cast; ring
      rw [h1, one_smul]
    rw [hG_eq, map_sub]
    filter_upwards [Lp.coeFn_sub (A Gp) (A Gm), (hA Gp hGp_nn).2, (hA Gm hGm_nn).2] with q h1 h2 h3
    rw [h1, Pi.sub_apply, Complex.sub_im, h2, h3, sub_self]
  have hre_real : ∀ᵐ q ∂qMeasure ι, ((A (reLp F) : QSpace ι → ℂ) q).im = 0 :=
    hreal_pres (reLp F) (by filter_upwards [reLp_coeFn F] with q hq; rw [hq, Complex.ofReal_im])
  have him_real : ∀ᵐ q ∂qMeasure ι, ((A (imLp F) : QSpace ι → ℂ) q).im = 0 :=
    hreal_pres (imLp F) (by filter_upwards [imLp_coeFn F] with q hq; rw [hq, Complex.ofReal_im])
  have hF_split : F = reLp F + Complex.I • imLp F := (reLp_add_I_smul_imLp F).symm
  have hAF_split : A F = A (reLp F) + Complex.I • A (imLp F) := by
    conv_lhs => rw [hF_split]
    rw [map_add, map_smul]
  constructor
  · apply Lp.ext
    filter_upwards [reLp_coeFn (A F), hAF_split ▸ Lp.coeFn_add (A (reLp F)) (Complex.I • A (imLp F)),
      Lp.coeFn_smul Complex.I (A (imLp F)), hre_real, him_real] with q h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, Pi.smul_apply, smul_eq_mul]
    apply Complex.ext
    · simp [h5]
    · simp [h4]
  · apply Lp.ext
    filter_upwards [imLp_coeFn (A F), hAF_split ▸ Lp.coeFn_add (A (reLp F)) (Complex.I • A (imLp F)),
      Lp.coeFn_smul Complex.I (A (imLp F)), hre_real, him_real] with q h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, Pi.smul_apply, smul_eq_mul]
    apply Complex.ext
    · simp [h4]
    · simp [h5]

/-- **Perron–Frobenius Ground State Simplicity & Strict Positivity**:
Under Faris ergodicity and semigroup positivity preservation for `T` with `E := infSpectrum T`:
1. Every nonzero ground state `ψ₀` of `T` has a unit complex phase `ζ` (`‖ζ‖ = 1`) such that
   `qSpaceEquiv J b hb (ζ • ψ₀)` is strictly positive a.e., and `0 < Re ⟪vacuum ℌ, ζ • ψ₀⟫`
   with `Im ⟪vacuum ℌ, ζ • ψ₀⟫ = 0`.
2. The ground-state eigenspace `ker(T - E)` has dimension `≤ 1` (any two ground states with
   `ψ₁ ≠ 0` satisfy `ψ₂ = c • ψ₁` for some `c : ℂ`). -/
theorem fiber_ground_state_unique
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (T : SelfAdjointOperator (FockSpace ℌ)) (hB : T.toPMap.BddBelow)
    (hvac : vacuum ℌ ∈ T.toPMap.domain)
    (hdom : ∀ i : ι, T.toPMap.domain ≤ createDomain (b i))
    (hpos : ∀ t : ℝ, 0 ≤ t → IsPositivityPreservingQ (conjQ J b hb (expNegSemigroup T hB t))) :
    let E := infSpectrum T.toPMap
    (∀ (ψ₀ : T.toPMap.domain), T.toPMap ψ₀ = (E : ℂ) • (ψ₀ : FockSpace ℌ) →
        (ψ₀ : FockSpace ℌ) ≠ 0 →
        ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
          (∀ᵐ q ∂qMeasure ι,
            0 < ((qSpaceEquiv J b hb (ζ • (ψ₀ : FockSpace ℌ)) : QSpace ι → ℂ) q).re ∧
            ((qSpaceEquiv J b hb (ζ • (ψ₀ : FockSpace ℌ)) : QSpace ι → ℂ) q).im = 0) ∧
          0 < (⟪vacuum ℌ, ζ • (ψ₀ : FockSpace ℌ)⟫_ℂ).re ∧
          (⟪vacuum ℌ, ζ • (ψ₀ : FockSpace ℌ)⟫_ℂ).im = 0) ∧
    (∀ (ψ₁ ψ₂ : T.toPMap.domain),
        T.toPMap ψ₁ = (E : ℂ) • (ψ₁ : FockSpace ℌ) →
        T.toPMap ψ₂ = (E : ℂ) • (ψ₂ : FockSpace ℌ) →
        (ψ₁ : FockSpace ℌ) ≠ 0 →
        ∃ c : ℂ, (ψ₂ : FockSpace ℌ) = c • (ψ₁ : FockSpace ℌ)) := by
  intro E
  have hE : T.toPMap.IsSemiboundedBelow E := isSemiboundedBelow_infSpectrum T.isSelfAdjoint hB
  set a : ℝ := E - 1
  have ha : a < E := by dsimp [a]; linarith
  have hres_bd := mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint hE ha
  have hres : (a : ℂ) ∈ operatorResolventSet T.toPMap := hres_bd.1
  set R := resolvent T.toPMap (a : ℂ)
  set R_Q := conjQ J b hb R
  have hR_pos : IsPositivityPreservingQ R_Q :=
    isPositivityPreservingQ_conjQ_resolvent J b hb T hB hE ha hpos
  have hR_imp : ∀ {F : Lp ℂ 2 (qMeasure ι)}, IsNonnegQ F → F ≠ 0 →
      ∀ᵐ q ∂qMeasure ι, 0 < ((R_Q F : QSpace ι → ℂ) q).re := fun hF hFne =>
    resolvent_positivityImproving J b hb T hB hE ha hvac hdom hpos hF hFne
  have hR_norm : ‖R_Q‖ ≤ 1 := by
    have hnormR : ‖R‖ ≤ 1 := by
      have h1 : E - a = 1 := by dsimp [a]; ring
      simpa [R, h1] using hres_bd.2
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun F => ?_
    rw [one_mul, conjQ_apply, (qSpaceEquiv J b hb).norm_map]
    calc ‖R ((qSpaceEquiv J b hb).symm F)‖
        ≤ ‖R‖ * ‖(qSpaceEquiv J b hb).symm F‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖F‖ := by
          rw [(qSpaceEquiv J b hb).symm.norm_map]
          exact mul_le_mul_of_nonneg_right hnormR (norm_nonneg F)
      _ = ‖F‖ := one_mul _
  -- Ground-state eigenvalue equation in Q-space: `T ψ = E • ψ → R_Q (qSpaceEquiv ψ) = qSpaceEquiv ψ`.
  have hfix_of_eig : ∀ (ψ : T.toPMap.domain), T.toPMap ψ = (E : ℂ) • (ψ : FockSpace ℌ) →
      R_Q (qSpaceEquiv J b hb (ψ : FockSpace ℌ)) = qSpaceEquiv J b hb (ψ : FockSpace ℌ) := by
    intro ψ hψ
    have hsub : T.toPMap ψ - (a : ℂ) • (ψ : FockSpace ℌ) = (ψ : FockSpace ℌ) := by
      rw [hψ, ← sub_smul]
      have h1 : (E : ℂ) - (a : ℂ) = 1 := by dsimp [a]; push_cast; ring
      rw [h1, one_smul]
    have hRψ : R (ψ : FockSpace ℌ) = (ψ : FockSpace ℌ) := by
      conv_lhs => rw [← hsub]
      exact resolvent_subScalar_apply hres ψ
    simp [R_Q, conjQ_apply, hRψ]
  -- Core Perron–Frobenius Step 1: `R_Q F = F → R_Q (absLp F) = absLp F`.
  have hfix_abs : ∀ {F : Lp ℂ 2 (qMeasure ι)}, R_Q F = F → R_Q (absLp F) = absLp F := by
    intro F hF
    have hpt : ∀ᵐ q ∂qMeasure ι, ‖(F : QSpace ι → ℂ) q‖ ≤ ((R_Q (absLp F) : QSpace ι → ℂ) q).re := by
      have h1 := pointwiseDomQ_self hR_pos F
      rwa [hF] at h1
    have hRabs_nn : IsNonnegQ (R_Q (absLp F)) := hR_pos _ (isNonnegQ_absLp F)
    have hinner_ge : ‖absLp F‖ ^ 2 ≤ (⟪absLp F, R_Q (absLp F)⟫_ℂ).re := by
      have hre_in : (⟪absLp F, R_Q (absLp F)⟫_ℂ).re =
          ∫ q : QSpace ι, ‖(F : QSpace ι → ℂ) q‖ * ((R_Q (absLp F) : QSpace ι → ℂ) q).re ∂qMeasure ι := by
        rw [L2.inner_def, ← Complex.reCLM_apply,
          ← Complex.reCLM.integral_comp_comm (L2.integrable_inner (absLp F) (R_Q (absLp F)))]
        refine integral_congr_ae ?_
        filter_upwards [absLp_coeFn F, hRabs_nn.2] with q ha him
        change (⟪(absLp F : QSpace ι → ℂ) q, (R_Q (absLp F) : QSpace ι → ℂ) q⟫_ℂ).re = _
        rw [ha, RCLike.inner_apply, Complex.mul_re, Complex.conj_ofReal, Complex.ofReal_re,
          Complex.ofReal_im, him]
        ring
      have hre_sq : ‖absLp F‖ ^ 2 = ∫ q : QSpace ι, ‖(F : QSpace ι → ℂ) q‖ * ‖(F : QSpace ι → ℂ) q‖ ∂qMeasure ι := by
        have h0 : ‖absLp F‖ ^ 2 = (⟪absLp F, absLp F⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
        rw [h0, L2.inner_def, ← Complex.reCLM_apply,
          ← Complex.reCLM.integral_comp_comm (L2.integrable_inner (absLp F) (absLp F))]
        refine integral_congr_ae ?_
        filter_upwards [absLp_coeFn F] with q ha
        change (⟪(absLp F : QSpace ι → ℂ) q, (absLp F : QSpace ι → ℂ) q⟫_ℂ).re = _
        rw [ha, ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ), Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg _), sq]
      rw [hre_in, hre_sq]
      have hint1 : Integrable (fun q : QSpace ι => ‖(F : QSpace ι → ℂ) q‖ * ‖(F : QSpace ι → ℂ) q‖) (qMeasure ι) := by
        refine (Complex.reCLM.integrable_comp (L2.integrable_inner F F)).congr (Eventually.of_forall fun q => ?_)
        change (⟪(F : QSpace ι → ℂ) q, (F : QSpace ι → ℂ) q⟫_ℂ).re = ‖(F : QSpace ι → ℂ) q‖ * ‖(F : QSpace ι → ℂ) q‖
        rw [← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ), sq]
      have hint2 : Integrable (fun q : QSpace ι =>
          ‖(F : QSpace ι → ℂ) q‖ * ((R_Q (absLp F) : QSpace ι → ℂ) q).re) (qMeasure ι) := by
        refine (Complex.reCLM.integrable_comp (L2.integrable_inner (absLp F) (R_Q (absLp F)))).congr ?_
        filter_upwards [absLp_coeFn F, hRabs_nn.2] with q ha him
        change (⟪(absLp F : QSpace ι → ℂ) q, (R_Q (absLp F) : QSpace ι → ℂ) q⟫_ℂ).re = _
        rw [ha, RCLike.inner_apply, Complex.mul_re, Complex.conj_ofReal, Complex.ofReal_re,
          Complex.ofReal_im, him]
        ring
      refine integral_mono_ae hint1 hint2 ?_
      filter_upwards [hpt] with q hq
      exact mul_le_mul_of_nonneg_left hq (norm_nonneg _)
    have hnorm_le : ‖R_Q (absLp F)‖ ≤ ‖absLp F‖ := by
      calc ‖R_Q (absLp F)‖ ≤ ‖R_Q‖ * ‖absLp F‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖absLp F‖ := mul_le_mul_of_nonneg_right hR_norm (norm_nonneg _)
        _ = ‖absLp F‖ := one_mul _
    have hsq_zero : ‖R_Q (absLp F) - absLp F‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq (𝕜 := ℂ)]
      have hre_sym : (⟪R_Q (absLp F), absLp F⟫_ℂ).re = (⟪absLp F, R_Q (absLp F)⟫_ℂ).re := by
        rw [← inner_conj_symm (absLp F) (R_Q (absLp F)), Complex.conj_re]
      have hsq_le : ‖R_Q (absLp F)‖ ^ 2 ≤ ‖absLp F‖ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (R_Q (absLp F)), norm_nonneg (absLp F)]) hnorm_le
      rw [RCLike.re_to_complex, hre_sym]
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_zero (sq_nonneg _))))
  -- Core Perron–Frobenius Step 2: Every nonzero real fixed point `G` of `R_Q` is strictly positive or strictly negative a.e.!
  have hreal_sign : ∀ {G : Lp ℂ 2 (qMeasure ι)}, R_Q G = G → G ≠ 0 →
      (∀ᵐ q ∂qMeasure ι, ((G : QSpace ι → ℂ) q).im = 0) →
      (∀ᵐ q ∂qMeasure ι, 0 < ((G : QSpace ι → ℂ) q).re) ∨
      (∀ᵐ q ∂qMeasure ι, 0 < (((-G : Lp ℂ 2 (qMeasure ι)) : QSpace ι → ℂ) q).re) := by
    intro G hG hGne hGreal
    let Gp : Lp ℂ 2 (qMeasure ι) := ((1 / 2 : ℝ) : ℂ) • (absLp G + G)
    let Gm : Lp ℂ 2 (qMeasure ι) := ((1 / 2 : ℝ) : ℂ) • (absLp G - G)
    have hGp_nn : IsNonnegQ Gp := by
      constructor
      · filter_upwards [Lp.coeFn_smul ((1 / 2 : ℝ) : ℂ) (absLp G + G),
          Lp.coeFn_add (absLp G) G, absLp_coeFn G] with q h1 h2 h3
        rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.add_apply, h3, Complex.re_ofReal_mul,
          Complex.add_re, Complex.ofReal_re]
        have := Complex.abs_re_le_norm ((G : QSpace ι → ℂ) q)
        linarith [neg_abs_le ((G : QSpace ι → ℂ) q).re]
      · filter_upwards [Lp.coeFn_smul ((1 / 2 : ℝ) : ℂ) (absLp G + G),
          Lp.coeFn_add (absLp G) G, absLp_coeFn G, hGreal] with q h1 h2 h3 h4
        rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.add_apply, h3, Complex.im_ofReal_mul,
          Complex.add_im, Complex.ofReal_im, h4, add_zero, mul_zero]
    have hGm_nn : IsNonnegQ Gm := by
      constructor
      · filter_upwards [Lp.coeFn_smul ((1 / 2 : ℝ) : ℂ) (absLp G - G),
          Lp.coeFn_sub (absLp G) G, absLp_coeFn G] with q h1 h2 h3
        rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.sub_apply, h3, Complex.re_ofReal_mul,
          Complex.sub_re, Complex.ofReal_re]
        linarith [Complex.re_le_norm ((G : QSpace ι → ℂ) q)]
      · filter_upwards [Lp.coeFn_smul ((1 / 2 : ℝ) : ℂ) (absLp G - G),
          Lp.coeFn_sub (absLp G) G, absLp_coeFn G, hGreal] with q h1 h2 h3 h4
        rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.sub_apply, h3, Complex.im_ofReal_mul,
          Complex.sub_im, Complex.ofReal_im, h4, sub_self, mul_zero]
    have hGp_fix : R_Q Gp = Gp := by
      dsimp only [Gp]; rw [map_smul, map_add, hfix_abs hG, hG]
    have hGm_fix : R_Q Gm = Gm := by
      dsimp only [Gm]; rw [map_smul, map_sub, hfix_abs hG, hG]
    by_cases hGm0 : Gm = 0
    · left
      have hGeq : G = absLp G := by
        have h1 : absLp G - G = 0 := by
          have h2 : ((1 / 2 : ℝ) : ℂ) • (absLp G - G) = 0 := hGm0
          exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
        exact (sub_eq_zero.mp h1).symm
      have habs_ne : absLp G ≠ 0 := by rwa [← hGeq]
      have hpos_abs := hR_imp (isNonnegQ_absLp G) habs_ne
      rwa [hfix_abs hG, ← hGeq] at hpos_abs
    · by_cases hGp0 : Gp = 0
      · right
        have hGeq : -G = absLp G := by
          have h1 : absLp G + G = 0 := by
            have h2 : ((1 / 2 : ℝ) : ℂ) • (absLp G + G) = 0 := hGp0
            exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
          exact (eq_neg_of_add_eq_zero_left h1).symm
        have habs_ne : absLp G ≠ 0 := by
          intro h0; exact hGne (neg_eq_zero.mp (hGeq.trans h0))
        have hpos_abs := hR_imp (isNonnegQ_absLp G) habs_ne
        rwa [hfix_abs hG, ← hGeq] at hpos_abs
      · exfalso
        have hpos_p : ∀ᵐ q ∂qMeasure ι, 0 < ((Gp : QSpace ι → ℂ) q).re := by
          simpa [hGp_fix] using hR_imp hGp_nn hGp0
        have hpos_m : ∀ᵐ q ∂qMeasure ι, 0 < ((Gm : QSpace ι → ℂ) q).re := by
          simpa [hGm_fix] using hR_imp hGm_nn hGm0
        have hboth : ∀ᵐ q ∂qMeasure ι, False := by
          filter_upwards [hpos_p, hpos_m, Lp.coeFn_smul ((1 / 2 : ℝ) : ℂ) (absLp G + G),
            Lp.coeFn_add (absLp G) G, Lp.coeFn_smul ((1 / 2 : ℝ) : ℂ) (absLp G - G),
            Lp.coeFn_sub (absLp G) G, absLp_coeFn G, hGreal] with q hp hm h1 h2 h3 h4 ha him
          rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.add_apply, ha, Complex.re_ofReal_mul,
            Complex.add_re, Complex.ofReal_re] at hp
          rw [h3, Pi.smul_apply, smul_eq_mul, h4, Pi.sub_apply, ha, Complex.re_ofReal_mul,
            Complex.sub_re, Complex.ofReal_re] at hm
          have hnorm_eq : ‖(G : QSpace ι → ℂ) q‖ = |((G : QSpace ι → ℂ) q).re| := by
            have hreal_c : (G : QSpace ι → ℂ) q = (((G : QSpace ι → ℂ) q).re : ℂ) :=
              Complex.ext rfl (by simp [him])
            conv_lhs => rw [hreal_c]
            rw [Complex.norm_real, Real.norm_eq_abs]
          rw [hnorm_eq] at hp hm
          rcases le_total 0 ((G : QSpace ι → ℂ) q).re with hge | hle
          · rw [abs_of_nonneg hge] at hm; linarith
          · rw [abs_of_nonpos hle] at hp; linarith
        exact hboth.exists.choose_spec
  -- Core Perron–Frobenius Step 3: Real fixed-point subspace has dimension `≤ 1`!
  have hreal_uniq : ∀ {G₁ G₂ : Lp ℂ 2 (qMeasure ι)},
      R_Q G₁ = G₁ → G₁ ≠ 0 → (∀ᵐ q ∂qMeasure ι, ((G₁ : QSpace ι → ℂ) q).im = 0) →
      R_Q G₂ = G₂ → (∀ᵐ q ∂qMeasure ι, ((G₂ : QSpace ι → ℂ) q).im = 0) →
      ∃ r : ℝ, G₂ = (r : ℂ) • G₁ := by
    intro G₁ G₂ hG₁ hG₁ne hG₁r hG₂ hG₂r
    set r : ℝ := (⟪G₁, G₂⟫_ℂ).re / ‖G₁‖ ^ 2
    refine ⟨r, ?_⟩
    set H := G₂ - (r : ℂ) • G₁
    have hH_fix : R_Q H = H := by dsimp only [H]; rw [map_sub, map_smul, hG₂, hG₁]
    have hH_real : ∀ᵐ q ∂qMeasure ι, ((H : QSpace ι → ℂ) q).im = 0 := by
      filter_upwards [Lp.coeFn_sub G₂ ((r : ℂ) • G₁), Lp.coeFn_smul (r : ℂ) G₁,
        hG₁r, hG₂r] with q h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, Complex.sub_im,
        Complex.im_ofReal_mul, h3, h4, mul_zero, sub_self]
    have hH_orth : (⟪G₁, H⟫_ℂ).re = 0 := by
      dsimp only [H]
      have hself : (⟪G₁, G₁⟫_ℂ).re = ‖G₁‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) G₁
      rw [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul, hself]
      have hne : ‖G₁‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hG₁ne)
      dsimp only [r]
      rw [div_mul_cancel₀ _ hne, sub_self]
    by_contra hne_eq
    have hHne : H ≠ 0 := sub_ne_zero.mpr hne_eq
    -- Helper: two strictly positive a.e. real functions have strictly positive real inner product!
    have hpos_inner : ∀ {U V : Lp ℂ 2 (qMeasure ι)},
        (∀ᵐ q ∂qMeasure ι, 0 < ((U : QSpace ι → ℂ) q).re) →
        (∀ᵐ q ∂qMeasure ι, ((U : QSpace ι → ℂ) q).im = 0) →
        (∀ᵐ q ∂qMeasure ι, 0 < ((V : QSpace ι → ℂ) q).re) →
        (∀ᵐ q ∂qMeasure ι, ((V : QSpace ι → ℂ) q).im = 0) →
        0 < (⟪U, V⟫_ℂ).re := by
      intro U V hUr hUi hVr hVi
      have hint : Integrable (fun q : QSpace ι =>
          ((U : QSpace ι → ℂ) q).re * ((V : QSpace ι → ℂ) q).re) (qMeasure ι) := by
        refine (Complex.reCLM.integrable_comp (L2.integrable_inner U V)).congr ?_
        filter_upwards [hUi, hVi] with q h1 h2
        change (⟪(U : QSpace ι → ℂ) q, (V : QSpace ι → ℂ) q⟫_ℂ).re = _
        rw [RCLike.inner_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im, h1, h2]; ring
      have hre : (⟪U, V⟫_ℂ).re =
          ∫ q : QSpace ι, ((U : QSpace ι → ℂ) q).re * ((V : QSpace ι → ℂ) q).re ∂qMeasure ι := by
        rw [L2.inner_def, ← Complex.reCLM_apply,
          ← Complex.reCLM.integral_comp_comm (L2.integrable_inner U V)]
        refine integral_congr_ae ?_
        filter_upwards [hUi, hVi] with q h1 h2
        change (⟪(U : QSpace ι → ℂ) q, (V : QSpace ι → ℂ) q⟫_ℂ).re = _
        rw [RCLike.inner_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im, h1, h2]; ring
      rw [hre]
      have hnn : 0 ≤ᵐ[qMeasure ι] fun q => ((U : QSpace ι → ℂ) q).re * ((V : QSpace ι → ℂ) q).re := by
        filter_upwards [hUr, hVr] with q h1 h2; exact mul_nonneg h1.le h2.le
      refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) ?_
      intro h0
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp h0.symm
      have hcontra : ∀ᵐ q ∂qMeasure ι, False := by
        filter_upwards [hae0, hUr, hVr] with q hq h1 h2
        exact (mul_pos h1 h2).ne' hq
      exact hcontra.exists.choose_spec
    have hneg_im : ∀ {U : Lp ℂ 2 (qMeasure ι)},
        (∀ᵐ q ∂qMeasure ι, ((U : QSpace ι → ℂ) q).im = 0) →
        ∀ᵐ q ∂qMeasure ι, (((-U : Lp ℂ 2 (qMeasure ι)) : QSpace ι → ℂ) q).im = 0 := by
      intro U hUi
      filter_upwards [Lp.coeFn_neg U, hUi] with q h1 h2
      rw [h1, Pi.neg_apply, Complex.neg_im, h2, neg_zero]
    rcases hreal_sign hG₁ hG₁ne hG₁r with h1p | h1n <;>
    rcases hreal_sign hH_fix hHne hH_real with h2p | h2n
    · linarith [hpos_inner h1p hG₁r h2p hH_real]
    · have hp := hpos_inner h1p hG₁r h2n (hneg_im hH_real)
      rw [inner_neg_right, Complex.neg_re] at hp; linarith
    · have hp := hpos_inner h1n (hneg_im hG₁r) h2p hH_real
      rw [inner_neg_left, Complex.neg_re] at hp; linarith
    · have hp := hpos_inner h1n (hneg_im hG₁r) h2n (hneg_im hH_real)
      rw [inner_neg_left, inner_neg_right, neg_neg] at hp; linarith
  -- Core Perron–Frobenius Step 4: Every nonzero complex fixed point `F` of `R_Q` is a complex multiple of a strictly positive real fixed point `G`!
  have hcomplex_decomp : ∀ {F : Lp ℂ 2 (qMeasure ι)}, R_Q F = F → F ≠ 0 →
      ∃ (G : Lp ℂ 2 (qMeasure ι)) (w : ℂ), R_Q G = G ∧ w ≠ 0 ∧ F = w • G ∧
        (∀ᵐ q ∂qMeasure ι, 0 < ((G : QSpace ι → ℂ) q).re ∧ ((G : QSpace ι → ℂ) q).im = 0) := by
    intro F hF hFne
    have ⟨hre_fix, him_fix⟩ := isPositivityPreservingQ_comm_reLp_imLp hR_pos F
    rw [hF] at hre_fix him_fix
    have hre_im0 : ∀ᵐ q ∂qMeasure ι, ((reLp F : QSpace ι → ℂ) q).im = 0 := by
      filter_upwards [reLp_coeFn F] with q hq; rw [hq, Complex.ofReal_im]
    have him_im0 : ∀ᵐ q ∂qMeasure ι, ((imLp F : QSpace ι → ℂ) q).im = 0 := by
      filter_upwards [imLp_coeFn F] with q hq; rw [hq, Complex.ofReal_im]
    -- Pick a nonzero real fixed point `G₀ ∈ {reLp F, imLp F}` and orient it to be strictly positive a.e.!
    have hex_pos : ∃ G : Lp ℂ 2 (qMeasure ι), R_Q G = G ∧ G ≠ 0 ∧
        (∀ᵐ q ∂qMeasure ι, 0 < ((G : QSpace ι → ℂ) q).re ∧ ((G : QSpace ι → ℂ) q).im = 0) := by
      have hor : reLp F ≠ 0 ∨ imLp F ≠ 0 := by
        by_contra hboth
        push Not at hboth
        exact hFne (by rw [← reLp_add_I_smul_imLp F, hboth.1, hboth.2, smul_zero, add_zero])
      rcases hor with hne | hne
      · rcases hreal_sign hre_fix hne hre_im0 with hp | hn
        · exact ⟨reLp F, hre_fix, hne, hp.and hre_im0⟩
        · refine ⟨-reLp F, by rw [map_neg, hre_fix], neg_ne_zero.mpr hne, hn.and ?_⟩
          filter_upwards [Lp.coeFn_neg (reLp F), hre_im0] with q h1 h2
          rw [h1, Pi.neg_apply, Complex.neg_im, h2, neg_zero]
      · rcases hreal_sign him_fix hne him_im0 with hp | hn
        · exact ⟨imLp F, him_fix, hne, hp.and him_im0⟩
        · refine ⟨-imLp F, by rw [map_neg, him_fix], neg_ne_zero.mpr hne, hn.and ?_⟩
          filter_upwards [Lp.coeFn_neg (imLp F), him_im0] with q h1 h2
          rw [h1, Pi.neg_apply, Complex.neg_im, h2, neg_zero]
    obtain ⟨G, hG_fix, hGne, hG_pos⟩ := hex_pos
    have hG_im0 : ∀ᵐ q ∂qMeasure ι, ((G : QSpace ι → ℂ) q).im = 0 := hG_pos.mono fun _ h => h.2
    obtain ⟨r₁, hr₁⟩ := hreal_uniq hG_fix hGne hG_im0 hre_fix hre_im0
    obtain ⟨r₂, hr₂⟩ := hreal_uniq hG_fix hGne hG_im0 him_fix him_im0
    let w : ℂ := (r₁ : ℂ) + Complex.I * (r₂ : ℂ)
    have hFw : F = w • G := by
      rw [← reLp_add_I_smul_imLp F, hr₁, hr₂, smul_smul, ← add_smul]
    have hw_ne : w ≠ 0 := by
      intro h0; exact hFne (by rw [hFw, h0, zero_smul])
    exact ⟨G, w, hG_fix, hw_ne, hFw, hG_pos⟩
  -- Assemble Part 1 and Part 2!
  constructor
  · intro ψ₀ hψ₀ hψ₀_ne
    set F := qSpaceEquiv J b hb (ψ₀ : FockSpace ℌ)
    have hF_fix : R_Q F = F := hfix_of_eig ψ₀ hψ₀
    have hF_ne : F ≠ 0 := fun h0 => hψ₀_ne ((qSpaceEquiv J b hb).injective (by simpa [F] using h0))
    obtain ⟨G, w, _, hw_ne, hFw, hG_pos⟩ := hcomplex_decomp hF_fix hF_ne
    set ζ : ℂ := ((‖w‖ : ℝ) : ℂ) / w
    have hζ_norm : ‖ζ‖ = 1 := by
      dsimp only [ζ]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
        div_self (norm_ne_zero_iff.mpr hw_ne)]
    have hζF : qSpaceEquiv J b hb (ζ • (ψ₀ : FockSpace ℌ)) = ((‖w‖ : ℝ) : ℂ) • G := by
      rw [map_smul]
      change ζ • F = _
      rw [hFw, smul_smul]
      congr 1
      dsimp only [ζ]
      exact div_mul_cancel₀ _ hw_ne
    have hζ_pos : ∀ᵐ q ∂qMeasure ι,
        0 < ((qSpaceEquiv J b hb (ζ • (ψ₀ : FockSpace ℌ)) : QSpace ι → ℂ) q).re ∧
        ((qSpaceEquiv J b hb (ζ • (ψ₀ : FockSpace ℌ)) : QSpace ι → ℂ) q).im = 0 := by
      rw [hζF]
      filter_upwards [Lp.coeFn_smul ((‖w‖ : ℝ) : ℂ) G, hG_pos] with q h1 ⟨hgr, hgi⟩
      rw [h1, Pi.smul_apply, smul_eq_mul, Complex.re_ofReal_mul, Complex.im_ofReal_mul, hgi, mul_zero]
      exact ⟨mul_pos (norm_pos_iff.mpr hw_ne) hgr, rfl⟩
    have hvac_in : 0 < (⟪vacuum ℌ, ζ • (ψ₀ : FockSpace ℌ)⟫_ℂ).re ∧
        (⟪vacuum ℌ, ζ • (ψ₀ : FockSpace ℌ)⟫_ℂ).im = 0 := by
      rw [← (qSpaceEquiv J b hb).inner_map_map, L2.inner_def]
      have hcongr : (fun q : QSpace ι =>
          ⟪(qSpaceEquiv J b hb (vacuum ℌ) : QSpace ι → ℂ) q,
            (qSpaceEquiv J b hb (ζ • (ψ₀ : FockSpace ℌ)) : QSpace ι → ℂ) q⟫_ℂ) =ᵐ[qMeasure ι]
          fun q => (((qSpaceEquiv J b hb (ζ • (ψ₀ : FockSpace ℌ)) : QSpace ι → ℂ) q).re : ℂ) := by
        filter_upwards [qSpaceEquiv_vacuum_coeFn J b hb, hζ_pos] with q hv ⟨_, him⟩
        rw [hv, RCLike.inner_apply, map_one, mul_one]
        exact Complex.ext rfl (by rw [Complex.ofReal_im]; exact him)
      rw [integral_congr_ae hcongr, integral_complex_ofReal, Complex.ofReal_re, Complex.ofReal_im]
      refine ⟨?_, rfl⟩
      have hint : Integrable (fun q : QSpace ι =>
          ((qSpaceEquiv J b hb (ζ • (ψ₀ : FockSpace ℌ)) : QSpace ι → ℂ) q).re) (qMeasure ι) :=
        Complex.reCLM.integrable_comp
          ((Lp.memLp (qSpaceEquiv J b hb (ζ • (ψ₀ : FockSpace ℌ)))).integrable one_le_two)
      have hnn : 0 ≤ᵐ[qMeasure ι] fun q =>
          ((qSpaceEquiv J b hb (ζ • (ψ₀ : FockSpace ℌ)) : QSpace ι → ℂ) q).re :=
        hζ_pos.mono fun _ h => h.1.le
      refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) ?_
      intro h0
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp h0.symm
      have hcontra : ∀ᵐ q ∂qMeasure ι, False := by
        filter_upwards [hae0, hζ_pos] with q hq ⟨hpos, _⟩
        exact hpos.ne' hq
      exact hcontra.exists.choose_spec
    exact ⟨ζ, hζ_norm, hζ_pos, hvac_in.1, hvac_in.2⟩
  · intro ψ₁ ψ₂ hψ₁ hψ₂ hψ₁_ne
    set F₁ := qSpaceEquiv J b hb (ψ₁ : FockSpace ℌ)
    set F₂ := qSpaceEquiv J b hb (ψ₂ : FockSpace ℌ)
    have hF₁_fix : R_Q F₁ = F₁ := hfix_of_eig ψ₁ hψ₁
    have hF₂_fix : R_Q F₂ = F₂ := hfix_of_eig ψ₂ hψ₂
    have hF₁_ne : F₁ ≠ 0 := fun h0 => hψ₁_ne ((qSpaceEquiv J b hb).injective (by simpa [F₁] using h0))
    obtain ⟨G, w₁, hG_fix, hw₁_ne, hF₁w, hG_pos⟩ := hcomplex_decomp hF₁_fix hF₁_ne
    have hG_ne : G ≠ 0 := fun h0 => hF₁_ne (by rw [hF₁w, h0, smul_zero])
    have hG_im0 : ∀ᵐ q ∂qMeasure ι, ((G : QSpace ι → ℂ) q).im = 0 := hG_pos.mono fun _ h => h.2
    have ⟨hre2_fix, him2_fix⟩ := isPositivityPreservingQ_comm_reLp_imLp hR_pos F₂
    rw [hF₂_fix] at hre2_fix him2_fix
    have hre2_im0 : ∀ᵐ q ∂qMeasure ι, ((reLp F₂ : QSpace ι → ℂ) q).im = 0 := by
      filter_upwards [reLp_coeFn F₂] with q hq; rw [hq, Complex.ofReal_im]
    have him2_im0 : ∀ᵐ q ∂qMeasure ι, ((imLp F₂ : QSpace ι → ℂ) q).im = 0 := by
      filter_upwards [imLp_coeFn F₂] with q hq; rw [hq, Complex.ofReal_im]
    obtain ⟨r₁, hr₁⟩ := hreal_uniq hG_fix hG_ne hG_im0 hre2_fix hre2_im0
    obtain ⟨r₂, hr₂⟩ := hreal_uniq hG_fix hG_ne hG_im0 him2_fix him2_im0
    let w₂ : ℂ := (r₁ : ℂ) + Complex.I * (r₂ : ℂ)
    have hF₂w : F₂ = w₂ • G := by
      rw [← reLp_add_I_smul_imLp F₂, hr₁, hr₂, smul_smul, ← add_smul]
    refine ⟨w₂ / w₁, (qSpaceEquiv J b hb).injective ?_⟩
    rw [map_smul]
    change F₂ = (w₂ / w₁) • F₁
    rw [hF₂w, hF₁w, smul_smul, div_mul_cancel₀ _ hw₁_ne]

/-- Generic Hilbert-space lemma: if `ker(T - E)` is spanned by a unit vector `ψ₀` and
`0 < (⟪g, ψ₀⟫_ℂ).re`, `(⟪g, ψ₀⟫_ℂ).im = 0`, then `heatApproxState T hB g t → ψ₀` in norm. -/
private lemma tendsto_heatApproxState_of_unique_groundState
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (T : SelfAdjointOperator H) (hB : T.toPMap.BddBelow)
    (g : H) (ψ₀ : T.toPMap.domain) (hψ₀_norm : ‖(ψ₀ : H)‖ = 1)
    (hψ₀_eig : T.toPMap ψ₀ = (infSpectrum T.toPMap : ℂ) • (ψ₀ : H))
    (huniq : ∀ (v : T.toPMap.domain), T.toPMap v = (infSpectrum T.toPMap : ℂ) • (v : H) →
      ∃ c : ℂ, (v : H) = c • (ψ₀ : H))
    (hg_re : 0 < (⟪g, (ψ₀ : H)⟫_ℂ).re) (hg_im : (⟪g, (ψ₀ : H)⟫_ℂ).im = 0) :
    Tendsto (fun t : ℝ => heatApproxState T hB g t) atTop (𝓝 (ψ₀ : H)) := by
  set E := infSpectrum T.toPMap
  have hE : T.toPMap.IsSemiboundedBelow E := isSemiboundedBelow_infSpectrum T.isSelfAdjoint hB
  set a : ℝ := E - 1
  have ha : a < E := by dsimp [a]; linarith
  have hres : (a : ℂ) ∈ operatorResolventSet T.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint hE ha).1
  let K : Submodule ℂ H :=
    LinearMap.ker ((1 : H →L[ℂ] H) - resolvent T.toPMap (a : ℂ)).toLinearMap
  have hK_cl : IsClosed (K : Set H) :=
    isClosed_eq ((1 : H →L[ℂ] H) - resolvent T.toPMap (a : ℂ)).continuous continuous_const
  have : CompleteSpace K := hK_cl.completeSpace_coe
  have : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  have hψ₀_K : (ψ₀ : H) ∈ K := by
    change (1 : H →L[ℂ] H) (ψ₀ : H) - resolvent T.toPMap (a : ℂ) (ψ₀ : H) = 0
    have hsub : T.toPMap ψ₀ - (a : ℂ) • (ψ₀ : H) = (ψ₀ : H) := by
      rw [hψ₀_eig, ← sub_smul]
      have h1 : (E : ℂ) - (a : ℂ) = 1 := by dsimp [a]; push_cast; ring
      rw [h1, one_smul]
    have hRψ : resolvent T.toPMap (a : ℂ) (ψ₀ : H) = (ψ₀ : H) := by
      conv_lhs => rw [← hsub]
      exact resolvent_subScalar_apply hres ψ₀
    simp [hRψ]
  have hK_span : ∀ v ∈ K, ∃ c : ℂ, v = c • (ψ₀ : H) := by
    intro v hv
    have hRv : resolvent T.toPMap (a : ℂ) v = v := (sub_eq_zero.mp hv).symm
    have hv_dom : v ∈ T.toPMap.domain := by rw [← hRv]; exact resolvent_mem_domain hres v
    have hTv : T.toPMap ⟨v, hv_dom⟩ = (E : ℂ) • v := by
      have hsub := subScalar_resolvent_apply hres v
      have hmk : (⟨resolvent T.toPMap (a : ℂ) v, resolvent_mem_domain hres v⟩ : T.toPMap.domain) =
          ⟨v, hv_dom⟩ := Subtype.ext hRv
      rw [hmk, hRv] at hsub
      have h1 := eq_add_of_sub_eq hsub
      rw [h1]
      have h2 : (E : ℂ) = 1 + (a : ℂ) := by dsimp [a]; push_cast; ring
      rw [h2, add_smul, one_smul]
    exact huniq ⟨v, hv_dom⟩ hTv
  set c_g : ℝ := (⟪g, (ψ₀ : H)⟫_ℂ).re
  have hproj_eq : K.starProjection g = (c_g : ℂ) • (ψ₀ : H) := by
    obtain ⟨c, hc⟩ := hK_span (K.starProjection g) (Submodule.coe_mem _)
    have hc_eq : c = ⟪(ψ₀ : H), g⟫_ℂ := by
      have horth : ⟪(ψ₀ : H), g - K.starProjection g⟫_ℂ = 0 :=
        Submodule.inner_right_of_mem_orthogonal hψ₀_K
          (Submodule.sub_starProjection_mem_orthogonal g)
      rw [inner_sub_right, sub_eq_zero, hc, inner_smul_right,
        inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hψ₀_norm] at horth
      simpa using horth.symm
    have hcc : ⟪(ψ₀ : H), g⟫_ℂ = (c_g : ℂ) := by
      rw [← inner_conj_symm (ψ₀ : H) g]
      apply Complex.ext
      · rw [Complex.conj_re, Complex.ofReal_re]
      · rw [Complex.conj_im, Complex.ofReal_im, hg_im, neg_zero]
    rw [hc, hc_eq, hcc]
  have hlim_P : Tendsto (fun t : ℝ => Real.exp (t * E) • expNegSemigroup T hB t g)
      atTop (𝓝 ((c_g : ℂ) • (ψ₀ : H))) := by
    have h1 := expNegSemigroup_tendsto_kerProjection T hE g
    convert h1 using 2
    exact hproj_eq.symm
  have hnorm_lim : Tendsto (fun t : ℝ => ‖Real.exp (t * E) • expNegSemigroup T hB t g‖)
      atTop (𝓝 c_g) := by
    have h1 := hlim_P.norm
    have hnorm_rhs : ‖(c_g : ℂ) • (ψ₀ : H)‖ = c_g := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hg_re.le, hψ₀_norm, mul_one]
    rwa [hnorm_rhs] at h1
  have hinv_lim : Tendsto (fun t : ℝ =>
      ((‖Real.exp (t * E) • expNegSemigroup T hB t g‖⁻¹ : ℝ) : ℂ))
      atTop (𝓝 ((c_g⁻¹ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (hnorm_lim.inv₀ hg_re.ne')
  have hprod_lim : Tendsto (fun t : ℝ =>
      ((‖Real.exp (t * E) • expNegSemigroup T hB t g‖⁻¹ : ℝ) : ℂ) •
        (Real.exp (t * E) • expNegSemigroup T hB t g))
      atTop (𝓝 (ψ₀ : H)) := by
    have h1 := hinv_lim.smul hlim_P
    rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hg_re.ne', Complex.ofReal_one,
      one_smul] at h1
    exact h1
  refine hprod_lim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
  dsimp only [heatApproxState]
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_inv, Complex.ofReal_mul,
    ← Complex.coe_smul (Real.exp (t * E)), smul_smul]
  congr 1
  rw [mul_comm (((Real.exp (t * E))⁻¹ : ℝ) : ℂ), mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (Real.exp_pos _).ne', Complex.ofReal_one, mul_one]

/-- **Heat-Semigroup Convergence to the Unique Positive Ground State**:
if `T` satisfies the Perron–Frobenius uniqueness hypotheses and possesses a normalized ground state
`ψ₀` with `0 < (⟪vacuum ℌ, ψ₀⟫_ℂ).re` and `(⟪vacuum ℌ, ψ₀⟫_ℂ).im = 0`, then the normalized heat
states `heatApproxState T hB (vacuum ℌ) t` converge in norm to `ψ₀` as `t → ∞`. -/
theorem tendsto_heatApproxState_groundState
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (T : SelfAdjointOperator (FockSpace ℌ)) (hB : T.toPMap.BddBelow)
    (hvac : vacuum ℌ ∈ T.toPMap.domain)
    (hdom : ∀ i : ι, T.toPMap.domain ≤ createDomain (b i))
    (hpos : ∀ t : ℝ, 0 ≤ t → IsPositivityPreservingQ (conjQ J b hb (expNegSemigroup T hB t)))
    (ψ₀ : T.toPMap.domain) (hψ₀_norm : ‖(ψ₀ : FockSpace ℌ)‖ = 1)
    (hψ₀_eig : T.toPMap ψ₀ = (infSpectrum T.toPMap : ℂ) • (ψ₀ : FockSpace ℌ))
    (hψ₀_vac_re : 0 < (⟪vacuum ℌ, (ψ₀ : FockSpace ℌ)⟫_ℂ).re)
    (hψ₀_vac_im : (⟪vacuum ℌ, (ψ₀ : FockSpace ℌ)⟫_ℂ).im = 0) :
    Tendsto (fun t : ℝ => heatApproxState T hB (vacuum ℌ) t) atTop (𝓝 (ψ₀ : FockSpace ℌ)) := by
  have hψ₀_ne : (ψ₀ : FockSpace ℌ) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hψ₀_norm; norm_num at hψ₀_norm
  have huniq := (fiber_ground_state_unique J b hb T hB hvac hdom hpos).2
  exact tendsto_heatApproxState_of_unique_groundState T hB (vacuum ℌ) ψ₀ hψ₀_norm hψ₀_eig
    (fun v hv => huniq ψ₀ v hψ₀_eig hv hψ₀_ne) hψ₀_vac_re hψ₀_vac_im

end FarisPerronFrobenius

end ErgodicityPerronFrobenius

end PauliFierzUV.Foundations.Gaussian
