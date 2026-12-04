import PauliFierzUV.Foundations.Analysis.Basic
import PauliFierzUV.Foundations.Analysis.Cutoffs
import PauliFierzUV.Foundations.Analysis.IMS.Localization
import PauliFierzUV.Foundations.Analysis.Sobolev.WeakGrad
import PauliFierzUV.Foundations.Analysis.Sobolev.ChainRule
import PauliFierzUV.Foundations.Analysis.Sobolev.Density
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Sharp Hardy, Weighted Hardy, and Rellich Inequalities & Punctured `H²` Density on `ℝ^d`

We establish the classical singular-potential inequalities on `Vec d := EuclideanSpace ℝ (Fin d)`
via singularity-free lifted weights `w_a(x) = ‖x‖² + a²` (`a > 0`), integration by parts, and
Fatou's lemma as `a ↓ 0`:

1. **General Weighted Lifted-Norm Hardy Inequality** (`weighted_lifted_hardy_contDiff`):
   for all `d : ℕ`, `γ ≥ 0` with `2γ + 2 ≤ d`, `a > 0`, and `u ∈ C¹_c(ℝ^d; ℂ)`:
   `((d - 2γ - 2) / 2)² ∫ ‖u x‖² / (‖x‖² + a²)^{γ + 1} ≤ ∫ ‖∇u x‖² / (‖x‖² + a²)^γ`.
2. **Sharp Hardy Inequality on `H¹(ℝ^d)`** (`lifted_hardy_H1`, `hardy_inequality_H1`) for `d ≥ 3`:
   `((d - 2) / 2)² ∫ ‖u x‖² / ‖x‖² ≤ ∫ ‖g x‖²` for every `HasWeakGradOn Set.univ u g`.
3. **Sharp Weighted Hardy & Sharp Rellich Inequalities** (`lifted_weighted_hardy_contDiff`,
   `lifted_rellich_contDiff`, `rellich_inequality_contDiff`) for `d ≥ 5`, `u ∈ C²_c(ℝ^d; ℂ)`:
   `(d (d - 4) / 4)² ∫ ‖u x‖² / ‖x‖⁴ ≤ ∫ ‖Δu x‖²`.
4. **Punctured Smooth Density in `H²(ℝ^d)` for `d ≥ 5`** (`exists_punctured_approx_H2`):
   every `u ∈ C_c^∞(ℝ^d; ℂ)` is approximated in `L²`, `∇L²`, and `ΔL²` by `φ ∈ C_c^∞(ℝ^d; ℂ)`
   vanishing identically in a neighborhood of `0` (`0 ∉ tsupport φ`), via rescaling
   `x ↦ radialShell1 1 2 (r⁻¹ • x)`.
-/

noncomputable section

open MeasureTheory Set Finset Filter Topology
open scoped ContDiff InnerProductSpace ENNReal Pointwise

namespace PauliFierzUV.Foundations.Analysis

open PauliFierzUV.Foundations.Analysis.IMS

/-! ### 1. Classical Laplacian and Lifted Weight Calculus -/

/-- Classical Euclidean Laplacian `Δu(x) = ∑ i, ∂_i ∂_i u(x)` for `u : Vec d → ℂ`. -/
def laplacianC {d : ℕ} (u : Vec d → ℂ) (x : Vec d) : ℂ :=
  ∑ i : Fin d, fderiv ℝ (fun y => fderiv ℝ u y (stdBasis i)) x (stdBasis i)

/-- Real classical Laplacian `Δf(x) = ∑ i, ∂_i ∂_i f(x)` for `f : Vec d → ℝ`. -/
def laplacianR {d : ℕ} (f : Vec d → ℝ) (x : Vec d) : ℝ :=
  ∑ i : Fin d, fderiv ℝ (fun y => fderiv ℝ f y (stdBasis i)) x (stdBasis i)

private lemma hasFDerivAt_norm_sq_vec' {d : ℕ} (x : Vec d) :
    HasFDerivAt (fun y : Vec d => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
  have h : HasFDerivAt (fun y : Vec d => ⟪y, y⟫_ℝ) _ x :=
    (hasFDerivAt_id (𝕜 := ℝ) (E := Vec d) x).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) (E := Vec d) x)
  have heq : (fun y : Vec d => ⟪y, y⟫_ℝ) = fun y : Vec d => ‖y‖ ^ 2 := by
    ext y; exact real_inner_self_eq_norm_sq y
  rw [heq] at h
  convert h using 1
  ext v
  simp [innerSL_apply_apply, real_inner_comm]
  ring

private lemma hasFDerivAt_wSq_rpow {d : ℕ} {a : ℝ} (ha : 0 < a) (p : ℝ) (x : Vec d) :
    HasFDerivAt (fun y : Vec d => (‖y‖ ^ 2 + a ^ 2) ^ p)
      ((2 * p * (‖x‖ ^ 2 + a ^ 2) ^ (p - 1)) • innerSL ℝ x) x := by
  have hpos : 0 < ‖x‖ ^ 2 + a ^ 2 := by positivity
  have h1 := (hasFDerivAt_norm_sq_vec' x).add_const (a ^ 2)
  have h2 := (Real.hasDerivAt_rpow_const (Or.inl hpos.ne') (p := p)).comp_hasFDerivAt x h1
  change HasFDerivAt (fun y : Vec d => (‖y‖ ^ 2 + a ^ 2) ^ p) _ x at h2
  convert h2 using 1
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

private lemma inner_stdBasis_vec {d : ℕ} (x : Vec d) (i : Fin d) :
    ⟪x, stdBasis i⟫_ℝ = x i := by
  simp [stdBasis, EuclideanSpace.inner_single_right]

private lemma fderiv_coord_mul_wSq_rpow {d : ℕ} {a : ℝ} (ha : 0 < a) (p : ℝ) (x : Vec d) (i : Fin d) :
    fderiv ℝ (fun y : Vec d => y i * (‖y‖ ^ 2 + a ^ 2) ^ p) x (stdBasis i) =
      (‖x‖ ^ 2 + a ^ 2) ^ p + 2 * p * (x i) ^ 2 * (‖x‖ ^ 2 + a ^ 2) ^ (p - 1) := by
  have hcoord : HasFDerivAt (fun y : Vec d => y i) (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hpow := hasFDerivAt_wSq_rpow ha p x
  have hmul := hcoord.mul hpow
  change HasFDerivAt (fun y : Vec d => y i * (‖y‖ ^ 2 + a ^ 2) ^ p) _ x at hmul
  rw [hmul.fderiv]
  simp only [add_apply, smul_apply, innerSL_apply_apply, inner_stdBasis_vec, smul_eq_mul]
  have hproj : (EuclideanSpace.proj (𝕜 := ℝ) i) (stdBasis i) = 1 := by
    change (stdBasis i) i = 1
    simp [stdBasis]
  rw [hproj]
  ring

private lemma hasFDerivAt_norm_sq_comp {d : ℕ} {u : Vec d → ℂ} {x : Vec d}
    (hu : DifferentiableAt ℝ u x) :
    HasFDerivAt (fun y : Vec d => ‖u y‖ ^ 2)
      ((2 : ℝ) • ((innerSL ℝ (u x)).comp (fderiv ℝ u x))) x := by
  have h1 : HasFDerivAt (fun w : ℂ => ‖w‖ ^ 2) ((2 : ℝ) • innerSL ℝ (u x)) (u x) := by
    have h : HasFDerivAt (fun w : ℂ => ⟪w, w⟫_ℝ) _ (u x) :=
      (hasFDerivAt_id (𝕜 := ℝ) (E := ℂ) (u x)).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) (E := ℂ) (u x))
    have heq : (fun w : ℂ => ⟪w, w⟫_ℝ) = fun w : ℂ => ‖w‖ ^ 2 := by
      ext w; exact real_inner_self_eq_norm_sq w
    rw [heq] at h
    convert h using 1
    ext v
    simp [innerSL_apply_apply, real_inner_comm]
    ring
  have hcomp := h1.comp x hu.hasFDerivAt
  change HasFDerivAt (fun y : Vec d => ‖u y‖ ^ 2) _ x at hcomp
  convert hcomp using 1
  ext v
  simp [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply]

/-- Lebesgue measure of `{0}` in `Vec d` is zero for `d ≥ 1`. -/
private lemma volume_singleton_zero_eq_zero {d : ℕ} (hd : 1 ≤ d) :
    (volume : Measure (Vec d)) ({0} : Set (Vec d)) = 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have h0 : ({0} : Set (Vec d)) = Metric.closedBall (0 : Vec d) 0 := (Metric.closedBall_zero).symm
  rw [h0, EuclideanSpace.volume_closedBall]
  simp [zero_pow (by omega : d ≠ 0)]

/-! ### 2. General Weighted Lifted-Norm Hardy Inequality -/

set_option maxHeartbeats 600000 in
/-- **General Weighted Lifted-Norm Hardy Inequality** for `C¹_c(ℝ^d; ℂ)`:
for any `d : ℕ`, `γ ≥ 0` with `2γ + 2 ≤ d`, `a > 0`, and compactly supported `C¹` function `u`,
`((d - 2γ - 2) / 2)² ∫ ‖u x‖² / (‖x‖² + a²)^{γ + 1} ≤ ∫ ‖∇u x‖² / (‖x‖² + a²)^γ`. -/
theorem weighted_lifted_hardy_contDiff {d : ℕ} {γ a : ℝ}
    (hγ_nn : 0 ≤ γ) (hγ_le : 2 * γ + 2 ≤ (d : ℝ)) (ha : 0 < a)
    {u : Vec d → ℂ} (hu : ContDiff ℝ 1 u) (hcs : HasCompactSupport u) :
    (((d : ℝ) - 2 * γ - 2) / 2) ^ 2 *
        ∫ x : Vec d, ‖u x‖ ^ 2 / (‖x‖ ^ 2 + a ^ 2) ^ (γ + 1) ≤
      ∫ x : Vec d, ‖gradCComplex u x‖ ^ 2 / (‖x‖ ^ 2 + a ^ 2) ^ γ := by
  set c : ℝ := ((d : ℝ) - 2 * γ - 2) / 2
  have hc_nn : 0 ≤ c := by dsimp only [c]; linarith
  have hw_pos : ∀ x : Vec d, 0 < ‖x‖ ^ 2 + a ^ 2 := fun x => by positivity
  have hw_cd : ∀ p : ℝ, ContDiff ℝ 1 (fun x : Vec d => (‖x‖ ^ 2 + a ^ 2) ^ p) := fun p =>
    (((contDiff_norm_sq ℝ).add contDiff_const).rpow_const_of_ne (fun x => (hw_pos x).ne')).of_le le_top
  have hu_sq_cd : ContDiff ℝ 1 (fun x : Vec d => ‖u x‖ ^ 2) := by
    have heq : (fun x : Vec d => ‖u x‖ ^ 2) = fun x => ⟪u x, u x⟫_ℝ := by
      ext x; exact (real_inner_self_eq_norm_sq (u x)).symm
    rw [heq]; exact hu.inner ℝ hu
  have hu_sq_cs : HasCompactSupport (fun x : Vec d => ‖u x‖ ^ 2) :=
    hcs.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
  have hdu_cont : ∀ i : Fin d, Continuous (fun x : Vec d => fderiv ℝ u x (stdBasis i)) := fun i =>
    (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdu_cs : ∀ i : Fin d, HasCompactSupport (fun x : Vec d => fderiv ℝ u x (stdBasis i)) := fun i =>
    (hcs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℂ => L (stdBasis i)) (by simp)
  -- Integration by parts in each coordinate `i : Fin d`:
  -- `∫ (∂_i ‖u‖²) * (x_i w^{-(γ+1)}) = -∫ ‖u‖² * ∂_i(x_i w^{-(γ+1)})`
  have hibp_coord : ∀ i : Fin d,
      ∫ x : Vec d, 2 * ⟪u x, fderiv ℝ u x (stdBasis i)⟫_ℝ * (x i * (‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 1))) =
        -∫ x : Vec d, ‖u x‖ ^ 2 *
          ((‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 1)) - 2 * (γ + 1) * (x i) ^ 2 * (‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 1) - 1)) := fun i => by
    let ψ : Vec d → ℝ := fun x => x i * (‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 1))
    have hψ_cd : ContDiff ℝ 1 ψ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.of_le le_top).mul (hw_cd (-(γ + 1)))
    have hdψ_cont : Continuous (fun x => fderiv ℝ ψ x (stdBasis i)) :=
      (hψ_cd.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdusq_cont : Continuous (fun x => fderiv ℝ (fun y => ‖u y‖ ^ 2) x (stdBasis i)) :=
      (hu_sq_cd.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdusq_cs : HasCompactSupport (fun x => fderiv ℝ (fun y => ‖u y‖ ^ 2) x (stdBasis i)) :=
      (hu_sq_cs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℝ => L (stdBasis i)) (by simp)
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun y => ‖u y‖ ^ 2) (g := ψ) (v := stdBasis i)
      ((hdusq_cont.mul hψ_cd.continuous).integrable_of_hasCompactSupport hdusq_cs.mul_right)
      ((hu_sq_cd.continuous.mul hdψ_cont).integrable_of_hasCompactSupport hu_sq_cs.mul_right)
      ((hu_sq_cd.continuous.mul hψ_cd.continuous).integrable_of_hasCompactSupport hu_sq_cs.mul_right)
      (fun x _ => hu_sq_cd.differentiable (by simp) x)
      (fun x _ => hψ_cd.differentiable (by simp) x)
    have hLHS : ∫ x : Vec d, 2 * ⟪u x, fderiv ℝ u x (stdBasis i)⟫_ℝ * (x i * (‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 1))) =
        ∫ x : Vec d, fderiv ℝ (fun y => ‖u y‖ ^ 2) x (stdBasis i) * ψ x := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      have hfd := (hasFDerivAt_norm_sq_comp (hu.differentiable (by simp) x)).fderiv
      rw [hfd]
      simp [ψ, ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply]
    have hRHS : ∫ x : Vec d, ‖u x‖ ^ 2 *
          ((‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 1)) - 2 * (γ + 1) * (x i) ^ 2 * (‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 1) - 1)) =
        ∫ x : Vec d, ‖u x‖ ^ 2 * fderiv ℝ ψ x (stdBasis i) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only [ψ]
      rw [fderiv_coord_mul_wSq_rpow ha (-(γ + 1)) x i]
      ring
    rw [hLHS, hRHS, hibp, neg_neg]
  -- Pointwise nonnegativity of `∑ i, ‖∂_i u / w^{γ/2} + c (x_i / w^{γ/2 + 1}) u‖² ≥ 0`
  have hsq_nonneg : ∀ x : Vec d,
      0 ≤ ‖gradCComplex u x‖ ^ 2 * (‖x‖ ^ 2 + a ^ 2) ^ (-γ) +
        c * (∑ i : Fin d, 2 * ⟪u x, fderiv ℝ u x (stdBasis i)⟫_ℝ * (x i * (‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 1)))) +
        c ^ 2 * ‖x‖ ^ 2 * ‖u x‖ ^ 2 * (‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 2)) := fun x => by
    have hsum_nn : 0 ≤ ∑ i : Fin d,
        ‖((‖x‖ ^ 2 + a ^ 2) ^ (-γ / 2) : ℝ) • fderiv ℝ u x (stdBasis i) +
          (c * x i * (‖x‖ ^ 2 + a ^ 2) ^ (-γ / 2 - 1) : ℝ) • u x‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hterm_eq : ∀ i : Fin d,
        ‖((‖x‖ ^ 2 + a ^ 2) ^ (-γ / 2) : ℝ) • fderiv ℝ u x (stdBasis i) +
          (c * x i * (‖x‖ ^ 2 + a ^ 2) ^ (-γ / 2 - 1) : ℝ) • u x‖ ^ 2 =
        ‖fderiv ℝ u x (stdBasis i)‖ ^ 2 * (‖x‖ ^ 2 + a ^ 2) ^ (-γ) +
        c * (2 * ⟪u x, fderiv ℝ u x (stdBasis i)⟫_ℝ * (x i * (‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 1)))) +
        c ^ 2 * (x i) ^ 2 * ‖u x‖ ^ 2 * (‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 2)) := fun i => by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (hw_pos x).le _),
        Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, mul_pow, mul_pow]
      have hp1 : ((‖x‖ ^ 2 + a ^ 2) ^ (-γ / 2)) ^ 2 = (‖x‖ ^ 2 + a ^ 2) ^ (-γ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hw_pos x).le]; congr 1; push_cast; ring
      have hp2 : ((‖x‖ ^ 2 + a ^ 2) ^ (-γ / 2 - 1)) ^ 2 = (‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 2)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hw_pos x).le]; congr 1; push_cast; ring
      have hp12 : (‖x‖ ^ 2 + a ^ 2) ^ (-γ / 2) * (‖x‖ ^ 2 + a ^ 2) ^ (-γ / 2 - 1) =
          (‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 1)) := by
        rw [← Real.rpow_add (hw_pos x)]; congr 1; ring
      rw [hp1, hp2, inner_smul_left, inner_smul_right, real_inner_comm (u x) (fderiv ℝ u x (stdBasis i))]
      simp only [RCLike.conj_to_real]
      calc (‖x‖ ^ 2 + a ^ 2) ^ (-γ) * ‖fderiv ℝ u x (stdBasis i)‖ ^ 2 +
            2 * ((‖x‖ ^ 2 + a ^ 2) ^ (-γ / 2) * (c * x i * (‖x‖ ^ 2 + a ^ 2) ^ (-γ / 2 - 1) *
              ⟪u x, fderiv ℝ u x (stdBasis i)⟫_ℝ)) +
            c ^ 2 * (x i) ^ 2 * (‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 2)) * ‖u x‖ ^ 2
          = ‖fderiv ℝ u x (stdBasis i)‖ ^ 2 * (‖x‖ ^ 2 + a ^ 2) ^ (-γ) +
            c * (2 * ⟪u x, fderiv ℝ u x (stdBasis i)⟫_ℝ *
              (x i * ((‖x‖ ^ 2 + a ^ 2) ^ (-γ / 2) * (‖x‖ ^ 2 + a ^ 2) ^ (-γ / 2 - 1)))) +
            c ^ 2 * (x i) ^ 2 * ‖u x‖ ^ 2 * (‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 2)) := by ring
        _ = _ := by rw [hp12]
    simp_rw [hterm_eq, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hsum_nn
    have hnorm_g : ∑ i : Fin d, ‖fderiv ℝ u x (stdBasis i)‖ ^ 2 = ‖gradCComplex u x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; rfl
    have hnorm_x : ∑ i : Fin d, (x i) ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs]
    rwa [hnorm_g, hnorm_x] at hsum_nn
  -- Integrability of the three pieces (all continuous with compact support!)
  have hint1 : Integrable (fun x : Vec d => ‖gradCComplex u x‖ ^ 2 * (‖x‖ ^ 2 + a ^ 2) ^ (-γ)) volume := by
    have hcont : Continuous (fun x : Vec d => ‖gradCComplex u x‖ ^ 2 * (‖x‖ ^ 2 + a ^ 2) ^ (-γ)) := by
      have hg_cont : Continuous (gradCComplex u) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin d => ℂ)).comp (continuous_pi fun i => hdu_cont i)
      exact (hg_cont.norm.pow 2).mul (hw_cd (-γ)).continuous
    have hcs1 : HasCompactSupport (fun x : Vec d => ‖gradCComplex u x‖ ^ 2 * (‖x‖ ^ 2 + a ^ 2) ^ (-γ)) := by
      refine HasCompactSupport.mul_right ?_
      refine HasCompactSupport.of_support_subset_isCompact (hcs.fderiv (𝕜 := ℝ)) fun x hx => ?_
      rw [Function.mem_support] at hx
      refine subset_tsupport (fderiv ℝ u) ?_
      intro h0
      apply hx
      have hgz : gradCComplex u x = 0 := by ext i; simp [gradCComplex_apply, h0]
      simp [hgz]
    exact hcont.integrable_of_hasCompactSupport hcs1
  have hint2_i : ∀ i : Fin d, Integrable
      (fun x : Vec d => 2 * ⟪u x, fderiv ℝ u x (stdBasis i)⟫_ℝ * (x i * (‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 1)))) volume := fun i => by
    have hcont : Continuous (fun x : Vec d =>
        2 * ⟪u x, fderiv ℝ u x (stdBasis i)⟫_ℝ * (x i * (‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 1)))) :=
      (continuous_const.mul (hu.continuous.inner (hdu_cont i))).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul (hw_cd (-(γ + 1))).continuous)
    have hcs2 : HasCompactSupport (fun x : Vec d =>
        2 * ⟪u x, fderiv ℝ u x (stdBasis i)⟫_ℝ * (x i * (‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 1)))) := by
      refine HasCompactSupport.of_support_subset_isCompact hcs fun x hx => ?_
      rw [Function.mem_support] at hx
      refine subset_tsupport u ?_
      intro h0; apply hx; simp [h0]
    exact hcont.integrable_of_hasCompactSupport hcs2
  have hint2 : Integrable (fun x : Vec d =>
      c * (∑ i : Fin d, 2 * ⟪u x, fderiv ℝ u x (stdBasis i)⟫_ℝ * (x i * (‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 1))))) volume :=
    (integrable_finsetSum Finset.univ fun i _ => hint2_i i).const_mul c
  have hint3 : Integrable (fun x : Vec d => c ^ 2 * ‖x‖ ^ 2 * ‖u x‖ ^ 2 * (‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 2))) volume := by
    have hcont : Continuous (fun x : Vec d => c ^ 2 * ‖x‖ ^ 2 * ‖u x‖ ^ 2 * (‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 2))) :=
      ((continuous_const.mul (continuous_norm.pow 2)).mul (hu.continuous.norm.pow 2)).mul (hw_cd (-(γ + 2))).continuous
    have hcs3 : HasCompactSupport (fun x : Vec d => c ^ 2 * ‖x‖ ^ 2 * ‖u x‖ ^ 2 * (‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 2))) := by
      refine HasCompactSupport.of_support_subset_isCompact hcs fun x hx => ?_
      rw [Function.mem_support] at hx
      refine subset_tsupport u ?_
      intro h0; apply hx; simp [h0]
    exact hcont.integrable_of_hasCompactSupport hcs3
  have hint_ibp_i : ∀ i : Fin d, Integrable (fun x : Vec d => ‖u x‖ ^ 2 *
      ((‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 1)) - 2 * (γ + 1) * (x i) ^ 2 * (‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 1) - 1))) volume := fun i => by
    have hcont : Continuous (fun x : Vec d => ‖u x‖ ^ 2 *
        ((‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 1)) - 2 * (γ + 1) * (x i) ^ 2 * (‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 1) - 1))) :=
      (hu.continuous.norm.pow 2).mul ((hw_cd (-(γ + 1))).continuous.sub
        ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.pow 2)).mul (hw_cd (-(γ + 1) - 1)).continuous))
    exact hcont.integrable_of_hasCompactSupport hu_sq_cs.mul_right
  -- Integrate `hsq_nonneg` and substitute `hibp_coord`
  have hint12 : Integrable (fun x : Vec d =>
      ‖gradCComplex u x‖ ^ 2 * (‖x‖ ^ 2 + a ^ 2) ^ (-γ) +
        c * (∑ i : Fin d, 2 * ⟪u x, fderiv ℝ u x (stdBasis i)⟫_ℝ * (x i * (‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 1))))) volume :=
    hint1.add hint2
  have hint_nn : 0 ≤ ∫ x : Vec d,
      (‖gradCComplex u x‖ ^ 2 * (‖x‖ ^ 2 + a ^ 2) ^ (-γ) +
        c * (∑ i : Fin d, 2 * ⟪u x, fderiv ℝ u x (stdBasis i)⟫_ℝ * (x i * (‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 1)))) +
        c ^ 2 * ‖x‖ ^ 2 * ‖u x‖ ^ 2 * (‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 2))) :=
    integral_nonneg hsq_nonneg
  rw [integral_add hint12 hint3, integral_add hint1 hint2, integral_const_mul,
    integral_finsetSum Finset.univ fun i _ => hint2_i i] at hint_nn
  simp_rw [hibp_coord] at hint_nn
  rw [Finset.sum_neg_distrib, ← integral_finsetSum Finset.univ fun i _ => hint_ibp_i i] at hint_nn
  -- Simplify the combined lower-order integral and compare pointwise to `c² ‖u x‖² / (‖x‖² + a²)^{γ+1}`
  have hcomb : Integrable (fun x : Vec d =>
      c * (∑ i : Fin d, ‖u x‖ ^ 2 *
        ((‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 1)) - 2 * (γ + 1) * (x i) ^ 2 * (‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 1) - 1))) -
      c ^ 2 * ‖x‖ ^ 2 * ‖u x‖ ^ 2 * (‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 2))) volume :=
    ((integrable_finsetSum Finset.univ fun i _ => hint_ibp_i i).const_mul c).sub hint3
  have htarget_int : Integrable (fun x : Vec d => c ^ 2 * (‖u x‖ ^ 2 / (‖x‖ ^ 2 + a ^ 2) ^ (γ + 1))) volume := by
    have hcont : Continuous (fun x : Vec d => c ^ 2 * (‖u x‖ ^ 2 / (‖x‖ ^ 2 + a ^ 2) ^ (γ + 1))) :=
      continuous_const.mul ((hu.continuous.norm.pow 2).div (hw_cd (γ + 1)).continuous
        fun x => (Real.rpow_pos_of_pos (hw_pos x) _).ne')
    have hcs_t : HasCompactSupport (fun x : Vec d => c ^ 2 * (‖u x‖ ^ 2 / (‖x‖ ^ 2 + a ^ 2) ^ (γ + 1))) := by
      refine HasCompactSupport.of_support_subset_isCompact hcs fun x hx => ?_
      rw [Function.mem_support] at hx
      refine subset_tsupport u ?_
      intro h0; apply hx; simp [h0]
    exact hcont.integrable_of_hasCompactSupport hcs_t
  have hpt_ge : ∀ x : Vec d,
      c ^ 2 * (‖u x‖ ^ 2 / (‖x‖ ^ 2 + a ^ 2) ^ (γ + 1)) ≤
        c * (∑ i : Fin d, ‖u x‖ ^ 2 *
          ((‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 1)) - 2 * (γ + 1) * (x i) ^ 2 * (‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 1) - 1))) -
        c ^ 2 * ‖x‖ ^ 2 * ‖u x‖ ^ 2 * (‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 2)) := fun x => by
    have hnorm_x : ∑ i : Fin d, (x i) ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs]
    have hsum_simp : ∑ i : Fin d, ‖u x‖ ^ 2 *
        ((‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 1)) - 2 * (γ + 1) * (x i) ^ 2 * (‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 1) - 1)) =
        ‖u x‖ ^ 2 * ((d : ℝ) * (‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 1)) -
          2 * (γ + 1) * ‖x‖ ^ 2 * (‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 2))) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have h2 : ∑ i : Fin d, 2 * (γ + 1) * (x i) ^ 2 * (‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 1) - 1) =
          2 * (γ + 1) * (∑ i : Fin d, (x i) ^ 2) * (‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 2)) := by
        rw [show -(γ + 1) - 1 = -(γ + 2) by ring, Finset.mul_sum, Finset.sum_mul]
      rw [h2, hnorm_x]
    rw [hsum_simp]
    -- Convert powers to `w^{-(γ+2)}` via `w^{-(γ+1)} = (‖x‖² + a²) * w^{-(γ+2)}`
    have hrel : (‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 1)) = (‖x‖ ^ 2 + a ^ 2) * (‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 2)) := by
      conv_lhs => rw [show -(γ + 1) = 1 + -(γ + 2) by ring, Real.rpow_add (hw_pos x), Real.rpow_one]
    have hdiv_eq : ‖u x‖ ^ 2 / (‖x‖ ^ 2 + a ^ 2) ^ (γ + 1) =
        ‖u x‖ ^ 2 * ((‖x‖ ^ 2 + a ^ 2) * (‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 2))) := by
      rw [← hrel, div_eq_mul_inv, ← Real.rpow_neg (hw_pos x).le]
    rw [hdiv_eq, hrel]
    have hrem : c * (‖u x‖ ^ 2 * ((d : ℝ) * ((‖x‖ ^ 2 + a ^ 2) * (‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 2))) -
          2 * (γ + 1) * ‖x‖ ^ 2 * (‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 2)))) -
        c ^ 2 * ‖x‖ ^ 2 * ‖u x‖ ^ 2 * (‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 2)) -
        c ^ 2 * (‖u x‖ ^ 2 * ((‖x‖ ^ 2 + a ^ 2) * (‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 2)))) =
        (a ^ 2 * ((d : ℝ) - 2 * γ - 2) * ((d : ℝ) + 2 * γ + 2) / 4) *
          (‖u x‖ ^ 2 * (‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 2))) := by
      dsimp only [c]; ring
    have hrem_nn : 0 ≤ (a ^ 2 * ((d : ℝ) - 2 * γ - 2) * ((d : ℝ) + 2 * γ + 2) / 4) *
        (‖u x‖ ^ 2 * (‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 2))) := by
      have h1 : 0 ≤ (d : ℝ) - 2 * γ - 2 := by linarith
      have h2 : 0 ≤ (d : ℝ) + 2 * γ + 2 := by linarith [Nat.cast_nonneg (α := ℝ) d]
      have h3 : 0 ≤ (‖x‖ ^ 2 + a ^ 2) ^ (-(γ + 2)) := Real.rpow_nonneg (hw_pos x).le _
      positivity
    linarith
  have hint_mono := integral_mono htarget_int hcomb hpt_ge
  rw [integral_const_mul] at hint_mono
  rw [integral_sub ((integrable_finsetSum Finset.univ fun i _ => hint_ibp_i i).const_mul c) hint3,
    integral_const_mul] at hint_mono
  have hrhs_eq : ∫ x : Vec d, ‖gradCComplex u x‖ ^ 2 * (‖x‖ ^ 2 + a ^ 2) ^ (-γ) =
      ∫ x : Vec d, ‖gradCComplex u x‖ ^ 2 / (‖x‖ ^ 2 + a ^ 2) ^ γ := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [div_eq_mul_inv, ← Real.rpow_neg (hw_pos x).le]
  rw [hrhs_eq] at hint_nn
  linarith

/-! ### 3. Sharp Hardy Inequality on `H¹(ℝ^d)` (`d ≥ 3`) -/

/-- **Lifted-Norm Sharp Hardy Inequality** for arbitrary `u ∈ H¹(ℝ^d)` (`d ≥ 3`, `a > 0`):
`((d - 2) / 2)² ∫ ‖u x‖² / (‖x‖² + a²) ≤ ∫ ‖g x‖²`. -/
theorem lifted_hardy_H1 {d : ℕ} (hd : 3 ≤ d) {a : ℝ} (ha : 0 < a)
    {u : Vec d → ℂ} {g : Vec d → VecC d} (hu : HasWeakGradOn Set.univ u g) :
    (((d : ℝ) - 2) / 2) ^ 2 * ∫ x : Vec d, ‖u x‖ ^ 2 / (‖x‖ ^ 2 + a ^ 2) ≤
      ∫ x : Vec d, ‖g x‖ ^ 2 := by
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hu_L2 : MemLp u 2 volume := by simpa [Measure.restrict_univ] using hu.1
  have hg_L2 : MemLp g 2 volume := by simpa [Measure.restrict_univ] using hu.2.1
  -- Approximate `(u, g)` in `H¹(ℝ^d)` by `φ_n ∈ C_c^∞(ℝ^d; ℂ)`
  have happrox : ∀ n : ℕ, ∃ φ : Vec d → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∫ x : Vec d, ‖φ x - u x‖ ^ 2 < 1 / ((n : ℝ) + 1)) ∧
      (∫ x : Vec d, ‖gradCComplex φ x - g x‖ ^ 2 < 1 / ((n : ℝ) + 1)) := fun n =>
    exists_contDiff_hasCompactSupport_approx_H1 hu (by positivity)
  choose φn hφ_cd hφ_cs hφ_L2 hφ_G2 using happrox
  have hle_n : ∀ n : ℕ, (((d : ℝ) - 2) / 2) ^ 2 * ∫ x : Vec d, ‖φn n x‖ ^ 2 / (‖x‖ ^ 2 + a ^ 2) ≤
      ∫ x : Vec d, ‖gradCComplex (φn n) x‖ ^ 2 := fun n => by
    have h := weighted_lifted_hardy_contDiff (γ := 0) le_rfl (by linarith) ha
      ((hφ_cd n).of_le (by simp)) (hφ_cs n)
    simpa only [mul_zero, sub_zero, zero_add, Real.rpow_one, Real.rpow_zero, div_one] using h
  -- Both sides converge as `n → ∞`!
  have h1div : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hsqrt_1div : Tendsto (fun n : ℕ => Real.sqrt (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h1div
  have hR_lim : Tendsto (fun n : ℕ => ∫ x : Vec d, ‖gradCComplex (φn n) x‖ ^ 2) atTop
      (𝓝 (∫ x : Vec d, ‖g x‖ ^ 2)) := by
    have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (∫ x : Vec d, ‖gradCComplex (φn n) x‖ ^ 2)) atTop
        (𝓝 (Real.sqrt (∫ x : Vec d, ‖g x‖ ^ 2))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hsqrt_1div
      have hgm : MemLp (gradCComplex (φn n)) 2 volume := by
        have hw := HasWeakGradOn.of_contDiff_hasCompactSupport (Ω := Set.univ)
          ((hφ_cd n).of_le (by simp)) (hφ_cs n)
        change HasWeakGradOn Set.univ (φn n) (gradCComplex (φn n)) at hw
        exact Measure.restrict_univ (μ := (volume : Measure (Vec d))) ▸ hw.2.1
      have h1 : |Real.sqrt (∫ x : Vec d, ‖gradCComplex (φn n) x‖ ^ 2) - Real.sqrt (∫ x : Vec d, ‖g x‖ ^ 2)| ≤
          Real.sqrt (∫ x : Vec d, ‖gradCComplex (φn n) x - g x‖ ^ 2) := by
        have hnorm_eq : ∀ {f : Vec d → VecC d} (hf : MemLp f 2 volume),
            ‖hf.toLp f‖ = Real.sqrt (∫ x : Vec d, ‖f x‖ ^ 2) := fun {f} hf => by
          rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
            (Lp.aestronglyMeasurable _)]
          have hlin : ∫⁻ x : Vec d, ‖(hf.toLp f : Vec d → VecC d) x‖ₑ ^ (2 : ℝ) =
              ENNReal.ofReal (∫ x : Vec d, ‖f x‖ ^ 2) := by
            rw [ofReal_integral_eq_lintegral_ofReal hf.norm.integrable_sq
              (Eventually.of_forall fun _ => sq_nonneg _)]
            refine lintegral_congr_ae ?_
            filter_upwards [hf.coeFn_toLp] with x hx
            rw [hx, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
          simp only [ENNReal.toReal_ofNat]
          rw [hlin, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _),
            Real.sqrt_eq_rpow]
        have hsub : hgm.toLp (gradCComplex (φn n)) - hg_L2.toLp g =
            (hgm.sub hg_L2).toLp (gradCComplex (φn n) - g) := by
          apply Lp.ext
          filter_upwards [Lp.coeFn_sub (hgm.toLp (gradCComplex (φn n))) (hg_L2.toLp g),
            hgm.coeFn_toLp, hg_L2.coeFn_toLp, (hgm.sub hg_L2).coeFn_toLp] with x h1 h2 h3 h4
          rw [h1, Pi.sub_apply, h2, h3, h4]; rfl
        rw [← hnorm_eq hgm, ← hnorm_eq hg_L2, show Real.sqrt (∫ x, ‖gradCComplex (φn n) x - g x‖ ^ 2) =
          ‖hgm.toLp (gradCComplex (φn n)) - hg_L2.toLp g‖ by rw [hsub, hnorm_eq (hgm.sub hg_L2)]; rfl]
        exact abs_norm_sub_norm_le _ _
      rw [Real.norm_eq_abs]
      exact h1.trans (Real.sqrt_le_sqrt (hφ_G2 n).le)
    simpa only [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] using hsqrt.pow 2
  -- For the LHS: `w_a^{-1/2} * φ_n → w_a^{-1/2} * u` in `L²` because `w_a^{-1} ≤ a⁻²`!
  have hL_lim : Tendsto (fun n : ℕ => ∫ x : Vec d, ‖φn n x‖ ^ 2 / (‖x‖ ^ 2 + a ^ 2)) atTop
      (𝓝 (∫ x : Vec d, ‖u x‖ ^ 2 / (‖x‖ ^ 2 + a ^ 2))) := by
    let w : Vec d → ℝ := fun x => (Real.sqrt (‖x‖ ^ 2 + a ^ 2))⁻¹
    have hw_cont : Continuous w :=
      (Real.continuous_sqrt.comp ((continuous_norm.pow 2).add continuous_const)).inv₀
        fun x => (Real.sqrt_pos.mpr (show 0 < ‖x‖ ^ 2 + a ^ 2 by positivity)).ne'
    have hw_bd : ∀ x : Vec d, 0 ≤ w x ∧ w x ≤ a⁻¹ := fun x => by
      have hpos : 0 < ‖x‖ ^ 2 + a ^ 2 := by positivity
      refine ⟨inv_nonneg.mpr (Real.sqrt_nonneg _), ?_⟩
      rw [inv_le_inv₀ (Real.sqrt_pos.mpr hpos) ha]
      conv_lhs => rw [← Real.sqrt_sq ha.le]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖x‖])
    have hwu_L2 : MemLp (fun x : Vec d => (w x : ℂ) * u x) 2 volume := by
      refine (hu_L2.norm.const_mul a⁻¹).mono'
        ((Complex.continuous_ofReal.comp hw_cont).aestronglyMeasurable.mul hu_L2.aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_bd x).1]
      exact mul_le_mul_of_nonneg_right (hw_bd x).2 (norm_nonneg _)
    have hnorm_w : ∀ (v : Vec d → ℂ) (x : Vec d), ‖(w x : ℂ) * v x‖ ^ 2 = ‖v x‖ ^ 2 / (‖x‖ ^ 2 + a ^ 2) := fun v x => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_bd x).1, mul_pow]
      dsimp only [w]
      rw [inv_pow, Real.sq_sqrt (by positivity), div_eq_inv_mul]
    have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (∫ x : Vec d, ‖(w x : ℂ) * φn n x‖ ^ 2)) atTop
        (𝓝 (Real.sqrt (∫ x : Vec d, ‖(w x : ℂ) * u x‖ ^ 2))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
        (by simpa only [mul_zero] using hsqrt_1div.const_mul a⁻¹)
      have hφ_L2n : MemLp (φn n) 2 volume := (hφ_cd n).continuous.memLp_of_hasCompactSupport (hφ_cs n)
      let fφ : Vec d → ℂ := fun x => (w x : ℂ) * φn n x
      let fu : Vec d → ℂ := fun x => (w x : ℂ) * u x
      have hwφ_L2 : MemLp fφ 2 volume := by
        refine (hφ_L2n.norm.const_mul a⁻¹).mono'
          ((Complex.continuous_ofReal.comp hw_cont).aestronglyMeasurable.mul hφ_L2n.aestronglyMeasurable)
          (Eventually.of_forall fun x => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_bd x).1]
        exact mul_le_mul_of_nonneg_right (hw_bd x).2 (norm_nonneg _)
      have hwu_L2' : MemLp fu 2 volume := hwu_L2
      have hnorm_eq : ∀ {f : Vec d → ℂ} (hf : MemLp f 2 volume),
          ‖hf.toLp f‖ = Real.sqrt (∫ x : Vec d, ‖f x‖ ^ 2) := fun {f} hf => by
        rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
          (Lp.aestronglyMeasurable _)]
        have hlin : ∫⁻ x : Vec d, ‖(hf.toLp f : Vec d → ℂ) x‖ₑ ^ (2 : ℝ) =
            ENNReal.ofReal (∫ x : Vec d, ‖f x‖ ^ 2) := by
          rw [ofReal_integral_eq_lintegral_ofReal hf.norm.integrable_sq
            (Eventually.of_forall fun _ => sq_nonneg _)]
          refine lintegral_congr_ae ?_
          filter_upwards [hf.coeFn_toLp] with x hx
          rw [hx, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        simp only [ENNReal.toReal_ofNat]
        rw [hlin, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _),
          Real.sqrt_eq_rpow]
      have hsub : hwφ_L2.toLp fφ - hwu_L2'.toLp fu = (hwφ_L2.sub hwu_L2').toLp (fφ - fu) := by
        apply Lp.ext
        filter_upwards [Lp.coeFn_sub (hwφ_L2.toLp fφ) (hwu_L2'.toLp fu),
          hwφ_L2.coeFn_toLp, hwu_L2'.coeFn_toLp, (hwφ_L2.sub hwu_L2').coeFn_toLp] with x h1 h2 h3 h4
        rw [h1, Pi.sub_apply, h2, h3, h4, Pi.sub_apply]
      have h1 : |Real.sqrt (∫ x : Vec d, ‖fφ x‖ ^ 2) - Real.sqrt (∫ x : Vec d, ‖fu x‖ ^ 2)| ≤
          Real.sqrt (∫ x : Vec d, ‖(fφ - fu) x‖ ^ 2) := by
        rw [← hnorm_eq hwφ_L2, ← hnorm_eq hwu_L2', ← hnorm_eq (hwφ_L2.sub hwu_L2'), ← hsub]
        exact abs_norm_sub_norm_le _ _
      have h2 : ∫ x : Vec d, ‖(fφ - fu) x‖ ^ 2 ≤ a⁻¹ ^ 2 * ∫ x : Vec d, ‖φn n x - u x‖ ^ 2 := by
        rw [← integral_const_mul]
        refine integral_mono (hwφ_L2.sub hwu_L2').norm.integrable_sq
          ((hφ_L2n.sub hu_L2).norm.integrable_sq.const_mul _) fun x => ?_
        have hfac : (fφ - fu) x = (w x : ℂ) * (φn n x - u x) := by simp only [Pi.sub_apply, fφ, fu]; ring
        rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_bd x).1, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hw_bd x).1 (hw_bd x).2 2) (sq_nonneg _)
      have h3 : Real.sqrt (∫ x : Vec d, ‖(fφ - fu) x‖ ^ 2) ≤
          a⁻¹ * Real.sqrt (1 / ((n : ℝ) + 1)) := by
        calc Real.sqrt (∫ x : Vec d, ‖(fφ - fu) x‖ ^ 2)
            ≤ Real.sqrt (a⁻¹ ^ 2 * ∫ x : Vec d, ‖φn n x - u x‖ ^ 2) := Real.sqrt_le_sqrt h2
          _ = a⁻¹ * Real.sqrt (∫ x : Vec d, ‖φn n x - u x‖ ^ 2) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr ha.le)]
          _ ≤ a⁻¹ * Real.sqrt (1 / ((n : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hφ_L2 n).le) (inv_nonneg.mpr ha.le)
      rw [Real.norm_eq_abs]
      exact h1.trans h3
    have hsq := hsqrt.pow 2
    simp_rw [hnorm_w] at hsq
    rw [Real.sq_sqrt (integral_nonneg fun _ => div_nonneg (sq_nonneg _) (by positivity))] at hsq
    exact hsq.congr fun n =>
      Real.sq_sqrt (integral_nonneg fun _ => div_nonneg (sq_nonneg _) (by positivity))
  exact le_of_tendsto_of_tendsto (hL_lim.const_mul _) hR_lim (Eventually.of_forall hle_n)

/-- **Sharp Classical Hardy Inequality** on `H¹(ℝ^d)` (`d ≥ 3`):
`‖u(x)‖² / ‖x‖²` is integrable and `((d - 2) / 2)² ∫ ‖u x‖² / ‖x‖² ≤ ∫ ‖g x‖²`. -/
theorem hardy_inequality_H1 {d : ℕ} (hd : 3 ≤ d)
    {u : Vec d → ℂ} {g : Vec d → VecC d} (hu : HasWeakGradOn Set.univ u g) :
    Integrable (fun x : Vec d => ‖u x‖ ^ 2 / ‖x‖ ^ 2) volume ∧
      (((d : ℝ) - 2) / 2) ^ 2 * ∫ x : Vec d, ‖u x‖ ^ 2 / ‖x‖ ^ 2 ≤
        ∫ x : Vec d, ‖g x‖ ^ 2 := by
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hc_pos : 0 < (((d : ℝ) - 2) / 2) ^ 2 := sq_pos_of_pos (by linarith)
  have hu_L2 : MemLp u 2 volume := by simpa [Measure.restrict_univ] using hu.1
  let a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ha_pos : ∀ n, 0 < a n := fun n => by dsimp only [a]; positivity
  let fn : ℕ → Vec d → ENNReal := fun n x => ENNReal.ofReal (‖u x‖ ^ 2 / (‖x‖ ^ 2 + (a n) ^ 2))
  let f : Vec d → ENNReal := fun x => ENNReal.ofReal (‖u x‖ ^ 2 / ‖x‖ ^ 2)
  have hfn_meas : ∀ n, AEMeasurable (fn n) volume := fun n => by
    have hdiv : AEStronglyMeasurable (fun x : Vec d => ‖u x‖ ^ 2 / (‖x‖ ^ 2 + (a n) ^ 2)) volume := by
      simp_rw [div_eq_mul_inv]
      exact (hu_L2.aestronglyMeasurable.norm.pow 2).mul
        (((continuous_norm.pow 2).add continuous_const).inv₀
          fun x => (show 0 < ‖x‖ ^ 2 + (a n) ^ 2 by positivity).ne').aestronglyMeasurable
    exact hdiv.aemeasurable.ennreal_ofReal
  have hf_meas : AEStronglyMeasurable (fun x : Vec d => ‖u x‖ ^ 2 / ‖x‖ ^ 2) volume := by
    simp_rw [div_eq_mul_inv]
    exact (hu_L2.aestronglyMeasurable.norm.pow 2).mul
      ((continuous_norm.pow 2).measurable.inv.aestronglyMeasurable)
  -- Pointwise convergence `fn n x → f x` for a.e. `x` (all `x ≠ 0`)
  have hae_ne0 : ∀ᵐ x : Vec d ∂volume, x ≠ 0 := by
    rw [ae_iff]
    have hset : {x : Vec d | ¬x ≠ 0} = ({0} : Set (Vec d)) := by ext x; simp
    rw [hset]
    exact volume_singleton_zero_eq_zero (by omega)
  have hlim_ae : ∀ᵐ x : Vec d ∂volume, f x = liminf (fun n => fn n x) atTop := by
    filter_upwards [hae_ne0] with x hx
    have hx2 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    have hden : Tendsto (fun n => ‖x‖ ^ 2 + (a n) ^ 2) atTop (𝓝 (‖x‖ ^ 2)) := by
      simpa only [zero_pow two_ne_zero, add_zero] using
        (tendsto_const_nhds (x := ‖x‖ ^ 2)).add (tendsto_one_div_add_atTop_nhds_zero_nat.pow 2)
    have hq : Tendsto (fun n => ‖u x‖ ^ 2 / (‖x‖ ^ 2 + (a n) ^ 2)) atTop (𝓝 (‖u x‖ ^ 2 / ‖x‖ ^ 2)) :=
      (tendsto_const_nhds (x := ‖u x‖ ^ 2)).div hden hx2.ne'
    exact ((ENNReal.continuous_ofReal.tendsto _).comp hq).liminf_eq.symm
  -- Uniform `lintegral` bound for `fn n`
  have hlin_n : ∀ n : ℕ, ENNReal.ofReal ((((d : ℝ) - 2) / 2) ^ 2) * ∫⁻ x : Vec d, fn n x ≤
      ENNReal.ofReal (∫ x : Vec d, ‖g x‖ ^ 2) := fun n => by
    have hint_n : Integrable (fun x : Vec d => ‖u x‖ ^ 2 / (‖x‖ ^ 2 + (a n) ^ 2)) volume := by
      have hm_n : AEStronglyMeasurable (fun x : Vec d => ‖u x‖ ^ 2 / (‖x‖ ^ 2 + (a n) ^ 2)) volume := by
        simp_rw [div_eq_mul_inv]
        exact (hu_L2.aestronglyMeasurable.norm.pow 2).mul
          (((continuous_norm.pow 2).add continuous_const).inv₀
            fun x => (show 0 < ‖x‖ ^ 2 + (a n) ^ 2 by positivity).ne').aestronglyMeasurable
      refine (hu_L2.norm.integrable_sq.const_mul ((a n) ^ 2)⁻¹).mono' hm_n
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (by positivity)), div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [inv_le_inv₀ (by positivity) (sq_pos_of_pos (ha_pos n))]
      linarith [sq_nonneg ‖x‖]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_n (Eventually.of_forall fun _ => div_nonneg (sq_nonneg _) (by positivity)),
      ← ENNReal.ofReal_mul hc_pos.le]
    exact ENNReal.ofReal_le_ofReal (lifted_hardy_H1 hd (ha_pos n) hu)
  have hfatou : ∫⁻ x : Vec d, f x ≤ ENNReal.ofReal ((∫ x : Vec d, ‖g x‖ ^ 2) / (((d : ℝ) - 2) / 2) ^ 2) := by
    have h1 : ∫⁻ x : Vec d, f x = ∫⁻ x : Vec d, liminf (fun n => fn n x) atTop :=
      lintegral_congr_ae hlim_ae
    rw [h1]
    have h2 : ∫⁻ x : Vec d, liminf (fun n => fn n x) atTop ≤
        liminf (fun n => ∫⁻ x : Vec d, fn n x) atTop :=
      lintegral_liminf_le' hfn_meas
    have h3 : liminf (fun n => ∫⁻ x : Vec d, fn n x) atTop ≤
        ENNReal.ofReal ((∫ x : Vec d, ‖g x‖ ^ 2) / (((d : ℝ) - 2) / 2) ^ 2) := by
      refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
      have hmul := hlin_n n
      have hne0 : ENNReal.ofReal ((((d : ℝ) - 2) / 2) ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
      have hnetop : ENNReal.ofReal ((((d : ℝ) - 2) / 2) ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
      rw [ENNReal.ofReal_div_of_pos hc_pos, ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl hnetop), mul_comm]
      exact hmul
    exact h2.trans h3
  have hint_f : Integrable (fun x : Vec d => ‖u x‖ ^ 2 / ‖x‖ ^ 2) volume := by
    refine ⟨hf_meas, ?_⟩
    have hlt : ∫⁻ x : Vec d, ‖‖u x‖ ^ 2 / ‖x‖ ^ 2‖ₑ < ⊤ := by
      have heq : ∫⁻ x : Vec d, ‖‖u x‖ ^ 2 / ‖x‖ ^ 2‖ₑ = ∫⁻ x : Vec d, f x := by
        refine lintegral_congr fun x => ?_
        rw [← ofReal_norm, Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
      rw [heq]
      exact lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top
    exact hlt
  refine ⟨hint_f, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint_f (Eventually.of_forall fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _))] at hfatou
  have hreal := (ENNReal.ofReal_le_ofReal_iff (div_nonneg (integral_nonneg fun _ => sq_nonneg _) hc_pos.le)).mp hfatou
  rwa [le_div_iff₀ hc_pos, mul_comm] at hreal

/-! ### 4. Sharp Weighted Hardy and Sharp Rellich Inequalities (`d ≥ 5`) -/

/-- **Lifted-Norm Sharp Weighted Hardy Inequality** (`d ≥ 5`, `a > 0`, `u ∈ C¹_c(ℝ^d; ℂ)`):
`((d - 4) / 2)² ∫ ‖u x‖² / (‖x‖² + a²)² ≤ ∫ ‖∇u x‖² / (‖x‖² + a²)`. -/
theorem lifted_weighted_hardy_contDiff {d : ℕ} (hd : 5 ≤ d) {a : ℝ} (ha : 0 < a)
    {u : Vec d → ℂ} (hu : ContDiff ℝ 1 u) (hcs : HasCompactSupport u) :
    (((d : ℝ) - 4) / 2) ^ 2 * ∫ x : Vec d, ‖u x‖ ^ 2 / (‖x‖ ^ 2 + a ^ 2) ^ 2 ≤
      ∫ x : Vec d, ‖gradCComplex u x‖ ^ 2 / (‖x‖ ^ 2 + a ^ 2) := by
  have hdR : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h := weighted_lifted_hardy_contDiff (γ := 1) zero_le_one (by linarith) ha hu hcs
  have h1 : ((d : ℝ) - 2 * 1 - 2) / 2 = ((d : ℝ) - 4) / 2 := by ring
  have h2 : (1 : ℝ) + 1 = (2 : ℕ) := by norm_num
  simpa only [h1, h2, Real.rpow_natCast, Real.rpow_one] using h

set_option maxHeartbeats 800000 in
/-- **Lifted-Norm Sharp Rellich Inequality** (`d ≥ 5`, `a > 0`, `u ∈ C²_c(ℝ^d; ℂ)`):
`(d (d - 4) / 4)² ∫ ‖u x‖² / (‖x‖² + a²)² ≤ ∫ ‖Δu x‖²`. -/
theorem lifted_rellich_contDiff {d : ℕ} (hd : 5 ≤ d) {a : ℝ} (ha : 0 < a)
    {u : Vec d → ℂ} (hu : ContDiff ℝ 2 u) (hcs : HasCompactSupport u) :
    ((d : ℝ) * ((d : ℝ) - 4) / 4) ^ 2 * ∫ x : Vec d, ‖u x‖ ^ 2 / (‖x‖ ^ 2 + a ^ 2) ^ 2 ≤
      ∫ x : Vec d, ‖laplacianC u x‖ ^ 2 := by
  have hdR : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hw_pos : ∀ x : Vec d, 0 < ‖x‖ ^ 2 + a ^ 2 := fun x => by positivity
  let φ : Vec d → ℝ := fun x => (‖x‖ ^ 2 + a ^ 2)⁻¹
  have hφ_cd : ContDiff ℝ 2 φ :=
    (((contDiff_norm_sq ℝ).add contDiff_const).inv (fun x => (hw_pos x).ne')).of_le le_top
  have hφ_fd : ∀ (x : Vec d) (i : Fin d), fderiv ℝ φ x (stdBasis i) = -2 * x i / (‖x‖ ^ 2 + a ^ 2) ^ 2 := fun x i => by
    have h1 := hasFDerivAt_wSq_rpow ha (-1) x
    have hrew : (fun y : Vec d => (‖y‖ ^ 2 + a ^ 2) ^ (-1 : ℝ)) = φ := by
      ext y; simp [φ, Real.rpow_neg_one]
    rw [hrew] at h1
    rw [h1.fderiv]
    simp only [smul_apply, innerSL_apply_apply, inner_stdBasis_vec, smul_eq_mul]
    rw [show (-1 : ℝ) - 1 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hw_pos x).le, Real.rpow_natCast, div_eq_mul_inv]
    ring
  have hφ_lap : ∀ x : Vec d,
      ∑ i : Fin d, fderiv ℝ (fun y => fderiv ℝ φ y (stdBasis i)) x (stdBasis i) =
        -2 * ((d : ℝ) - 4) / (‖x‖ ^ 2 + a ^ 2) ^ 2 - 8 * a ^ 2 / (‖x‖ ^ 2 + a ^ 2) ^ 3 := fun x => by
    have hterm : ∀ i : Fin d, fderiv ℝ (fun y => fderiv ℝ φ y (stdBasis i)) x (stdBasis i) =
        -2 / (‖x‖ ^ 2 + a ^ 2) ^ 2 + 8 * (x i) ^ 2 / (‖x‖ ^ 2 + a ^ 2) ^ 3 := fun i => by
      have hfn : (fun y : Vec d => fderiv ℝ φ y (stdBasis i)) =
          fun y => (-2 : ℝ) * (y i * (‖y‖ ^ 2 + a ^ 2) ^ (-2 : ℝ)) := by
        ext y
        rw [hφ_fd y i, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hw_pos y).le,
          Real.rpow_natCast, div_eq_mul_inv]
        ring
      rw [hfn, fderiv_const_mul]
      · simp only [smul_apply, smul_eq_mul]
        rw [fderiv_coord_mul_wSq_rpow ha (-2) x i,
          show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
          show -((2 : ℕ) : ℝ) - 1 = -((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg (hw_pos x).le, Real.rpow_neg (hw_pos x).le, Real.rpow_natCast, Real.rpow_natCast]
        field_simp [(hw_pos x).ne']
        ring
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt).mul
          (hasFDerivAt_wSq_rpow ha (-2) x).differentiableAt
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum]
    have hnorm_x : ∑ i : Fin d, (x i) ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs]
    rw [hnorm_x]
    field_simp [(hw_pos x).ne']
    ring
  -- Regularity of `u`, `∂_i u`, `∂_i² u`, `‖u‖²`
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hdu_cd : ∀ i : Fin d, ContDiff ℝ 1 (fun x => fderiv ℝ u x (stdBasis i)) := fun i =>
    (ContinuousLinearMap.apply ℝ ℂ (stdBasis i)).contDiff.comp (hu.fderiv_right (m := 1) (by norm_num))
  have hdu_cs : ∀ i : Fin d, HasCompactSupport (fun x => fderiv ℝ u x (stdBasis i)) := fun i =>
    (hcs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℂ => L (stdBasis i)) (by simp)
  have hd2u_cont : ∀ i : Fin d, Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ u y (stdBasis i)) x (stdBasis i)) := fun i =>
    ((hdu_cd i).continuous_fderiv (by simp)).clm_apply continuous_const
  have hd2u_cs : ∀ i : Fin d, HasCompactSupport (fun x => fderiv ℝ (fun y => fderiv ℝ u y (stdBasis i)) x (stdBasis i)) := fun i =>
    ((hdu_cs i).fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℂ => L (stdBasis i)) (by simp)
  have hu_sq_cd : ContDiff ℝ 1 (fun x : Vec d => ‖u x‖ ^ 2) := by
    have heq : (fun x : Vec d => ‖u x‖ ^ 2) = fun x => ⟪u x, u x⟫_ℝ := by
      ext x; exact (real_inner_self_eq_norm_sq (u x)).symm
    rw [heq]; exact hu1.inner ℝ hu1
  have hu_sq_cs : HasCompactSupport (fun x : Vec d => ‖u x‖ ^ 2) :=
    hcs.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
  -- Key IBP identity in each coordinate `i`:
  -- `∫ Re(-∂_i² u * conj(u) * φ) = ∫ ‖∂_i u‖² φ - (1/2) ∫ ‖u‖² ∂_i² φ`
  have hibp1 : ∀ i : Fin d,
      ∫ x : Vec d, -⟪u x, fderiv ℝ (fun y => fderiv ℝ u y (stdBasis i)) x (stdBasis i)⟫_ℝ * φ x =
        (∫ x : Vec d, ‖fderiv ℝ u x (stdBasis i)‖ ^ 2 * φ x) -
          (1 / 2) * ∫ x : Vec d, ‖u x‖ ^ 2 * fderiv ℝ (fun y => fderiv ℝ φ y (stdBasis i)) x (stdBasis i) := fun i => by
    let ψ : Vec d → ℂ := fun x => starRingEnd ℂ (u x) * (φ x : ℂ)
    have hψ_cd : ContDiff ℝ 1 ψ :=
      (Complex.conjCLE.contDiff.comp hu1).mul (Complex.ofRealCLM.contDiff.comp (hφ_cd.of_le (by norm_num)))
    have hψ_cs : HasCompactSupport ψ := (hcs.comp_left (map_zero _)).mul_right
    have hdψ_cont : Continuous (fun x => fderiv ℝ ψ x (stdBasis i)) :=
      (hψ_cd.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdψ_cs : HasCompactSupport (fun x => fderiv ℝ ψ x (stdBasis i)) :=
      (hψ_cs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℂ => L (stdBasis i)) (by simp)
    have hibpC := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := ψ) (g := fun y => fderiv ℝ u y (stdBasis i)) (v := stdBasis i)
      ((hdψ_cont.mul (hdu_cd i).continuous).integrable_of_hasCompactSupport hdψ_cs.mul_right)
      ((hψ_cd.continuous.mul (hd2u_cont i)).integrable_of_hasCompactSupport hψ_cs.mul_right)
      ((hψ_cd.continuous.mul (hdu_cd i).continuous).integrable_of_hasCompactSupport hψ_cs.mul_right)
      (fun x _ => hψ_cd.differentiable (by simp) x)
      (fun x _ => (hdu_cd i).differentiable (by simp) x)
    -- Take real parts of `-hibpC`
    have hnegC : ∫ x : Vec d, -(ψ x * fderiv ℝ (fun y => fderiv ℝ u y (stdBasis i)) x (stdBasis i)) =
        ∫ x : Vec d, fderiv ℝ ψ x (stdBasis i) * fderiv ℝ u x (stdBasis i) := by
      rw [integral_neg, hibpC, neg_neg]
    have hre := congrArg Complex.re hnegC
    have hL_int : Integrable (fun x : Vec d => -(ψ x * fderiv ℝ (fun y => fderiv ℝ u y (stdBasis i)) x (stdBasis i))) volume :=
      ((hψ_cd.continuous.mul (hd2u_cont i)).integrable_of_hasCompactSupport hψ_cs.mul_right).neg
    have hR_int : Integrable (fun x : Vec d => fderiv ℝ ψ x (stdBasis i) * fderiv ℝ u x (stdBasis i)) volume :=
      (hdψ_cont.mul (hdu_cd i).continuous).integrable_of_hasCompactSupport hdψ_cs.mul_right
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hL_int,
      ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hR_int] at hre
    -- Compute `fderiv ℝ ψ x (stdBasis i)`
    have hdψ_eq : ∀ x : Vec d, fderiv ℝ ψ x (stdBasis i) =
        starRingEnd ℂ (fderiv ℝ u x (stdBasis i)) * (φ x : ℂ) +
        starRingEnd ℂ (u x) * (fderiv ℝ φ x (stdBasis i) : ℂ) := fun x => by
      have h1 : HasFDerivAt (fun y => starRingEnd ℂ (u y))
          ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ u x)) x :=
        Complex.conjCLE.hasFDerivAt.comp x (hu1.differentiable (by simp) x).hasFDerivAt
      have h2 : HasFDerivAt (fun y => (φ y : ℂ))
          (Complex.ofRealCLM.comp (fderiv ℝ φ x)) x :=
        Complex.ofRealCLM.hasFDerivAt.comp x (hφ_cd.differentiable (by norm_num) x).hasFDerivAt
      have hm := h1.mul h2
      change HasFDerivAt ψ _ x at hm
      rw [hm.fderiv]
      simp [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
      ring
    -- Match LHS real part
    have hL_eq : ∫ x : Vec d, Complex.reCLM (-(ψ x * fderiv ℝ (fun y => fderiv ℝ u y (stdBasis i)) x (stdBasis i))) =
        ∫ x : Vec d, -⟪u x, fderiv ℝ (fun y => fderiv ℝ u y (stdBasis i)) x (stdBasis i)⟫_ℝ * φ x := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Complex.reCLM_apply, ψ, Complex.neg_re]
      have h1 : (starRingEnd ℂ (u x) * (φ x : ℂ) * fderiv ℝ (fun y => fderiv ℝ u y (stdBasis i)) x (stdBasis i)).re =
          ⟪u x, fderiv ℝ (fun y => fderiv ℝ u y (stdBasis i)) x (stdBasis i)⟫_ℝ * φ x := by
        have hrew : starRingEnd ℂ (u x) * (φ x : ℂ) * fderiv ℝ (fun y => fderiv ℝ u y (stdBasis i)) x (stdBasis i) =
            (fderiv ℝ (fun y => fderiv ℝ u y (stdBasis i)) x (stdBasis i) * starRingEnd ℂ (u x)) * (φ x : ℂ) := by ring
        rw [hrew, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, ← Complex.inner]
      rw [h1]; ring
    -- Match RHS real part and perform second IBP on `(1/2) ∂_i(‖u‖²) ∂_i φ`
    have hR_split : ∫ x : Vec d, Complex.reCLM (fderiv ℝ ψ x (stdBasis i) * fderiv ℝ u x (stdBasis i)) =
        (∫ x : Vec d, ‖fderiv ℝ u x (stdBasis i)‖ ^ 2 * φ x) +
        (1 / 2) * ∫ x : Vec d, fderiv ℝ (fun y => ‖u y‖ ^ 2) x (stdBasis i) * fderiv ℝ φ x (stdBasis i) := by
      have hiA : Integrable (fun x : Vec d => ‖fderiv ℝ u x (stdBasis i)‖ ^ 2 * φ x) volume := by
        have hcontA : Continuous (fun x : Vec d => ‖fderiv ℝ u x (stdBasis i)‖ ^ 2 * φ x) :=
          ((hdu_cd i).continuous.norm.pow 2).mul hφ_cd.continuous
        have hcsA : HasCompactSupport (fun x : Vec d => ‖fderiv ℝ u x (stdBasis i)‖ ^ 2 * φ x) :=
          HasCompactSupport.of_support_subset_isCompact (hdu_cs i) fun x hx => by
            rw [Function.mem_support] at hx
            exact subset_tsupport (fun y => fderiv ℝ u y (stdBasis i)) fun h0 => hx (by simp [h0])
        exact hcontA.integrable_of_hasCompactSupport hcsA
      have hiB : Integrable (fun x : Vec d => (1 / 2 : ℝ) * (fderiv ℝ (fun y => ‖u y‖ ^ 2) x (stdBasis i) *
          fderiv ℝ φ x (stdBasis i))) volume := by
        have hdusq_cont : Continuous (fun x => fderiv ℝ (fun y => ‖u y‖ ^ 2) x (stdBasis i)) :=
          (hu_sq_cd.continuous_fderiv (by simp)).clm_apply continuous_const
        have hdusq_cs : HasCompactSupport (fun x => fderiv ℝ (fun y => ‖u y‖ ^ 2) x (stdBasis i)) :=
          (hu_sq_cs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℝ => L (stdBasis i)) (by simp)
        have hdφ_cont : Continuous (fun x => fderiv ℝ φ x (stdBasis i)) :=
          (hφ_cd.continuous_fderiv (by norm_num)).clm_apply continuous_const
        exact ((hdusq_cont.mul hdφ_cont).integrable_of_hasCompactSupport hdusq_cs.mul_right).const_mul (1 / 2)
      rw [← integral_const_mul, ← integral_add hiA hiB]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Complex.reCLM_apply, hdψ_eq x, add_mul, Complex.add_re]
      have hterm1 : (starRingEnd ℂ (fderiv ℝ u x (stdBasis i)) * (φ x : ℂ) * fderiv ℝ u x (stdBasis i)).re =
          ‖fderiv ℝ u x (stdBasis i)‖ ^ 2 * φ x := by
        have hrew : starRingEnd ℂ (fderiv ℝ u x (stdBasis i)) * (φ x : ℂ) * fderiv ℝ u x (stdBasis i) =
            ((‖fderiv ℝ u x (stdBasis i)‖ ^ 2 : ℝ) : ℂ) * (φ x : ℂ) := by
          have hc : starRingEnd ℂ (fderiv ℝ u x (stdBasis i)) * fderiv ℝ u x (stdBasis i) =
              ((‖fderiv ℝ u x (stdBasis i)‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.conj_mul', Complex.ofReal_pow]
          calc starRingEnd ℂ (fderiv ℝ u x (stdBasis i)) * (φ x : ℂ) * fderiv ℝ u x (stdBasis i)
              = (starRingEnd ℂ (fderiv ℝ u x (stdBasis i)) * fderiv ℝ u x (stdBasis i)) * (φ x : ℂ) := by ring
            _ = _ := by rw [hc]
        rw [hrew, ← Complex.ofReal_mul, Complex.ofReal_re]
      have hterm2 : (starRingEnd ℂ (u x) * (fderiv ℝ φ x (stdBasis i) : ℂ) * fderiv ℝ u x (stdBasis i)).re =
          (1 / 2) * (fderiv ℝ (fun y => ‖u y‖ ^ 2) x (stdBasis i) * fderiv ℝ φ x (stdBasis i)) := by
        have hrew : starRingEnd ℂ (u x) * (fderiv ℝ φ x (stdBasis i) : ℂ) * fderiv ℝ u x (stdBasis i) =
            (fderiv ℝ u x (stdBasis i) * starRingEnd ℂ (u x)) * (fderiv ℝ φ x (stdBasis i) : ℂ) := by ring
        rw [hrew, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, ← Complex.inner]
        have hfd := (hasFDerivAt_norm_sq_comp (hu1.differentiable (by simp) x)).fderiv
        rw [hfd]
        simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]
        ring
      rw [hterm1, hterm2]
    -- Second IBP: `∫ (∂_i ‖u‖²) * (∂_i φ) = -∫ ‖u‖² * (∂_i² φ)`
    have hibp2 : ∫ x : Vec d, fderiv ℝ (fun y => ‖u y‖ ^ 2) x (stdBasis i) * fderiv ℝ φ x (stdBasis i) =
        -∫ x : Vec d, ‖u x‖ ^ 2 * fderiv ℝ (fun y => fderiv ℝ φ y (stdBasis i)) x (stdBasis i) := by
      have hdφ_cd : ContDiff ℝ 1 (fun y => fderiv ℝ φ y (stdBasis i)) :=
        (ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).contDiff.comp (hφ_cd.fderiv_right (m := 1) (by norm_num))
      have hdusq_cont : Continuous (fun x => fderiv ℝ (fun y => ‖u y‖ ^ 2) x (stdBasis i)) :=
        (hu_sq_cd.continuous_fderiv (by simp)).clm_apply continuous_const
      have hdusq_cs : HasCompactSupport (fun x => fderiv ℝ (fun y => ‖u y‖ ^ 2) x (stdBasis i)) :=
        (hu_sq_cs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℝ => L (stdBasis i)) (by simp)
      have hd2φ_cont : Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ φ y (stdBasis i)) x (stdBasis i)) :=
        (hdφ_cd.continuous_fderiv (by simp)).clm_apply continuous_const
      have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
        (f := fun y => ‖u y‖ ^ 2) (g := fun y => fderiv ℝ φ y (stdBasis i)) (v := stdBasis i)
        ((hdusq_cont.mul hdφ_cd.continuous).integrable_of_hasCompactSupport hdusq_cs.mul_right)
        ((hu_sq_cd.continuous.mul hd2φ_cont).integrable_of_hasCompactSupport hu_sq_cs.mul_right)
        ((hu_sq_cd.continuous.mul hdφ_cd.continuous).integrable_of_hasCompactSupport hu_sq_cs.mul_right)
        (fun x _ => hu_sq_cd.differentiable (by simp) x)
        (fun x _ => hdφ_cd.differentiable (by simp) x)
      linarith
    rw [hL_eq, hR_split, hibp2] at hre
    linarith
  -- Sum `hibp1` over `i : Fin d` to obtain:
  -- `((d * (d - 4)) / 4) * ∫ ‖u‖² / w² ≤ ∫ (-⟪u, Δu⟫_ℝ) / w`
  have hmain_lower : ((d : ℝ) * ((d : ℝ) - 4) / 4) * ∫ x : Vec d, ‖u x‖ ^ 2 / (‖x‖ ^ 2 + a ^ 2) ^ 2 ≤
      ∫ x : Vec d, -⟪u x, laplacianC u x⟫_ℝ / (‖x‖ ^ 2 + a ^ 2) := by
    have hiL : ∀ i : Fin d, Integrable (fun x : Vec d =>
        -⟪u x, fderiv ℝ (fun y => fderiv ℝ u y (stdBasis i)) x (stdBasis i)⟫_ℝ * φ x) volume := fun i =>
      (((hu1.continuous.inner (hd2u_cont i)).neg).mul hφ_cd.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hcs fun x hx => by
          rw [Function.mem_support] at hx
          exact subset_tsupport u fun h0 => hx (by simp [h0]))
    have hiR1 : ∀ i : Fin d, Integrable (fun x : Vec d => ‖fderiv ℝ u x (stdBasis i)‖ ^ 2 * φ x) volume := fun i => by
      have hcontR1 : Continuous (fun x : Vec d => ‖fderiv ℝ u x (stdBasis i)‖ ^ 2 * φ x) :=
        ((hdu_cd i).continuous.norm.pow 2).mul hφ_cd.continuous
      have hcsR1 : HasCompactSupport (fun x : Vec d => ‖fderiv ℝ u x (stdBasis i)‖ ^ 2 * φ x) :=
        HasCompactSupport.of_support_subset_isCompact (hdu_cs i) fun x hx => by
          rw [Function.mem_support] at hx
          exact subset_tsupport (fun y => fderiv ℝ u y (stdBasis i)) fun h0 => hx (by simp [h0])
      exact hcontR1.integrable_of_hasCompactSupport hcsR1
    have hiR2 : ∀ i : Fin d, Integrable (fun x : Vec d =>
        ‖u x‖ ^ 2 * fderiv ℝ (fun y => fderiv ℝ φ y (stdBasis i)) x (stdBasis i)) volume := fun i => by
      have hdφ_cd : ContDiff ℝ 1 (fun y => fderiv ℝ φ y (stdBasis i)) :=
        (ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).contDiff.comp (hφ_cd.fderiv_right (m := 1) (by norm_num))
      exact (hu_sq_cd.continuous.mul ((hdφ_cd.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
        hu_sq_cs.mul_right
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => hibp1 i
    rw [← integral_finsetSum Finset.univ fun i _ => hiL i, Finset.sum_sub_distrib,
      ← integral_finsetSum Finset.univ fun i _ => hiR1 i, ← Finset.mul_sum,
      ← integral_finsetSum Finset.univ fun i _ => hiR2 i] at hsum
    have hLHS_eq : ∫ x : Vec d, ∑ i : Fin d,
          -⟪u x, fderiv ℝ (fun y => fderiv ℝ u y (stdBasis i)) x (stdBasis i)⟫_ℝ * φ x =
        ∫ x : Vec d, -⟪u x, laplacianC u x⟫_ℝ / (‖x‖ ^ 2 + a ^ 2) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [← Finset.sum_mul, Finset.sum_neg_distrib, ← inner_sum]
      simp [laplacianC, φ, div_eq_mul_inv]
    have hR1_eq : ∫ x : Vec d, ∑ i : Fin d, ‖fderiv ℝ u x (stdBasis i)‖ ^ 2 * φ x =
        ∫ x : Vec d, ‖gradCComplex u x‖ ^ 2 / (‖x‖ ^ 2 + a ^ 2) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [← Finset.sum_mul, show ∑ i : Fin d, ‖fderiv ℝ u x (stdBasis i)‖ ^ 2 = ‖gradCComplex u x‖ ^ 2 by
        rw [EuclideanSpace.norm_sq_eq]; rfl]
      simp [φ, div_eq_mul_inv]
    have hR2_le : -((1 / 2) * ∫ x : Vec d, ∑ i : Fin d, ‖u x‖ ^ 2 *
          fderiv ℝ (fun y => fderiv ℝ φ y (stdBasis i)) x (stdBasis i)) ≥
        ((d : ℝ) - 4) * ∫ x : Vec d, ‖u x‖ ^ 2 / (‖x‖ ^ 2 + a ^ 2) ^ 2 := by
      have hi_target : Integrable (fun x : Vec d => ((d : ℝ) - 4) * (‖u x‖ ^ 2 / (‖x‖ ^ 2 + a ^ 2) ^ 2)) volume :=
        (continuous_const.mul ((hu_sq_cd.continuous).div (((continuous_norm.pow 2).add continuous_const).pow 2)
          fun x => (pow_pos (hw_pos x) 2).ne')).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hcs fun x hx => by
            rw [Function.mem_support] at hx
            exact subset_tsupport u fun h0 => hx (by simp [h0]))
      have hi_neg : Integrable (fun x : Vec d => -(1 / 2) * ∑ i : Fin d, ‖u x‖ ^ 2 *
          fderiv ℝ (fun y => fderiv ℝ φ y (stdBasis i)) x (stdBasis i)) volume :=
        (integrable_finsetSum Finset.univ fun i _ => hiR2 i).const_mul (-(1 / 2))
      have hmono : ∫ x : Vec d, ((d : ℝ) - 4) * (‖u x‖ ^ 2 / (‖x‖ ^ 2 + a ^ 2) ^ 2) ≤
          ∫ x : Vec d, -(1 / 2) * ∑ i : Fin d, ‖u x‖ ^ 2 *
            fderiv ℝ (fun y => fderiv ℝ φ y (stdBasis i)) x (stdBasis i) := by
        refine integral_mono hi_target hi_neg fun x => ?_
        rw [← Finset.mul_sum, hφ_lap x]
        have hpos3 : 0 ≤ 4 * a ^ 2 * ‖u x‖ ^ 2 / (‖x‖ ^ 2 + a ^ 2) ^ 3 := by positivity
        have halg : -(1 / 2) * (‖u x‖ ^ 2 * (-2 * ((d : ℝ) - 4) / (‖x‖ ^ 2 + a ^ 2) ^ 2 -
            8 * a ^ 2 / (‖x‖ ^ 2 + a ^ 2) ^ 3)) =
            ((d : ℝ) - 4) * (‖u x‖ ^ 2 / (‖x‖ ^ 2 + a ^ 2) ^ 2) +
            4 * a ^ 2 * ‖u x‖ ^ 2 / (‖x‖ ^ 2 + a ^ 2) ^ 3 := by ring
        linarith
      rw [integral_const_mul, integral_const_mul] at hmono
      linarith
    have hwh := lifted_weighted_hardy_contDiff hd ha hu1 hcs
    have halg_const : (((d : ℝ) - 4) / 2) ^ 2 + ((d : ℝ) - 4) = (d : ℝ) * ((d : ℝ) - 4) / 4 := by ring
    rw [hLHS_eq, hR1_eq] at hsum
    nlinarith
  -- Cauchy–Schwarz: `(∫ -⟪u, Δu⟫_ℝ / w)² ≤ (∫ ‖u‖² / w²) * (∫ ‖Δu‖²)`
  set Iu : ℝ := ∫ x : Vec d, ‖u x‖ ^ 2 / (‖x‖ ^ 2 + a ^ 2) ^ 2
  set IL : ℝ := ∫ x : Vec d, ‖laplacianC u x‖ ^ 2
  have hIu_nn : 0 ≤ Iu := integral_nonneg fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hIL_nn : 0 ≤ IL := integral_nonneg fun _ => sq_nonneg _
  have hcs_rellich : (∫ x : Vec d, -⟪u x, laplacianC u x⟫_ℝ / (‖x‖ ^ 2 + a ^ 2)) ^ 2 ≤ Iu * IL := by
    have hlap_cont : Continuous (laplacianC u) := continuous_finsetSum Finset.univ fun i _ => hd2u_cont i
    have hlap_cs : HasCompactSupport (laplacianC u) := by
      refine HasCompactSupport.of_support_subset_isCompact (hcs.fderiv (𝕜 := ℝ)) fun x hx => ?_
      rw [Function.mem_support] at hx
      have hsub : ∀ i : Fin d, x ∉ tsupport (fun y => fderiv ℝ u y (stdBasis i)) →
          fderiv ℝ (fun y => fderiv ℝ u y (stdBasis i)) x (stdBasis i) = 0 := fun i hi => by
        have h := image_eq_zero_of_notMem_tsupport (f := fderiv ℝ (fun y => fderiv ℝ u y (stdBasis i)))
          (fun hm => hi (tsupport_fderiv_subset ℝ hm))
        simp [h]
      by_contra hnot
      apply hx
      unfold laplacianC
      refine Finset.sum_eq_zero fun i _ => hsub i fun hm => hnot ?_
      exact (tsupport_comp_subset (g := fun L : Vec d →L[ℝ] ℂ => L (stdBasis i)) (by simp) (fderiv ℝ u)) hm
    have hA_int : Integrable (fun x : Vec d => ‖u x‖ ^ 2 / (‖x‖ ^ 2 + a ^ 2) ^ 2) volume :=
      ((hu_sq_cd.continuous).div (((continuous_norm.pow 2).add continuous_const).pow 2)
        fun x => (pow_pos (hw_pos x) 2).ne').integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hcs fun x hx => by
          rw [Function.mem_support] at hx
          exact subset_tsupport u fun h0 => hx (by simp [h0]))
    have hB_int : Integrable (fun x : Vec d => ‖laplacianC u x‖ ^ 2) volume := by
      have hcontB : Continuous (fun x : Vec d => ‖laplacianC u x‖ ^ 2) := hlap_cont.norm.pow 2
      have hcsB : HasCompactSupport (fun x : Vec d => ‖laplacianC u x‖ ^ 2) :=
        HasCompactSupport.of_support_subset_isCompact hlap_cs fun x hx => by
          rw [Function.mem_support] at hx
          exact subset_tsupport (laplacianC u) fun h0 => hx (by simp [h0])
      exact hcontB.integrable_of_hasCompactSupport hcsB
    have hC_int : Integrable (fun x : Vec d => ‖u x‖ / (‖x‖ ^ 2 + a ^ 2) * ‖laplacianC u x‖) volume :=
      (((hu1.continuous.norm).div ((continuous_norm.pow 2).add continuous_const) fun x => (hw_pos x).ne').mul
        hlap_cont.norm).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hcs fun x hx => by
          rw [Function.mem_support] at hx
          exact subset_tsupport u fun h0 => hx (by simp [h0]))
    have htri_int : Integrable (fun x : Vec d => -⟪u x, laplacianC u x⟫_ℝ / (‖x‖ ^ 2 + a ^ 2)) volume :=
      (((hu1.continuous.inner hlap_cont).neg).div ((continuous_norm.pow 2).add continuous_const)
        fun x => (hw_pos x).ne').integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hcs fun x hx => by
          rw [Function.mem_support] at hx
          exact subset_tsupport u fun h0 => hx (by simp [h0]))
    have htri : ∫ x : Vec d, -⟪u x, laplacianC u x⟫_ℝ / (‖x‖ ^ 2 + a ^ 2) ≤
        ∫ x : Vec d, ‖u x‖ / (‖x‖ ^ 2 + a ^ 2) * ‖laplacianC u x‖ := by
      refine integral_mono htri_int hC_int fun x => ?_
      have h1 : -⟪u x, laplacianC u x⟫_ℝ ≤ ‖u x‖ * ‖laplacianC u x‖ :=
        (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h1 (hw_pos x).le
    set C : ℝ := ∫ x : Vec d, ‖u x‖ / (‖x‖ ^ 2 + a ^ 2) * ‖laplacianC u x‖
    have hC_sq : C ^ 2 ≤ Iu * IL := by
      rcases hIu_nn.eq_or_lt with h0 | hpos
      · have hae : (fun x : Vec d => ‖u x‖ ^ 2 / (‖x‖ ^ 2 + a ^ 2) ^ 2) =ᵐ[volume] 0 :=
          (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _))
            hA_int).mp h0.symm
        have hC0 : C = 0 := by
          refine integral_eq_zero_of_ae ?_
          filter_upwards [hae] with x hx
          have hu0 : ‖u x‖ = 0 := by
            have h1 : ‖u x‖ ^ 2 = 0 := (div_eq_zero_iff.mp hx).resolve_right (pow_pos (hw_pos x) 2).ne'
            exact sq_eq_zero_iff.mp h1
          simp [hu0]
        simp [hC0, ← h0]
      · have hq : 0 ≤ ∫ x : Vec d, ((C / Iu) * (‖u x‖ / (‖x‖ ^ 2 + a ^ 2)) - ‖laplacianC u x‖) ^ 2 :=
          integral_nonneg fun _ => sq_nonneg _
        have hexp : (fun x : Vec d => ((C / Iu) * (‖u x‖ / (‖x‖ ^ 2 + a ^ 2)) - ‖laplacianC u x‖) ^ 2) =
            fun x => ((C / Iu) ^ 2 * (‖u x‖ ^ 2 / (‖x‖ ^ 2 + a ^ 2) ^ 2) -
              2 * (C / Iu) * (‖u x‖ / (‖x‖ ^ 2 + a ^ 2) * ‖laplacianC u x‖)) + ‖laplacianC u x‖ ^ 2 := by
          ext x; field_simp [(hw_pos x).ne', hpos.ne']; ring
        have hsub1 : Integrable (fun x : Vec d =>
            (C / Iu) ^ 2 * (‖u x‖ ^ 2 / (‖x‖ ^ 2 + a ^ 2) ^ 2) -
              2 * (C / Iu) * (‖u x‖ / (‖x‖ ^ 2 + a ^ 2) * ‖laplacianC u x‖)) volume :=
          (hA_int.const_mul _).sub (hC_int.const_mul _)
        rw [hexp, integral_add hsub1 hB_int, integral_sub (hA_int.const_mul _) (hC_int.const_mul _),
          integral_const_mul, integral_const_mul] at hq
        have hmul := mul_nonneg hpos.le hq
        have halg : Iu * ((C / Iu) ^ 2 * Iu - 2 * (C / Iu) * C + IL) = Iu * IL - C ^ 2 := by
          field_simp [hpos.ne']; ring
        linarith
    have hlow_nn : 0 ≤ ∫ x : Vec d, -⟪u x, laplacianC u x⟫_ℝ / (‖x‖ ^ 2 + a ^ 2) :=
      le_trans (mul_nonneg (by nlinarith) hIu_nn) hmain_lower
    exact (pow_le_pow_left₀ hlow_nn htri 2).trans hC_sq
  -- Cancel `Iu`!
  rcases hIu_nn.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact hIL_nn
  · have hconst_nn : 0 ≤ (d : ℝ) * ((d : ℝ) - 4) / 4 := by nlinarith
    have hsq : (((d : ℝ) * ((d : ℝ) - 4) / 4) * Iu) ^ 2 ≤ Iu * IL :=
      (pow_le_pow_left₀ (mul_nonneg hconst_nn hIu_nn) hmain_lower 2).trans hcs_rellich
    have hrew : (((d : ℝ) * ((d : ℝ) - 4) / 4) * Iu) ^ 2 =
        Iu * (((d : ℝ) * ((d : ℝ) - 4) / 4) ^ 2 * Iu) := by ring
    rw [hrew] at hsq
    exact le_of_mul_le_mul_left hsq hpos

/-- **Sharp Classical Rellich Inequality** (`d ≥ 5`, `u ∈ C²_c(ℝ^d; ℂ)`):
`‖u(x)‖² / ‖x‖⁴` is integrable and `(d (d - 4) / 4)² ∫ ‖u x‖² / ‖x‖⁴ ≤ ∫ ‖Δu x‖²`. -/
theorem rellich_inequality_contDiff {d : ℕ} (hd : 5 ≤ d)
    {u : Vec d → ℂ} (hu : ContDiff ℝ 2 u) (hcs : HasCompactSupport u) :
    Integrable (fun x : Vec d => ‖u x‖ ^ 2 / ‖x‖ ^ 4) volume ∧
      ((d : ℝ) * ((d : ℝ) - 4) / 4) ^ 2 * ∫ x : Vec d, ‖u x‖ ^ 2 / ‖x‖ ^ 4 ≤
        ∫ x : Vec d, ‖laplacianC u x‖ ^ 2 := by
  have hdR : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hc_pos : 0 < ((d : ℝ) * ((d : ℝ) - 4) / 4) ^ 2 := by
    have h1 : 0 < (d : ℝ) * ((d : ℝ) - 4) / 4 := by nlinarith
    positivity
  let a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ha_pos : ∀ n, 0 < a n := fun n => by dsimp only [a]; positivity
  let fn : ℕ → Vec d → ENNReal := fun n x => ENNReal.ofReal (‖u x‖ ^ 2 / (‖x‖ ^ 2 + (a n) ^ 2) ^ 2)
  let f : Vec d → ENNReal := fun x => ENNReal.ofReal (‖u x‖ ^ 2 / ‖x‖ ^ 4)
  have hfn_meas : ∀ n, AEMeasurable (fn n) volume := fun n =>
    ((hu.continuous.norm.pow 2).div (((continuous_norm.pow 2).add continuous_const).pow 2)
      fun x => (by positivity : 0 < (‖x‖ ^ 2 + (a n) ^ 2) ^ 2).ne').aemeasurable.ennreal_ofReal
  have hf_meas : AEStronglyMeasurable (fun x : Vec d => ‖u x‖ ^ 2 / ‖x‖ ^ 4) volume := by
    simp_rw [div_eq_mul_inv]
    exact (hu.continuous.norm.pow 2).aestronglyMeasurable.mul
      ((continuous_norm.pow 4).measurable.inv.aestronglyMeasurable)
  have hae_ne0 : ∀ᵐ x : Vec d ∂volume, x ≠ 0 := by
    rw [ae_iff]
    have hset : {x : Vec d | ¬x ≠ 0} = ({0} : Set (Vec d)) := by ext x; simp
    rw [hset]
    exact volume_singleton_zero_eq_zero (by omega)
  have hlim_ae : ∀ᵐ x : Vec d ∂volume, f x = liminf (fun n => fn n x) atTop := by
    filter_upwards [hae_ne0] with x hx
    have hx4 : 0 < ‖x‖ ^ 4 := pow_pos (norm_pos_iff.mpr hx) 4
    have hden : Tendsto (fun n => (‖x‖ ^ 2 + (a n) ^ 2) ^ 2) atTop (𝓝 (‖x‖ ^ 4)) := by
      have h1 : Tendsto (fun n => ‖x‖ ^ 2 + (a n) ^ 2) atTop (𝓝 (‖x‖ ^ 2)) := by
        simpa only [zero_pow two_ne_zero, add_zero] using
          (tendsto_const_nhds (x := ‖x‖ ^ 2)).add (tendsto_one_div_add_atTop_nhds_zero_nat.pow 2)
      have h2 := h1.pow 2
      rwa [show (‖x‖ ^ 2) ^ 2 = ‖x‖ ^ 4 by ring] at h2
    have hq : Tendsto (fun n => ‖u x‖ ^ 2 / (‖x‖ ^ 2 + (a n) ^ 2) ^ 2) atTop (𝓝 (‖u x‖ ^ 2 / ‖x‖ ^ 4)) :=
      (tendsto_const_nhds (x := ‖u x‖ ^ 2)).div hden hx4.ne'
    exact ((ENNReal.continuous_ofReal.tendsto _).comp hq).liminf_eq.symm
  have hlin_n : ∀ n : ℕ, ENNReal.ofReal (((d : ℝ) * ((d : ℝ) - 4) / 4) ^ 2) * ∫⁻ x : Vec d, fn n x ≤
      ENNReal.ofReal (∫ x : Vec d, ‖laplacianC u x‖ ^ 2) := fun n => by
    have hint_n : Integrable (fun x : Vec d => ‖u x‖ ^ 2 / (‖x‖ ^ 2 + (a n) ^ 2) ^ 2) volume :=
      ((hu.continuous.norm.pow 2).div (((continuous_norm.pow 2).add continuous_const).pow 2)
        fun x => (by positivity : 0 < (‖x‖ ^ 2 + (a n) ^ 2) ^ 2).ne').integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hcs fun x hx => by
          rw [Function.mem_support] at hx
          exact subset_tsupport u fun h0 => hx (by simp [h0]))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_n (Eventually.of_forall fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _)),
      ← ENNReal.ofReal_mul hc_pos.le]
    exact ENNReal.ofReal_le_ofReal (lifted_rellich_contDiff hd (ha_pos n) hu hcs)
  have hfatou : ∫⁻ x : Vec d, f x ≤
      ENNReal.ofReal ((∫ x : Vec d, ‖laplacianC u x‖ ^ 2) / ((d : ℝ) * ((d : ℝ) - 4) / 4) ^ 2) := by
    rw [lintegral_congr_ae hlim_ae]
    refine (lintegral_liminf_le' hfn_meas).trans (liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_))
    have hne0 : ENNReal.ofReal (((d : ℝ) * ((d : ℝ) - 4) / 4) ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
    have hnetop : ENNReal.ofReal (((d : ℝ) * ((d : ℝ) - 4) / 4) ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [ENNReal.ofReal_div_of_pos hc_pos, ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl hnetop), mul_comm]
    exact hlin_n n
  have hint_f : Integrable (fun x : Vec d => ‖u x‖ ^ 2 / ‖x‖ ^ 4) volume := by
    refine ⟨hf_meas, ?_⟩
    change ∫⁻ x : Vec d, ‖‖u x‖ ^ 2 / ‖x‖ ^ 4‖ₑ < ⊤
    have heq : ∫⁻ x : Vec d, ‖‖u x‖ ^ 2 / ‖x‖ ^ 4‖ₑ = ∫⁻ x : Vec d, f x :=
      lintegral_congr fun x => by
        rw [← ofReal_norm, Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) 4))]
    rw [heq]
    exact lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top
  refine ⟨hint_f, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint_f
    (Eventually.of_forall fun _ => div_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) 4))] at hfatou
  have hreal := (ENNReal.ofReal_le_ofReal_iff (div_nonneg (integral_nonneg fun _ => sq_nonneg _) hc_pos.le)).mp hfatou
  rwa [le_div_iff₀ hc_pos, mul_comm] at hreal

/-! ### 5. Punctured `C_c^∞(ℝ^d \ {0})` Density in `H²(ℝ^d)` for `d ≥ 5` -/

set_option maxHeartbeats 600000 in
/-- **Punctured Smooth Density in `H²` for `d ≥ 5`**:
Every `u ∈ C_c^∞(ℝ^d; ℂ)` (`d ≥ 5`) can be approximated simultaneously in `L²`, `∇L²`, and `ΔL²`
by a smooth compactly supported function `φ` vanishing identically in a neighborhood of `0`
(`0 ∉ tsupport φ`). -/
theorem exists_punctured_approx_H2 {d : ℕ} (hd : 5 ≤ d)
    {u : Vec d → ℂ} (hu : ContDiff ℝ ∞ u) (hcs : HasCompactSupport u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : Vec d → ℂ,
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (0 : Vec d) ∉ tsupport φ ∧
      (∫ x : Vec d, ‖φ x - u x‖ ^ 2 < ε) ∧
      (∫ x : Vec d, ‖gradCComplex φ x - gradCComplex u x‖ ^ 2 < ε) ∧
      (∫ x : Vec d, ‖laplacianC φ x - laplacianC u x‖ ^ 2 < ε) := by
  -- Fixed smooth cutoff `ψ = radialShell1 1 2`: `= 0` on `‖y‖ ≤ 1`, `= 1` on `‖y‖ ≥ 2`.
  let ψ : Vec d → ℝ := radialShell1 1 2
  have hψ_cd : ContDiff ℝ ∞ ψ := contDiff_radialShell1 zero_lt_one one_lt_two
  have hψ_01 : ∀ y : Vec d, 0 ≤ ψ y ∧ ψ y ≤ 1 := fun y =>
    ⟨eta1_nonneg _, eta1_le_one _⟩
  have hψ_eq1 : ∀ y : Vec d, 2 ≤ ‖y‖ → ψ y = 1 := fun y hy => radialShell1_of_norm_ge one_lt_two hy
  have hψ_eq0 : ∀ y : Vec d, ‖y‖ ≤ 1 → ψ y = 0 := fun y hy => radialShell1_of_norm_le one_lt_two hy
  -- Uniform bounds on `fderiv ℝ ψ` and `laplacianR ψ` (compactly supported in `closedBall 0 2`!)
  have hdψ_cs : HasCompactSupport (fderiv ℝ ψ) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec d) 2) fun y hy => ?_
    rw [Function.mem_support] at hy
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    have hev : ψ =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds y (sub_pos.mpr hgt)] with z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hzn : 2 ≤ ‖z‖ := by
        have htri : ‖y‖ ≤ ‖y - z‖ + ‖z‖ := by simpa [sub_add_cancel] using norm_add_le (y - z) z
        rw [norm_sub_rev] at htri; linarith
      exact hψ_eq1 z hzn
    exact hy (by rw [hev.fderiv_eq, fderiv_const_apply])
  obtain ⟨M₁, hM₁⟩ := (hψ_cd.continuous_fderiv (by simp)).bounded_above_of_compact_support hdψ_cs
  have hlapψ_cont : Continuous (laplacianR ψ) := by
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    have hi : ContDiff ℝ 1 (fun y => fderiv ℝ ψ y (stdBasis i)) :=
      (ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).contDiff.comp (hψ_cd.fderiv_right (m := 1) (by simp))
    exact (hi.continuous_fderiv (by simp)).clm_apply continuous_const
  have hlapψ_cs : HasCompactSupport (laplacianR ψ) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec d) 2) fun y hy => ?_
    rw [Function.mem_support] at hy
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    have hev : ∀ i : Fin d, (fun z => fderiv ℝ ψ z (stdBasis i)) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := fun i => by
      filter_upwards [Metric.ball_mem_nhds y (sub_pos.mpr hgt)] with z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hzn : 2 < ‖z‖ := by
        have htri : ‖y‖ ≤ ‖y - z‖ + ‖z‖ := by simpa [sub_add_cancel] using norm_add_le (y - z) z
        rw [norm_sub_rev] at htri; linarith
      have hev2 : ψ =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
        filter_upwards [Metric.ball_mem_nhds z (sub_pos.mpr hzn)] with w hw
        rw [Metric.mem_ball, dist_eq_norm] at hw
        have hwn : 2 ≤ ‖w‖ := by
          have htri : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by simpa [sub_add_cancel] using norm_add_le (z - w) w
          rw [norm_sub_rev] at htri; linarith
        exact hψ_eq1 w hwn
      simp [hev2.fderiv_eq, fderiv_const_apply]
    apply hy
    unfold laplacianR
    refine Finset.sum_eq_zero fun i _ => by rw [(hev i).fderiv_eq, fderiv_const_apply]; rfl
  obtain ⟨M₂, hM₂⟩ := hlapψ_cont.bounded_above_of_compact_support hlapψ_cs
  -- Uniform bounds on `u`, `gradCComplex u`, and `laplacianC u`
  obtain ⟨U₀, hU₀⟩ := hu.continuous.bounded_above_of_compact_support hcs
  have hgu_cont : Continuous (gradCComplex u) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d => ℂ)).comp
      (continuous_pi fun i => (hu.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hgu_cs : HasCompactSupport (gradCComplex u) := by
    refine HasCompactSupport.of_support_subset_isCompact (hcs.fderiv (𝕜 := ℝ)) fun x hx => ?_
    rw [Function.mem_support] at hx
    refine subset_tsupport (fderiv ℝ u) fun h0 => hx ?_
    ext i; simp [gradCComplex_apply, h0]
  obtain ⟨U₁, hU₁⟩ := hgu_cont.bounded_above_of_compact_support hgu_cs
  have hlapu_cont : Continuous (laplacianC u) := by
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    have hi : ContDiff ℝ 1 (fun y => fderiv ℝ u y (stdBasis i)) :=
      (ContinuousLinearMap.apply ℝ ℂ (stdBasis i)).contDiff.comp (hu.fderiv_right (m := 1) (by simp))
    exact (hi.continuous_fderiv (by simp)).clm_apply continuous_const
  have hlapu_cs : HasCompactSupport (laplacianC u) := by
    refine HasCompactSupport.of_support_subset_isCompact (hcs.fderiv (𝕜 := ℝ)) fun x hx => ?_
    rw [Function.mem_support] at hx
    by_contra hnot
    apply hx
    unfold laplacianC
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : fderiv ℝ (fun y => fderiv ℝ u y (stdBasis i)) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm => hnot
        ((tsupport_comp_subset (g := fun L : Vec d →L[ℝ] ℂ => L (stdBasis i)) (by simp) (fderiv ℝ u))
          (tsupport_fderiv_subset ℝ hm))
    simp [h0]
  obtain ⟨U₂, hU₂⟩ := hlapu_cont.bounded_above_of_compact_support hlapu_cs
  -- For any `r ∈ (0, 1]`, define `ψ_r(x) = ψ(r⁻¹ • x)` and `φ_r(x) = (ψ_r x : ℂ) * u x`.
  let ψr : ℝ → Vec d → ℝ := fun r x => ψ (r⁻¹ • x)
  let φr : ℝ → Vec d → ℂ := fun r x => (ψr r x : ℂ) * u x
  -- Volume of `closedBall 0 (2 * r)` scales as `V_d * (2 * r)^d`!
  let Vd : ℝ := (volume (Metric.closedBall (0 : Vec d) 1)).toReal
  have hvol_scale : ∀ {r : ℝ}, 0 < r → (volume (Metric.closedBall (0 : Vec d) (2 * r))).toReal =
      Vd * (2 * r) ^ d := fun {r} hr => by
    have h1 : Metric.closedBall (0 : Vec d) (2 * r) = (2 * r) • Metric.closedBall (0 : Vec d) 1 := by
      ext x
      simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_smul_set]
      constructor
      · intro hx
        refine ⟨(2 * r)⁻¹ • x, ?_, smul_inv_smul₀ (by positivity) x⟩
        rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity), mul_one]
        exact hx
      · rintro ⟨y, hy, rfl⟩
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        nlinarith
    rw [h1, Measure.addHaar_smul, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), abs_of_pos (by positivity)]
    ring
  -- Master constant `K ≥ 0` bounding all three error integrands by `K * r^{-4}` on `closedBall 0 (2 * r)` for `r ∈ (0, 1]`!
  set K₀ : ℝ := (max U₀ 0) ^ 2
  set K₁ : ℝ := 2 * (max U₁ 0) ^ 2 + 2 * (d : ℝ) * (max M₁ 0) ^ 2 * (max U₀ 0) ^ 2
  set K₂ : ℝ := 3 * (max U₂ 0) ^ 2 + 12 * (d : ℝ) * (max M₁ 0) ^ 2 * (max U₁ 0) ^ 2 +
    3 * (max M₂ 0) ^ 2 * (max U₀ 0) ^ 2
  set K : ℝ := max (max K₀ K₁) K₂ + 1
  have hK_pos : 0 < K := by
    have : 0 ≤ K₀ := sq_nonneg _
    have : K₀ ≤ max (max K₀ K₁) K₂ := (le_max_left _ _).trans (le_max_left _ _)
    dsimp only [K]; linarith
  have hVd_nn : 0 ≤ Vd := ENNReal.toReal_nonneg
  -- Since `d ≥ 5`, `(2 * r)^d * r^{-4} = 2^d * r^{d - 4} → 0` as `r ↓ 0`; pick explicit `r ∈ (0, 1]`!
  let r : ℝ := min 1 (ε / (2 * (K * Vd * (2 : ℝ) ^ d + 1)))
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hr_le1 : r ≤ 1 := min_le_left _ _
  have hr_small : K * (Vd * (2 * r) ^ d) * r⁻¹ ^ 4 < ε := by
    have hpow_le : (2 * r) ^ d * r⁻¹ ^ 4 ≤ (2 : ℝ) ^ d * r := by
      rw [mul_pow, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsplit : r ^ d = r ^ (d - 4) * r ^ 4 := by
        rw [← pow_add, show (d - 4) + 4 = d by omega]
      rw [hsplit, mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero 4 hr_pos.ne'), mul_one]
      have hge1 : 1 ≤ d - 4 := by omega
      have h1 : r ^ (d - 4) ≤ r ^ 1 := pow_le_pow_of_le_one hr_pos.le hr_le1 hge1
      simpa using h1
    have hr_bound : r ≤ ε / (2 * (K * Vd * (2 : ℝ) ^ d + 1)) := min_le_right _ _
    have hden_pos : 0 < K * Vd * (2 : ℝ) ^ d + 1 := by positivity
    calc K * (Vd * (2 * r) ^ d) * r⁻¹ ^ 4
        = K * Vd * ((2 * r) ^ d * r⁻¹ ^ 4) := by ring
      _ ≤ K * Vd * ((2 : ℝ) ^ d * r) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (K * Vd * (2 : ℝ) ^ d) * r := by ring
      _ ≤ (K * Vd * (2 : ℝ) ^ d) * (ε / (2 * (K * Vd * (2 : ℝ) ^ d + 1))) :=
          mul_le_mul_of_nonneg_left hr_bound (by positivity)
      _ < (K * Vd * (2 : ℝ) ^ d + 1) * (ε / (2 * (K * Vd * (2 : ℝ) ^ d + 1))) :=
          mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = ε / 2 := by field_simp [hden_pos.ne']
      _ < ε := half_lt_self hε
  -- Verify smoothness, compact support, `0 ∉ tsupport (φr r)`, and derivatives of `ψr r`
  have hψr_cd : ContDiff ℝ ∞ (ψr r) := hψ_cd.comp (contDiff_id.const_smul r⁻¹)
  have hφr_cd : ContDiff ℝ ∞ (φr r) := (Complex.ofRealCLM.contDiff.comp hψr_cd).mul hu
  have hφr_cs : HasCompactSupport (φr r) := hcs.mul_left
  have h0_not_mem : (0 : Vec d) ∉ tsupport (φr r) := by
    intro hmem
    have hdisj : Metric.ball (0 : Vec d) r ∩ Function.support (φr r) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Metric.mem_ball, dist_zero_right, Function.mem_support,
        Set.mem_empty_iff_false, iff_false, not_and, not_not]
      intro hx
      have hn : ‖r⁻¹ • x‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
          inv_mul_le_iff₀ hr_pos, mul_one]
        exact hx.le
      simp [φr, ψr, hψ_eq0 _ hn]
    have hnot : (0 : Vec d) ∉ closure (Function.support (φr r)) := by
      rw [Metric.mem_closure_iff]
      push Not
      refine ⟨r, hr_pos, fun y hy => ?_⟩
      by_contra hlt; push Not at hlt
      have : y ∈ Metric.ball (0 : Vec d) r ∩ Function.support (φr r) :=
        ⟨by simpa [Metric.mem_ball, dist_comm] using hlt, hy⟩
      rw [hdisj] at this; exact this
    exact hnot hmem
  have hψr_fd : ∀ x : Vec d, fderiv ℝ (ψr r) x = r⁻¹ • fderiv ℝ ψ (r⁻¹ • x) := fun x => by
    have h1 : HasFDerivAt (fun y : Vec d => r⁻¹ • y) (r⁻¹ • ContinuousLinearMap.id ℝ (Vec d)) x :=
      (hasFDerivAt_id x).const_smul r⁻¹
    have h2 := ((hψ_cd.differentiable (by simp)).differentiableAt (x := r⁻¹ • x)).hasFDerivAt.comp x h1
    change HasFDerivAt (ψr r) _ x at h2
    rw [h2.fderiv]
    ext v; simp
  have hψr_d2 : ∀ (x : Vec d) (i : Fin d),
      fderiv ℝ (fun y => fderiv ℝ (ψr r) y (stdBasis i)) x (stdBasis i) =
        r⁻¹ ^ 2 * fderiv ℝ (fun y => fderiv ℝ ψ y (stdBasis i)) (r⁻¹ • x) (stdBasis i) := fun x i => by
    have hfn : (fun y : Vec d => fderiv ℝ (ψr r) y (stdBasis i)) =
        fun y => r⁻¹ * fderiv ℝ ψ (r⁻¹ • y) (stdBasis i) := by
      ext y; rw [hψr_fd y]; simp
    rw [hfn]
    have hsc : HasFDerivAt (fun y : Vec d => r⁻¹ • y) (r⁻¹ • ContinuousLinearMap.id ℝ (Vec d)) x :=
      (hasFDerivAt_id x).const_smul r⁻¹
    have hi : ContDiff ℝ 1 (fun y => fderiv ℝ ψ y (stdBasis i)) :=
      (ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).contDiff.comp (hψ_cd.fderiv_right (m := 1) (by simp))
    have hcomp := ((hi.differentiable (by simp) (r⁻¹ • x)).hasFDerivAt.comp x hsc).const_mul r⁻¹
    change HasFDerivAt (fun y : Vec d => r⁻¹ * fderiv ℝ ψ (r⁻¹ • y) (stdBasis i)) _ x at hcomp
    rw [hcomp.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_eq_mul, map_smul]
    ring
  have hψr_lap : ∀ x : Vec d, laplacianR (ψr r) x = r⁻¹ ^ 2 * laplacianR ψ (r⁻¹ • x) := fun x => by
    unfold laplacianR
    simp_rw [hψr_d2 x]
    rw [← Finset.mul_sum]
  -- Support of all three errors lies in `closedBall 0 (2 * r)`
  have houtside : ∀ x : Vec d, 2 * r < ‖x‖ →
      (φr r x = u x) ∧ (gradCComplex (φr r) x = gradCComplex u x) ∧
      (laplacianC (φr r) x = laplacianC u x) := fun x hx => by
    have hev : φr r =ᶠ[𝓝 x] u := by
      filter_upwards [Metric.ball_mem_nhds x (sub_pos.mpr hx)] with y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have hyn : 2 * r ≤ ‖y‖ := by
        have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa [sub_add_cancel] using norm_add_le (x - y) y
        rw [norm_sub_rev] at htri; linarith
      have hsc : 2 ≤ ‖r⁻¹ • y‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), le_inv_mul_iff₀ hr_pos]
        linarith
      simp [φr, ψr, hψ_eq1 _ hsc]
    have hfd_ev : ∀ i : Fin d, (fun y => fderiv ℝ (φr r) y (stdBasis i)) =ᶠ[𝓝 x]
        fun y => fderiv ℝ u y (stdBasis i) := fun i => by
      filter_upwards [hev.fderiv (𝕜 := ℝ)] with y hy
      rw [hy]
    refine ⟨hev.eq_of_nhds, ?_, ?_⟩
    · ext i; simp [gradCComplex_apply, hev.fderiv_eq]
    · unfold laplacianC
      refine Finset.sum_congr rfl fun i _ => by rw [(hfd_ev i).fderiv_eq]
  -- Helper: bound any continuous error `E ≥ 0` supported in `closedBall 0 (2 * r)` with `E x ≤ B`
  have hint_ball_le : ∀ {E : Vec d → ℝ}, Continuous E → (∀ x, 0 ≤ E x) →
      (∀ x, 2 * r < ‖x‖ → E x = 0) → {B : ℝ} → (0 ≤ B) → (∀ x, E x ≤ B) →
      ∫ x : Vec d, E x ≤ B * (Vd * (2 * r) ^ d) := fun {E} hEc hEnn hEout {B} hBnn hEbd => by
    have hEcs : HasCompactSupport E := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec d) (2 * r)) fun x hx => ?_
      rw [Function.mem_support] at hx
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; push Not at hgt; exact hx (hEout x hgt)
    have hset : ∫ x : Vec d, E x = ∫ x in Metric.closedBall (0 : Vec d) (2 * r), E x := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      exact hEout x hx
    rw [hset]
    have hconst : ∫ _x in Metric.closedBall (0 : Vec d) (2 * r), B = B * (Vd * (2 * r) ^ d) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol_scale hr_pos, mul_comm]
    rw [← hconst]
    exact setIntegral_mono_on (hEc.integrable_of_hasCompactSupport hEcs).integrableOn
      (integrableOn_const (by simp [measure_closedBall_lt_top.ne])) measurableSet_closedBall fun x _ => hEbd x
  have hr_inv_ge1 : 1 ≤ r⁻¹ := one_le_inv₀ hr_pos |>.mpr hr_le1
  have hr_inv_pow : 1 ≤ r⁻¹ ^ 2 ∧ r⁻¹ ^ 2 ≤ r⁻¹ ^ 4 :=
    ⟨one_le_pow₀ hr_inv_ge1, by nlinarith [sq_nonneg (r⁻¹ ^ 2 - 1), sq_nonneg (r⁻¹ - 1)]⟩
  refine ⟨φr r, hφr_cd, hφr_cs, h0_not_mem, ?_, ?_, ?_⟩
  · -- (1) `L²` error
    have hbd : ∀ x : Vec d, ‖φr r x - u x‖ ^ 2 ≤ K * r⁻¹ ^ 4 := fun x => by
      have heq : φr r x - u x = (((ψr r x - 1 : ℝ) : ℂ)) * u x := by simp only [φr]; push_cast; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      have h1 : |ψr r x - 1| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [(hψ_01 (r⁻¹ • x)).1, (hψ_01 (r⁻¹ • x)).2]
      have h2 : ‖u x‖ ≤ max U₀ 0 := (hU₀ x).trans (le_max_left _ _)
      have h3 : |ψr r x - 1| ^ 2 * ‖u x‖ ^ 2 ≤ K₀ := by
        dsimp only [K₀]
        have ha1 : |ψr r x - 1| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (ψr r x - 1)]
        have ha2 : ‖u x‖ ^ 2 ≤ (max U₀ 0) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        nlinarith [sq_nonneg ‖u x‖]
      have h4 : K₀ ≤ K := by
        have : K₀ ≤ max (max K₀ K₁) K₂ := (le_max_left _ _).trans (le_max_left _ _)
        dsimp only [K]; linarith
      nlinarith [hr_inv_pow.1, hr_inv_pow.2]
    have h1 := hint_ball_le (E := fun x => ‖φr r x - u x‖ ^ 2)
      ((hφr_cd.continuous.sub hu.continuous).norm.pow 2)
      (fun _ => sq_nonneg _) (fun x hx => by rw [(houtside x hx).1]; simp) (by positivity) hbd
    exact lt_of_le_of_lt (by linarith : ∫ x, ‖φr r x - u x‖ ^ 2 ≤ K * (Vd * (2 * r) ^ d) * r⁻¹ ^ 4) hr_small
  · -- (2) `∇L²` error
    have hgφ_cont : Continuous (gradCComplex (φr r)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin d => ℂ)).comp
        (continuous_pi fun i => (hφr_cd.continuous_fderiv (by simp)).clm_apply continuous_const)
    have hbd : ∀ x : Vec d, ‖gradCComplex (φr r) x - gradCComplex u x‖ ^ 2 ≤ K * r⁻¹ ^ 4 := fun x => by
      have hdiff_i : ∀ i : Fin d, gradCComplex (φr r) x i - gradCComplex u x i =
          (((ψr r x - 1 : ℝ) : ℂ)) * fderiv ℝ u x (stdBasis i) +
          (fderiv ℝ (ψr r) x (stdBasis i) : ℂ) * u x := fun i => by
        have h1 : HasFDerivAt (fun y => (ψr r y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ (ψr r) x)) x :=
          Complex.ofRealCLM.hasFDerivAt.comp x ((hψr_cd.differentiable (by simp) x).hasFDerivAt)
        have h2 : HasFDerivAt u (fderiv ℝ u x) x := (hu.differentiable (by simp) x).hasFDerivAt
        have hm := h1.mul h2
        change HasFDerivAt (φr r) _ x at hm
        simp only [gradCComplex_apply, hm.fderiv, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
          Complex.ofRealCLM_apply, smul_eq_mul]
        push_cast; ring
      have hdiff_vec : gradCComplex (φr r) x - gradCComplex u x =
          (((ψr r x - 1 : ℝ) : ℂ)) • gradCComplex u x + u x • gradC (ψr r) x := by
        ext i
        rw [PiLp.sub_apply, hdiff_i i]
        simp only [PiLp.add_apply, PiLp.smul_apply, gradCComplex_apply, gradC_apply, smul_eq_mul]
        ring
      rw [hdiff_vec]
      have htri := norm_add_le (((ψr r x - 1 : ℝ) : ℂ) • gradCComplex u x) (u x • gradC (ψr r) x)
      have hsq_tri : ‖((ψr r x - 1 : ℝ) : ℂ) • gradCComplex u x + u x • gradC (ψr r) x‖ ^ 2 ≤
          2 * ‖((ψr r x - 1 : ℝ) : ℂ) • gradCComplex u x‖ ^ 2 + 2 * ‖u x • gradC (ψr r) x‖ ^ 2 := by
        nlinarith [sq_nonneg (‖((ψr r x - 1 : ℝ) : ℂ) • gradCComplex u x‖ - ‖u x • gradC (ψr r) x‖),
          norm_nonneg (((ψr r x - 1 : ℝ) : ℂ) • gradCComplex u x + u x • gradC (ψr r) x)]
      have h1 : ‖((ψr r x - 1 : ℝ) : ℂ) • gradCComplex u x‖ ^ 2 ≤ (max U₁ 0) ^ 2 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
        have ha1 : |ψr r x - 1| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith [(hψ_01 (r⁻¹ • x)).1, (hψ_01 (r⁻¹ • x)).2]
        have ha1sq : |ψr r x - 1| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (ψr r x - 1)]
        have hu1 : ‖gradCComplex u x‖ ^ 2 ≤ (max U₁ 0) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((hU₁ x).trans (le_max_left _ _)) 2
        nlinarith [sq_nonneg ‖gradCComplex u x‖]
      have h2 : ‖u x • gradC (ψr r) x‖ ^ 2 ≤
          (d : ℝ) * (max M₁ 0) ^ 2 * (max U₀ 0) ^ 2 * r⁻¹ ^ 2 := by
        rw [norm_smul, mul_pow]
        have hfd_bd : ‖fderiv ℝ (ψr r) x‖ ≤ r⁻¹ * max M₁ 0 := by
          rw [hψr_fd x, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
          exact mul_le_mul_of_nonneg_left ((hM₁ (r⁻¹ • x)).trans (le_max_left _ _)) (inv_nonneg.mpr hr_pos.le)
        have hgc_sq : ‖gradC (ψr r) x‖ ^ 2 ≤ (d : ℝ) * (max M₁ 0) ^ 2 * r⁻¹ ^ 2 := by
          have hgc := (norm_gradC_le (ψr r) x).trans
            (mul_le_mul_of_nonneg_left hfd_bd (Real.sqrt_nonneg _))
          have hsq := pow_le_pow_left₀ (norm_nonneg _) hgc 2
          rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)] at hsq
          linarith
        have hu0_sq : ‖u x‖ ^ 2 ≤ (max U₀ 0) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((hU₀ x).trans (le_max_left _ _)) 2
        have hmul := mul_le_mul hu0_sq hgc_sq (sq_nonneg _) (sq_nonneg _)
        linarith
      have h3 : 2 * (max U₁ 0) ^ 2 + 2 * ((d : ℝ) * (max M₁ 0) ^ 2 * (max U₀ 0) ^ 2 * r⁻¹ ^ 2) ≤
          K₁ * r⁻¹ ^ 4 := by
        dsimp only [K₁]
        have hnnA : 0 ≤ 2 * (max U₁ 0) ^ 2 := by positivity
        have hnnB : 0 ≤ 2 * (d : ℝ) * (max M₁ 0) ^ 2 * (max U₀ 0) ^ 2 := by positivity
        nlinarith [hr_inv_pow.1, hr_inv_pow.2]
      have h4 : K₁ ≤ K := by
        have : K₁ ≤ max (max K₀ K₁) K₂ := (le_max_right _ _).trans (le_max_left _ _)
        dsimp only [K]; linarith
      nlinarith [sq_nonneg (r⁻¹ ^ 2)]
    have h1 := hint_ball_le (E := fun x => ‖gradCComplex (φr r) x - gradCComplex u x‖ ^ 2)
      ((hgφ_cont.sub hgu_cont).norm.pow 2)
      (fun _ => sq_nonneg _) (fun x hx => by rw [(houtside x hx).2.1]; simp) (by positivity) hbd
    exact lt_of_le_of_lt (by linarith : ∫ x, ‖gradCComplex (φr r) x - gradCComplex u x‖ ^ 2 ≤
      K * (Vd * (2 * r) ^ d) * r⁻¹ ^ 4) hr_small
  · -- (3) `ΔL²` error
    have hlapφ_cont : Continuous (laplacianC (φr r)) := by
      refine continuous_finsetSum Finset.univ fun i _ => ?_
      have hi : ContDiff ℝ 1 (fun y => fderiv ℝ (φr r) y (stdBasis i)) :=
        (ContinuousLinearMap.apply ℝ ℂ (stdBasis i)).contDiff.comp (hφr_cd.fderiv_right (m := 1) (by simp))
      exact (hi.continuous_fderiv (by simp)).clm_apply continuous_const
    have hbd : ∀ x : Vec d, ‖laplacianC (φr r) x - laplacianC u x‖ ^ 2 ≤ K * r⁻¹ ^ 4 := fun x => by
      -- Leibniz rule for Laplacian: `Δ(ψ_r u) = ψ_r Δu + 2 ∑ ∂_i ψ_r ∂_i u + (Δψ_r) u`
      have hlap_leibniz : laplacianC (φr r) x - laplacianC u x =
          (((ψr r x - 1 : ℝ) : ℂ)) * laplacianC u x +
          2 * (∑ i : Fin d, (fderiv ℝ (ψr r) x (stdBasis i) : ℂ) * fderiv ℝ u x (stdBasis i)) +
          (laplacianR (ψr r) x : ℂ) * u x := by
        have hterm : ∀ i : Fin d,
            fderiv ℝ (fun y => fderiv ℝ (φr r) y (stdBasis i)) x (stdBasis i) =
              (ψr r x : ℂ) * fderiv ℝ (fun y => fderiv ℝ u y (stdBasis i)) x (stdBasis i) +
              2 * ((fderiv ℝ (ψr r) x (stdBasis i) : ℂ) * fderiv ℝ u x (stdBasis i)) +
              (fderiv ℝ (fun y => fderiv ℝ (ψr r) y (stdBasis i)) x (stdBasis i) : ℂ) * u x := fun i => by
          have h1_fn : (fun y : Vec d => fderiv ℝ (φr r) y (stdBasis i)) =
              fun y => (ψr r y : ℂ) * fderiv ℝ u y (stdBasis i) +
                (fderiv ℝ (ψr r) y (stdBasis i) : ℂ) * u y := by
            ext y
            have ha1 : HasFDerivAt (fun z => (ψr r z : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ (ψr r) y)) y :=
              Complex.ofRealCLM.hasFDerivAt.comp y ((hψr_cd.differentiable (by simp) y).hasFDerivAt)
            have ha2 : HasFDerivAt u (fderiv ℝ u y) y := (hu.differentiable (by simp) y).hasFDerivAt
            have hm := ha1.mul ha2
            change HasFDerivAt (φr r) _ y at hm
            rw [hm.fderiv]
            simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
            ring
          rw [h1_fn]
          have hA1 : HasFDerivAt (fun y => (ψr r y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ (ψr r) x)) x :=
            Complex.ofRealCLM.hasFDerivAt.comp x ((hψr_cd.differentiable (by simp) x).hasFDerivAt)
          have hdu_cd : ContDiff ℝ 1 (fun y => fderiv ℝ u y (stdBasis i)) :=
            (ContinuousLinearMap.apply ℝ ℂ (stdBasis i)).contDiff.comp (hu.fderiv_right (m := 1) (by simp))
          have hA2 : HasFDerivAt (fun y => fderiv ℝ u y (stdBasis i))
              (fderiv ℝ (fun y => fderiv ℝ u y (stdBasis i)) x) x :=
            (hdu_cd.differentiable (by simp) x).hasFDerivAt
          have hdψr_cd : ContDiff ℝ 1 (fun y => fderiv ℝ (ψr r) y (stdBasis i)) :=
            (ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).contDiff.comp (hψr_cd.fderiv_right (m := 1) (by simp))
          have hB1 : HasFDerivAt (fun y => (fderiv ℝ (ψr r) y (stdBasis i) : ℂ))
              (Complex.ofRealCLM.comp (fderiv ℝ (fun y => fderiv ℝ (ψr r) y (stdBasis i)) x)) x :=
            Complex.ofRealCLM.hasFDerivAt.comp x (hdψr_cd.differentiable (by simp) x).hasFDerivAt
          have hB2 : HasFDerivAt u (fderiv ℝ u x) x := (hu.differentiable (by simp) x).hasFDerivAt
          have hsum := (hA1.mul hA2).add (hB1.mul hB2)
          change HasFDerivAt (fun y => (ψr r y : ℂ) * fderiv ℝ u y (stdBasis i) +
              (fderiv ℝ (ψr r) y (stdBasis i) : ℂ) * u y) _ x at hsum
          rw [hsum.fderiv]
          simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
          ring
        unfold laplacianC laplacianR
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        push_cast; ring
      rw [hlap_leibniz]
      set T₁ := (((ψr r x - 1 : ℝ) : ℂ)) * laplacianC u x
      set T₂ := (2 : ℂ) * (∑ i : Fin d, (fderiv ℝ (ψr r) x (stdBasis i) : ℂ) * fderiv ℝ u x (stdBasis i))
      set T₃ := (laplacianR (ψr r) x : ℂ) * u x
      have htri3 : ‖T₁ + T₂ + T₃‖ ^ 2 ≤ 3 * ‖T₁‖ ^ 2 + 3 * ‖T₂‖ ^ 2 + 3 * ‖T₃‖ ^ 2 := by
        have ht : ‖T₁ + T₂ + T₃‖ ≤ ‖T₁‖ + ‖T₂‖ + ‖T₃‖ := by
          linarith [norm_add_le (T₁ + T₂) T₃, norm_add_le T₁ T₂]
        nlinarith [sq_nonneg (‖T₁‖ - ‖T₂‖), sq_nonneg (‖T₂‖ - ‖T₃‖), sq_nonneg (‖T₃‖ - ‖T₁‖),
          norm_nonneg (T₁ + T₂ + T₃)]
      have hT1 : ‖T₁‖ ^ 2 ≤ (max U₂ 0) ^ 2 := by
        dsimp only [T₁]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
        have ha1 : |ψr r x - 1| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith [(hψ_01 (r⁻¹ • x)).1, (hψ_01 (r⁻¹ • x)).2]
        have ha1sq : |ψr r x - 1| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (ψr r x - 1)]
        have hu2 : ‖laplacianC u x‖ ^ 2 ≤ (max U₂ 0) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((hU₂ x).trans (le_max_left _ _)) 2
        nlinarith [sq_nonneg ‖laplacianC u x‖]
      have hT2 : ‖T₂‖ ^ 2 ≤ 4 * (d : ℝ) * (max M₁ 0) ^ 2 * (max U₁ 0) ^ 2 * r⁻¹ ^ 2 := by
        dsimp only [T₂]
        rw [norm_mul, Complex.norm_ofNat, mul_pow]
        have hcs_sum : ‖∑ i : Fin d, (fderiv ℝ (ψr r) x (stdBasis i) : ℂ) * fderiv ℝ u x (stdBasis i)‖ ≤
            ‖gradC (ψr r) x‖ * ‖gradCComplex u x‖ := by
          have h1 : ‖∑ i : Fin d, (fderiv ℝ (ψr r) x (stdBasis i) : ℂ) * fderiv ℝ u x (stdBasis i)‖ =
              ‖⟪gradC (ψr r) x, gradCComplex u x⟫_ℂ‖ := by
            congr 1
            rw [PiLp.inner_apply]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [gradC_apply, gradCComplex_apply, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
          rw [h1]
          exact norm_inner_le_norm (gradC (ψr r) x) (gradCComplex u x)
        have hcs_sq := pow_le_pow_left₀ (norm_nonneg _) hcs_sum 2
        rw [mul_pow] at hcs_sq
        have hfd_bd : ‖fderiv ℝ (ψr r) x‖ ≤ r⁻¹ * max M₁ 0 := by
          rw [hψr_fd x, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
          exact mul_le_mul_of_nonneg_left ((hM₁ (r⁻¹ • x)).trans (le_max_left _ _)) (inv_nonneg.mpr hr_pos.le)
        have hgc_sq : ‖gradC (ψr r) x‖ ^ 2 ≤ (d : ℝ) * (max M₁ 0) ^ 2 * r⁻¹ ^ 2 := by
          have hgc := (norm_gradC_le (ψr r) x).trans
            (mul_le_mul_of_nonneg_left hfd_bd (Real.sqrt_nonneg _))
          have hsq := pow_le_pow_left₀ (norm_nonneg _) hgc 2
          rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)] at hsq
          linarith
        have hu1_sq : ‖gradCComplex u x‖ ^ 2 ≤ (max U₁ 0) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((hU₁ x).trans (le_max_left _ _)) 2
        have hmul := mul_le_mul hgc_sq hu1_sq (sq_nonneg _) (by positivity)
        nlinarith
      have hT3 : ‖T₃‖ ^ 2 ≤ (max M₂ 0) ^ 2 * (max U₀ 0) ^ 2 * r⁻¹ ^ 4 := by
        dsimp only [T₃]
        rw [norm_mul, Complex.norm_real, hψr_lap x, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (sq_nonneg r⁻¹), mul_pow, mul_pow]
        have hm2_abs : |laplacianR ψ (r⁻¹ • x)| ≤ M₂ := by
          simpa [Real.norm_eq_abs] using hM₂ (r⁻¹ • x)
        have hm2 : |laplacianR ψ (r⁻¹ • x)| ^ 2 ≤ (max M₂ 0) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hm2_abs.trans (le_max_left _ _)) 2
        have hu0 : ‖u x‖ ^ 2 ≤ (max U₀ 0) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((hU₀ x).trans (le_max_left _ _)) 2
        have hmul := mul_le_mul hm2 hu0 (sq_nonneg _) (sq_nonneg _)
        have hpow4 : (r⁻¹ ^ 2) ^ 2 = r⁻¹ ^ 4 := by ring
        rw [hpow4]
        nlinarith [sq_nonneg (r⁻¹ ^ 2)]
      have hsum_bd : 3 * (max U₂ 0) ^ 2 + 3 * (4 * (d : ℝ) * (max M₁ 0) ^ 2 * (max U₁ 0) ^ 2 * r⁻¹ ^ 2) +
          3 * ((max M₂ 0) ^ 2 * (max U₀ 0) ^ 2 * r⁻¹ ^ 4) ≤ K₂ * r⁻¹ ^ 4 := by
        dsimp only [K₂]
        have hnn1 : 0 ≤ 3 * (max U₂ 0) ^ 2 := by positivity
        have hnn2 : 0 ≤ 12 * (d : ℝ) * (max M₁ 0) ^ 2 * (max U₁ 0) ^ 2 := by positivity
        nlinarith [hr_inv_pow.1, hr_inv_pow.2]
      have h4 : K₂ ≤ K := by
        have : K₂ ≤ max (max K₀ K₁) K₂ := le_max_right _ _
        dsimp only [K]; linarith
      nlinarith [sq_nonneg (r⁻¹ ^ 2)]
    have h1 := hint_ball_le (E := fun x => ‖laplacianC (φr r) x - laplacianC u x‖ ^ 2)
      ((hlapφ_cont.sub hlapu_cont).norm.pow 2)
      (fun _ => sq_nonneg _) (fun x hx => by rw [(houtside x hx).2.2]; simp) (by positivity) hbd
    exact lt_of_le_of_lt (by linarith : ∫ x, ‖laplacianC (φr r) x - laplacianC u x‖ ^ 2 ≤
      K * (Vd * (2 * r) ^ d) * r⁻¹ ^ 4) hr_small

end PauliFierzUV.Foundations.Analysis
