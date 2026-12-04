import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PauliFierzUV.PaperI.AbstractBOAlg
import PauliFierzUV.PaperI.HardyFieldSpaceExt
import PauliFierzUV.PaperI.MatrixTraceBounds

/-!
# Paper I, Section 6.2–6.4: Vacuum separation (`lem:vacuum`) and abstract block Born–Oppenheimer (`thm:abstractBO`)

Paper I is arXiv:2610.34122. This module proves:
1. Directional 1D harmonic-oscillator lower bound on `C¹_c(E, ℂ)` via square completion and
   integration by parts, with no Fubini slicing or change of variables.
2. Parseval gradient identities across orthonormal decompositions `E = S_in ⊕ S_out` and
   mutually orthogonal block decompositions `S_in = ⨁_{Q ∈ P} S_Q`.
3. Matrix Schur-complement quadratic form lower bound and **Lemma 6.3 (`lem:vacuum`)**:
   separation of the vacuum energy using `MatrixTraceBounds.hansen_trace_sqrt_matrix`.
4. **Assumption 6.1 (`ass:H`)** and **Theorem 6.2 (`thm:abstractBO` (i) & (ii))**, together
   with the individual Steps 1–4 (splitting the oscillator, block Hardy lower bound,
   configuration-wise case distinction, and square completion) used in Proposition 6.9.
5. Jointly measurable Tonelli translation-averaging lemma for Proposition 6.9(v).
-/

open MeasureTheory Real Filter Topology Matrix
open scoped InnerProductSpace ENNReal MatrixOrder ComplexOrder

namespace PauliFierzUV.PaperI

/-! ### Part 1: 1D directional harmonic-oscillator lower bound -/

section AbstractBOHelpers

private lemma contDiff_fderiv_apply_bo {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup α] [NormedSpace ℝ α] {f : E → α} (hf : ContDiff ℝ 1 f) (v : E) :
    Continuous fun x => fderiv ℝ f x v :=
  (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

private lemma hcs_sq_bo {E : Type*} [TopologicalSpace E] {ψ : E → ℝ} (hc : HasCompactSupport ψ) :
    HasCompactSupport fun x => ψ x ^ 2 := by
  have : (fun x => ψ x ^ 2) = fun x => ψ x * ψ x := by funext x; ring
  rw [this]
  exact hc.mul_left

private lemma hcs_norm_sq_bo {E α : Type*} [TopologicalSpace E] [NormedAddCommGroup α]
    {ψ : E → α} (hc : HasCompactSupport ψ) :
    HasCompactSupport fun x => ‖ψ x‖ ^ 2 := by
  have : (fun x => ‖ψ x‖ ^ 2) = fun x => ‖ψ x‖ * ‖ψ x‖ := by funext x; ring
  rw [this]
  exact hc.norm.mul_left

private lemma continuous_norm_sq_bo {E α : Type*} [TopologicalSpace E] [NormedAddCommGroup α]
    {ψ : E → α} (h : Continuous ψ) :
    Continuous fun x => ‖ψ x‖ ^ 2 := by
  have : (fun x => ‖ψ x‖ ^ 2) = fun x => ‖ψ x‖ * ‖ψ x‖ := by funext x; ring
  rw [this]
  exact h.norm.mul h.norm

private lemma hcs_fderiv_apply_bo {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup α] [NormedSpace ℝ α] {ψ : E → α} (hc : HasCompactSupport ψ) (v : E) :
    HasCompactSupport fun x => fderiv ℝ ψ x v :=
  HasCompactSupport.comp_left (g := fun L : E →L[ℝ] α => L v) (hc.fderiv (𝕜 := ℝ)) (by simp)

end AbstractBOHelpers

section DirectionalOscillator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- 1D directional harmonic-oscillator lower bound for real `ψ ∈ C¹_c(E, ℝ)` and any continuous
linear functional `L : E →L[ℝ] ℝ`:
`(L e) ∫ ψ² ≤ ∫ ((Dψ e)² + (L q)² ψ²)`. -/
theorem directional_oscillator_bound_real (L : E →L[ℝ] ℝ) (e : E)
    {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    L e * ∫ q, ψ q ^ 2 ∂μ
      ≤ ∫ q, (fderiv ℝ ψ q e ^ 2 + L q ^ 2 * ψ q ^ 2) ∂μ := by
  have hψ2_cd : ContDiff ℝ 1 (fun q => ψ q ^ 2) := hψ.pow 2
  have hψ2_cs : HasCompactSupport (fun q => ψ q ^ 2) := hcs_sq_bo hc
  have hdψ_cont : Continuous fun q => fderiv ℝ ψ q e := contDiff_fderiv_apply_bo hψ e
  have hdψ_cs : HasCompactSupport fun q => fderiv ℝ ψ q e := hcs_fderiv_apply_bo hc e
  have hdψ2_eq : ∀ q, fderiv ℝ (fun x => ψ x ^ 2) q e = 2 * ψ q * fderiv ℝ ψ q e := by
    intro q
    have hd : HasFDerivAt ψ (fderiv ℝ ψ q) q := (hψ.differentiable (by norm_num) q).hasFDerivAt
    have := (hd.pow 2).fderiv
    rw [this]; simp
  have hdL_eq : ∀ q, fderiv ℝ (fun x => L x) q e = L e := by
    intro q
    rw [L.hasFDerivAt.fderiv]
  have hint_cross : Integrable (fun q => 2 * L q * ψ q * fderiv ℝ ψ q e) μ := by
    have hcont : Continuous fun q => 2 * L q * ψ q * fderiv ℝ ψ q e :=
      ((continuous_const.mul L.continuous).mul hψ.continuous).mul hdψ_cont
    have hcs : HasCompactSupport fun q => 2 * L q * ψ q * fderiv ℝ ψ q e := hdψ_cs.mul_left
    exact hcont.integrable_of_hasCompactSupport hcs
  have hint_main : Integrable (fun q => fderiv ℝ ψ q e ^ 2 + L q ^ 2 * ψ q ^ 2) μ := by
    have h1 : Integrable (fun q => fderiv ℝ ψ q e ^ 2) μ :=
      (hdψ_cont.pow 2).integrable_of_hasCompactSupport (hcs_sq_bo hdψ_cs)
    have h2 : Integrable (fun q => L q ^ 2 * ψ q ^ 2) μ :=
      ((L.continuous.pow 2).mul hψ2_cd.continuous).integrable_of_hasCompactSupport hψ2_cs.mul_left
    exact h1.add h2
  -- Integration by parts: `∫ 2 L ψ (Dψ e) = - (L e) ∫ ψ²`.
  have hibp : ∫ q, 2 * L q * ψ q * fderiv ℝ ψ q e ∂μ = -(L e * ∫ q, ψ q ^ 2 ∂μ) := by
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ)
      (f := fun q => L q) (g := fun q => ψ q ^ 2) (v := e)
      (((contDiff_fderiv_apply_bo L.contDiff e).mul hψ2_cd.continuous).integrable_of_hasCompactSupport
        hψ2_cs.mul_left)
      ((L.continuous.mul (contDiff_fderiv_apply_bo hψ2_cd e)).integrable_of_hasCompactSupport
        (hcs_fderiv_apply_bo hψ2_cs e).mul_left)
      ((L.continuous.mul hψ2_cd.continuous).integrable_of_hasCompactSupport hψ2_cs.mul_left)
      (fun q _ => L.differentiableAt)
      (fun q _ => hψ2_cd.differentiable (by norm_num) q)
    have hlhs : ∫ q, 2 * L q * ψ q * fderiv ℝ ψ q e ∂μ
        = ∫ q, L q * fderiv ℝ (fun x => ψ x ^ 2) q e ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      dsimp only; rw [hdψ2_eq q]; ring
    have hrhs : ∫ q, fderiv ℝ (fun x => L x) q e * ψ q ^ 2 ∂μ = L e * ∫ q, ψ q ^ 2 ∂μ := by
      simp_rw [hdL_eq, integral_const_mul]
    rw [hlhs, h, hrhs]
  -- Nonnegativity of `∫ (Dψ e + L ψ)²`.
  have hsq_nn : 0 ≤ ∫ q, (fderiv ℝ ψ q e + L q * ψ q) ^ 2 ∂μ :=
    integral_nonneg fun q => sq_nonneg _
  have hexpand : ∫ q, (fderiv ℝ ψ q e + L q * ψ q) ^ 2 ∂μ
      = (∫ q, (fderiv ℝ ψ q e ^ 2 + L q ^ 2 * ψ q ^ 2) ∂μ)
        + ∫ q, 2 * L q * ψ q * fderiv ℝ ψ q e ∂μ := by
    rw [← integral_add hint_main hint_cross]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    ring
  rw [hexpand, hibp] at hsq_nn
  linarith

/-- 1D directional harmonic-oscillator lower bound for complex `ψ ∈ C¹_c(E, ℂ)`. -/
theorem directional_oscillator_bound_complex (L : E →L[ℝ] ℝ) (e : E)
    {ψ : E → ℂ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    L e * ∫ q, ‖ψ q‖ ^ 2 ∂μ
      ≤ (∫ q, ‖fderiv ℝ ψ q e‖ ^ 2 ∂μ) + ∫ q, L q ^ 2 * ‖ψ q‖ ^ 2 ∂μ := by
  let ψRe : E → ℝ := fun q => Complex.reCLM (ψ q)
  let ψIm : E → ℝ := fun q => Complex.imCLM (ψ q)
  have hRe_cd : ContDiff ℝ 1 ψRe := Complex.reCLM.contDiff.comp hψ
  have hIm_cd : ContDiff ℝ 1 ψIm := Complex.imCLM.contDiff.comp hψ
  have hRe_cs : HasCompactSupport ψRe := hc.comp_left (map_zero Complex.reCLM)
  have hIm_cs : HasCompactSupport ψIm := hc.comp_left (map_zero Complex.imCLM)
  have hRe := directional_oscillator_bound_real (μ := μ) L e hRe_cd hRe_cs
  have hIm := directional_oscillator_bound_real (μ := μ) L e hIm_cd hIm_cs
  have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = (Complex.reCLM z) ^ 2 + (Complex.imCLM z) ^ 2 := by
    intro z
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  have hdf_Re : ∀ q, fderiv ℝ ψRe q e = Complex.reCLM (fderiv ℝ ψ q e) := by
    intro q
    have hd : HasFDerivAt ψ (fderiv ℝ ψ q) q := (hψ.differentiable (by norm_num) q).hasFDerivAt
    have hcomp := (Complex.reCLM.hasFDerivAt.comp q hd).fderiv
    change fderiv ℝ (Complex.reCLM ∘ ψ) q e = _
    rw [hcomp]; rfl
  have hdf_Im : ∀ q, fderiv ℝ ψIm q e = Complex.imCLM (fderiv ℝ ψ q e) := by
    intro q
    have hd : HasFDerivAt ψ (fderiv ℝ ψ q) q := (hψ.differentiable (by norm_num) q).hasFDerivAt
    have hcomp := (Complex.imCLM.hasFDerivAt.comp q hd).fderiv
    change fderiv ℝ (Complex.imCLM ∘ ψ) q e = _
    rw [hcomp]; rfl
  have hint_Re : Integrable (fun q => ψRe q ^ 2) μ :=
    (hRe_cd.continuous.pow 2).integrable_of_hasCompactSupport (hcs_sq_bo hRe_cs)
  have hint_Im : Integrable (fun q => ψIm q ^ 2) μ :=
    (hIm_cd.continuous.pow 2).integrable_of_hasCompactSupport (hcs_sq_bo hIm_cs)
  have hlhs : ∫ q, ‖ψ q‖ ^ 2 ∂μ = (∫ q, ψRe q ^ 2 ∂μ) + ∫ q, ψIm q ^ 2 ∂μ := by
    rw [← integral_add hint_Re hint_Im]
    exact integral_congr_ae (Eventually.of_forall fun q => hnorm_sq (ψ q))
  have hint_dRe : Integrable (fun q => fderiv ℝ ψRe q e ^ 2) μ :=
    ((contDiff_fderiv_apply_bo hRe_cd e).pow 2).integrable_of_hasCompactSupport
      (hcs_sq_bo (hcs_fderiv_apply_bo hRe_cs e))
  have hint_dIm : Integrable (fun q => fderiv ℝ ψIm q e ^ 2) μ :=
    ((contDiff_fderiv_apply_bo hIm_cd e).pow 2).integrable_of_hasCompactSupport
      (hcs_sq_bo (hcs_fderiv_apply_bo hIm_cs e))
  have hint_vRe : Integrable (fun q => L q ^ 2 * ψRe q ^ 2) μ :=
    ((L.continuous.pow 2).mul (hRe_cd.continuous.pow 2)).integrable_of_hasCompactSupport
      (hcs_sq_bo hRe_cs).mul_left
  have hint_vIm : Integrable (fun q => L q ^ 2 * ψIm q ^ 2) μ :=
    ((L.continuous.pow 2).mul (hIm_cd.continuous.pow 2)).integrable_of_hasCompactSupport
      (hcs_sq_bo hIm_cs).mul_left
  have hrhs1 : ∫ q, ‖fderiv ℝ ψ q e‖ ^ 2 ∂μ
      = (∫ q, fderiv ℝ ψRe q e ^ 2 ∂μ) + ∫ q, fderiv ℝ ψIm q e ^ 2 ∂μ := by
    rw [← integral_add hint_dRe hint_dIm]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only; rw [hnorm_sq (fderiv ℝ ψ q e), hdf_Re, hdf_Im]
  have hrhs2 : ∫ q, L q ^ 2 * ‖ψ q‖ ^ 2 ∂μ
      = (∫ q, L q ^ 2 * ψRe q ^ 2 ∂μ) + ∫ q, L q ^ 2 * ψIm q ^ 2 ∂μ := by
    rw [← integral_add hint_vRe hint_vIm]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only; rw [hnorm_sq (ψ q)]; ring
  rw [integral_add hint_dRe hint_vRe] at hRe
  rw [integral_add hint_dIm hint_vIm] at hIm
  rw [hlhs, hrhs1, hrhs2]
  linarith

end DirectionalOscillator

/-! ### Part 2: Parseval identities for gradients across orthogonal decompositions -/

section ParsevalDecomp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For any linear functional `ℓ : E →L[ℝ] ℝ`, a subspace `S`, and any orthonormal basis `b` of `S`,
`∑ a, (ℓ (b a))² = ‖S.starProjection v‖²` where `v` is the Riesz vector of `ℓ`. -/
lemma sum_sq_clm_subspace_eq_norm_starProjection {ι : Type*} [Fintype ι]
    (S : Submodule ℝ E) (b : OrthonormalBasis ι ℝ S) (ℓ : E →L[ℝ] ℝ) :
    ∑ a : ι, ℓ (b a : E) ^ 2
      = ‖S.starProjection ((InnerProductSpace.toDual ℝ E).symm ℓ)‖ ^ 2 := by
  set v : E := (InnerProductSpace.toDual ℝ E).symm ℓ
  have hℓ : ∀ x : E, ℓ x = ⟪v, x⟫_ℝ := fun x => by simp [v]
  have h1 : ∀ a : ι, ℓ (b a : E) ^ 2 = ‖⟪b a, S.orthogonalProjectionOnto v⟫_ℝ‖ ^ 2 := by
    intro a
    rw [hℓ (b a : E), real_inner_comm, ← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (b a) v,
      Real.norm_eq_abs, sq_abs]
  simp_rw [h1]
  rw [b.sum_sq_norm_inner_right (S.orthogonalProjectionOnto v)]
  rfl

/-- Parseval identity for a real-linear map `T : E →L[ℝ] ℂ` across any orthonormal basis `b` of `E`
and any orthogonal splitting `E = S ⊕ Sᗮ`. -/
theorem sum_norm_clm_apply_sq_split {ι ι₁ ι₂ : Type*} [Fintype ι] [Fintype ι₁] [Fintype ι₂]
    (b : OrthonormalBasis ι ℝ E) (S : Submodule ℝ E)
    (b_in : OrthonormalBasis ι₁ ℝ S) (b_out : OrthonormalBasis ι₂ ℝ Sᗮ)
    (T : E →L[ℝ] ℂ) :
    ∑ i : ι, ‖T (b i)‖ ^ 2
      = (∑ a : ι₁, ‖T (b_in a : E)‖ ^ 2) + ∑ j : ι₂, ‖T (b_out j : E)‖ ^ 2 := by
  have hreal : ∀ ℓ : E →L[ℝ] ℝ,
      ∑ i : ι, ℓ (b i) ^ 2
        = (∑ a : ι₁, ℓ (b_in a : E) ^ 2) + ∑ j : ι₂, ℓ (b_out j : E) ^ 2 := by
    intro ℓ
    set v : E := (InnerProductSpace.toDual ℝ E).symm ℓ
    have hℓ : ∀ x : E, ℓ x = ⟪v, x⟫_ℝ := fun x => by simp [v]
    have hlhs : ∑ i : ι, ℓ (b i) ^ 2 = ‖v‖ ^ 2 := by
      have hpt : ∀ i : ι, ℓ (b i) ^ 2 = ‖⟪b i, v⟫_ℝ‖ ^ 2 := fun i => by
        rw [hℓ (b i), real_inner_comm, Real.norm_eq_abs, sq_abs]
      simp_rw [hpt]
      exact b.sum_sq_norm_inner_right v
    rw [hlhs, sum_sq_clm_subspace_eq_norm_starProjection S b_in ℓ,
      sum_sq_clm_subspace_eq_norm_starProjection Sᗮ b_out ℓ]
    have hadd : S.starProjection v + Sᗮ.starProjection v = v :=
      Submodule.starProjection_add_starProjection_orthogonal v
    have horth : ⟪S.starProjection v, Sᗮ.starProjection v⟫_ℝ = 0 := by
      have hmem1 : S.starProjection v ∈ S := Submodule.starProjection_apply_mem S v
      have hmem2 : Sᗮ.starProjection v ∈ Sᗮ := Submodule.starProjection_apply_mem Sᗮ v
      exact hmem2 (S.starProjection v) hmem1
    rw [← hadd, norm_add_sq_real, horth]; ring
  have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = (Complex.reCLM z) ^ 2 + (Complex.imCLM z) ^ 2 := by
    intro z
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  simp_rw [hnorm_sq]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hR := hreal (Complex.reCLM.comp T)
  have hI := hreal (Complex.imCLM.comp T)
  simp only [ContinuousLinearMap.comp_apply] at hR hI
  linarith

/-- Parseval identity for `T : E →L[ℝ] ℂ` across two orthonormal bases of the same subspace `S`. -/
theorem sum_norm_clm_apply_sq_subspace_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (S : Submodule ℝ E) (b₁ : OrthonormalBasis ι₁ ℝ S) (b₂ : OrthonormalBasis ι₂ ℝ S)
    (T : E →L[ℝ] ℂ) :
    ∑ i : ι₁, ‖T (b₁ i : E)‖ ^ 2 = ∑ j : ι₂, ‖T (b₂ j : E)‖ ^ 2 := by
  have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = (Complex.reCLM z) ^ 2 + (Complex.imCLM z) ^ 2 := by
    intro z
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  simp_rw [hnorm_sq]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hR1 := sum_sq_clm_subspace_eq_norm_starProjection S b₁ (Complex.reCLM.comp T)
  have hR2 := sum_sq_clm_subspace_eq_norm_starProjection S b₂ (Complex.reCLM.comp T)
  have hI1 := sum_sq_clm_subspace_eq_norm_starProjection S b₁ (Complex.imCLM.comp T)
  have hI2 := sum_sq_clm_subspace_eq_norm_starProjection S b₂ (Complex.imCLM.comp T)
  simp only [ContinuousLinearMap.comp_apply] at hR1 hR2 hI1 hI2
  linarith

/-- Orthogonal decomposition of the star projection onto `S_in = ⨆ Q ∈ P, S Q` for mutually
orthogonal subspaces `S Q`. -/
lemma starProjection_iSup_eq_sum {ι : Type*} (P : Finset ι) (S : ι → Submodule ℝ E)
    (horth : ∀ Q₁ ∈ P, ∀ Q₂ ∈ P, Q₁ ≠ Q₂ → ∀ x ∈ S Q₁, ∀ y ∈ S Q₂, ⟪x, y⟫_ℝ = 0)
    (v : E) :
    (⨆ Q ∈ P, S Q).starProjection v = ∑ Q ∈ P, (S Q).starProjection v := by
  classical
  set S_in : Submodule ℝ E := ⨆ Q ∈ P, S Q
  set w : E := ∑ Q ∈ P, (S Q).starProjection v
  have hw_mem : w ∈ S_in := by
    refine Submodule.sum_mem S_in fun Q hQ => ?_
    have hle : S Q ≤ S_in := le_biSup S hQ
    exact hle (Submodule.starProjection_apply_mem (S Q) v)
  have hdiff_orth : v - w ∈ S_inᗮ := by
    rw [Submodule.mem_orthogonal]
    -- Show `v - w` is orthogonal to every `S Q`, `Q ∈ P`, hence to `⨆ Q ∈ P, S Q`.
    have hsub : S_in ≤ (ℝ ∙ (v - w))ᗮ := by
      refine iSup₂_le fun Q hQ x hx => ?_
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      have hsum_inner : ⟪x, w⟫_ℝ = ⟪x, (S Q).starProjection v⟫_ℝ := by
        simp only [w, inner_sum]
        rw [Finset.sum_eq_single Q]
        · intro Q' hQ' hne
          exact horth Q hQ Q' hQ' hne.symm x hx _ (Submodule.starProjection_apply_mem (S Q') v)
        · intro hnot; exact absurd hQ hnot
      rw [inner_sub_right, hsum_inner]
      have hproj : ⟪x, (S Q).starProjection v⟫_ℝ = ⟪x, v⟫_ℝ :=
        Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (⟨x, hx⟩ : S Q) v
      rw [hproj, sub_self]
    intro u hu
    have := hsub hu
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at this
    exact this
  -- Since `w ∈ S_in` and `v - w ∈ S_inᗮ`, `S_in.starProjection (v - w) = 0`, so `S_in.starProjection v = w`.
  have hzero : S_in.starProjection (v - w) = 0 := by
    have hself : ⟪S_in.starProjection (v - w), S_in.starProjection (v - w)⟫_ℝ = 0 := by
      have h1 : ⟪S_in.starProjection (v - w), S_in.starProjection (v - w)⟫_ℝ
          = ⟪S_in.starProjection (v - w), v - w⟫_ℝ :=
        Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left
          (S_in.orthogonalProjectionOnto (v - w)) (v - w)
      rw [h1]
      exact hdiff_orth (S_in.starProjection (v - w)) (Submodule.starProjection_apply_mem S_in (v - w))
    exact inner_self_eq_zero.1 hself
  have huniq : S_in.starProjection (w + (v - w)) = w := by
    rw [map_add, Submodule.starProjection_eq_self_iff.2 hw_mem, hzero, add_zero]
  simpa [add_sub_cancel] using huniq

/-- Parseval identity across a mutually orthogonal block decomposition `S_in = ⨆ Q ∈ P, S Q`:
`∑ a, ‖T (b_in a)‖² = ∑ Q ∈ P, ∑ r, ‖T (b_Q Q r)‖²`. -/
theorem sum_norm_clm_apply_sq_blocks {ι ι_in : Type*} [Fintype ι_in]
    (P : Finset ι) (S : ι → Submodule ℝ E)
    (horth : ∀ Q₁ ∈ P, ∀ Q₂ ∈ P, Q₁ ≠ Q₂ → ∀ x ∈ S Q₁, ∀ y ∈ S Q₂, ⟪x, y⟫_ℝ = 0)
    (b_in : OrthonormalBasis ι_in ℝ ↥(⨆ Q ∈ P, S Q))
    {ι_Q : ι → Type*} [∀ Q, Fintype (ι_Q Q)]
    (b_Q : ∀ Q, OrthonormalBasis (ι_Q Q) ℝ (S Q))
    (T : E →L[ℝ] ℂ) :
    ∑ a : ι_in, ‖T (b_in a : E)‖ ^ 2
      = ∑ Q ∈ P, ∑ r : ι_Q Q, ‖T (b_Q Q r : E)‖ ^ 2 := by
  have hreal : ∀ ℓ : E →L[ℝ] ℝ,
      ∑ a : ι_in, ℓ (b_in a : E) ^ 2
        = ∑ Q ∈ P, ∑ r : ι_Q Q, ℓ (b_Q Q r : E) ^ 2 := by
    intro ℓ
    set v : E := (InnerProductSpace.toDual ℝ E).symm ℓ
    rw [sum_sq_clm_subspace_eq_norm_starProjection _ b_in ℓ]
    simp_rw [sum_sq_clm_subspace_eq_norm_starProjection _ (b_Q _) ℓ]
    rw [starProjection_iSup_eq_sum P S horth v]
    -- Pythagorean theorem for mutually orthogonal vectors `P_{S Q} v`.
    have hpyth : ‖∑ Q ∈ P, (S Q).starProjection v‖ ^ 2
        = ∑ Q ∈ P, ‖(S Q).starProjection v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun Q hQ => ?_
      rw [inner_sum, Finset.sum_eq_single Q]
      · exact real_inner_self_eq_norm_sq _
      · intro Q' hQ' hne
        exact horth Q hQ Q' hQ' hne.symm _ (Submodule.starProjection_apply_mem (S Q) v)
          _ (Submodule.starProjection_apply_mem (S Q') v)
      · intro hnot; exact absurd hQ hnot
    exact hpyth
  have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = (Complex.reCLM z) ^ 2 + (Complex.imCLM z) ^ 2 := by
    intro z
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  simp_rw [hnorm_sq]
  rw [Finset.sum_add_distrib]
  simp_rw [Finset.sum_add_distrib]
  have hR := hreal (Complex.reCLM.comp T)
  have hI := hreal (Complex.imCLM.comp T)
  simp only [ContinuousLinearMap.comp_apply] at hR hI
  linarith

end ParsevalDecomp

/-! ### Part 3: Subspace matrices, Schur complement, and Lemma 6.3 (`lem:vacuum`) -/

section VacuumSeparation

/-- Column-isometry matrix `K : Matrix (Fin d) (Fin m) ℝ` whose `j`-th column is the basis vector
`(b j : EuclideanSpace ℝ (Fin d))`. -/
noncomputable def subspaceIsometry {d m : ℕ} (S : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (b : OrthonormalBasis (Fin m) ℝ S) : Matrix (Fin d) (Fin m) ℝ :=
  fun i j => (b j : EuclideanSpace ℝ (Fin d)).ofLp i

/-- Orthogonal projection matrix onto a subspace `S ⊂ ℝ^d`, defined via `stdOrthonormalBasis`. -/
noncomputable def subspaceProjMatrix {d : ℕ}
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : Matrix (Fin d) (Fin d) ℝ :=
  subspaceIsometry S (stdOrthonormalBasis ℝ S) * (subspaceIsometry S (stdOrthonormalBasis ℝ S))ᴴ

/-- Real quadratic form `q · M q` on `EuclideanSpace ℝ (Fin d)`. -/
def quadForm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (q : EuclideanSpace ℝ (Fin d)) : ℝ :=
  q.ofLp ⬝ᵥ (M *ᵥ q.ofLp)

lemma subspaceIsometry_conjTranspose_mul_self {d m : ℕ}
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (b : OrthonormalBasis (Fin m) ℝ S) :
    (subspaceIsometry S b)ᴴ * subspaceIsometry S b = 1 := by
  ext j₁ j₂
  simp only [Matrix.mul_apply, conjTranspose_apply, star_trivial, subspaceIsometry, Matrix.one_apply]
  have hinner : ∑ i : Fin d, (b j₁ : EuclideanSpace ℝ (Fin d)).ofLp i *
      (b j₂ : EuclideanSpace ℝ (Fin d)).ofLp i = ⟪b j₁, b j₂⟫_ℝ := by
    change ∑ i : Fin d, (b j₁ : EuclideanSpace ℝ (Fin d)).ofLp i *
      (b j₂ : EuclideanSpace ℝ (Fin d)).ofLp i
      = ⟪(b j₁ : EuclideanSpace ℝ (Fin d)), (b j₂ : EuclideanSpace ℝ (Fin d))⟫_ℝ
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  rw [hinner, orthonormal_iff_ite.1 b.orthonormal j₁ j₂]

lemma subspaceIsometry_conjTranspose_mul_self_le_one {d m : ℕ}
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (b : OrthonormalBasis (Fin m) ℝ S) :
    (subspaceIsometry S b)ᴴ * subspaceIsometry S b ≤ 1 := by
  rw [subspaceIsometry_conjTranspose_mul_self]

lemma subspaceIsometry_mul_conjTranspose_mulVec {d m : ℕ}
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (b : OrthonormalBasis (Fin m) ℝ S)
    (q : EuclideanSpace ℝ (Fin d)) :
    (subspaceIsometry S b * (subspaceIsometry S b)ᴴ) *ᵥ q.ofLp = (S.starProjection q).ofLp := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, conjTranspose_apply, star_trivial,
    subspaceIsometry]
  have hrepr : (S.starProjection q) = ∑ j : Fin m, ⟪(b j : EuclideanSpace ℝ (Fin d)), q⟫_ℝ •
      (b j : EuclideanSpace ℝ (Fin d)) := by
    have h1 := b.sum_repr' (S.orthogonalProjectionOnto q)
    have h2 : (S.starProjection q) = ((S.orthogonalProjectionOnto q : S) : EuclideanSpace ℝ (Fin d)) := rfl
    rw [h2, ← h1]
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (b j) q]
  rw [hrepr]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc ∑ k : Fin d, (∑ j : Fin m, (b j : EuclideanSpace ℝ (Fin d)).ofLp i *
          (b j : EuclideanSpace ℝ (Fin d)).ofLp k) * q.ofLp k
      = ∑ k : Fin d, ∑ j : Fin m, (b j : EuclideanSpace ℝ (Fin d)).ofLp i *
          ((b j : EuclideanSpace ℝ (Fin d)).ofLp k * q.ofLp k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j : Fin m, ∑ k : Fin d, (b j : EuclideanSpace ℝ (Fin d)).ofLp i *
          ((b j : EuclideanSpace ℝ (Fin d)).ofLp k * q.ofLp k) := Finset.sum_comm
    _ = ∑ j : Fin m, (∑ k : Fin d, (b j : EuclideanSpace ℝ (Fin d)).ofLp k * q.ofLp k) *
          (b j : EuclideanSpace ℝ (Fin d)).ofLp i := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.mul_sum, mul_comm]
    _ = ∑ j : Fin m, ⟪(b j : EuclideanSpace ℝ (Fin d)), q⟫_ℝ *
          (b j : EuclideanSpace ℝ (Fin d)).ofLp i := by
            refine Finset.sum_congr rfl fun j _ => ?_
            congr 1
            rw [PiLp.inner_apply]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp [mul_comm]

lemma subspaceProjMatrix_eq_mul_conjTranspose {d m : ℕ}
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (b : OrthonormalBasis (Fin m) ℝ S) :
    subspaceProjMatrix S = subspaceIsometry S b * (subspaceIsometry S b)ᴴ := by
  apply Matrix.ext_of_mulVec_single
  intro j
  have h1 := subspaceIsometry_mul_conjTranspose_mulVec S (stdOrthonormalBasis ℝ S)
    (WithLp.toLp 2 (Pi.single j (1 : ℝ)))
  have h2 := subspaceIsometry_mul_conjTranspose_mulVec S b
    (WithLp.toLp 2 (Pi.single j (1 : ℝ)))
  simpa [subspaceProjMatrix] using h1.trans h2.symm

lemma subspaceProjMatrix_add_orthogonal {d : ℕ}
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    subspaceProjMatrix S + subspaceProjMatrix Sᗮ = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  set q : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single j (1 : ℝ))
  rw [Matrix.add_mulVec, Matrix.one_mulVec]
  have h1 := subspaceIsometry_mul_conjTranspose_mulVec S (stdOrthonormalBasis ℝ S) q
  have h2 := subspaceIsometry_mul_conjTranspose_mulVec Sᗮ (stdOrthonormalBasis ℝ Sᗮ) q
  have hadd := Submodule.starProjection_add_starProjection_orthogonal (K := S) q
  change (subspaceProjMatrix S) *ᵥ q.ofLp + (subspaceProjMatrix Sᗮ) *ᵥ q.ofLp = q.ofLp
  simp only [subspaceProjMatrix]
  rw [h1, h2, ← WithLp.ofLp_add, hadd]

lemma subspaceProjMatrix_posSemidef {d : ℕ}
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    (subspaceProjMatrix S).PosSemidef := by
  set K := subspaceIsometry S (stdOrthonormalBasis ℝ S)
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · change (K * Kᴴ)ᴴ = K * Kᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · change star v ⬝ᵥ ((K * Kᴴ) *ᵥ v) ≥ 0
    simp only [star_trivial]
    have hdot : v ⬝ᵥ ((K * Kᴴ) *ᵥ v) = (Kᴴ *ᵥ v) ⬝ᵥ (Kᴴ *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
      rfl
    rw [hdot]
    exact Finset.sum_nonneg fun j _ => mul_self_nonneg _

lemma subspaceProjMatrix_mul_self {d : ℕ}
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    subspaceProjMatrix S * subspaceProjMatrix S = subspaceProjMatrix S := by
  simp only [subspaceProjMatrix]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (subspaceIsometry S (stdOrthonormalBasis ℝ S))ᴴ,
    subspaceIsometry_conjTranspose_mul_self, Matrix.one_mul]

lemma subspaceIsometry_conjTranspose_mul_orthogonal {d m₁ m₂ : ℕ}
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (b₁ : OrthonormalBasis (Fin m₁) ℝ S) (b₂ : OrthonormalBasis (Fin m₂) ℝ Sᗮ) :
    (subspaceIsometry S b₁)ᴴ * subspaceIsometry Sᗮ b₂ = 0 := by
  ext a j
  simp only [Matrix.mul_apply, conjTranspose_apply, star_trivial, subspaceIsometry, Matrix.zero_apply]
  have hinner : ∑ i : Fin d, (b₁ a : EuclideanSpace ℝ (Fin d)).ofLp i *
      (b₂ j : EuclideanSpace ℝ (Fin d)).ofLp i
      = ⟪(b₁ a : EuclideanSpace ℝ (Fin d)), (b₂ j : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  rw [hinner]
  exact (b₂ j).2 (b₁ a : EuclideanSpace ℝ (Fin d)) (b₁ a).2

lemma compressed_posDef_of_isometry {d m : ℕ}
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (b : OrthonormalBasis (Fin m) ℝ S)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) :
    ((subspaceIsometry S b)ᴴ * M * subspaceIsometry S b).PosDef := by
  set K := subspaceIsometry S b
  have hKK : Kᴴ * K = 1 := subspaceIsometry_conjTranspose_mul_self S b
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv => ?_⟩
  · ext i j
    simp only [conjTranspose_apply, star_trivial, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    have hsym : M c a = M a c := by
      simpa [conjTranspose_apply] using congrFun (congrFun hM.isHermitian a) c
    rw [hsym]; ring
  · have hKv_ne : K *ᵥ v ≠ 0 := by
      intro h0
      have := congrArg (Kᴴ *ᵥ ·) h0
      rw [Matrix.mulVec_mulVec, hKK, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact hv this
    have hdot : star v ⬝ᵥ ((Kᴴ * M * K) *ᵥ v) = star (K *ᵥ v) ⬝ᵥ (M *ᵥ (K *ᵥ v)) := by
      simp only [star_trivial]
      calc v ⬝ᵥ ((Kᴴ * M * K) *ᵥ v)
          = v ⬝ᵥ (Kᴴ *ᵥ (M *ᵥ (K *ᵥ v))) := by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = v ⬝ᵥ (Kᵀ *ᵥ (M *ᵥ (K *ᵥ v))) := rfl
        _ = v ⬝ᵥ ((M *ᵥ (K *ᵥ v)) ᵥ* K) := by rw [mulVec_transpose]
        _ = ((M *ᵥ (K *ᵥ v)) ᵥ* K) ⬝ᵥ v := dotProduct_comm _ _
        _ = (M *ᵥ (K *ᵥ v)) ⬝ᵥ (K *ᵥ v) := (dotProduct_mulVec _ _ _).symm
        _ = (K *ᵥ v) ⬝ᵥ (M *ᵥ (K *ᵥ v)) := dotProduct_comm _ _
    rw [hdot]
    exact (posDef_iff_dotProduct_mulVec.1 hM).2 hKv_ne

/-- **Exact Schur-complement lower bound**:
With `K_out := subspaceIsometry Sᗮ b_out`, `M_oo := K_outᴴ * M * K_out`, and
`u(q) := K_outᴴ q + M_oo⁻¹ K_outᴴ M (P_in q)`, one has
`u(q)ᵀ M_oo u(q) ≤ qᵀ M q` for all `q`, and `u(K_out v) = v` for all `v ∈ ℝ^{m_out}`. -/
lemma schur_complement_quadForm_le {d : ℕ}
    (S_in : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) :
    let K_out := subspaceIsometry S_inᗮ (stdOrthonormalBasis ℝ S_inᗮ)
    let M_oo := K_outᴴ * M * K_out
    let U_mat := K_outᴴ + M_oo⁻¹ * K_outᴴ * M * subspaceProjMatrix S_in
    (∀ q : EuclideanSpace ℝ (Fin d),
      (U_mat *ᵥ q.ofLp) ⬝ᵥ (M_oo *ᵥ (U_mat *ᵥ q.ofLp)) ≤ quadForm M q) ∧
    (∀ v : Fin (Module.finrank ℝ S_inᗮ) → ℝ,
      U_mat *ᵥ (K_out *ᵥ v) = v) := by
  intro K_out M_oo U_mat
  have hMoo : M_oo.PosDef := compressed_posDef_of_isometry S_inᗮ (stdOrthonormalBasis ℝ S_inᗮ) hM
  have hMoo_inv : M_oo * M_oo⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M_oo ((Matrix.isUnit_iff_isUnit_det M_oo).1 hMoo.isUnit)
  have hKout_id : K_outᴴ * K_out = 1 := subspaceIsometry_conjTranspose_mul_self S_inᗮ _
  have hPin_Kout : subspaceProjMatrix S_in * K_out = 0 := by
    simp only [subspaceProjMatrix, Matrix.mul_assoc]
    rw [subspaceIsometry_conjTranspose_mul_orthogonal S_in (stdOrthonormalBasis ℝ S_in)
      (stdOrthonormalBasis ℝ S_inᗮ), Matrix.mul_zero]
  have hPin_Pout : subspaceProjMatrix S_in + K_out * K_outᴴ = 1 :=
    subspaceProjMatrix_add_orthogonal S_in
  constructor
  · intro q
    set u := U_mat *ᵥ q.ofLp
    set r := q.ofLp - K_out *ᵥ u
    -- Key orthogonality: `K_outᴴ * (M * r) = 0`.
    have horth : K_outᴴ *ᵥ (M *ᵥ r) = 0 := by
      have hKM_U : K_outᴴ * M * K_out * U_mat = K_outᴴ * M := by
        calc K_outᴴ * M * K_out * (K_outᴴ + M_oo⁻¹ * K_outᴴ * M * subspaceProjMatrix S_in)
            = K_outᴴ * M * (K_out * K_outᴴ)
              + (M_oo * M_oo⁻¹) * K_outᴴ * M * subspaceProjMatrix S_in := by
                simp only [M_oo, Matrix.mul_add, Matrix.mul_assoc]
          _ = K_outᴴ * M * (K_out * K_outᴴ) + K_outᴴ * M * subspaceProjMatrix S_in := by
                rw [hMoo_inv, Matrix.one_mul]
          _ = K_outᴴ * M * (subspaceProjMatrix S_in + K_out * K_outᴴ) := by
                rw [add_comm, Matrix.mul_add]
          _ = K_outᴴ * M := by rw [hPin_Pout, Matrix.mul_one]
      have h1 : K_outᴴ *ᵥ (M *ᵥ (K_out *ᵥ u)) = K_outᴴ *ᵥ (M *ᵥ q.ofLp) := by
        calc K_outᴴ *ᵥ (M *ᵥ (K_out *ᵥ (U_mat *ᵥ q.ofLp)))
            = (K_outᴴ * M * K_out * U_mat) *ᵥ q.ofLp := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = (K_outᴴ * M) *ᵥ q.ofLp := by rw [hKM_U]
          _ = K_outᴴ *ᵥ (M *ᵥ q.ofLp) := by rw [Matrix.mulVec_mulVec]
      simp only [r, Matrix.mulVec_sub, sub_eq_zero, h1]
    have hq_eq : q.ofLp = K_out *ᵥ u + r := by simp [r]
    have hcross1 : (K_out *ᵥ u) ⬝ᵥ (M *ᵥ r) = 0 := by
      calc (K_out *ᵥ u) ⬝ᵥ (M *ᵥ r)
          = (M *ᵥ r) ⬝ᵥ (K_out *ᵥ u) := dotProduct_comm _ _
        _ = ((M *ᵥ r) ᵥ* K_out) ⬝ᵥ u := dotProduct_mulVec _ _ _
        _ = (K_outᵀ *ᵥ (M *ᵥ r)) ⬝ᵥ u := by rw [← mulVec_transpose]
        _ = (K_outᴴ *ᵥ (M *ᵥ r)) ⬝ᵥ u := rfl
        _ = 0 := by rw [horth, zero_dotProduct]
    have hcross2 : r ⬝ᵥ (M *ᵥ (K_out *ᵥ u)) = 0 := by
      have hsym : Mᵀ = M := hM.isHermitian
      calc r ⬝ᵥ (M *ᵥ (K_out *ᵥ u))
          = (K_out *ᵥ u) ⬝ᵥ (Mᵀ *ᵥ r) := by
            rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, dotProduct_mulVec]
        _ = (K_out *ᵥ u) ⬝ᵥ (M *ᵥ r) := by rw [hsym]
        _ = 0 := hcross1
    have hquad : quadForm M q = u ⬝ᵥ (M_oo *ᵥ u) + r ⬝ᵥ (M *ᵥ r) := by
      unfold quadForm
      conv_lhs => rw [hq_eq]
      rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
        hcross1, hcross2, add_zero, zero_add]
      congr 1
      calc (K_out *ᵥ u) ⬝ᵥ (M *ᵥ (K_out *ᵥ u))
          = (M *ᵥ (K_out *ᵥ u)) ⬝ᵥ (K_out *ᵥ u) := dotProduct_comm _ _
        _ = ((M *ᵥ (K_out *ᵥ u)) ᵥ* K_out) ⬝ᵥ u := dotProduct_mulVec _ _ _
        _ = (K_outᵀ *ᵥ (M *ᵥ (K_out *ᵥ u))) ⬝ᵥ u := by rw [← mulVec_transpose]
        _ = (K_outᴴ *ᵥ (M *ᵥ (K_out *ᵥ u))) ⬝ᵥ u := rfl
        _ = u ⬝ᵥ (M_oo *ᵥ u) := by
            rw [dotProduct_comm]
            simp only [M_oo, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hr_nn : 0 ≤ r ⬝ᵥ (M *ᵥ r) := by
      simpa using hM.posSemidef.dotProduct_mulVec_nonneg r
    linarith
  · intro v
    simp only [U_mat, Matrix.add_mulVec]
    rw [Matrix.mulVec_mulVec, hKout_id, Matrix.one_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, hPin_Kout,
      Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero, Matrix.zero_mulVec, add_zero]

/-- **Lemma 6.3 (`lem:vacuum`, separation of the vacuum energy, core form on `C¹_c(ℝ^d, ℂ)`)**:
For any subspace `S_in ⊂ ℝ^d`, any positive definite frequency matrix `M = ω²` on `ℝ^d`, and any
`ψ ∈ C¹_c(ℝ^d, ℂ)`,
`(1/2) ∫ |P_in ∇ψ|² - (1/2) Tr(P_in ω P_in) ∫ |ψ|² ≤ (1/2) ∫ (|∇ψ|² + (q·ω²q)|ψ|²) - (1/2) Tr(ω) ∫ |ψ|²`,
where `ω := CFC.sqrt M`. -/
theorem paperI_lemma_6_3_vacuum_core {d : ℕ}
    (S_in : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [μ.IsAddHaarMeasure]
    {ψ : EuclideanSpace ℝ (Fin d) → ℂ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    (1 / 2 : ℝ) * (∑ a : Fin (Module.finrank ℝ S_in),
        ∫ q, ‖fderiv ℝ ψ q (stdOrthonormalBasis ℝ S_in a : EuclideanSpace ℝ (Fin d))‖ ^ 2 ∂μ)
      - (1 / 2 : ℝ) * (subspaceProjMatrix S_in * CFC.sqrt M * subspaceProjMatrix S_in).trace
          * ∫ q, ‖ψ q‖ ^ 2 ∂μ
    ≤ (1 / 2 : ℝ) * ((∑ i : Fin d,
          ∫ q, ‖fderiv ℝ ψ q (EuclideanSpace.basisFun (Fin d) ℝ i)‖ ^ 2 ∂μ)
        + ∫ q, quadForm M q * ‖ψ q‖ ^ 2 ∂μ)
      - (1 / 2 : ℝ) * (CFC.sqrt M).trace * ∫ q, ‖ψ q‖ ^ 2 ∂μ := by
  let E := EuclideanSpace ℝ (Fin d)
  set m_out := Module.finrank ℝ S_inᗮ
  set b_in := stdOrthonormalBasis ℝ S_in
  set b_out := stdOrthonormalBasis ℝ S_inᗮ
  set K_out : Matrix (Fin d) (Fin m_out) ℝ := subspaceIsometry S_inᗮ b_out
  set M_oo : Matrix (Fin m_out) (Fin m_out) ℝ := K_outᴴ * M * K_out
  set U_mat : Matrix (Fin m_out) (Fin d) ℝ :=
    K_outᴴ + M_oo⁻¹ * K_outᴴ * M * subspaceProjMatrix S_in
  have hMoo : M_oo.PosDef := compressed_posDef_of_isometry S_inᗮ b_out hM
  obtain ⟨hschur, hU_Kout⟩ := schur_complement_quadForm_le S_in hM
  -- Diagonalize `M_oo`: orthogonal matrix `W` and positive eigenvalues `lam j > 0`.
  set W : Matrix (Fin m_out) (Fin m_out) ℝ := (hMoo.1.eigenvectorUnitary : Matrix (Fin m_out) (Fin m_out) ℝ)
  set lam : Fin m_out → ℝ := hMoo.1.eigenvalues
  have hlam_pos : ∀ j : Fin m_out, 0 < lam j := hMoo.eigenvalues_pos
  have hW_mul : W * Wᴴ = 1 := Unitary.mul_star_self_of_mem hMoo.1.eigenvectorUnitary.prop
  have hW_mul' : Wᴴ * W = 1 := Unitary.star_mul_self_of_mem hMoo.1.eigenvectorUnitary.prop
  have hMoo_spec : M_oo = W * Matrix.diagonal lam * Wᴴ := by
    rw [← Matrix.star_eq_conjTranspose]
    simpa [W, lam, Unitary.conjStarAlgAut_apply] using hMoo.1.spectral_theorem
  -- Rotated orthonormal basis `e_out j ∈ S_inᗮ` given by `e_out j = ∑ r, W r j • b_out r`.
  let e_out_sub : Fin m_out → S_inᗮ := fun j => ∑ r : Fin m_out, W r j • b_out r
  have he_out_orth : Orthonormal ℝ e_out_sub := by
    rw [orthonormal_iff_ite]
    intro j₁ j₂
    simp only [e_out_sub, sum_inner, inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply,
      star_trivial]
    have hinner : ∀ r₁ r₂ : Fin m_out, ⟪b_out r₁, b_out r₂⟫_ℝ = if r₁ = r₂ then 1 else 0 :=
      fun r₁ r₂ => orthonormal_iff_ite.1 b_out.orthonormal r₁ r₂
    simp_rw [hinner]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hWW := congrFun (congrFun hW_mul' j₁) j₂
    simpa [Matrix.mul_apply, conjTranspose_apply, star_trivial, Matrix.one_apply, mul_comm] using hWW
  let b_out_rot : OrthonormalBasis (Fin m_out) ℝ S_inᗮ :=
    OrthonormalBasis.mkOfOrthogonalEqBot he_out_orth (by
      -- Finite-dimensional: `m_out` orthonormal vectors span `S_inᗮ`.
      rw [Submodule.orthogonal_eq_bot_iff]
      have hli := he_out_orth.linearIndependent
      exact Submodule.eq_top_of_finrank_eq (by
        rw [finrank_span_eq_card hli, Fintype.card_fin]))
  have hb_out_rot_apply : ∀ j : Fin m_out,
      (b_out_rot j : E).ofLp = K_out *ᵥ (W *ᵥ Pi.single j (1 : ℝ)) := by
    intro j
    have hcoe : (b_out_rot j : S_inᗮ) = e_out_sub j := by
      simp [b_out_rot]
    ext i
    rw [hcoe]
    simp only [e_out_sub, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, WithLp.ofLp_sum,
      WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      K_out, subspaceIsometry, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun r _ => mul_comm _ _
  -- Linear functionals `L_j(q) = √(lam j) * ((Wᴴ * U_mat) *ᵥ q.ofLp) j`.
  let L : Fin m_out → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := fun j =>
    LinearMap.toContinuousLinearMap
      { toFun := fun q => Real.sqrt (lam j) * ((Wᴴ * U_mat) *ᵥ q.ofLp) j
        map_add' := fun x y => by
          simp only [WithLp.ofLp_add, Matrix.mulVec_add, Pi.add_apply]; ring
        map_smul' := fun c x => by
          simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply]; ring }
  -- Fact A: `L j (b_out_rot j) = √(lam j)`.
  have hL_diag : ∀ j : Fin m_out, L j (b_out_rot j : E) = Real.sqrt (lam j) := by
    intro j
    change Real.sqrt (lam j) * ((Wᴴ * U_mat) *ᵥ (b_out_rot j : E).ofLp) j = Real.sqrt (lam j)
    rw [hb_out_rot_apply j, ← Matrix.mulVec_mulVec, hU_Kout (W *ᵥ Pi.single j (1 : ℝ)),
      Matrix.mulVec_mulVec, hW_mul', Matrix.one_mulVec, Pi.single_eq_same, mul_one]
  -- Fact B: `∑ j, (L j q)² ≤ quadForm M q`.
  have hL_sq_le : ∀ q : E, ∑ j : Fin m_out, L j q ^ 2 ≤ quadForm M q := by
    intro q
    set u := U_mat *ᵥ q.ofLp
    set w := Wᴴ *ᵥ u
    have hsum : ∑ j : Fin m_out, L j q ^ 2 = u ⬝ᵥ (M_oo *ᵥ u) := by
      have h1 : ∀ j : Fin m_out, L j q ^ 2 = lam j * w j ^ 2 := fun j => by
        change (Real.sqrt (lam j) * ((Wᴴ * U_mat) *ᵥ q.ofLp) j) ^ 2 = lam j * (Wᴴ *ᵥ u) j ^ 2
        rw [mul_pow, Real.sq_sqrt (hlam_pos j).le, Matrix.mulVec_mulVec]
      simp_rw [h1]
      calc ∑ j : Fin m_out, lam j * w j ^ 2
          = w ⬝ᵥ (Matrix.diagonal lam *ᵥ w) := by
            simp only [dotProduct, Matrix.mulVec_diagonal]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = (Wᴴ *ᵥ u) ⬝ᵥ (Matrix.diagonal lam *ᵥ (Wᴴ *ᵥ u)) := rfl
        _ = (Wᵀ *ᵥ u) ⬝ᵥ (Matrix.diagonal lam *ᵥ (Wᴴ *ᵥ u)) := rfl
        _ = (u ᵥ* W) ⬝ᵥ (Matrix.diagonal lam *ᵥ (Wᴴ *ᵥ u)) := by rw [mulVec_transpose]
        _ = u ⬝ᵥ (W *ᵥ (Matrix.diagonal lam *ᵥ (Wᴴ *ᵥ u))) := (dotProduct_mulVec _ _ _).symm
        _ = u ⬝ᵥ ((W * Matrix.diagonal lam * Wᴴ) *ᵥ u) := by
            simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = u ⬝ᵥ (M_oo *ᵥ u) := by rw [← hMoo_spec]
    rw [hsum]
    exact hschur q
  -- Apply 1D directional oscillator bound to each `(L j, b_out_rot j)` and sum over `j`.
  have hdir : ∀ j : Fin m_out,
      Real.sqrt (lam j) * ∫ q, ‖ψ q‖ ^ 2 ∂μ
        ≤ (∫ q, ‖fderiv ℝ ψ q (b_out_rot j : E)‖ ^ 2 ∂μ) + ∫ q, L j q ^ 2 * ‖ψ q‖ ^ 2 ∂μ := by
    intro j
    simpa [hL_diag j] using directional_oscillator_bound_complex (μ := μ) (L j) (b_out_rot j : E) hψ hc
  have hsum_dir : (∑ j : Fin m_out, Real.sqrt (lam j)) * ∫ q, ‖ψ q‖ ^ 2 ∂μ
      ≤ (∑ j : Fin m_out, ∫ q, ‖fderiv ℝ ψ q (b_out_rot j : E)‖ ^ 2 ∂μ)
        + ∑ j : Fin m_out, ∫ q, L j q ^ 2 * ‖ψ q‖ ^ 2 ∂μ := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hdir j
  -- Dominate `∑ j, ∫ (L j q)² ‖ψ q‖²` by `∫ quadForm M q * ‖ψ q‖²`.
  have hint_L : ∀ j : Fin m_out, Integrable (fun q => L j q ^ 2 * ‖ψ q‖ ^ 2) μ := fun j =>
    (((L j).continuous.pow 2).mul (continuous_norm_sq_bo hψ.continuous)).integrable_of_hasCompactSupport
      (hcs_norm_sq_bo hc).mul_left
  have hquad_cont : Continuous (quadForm M) := by
    unfold quadForm
    simp only [dotProduct, Matrix.mulVec]
    fun_prop
  have hint_Q : Integrable (fun q => quadForm M q * ‖ψ q‖ ^ 2) μ :=
    (hquad_cont.mul (continuous_norm_sq_bo hψ.continuous)).integrable_of_hasCompactSupport
      (hcs_norm_sq_bo hc).mul_left
  have hpot_le : ∑ j : Fin m_out, ∫ q, L j q ^ 2 * ‖ψ q‖ ^ 2 ∂μ
      ≤ ∫ q, quadForm M q * ‖ψ q‖ ^ 2 ∂μ := by
    rw [← integral_finsetSum _ fun j _ => hint_L j]
    refine integral_mono (integrable_finsetSum _ fun j _ => hint_L j) hint_Q fun q => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hL_sq_le q) (sq_nonneg _)
  -- Parseval gradient split: `∑ i, ∫ ‖Dψ e_i‖² = ∑ a, ∫ ‖Dψ b_in a‖² + ∑ j, ∫ ‖Dψ b_out_rot j‖²`.
  have hint_grad : ∀ v : E, Integrable (fun q => ‖fderiv ℝ ψ q v‖ ^ 2) μ := fun v =>
    (continuous_norm_sq_bo (contDiff_fderiv_apply_bo hψ v)).integrable_of_hasCompactSupport
      (hcs_norm_sq_bo (hcs_fderiv_apply_bo hc v))
  have hgrad_split :
      ∑ i : Fin d, ∫ q, ‖fderiv ℝ ψ q (EuclideanSpace.basisFun (Fin d) ℝ i)‖ ^ 2 ∂μ
        = (∑ a : Fin (Module.finrank ℝ S_in), ∫ q, ‖fderiv ℝ ψ q (b_in a : E)‖ ^ 2 ∂μ)
          + ∑ j : Fin m_out, ∫ q, ‖fderiv ℝ ψ q (b_out_rot j : E)‖ ^ 2 ∂μ := by
    rw [← integral_finsetSum _ fun i _ => hint_grad _,
      ← integral_finsetSum _ fun a _ => hint_grad _,
      ← integral_finsetSum _ fun j _ => hint_grad _,
      ← integral_add (integrable_finsetSum _ fun a _ => hint_grad _)
        (integrable_finsetSum _ fun j _ => hint_grad _)]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    exact sum_norm_clm_apply_sq_split (EuclideanSpace.basisFun (Fin d) ℝ) S_in b_in b_out_rot
      (fderiv ℝ ψ q)
  -- Hansen trace bound: `Tr(K_outᴴ √M K_out) ≤ Tr(√M_oo) = ∑ j, √(lam j)`.
  have htrace_sqrt_Moo : ∑ j : Fin m_out, Real.sqrt (lam j) = (CFC.sqrt M_oo).trace := by
    simpa [RCLike.re_to_real] using (re_trace_sqrt_eq_sum_sqrt_eigenvalues hMoo.posSemidef).symm
  have hhansen : (K_outᴴ * CFC.sqrt M * K_out).trace ≤ (CFC.sqrt M_oo).trace := by
    simpa [RCLike.re_to_real, M_oo] using
      hansen_trace_sqrt_matrix hM.posSemidef (subspaceIsometry_conjTranspose_mul_self_le_one S_inᗮ b_out)
  -- Trace complementarity: `Tr(√M) - Tr(K_outᴴ √M K_out) = Tr(P_in √M P_in)`.
  have htrace_comp : (CFC.sqrt M).trace - (K_outᴴ * CFC.sqrt M * K_out).trace
      = (subspaceProjMatrix S_in * CFC.sqrt M * subspaceProjMatrix S_in).trace := by
    have h1 : (K_outᴴ * CFC.sqrt M * K_out).trace = (CFC.sqrt M * (K_out * K_outᴴ)).trace := by
      rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
    have h2 : (subspaceProjMatrix S_in * CFC.sqrt M * subspaceProjMatrix S_in).trace
        = (CFC.sqrt M * subspaceProjMatrix S_in).trace := by
      rw [Matrix.trace_mul_cycle, subspaceProjMatrix_mul_self, Matrix.trace_mul_comm]
    have h3 : (CFC.sqrt M * subspaceProjMatrix S_in).trace + (CFC.sqrt M * (K_out * K_outᴴ)).trace
        = (CFC.sqrt M).trace := by
      have hsum_proj : subspaceProjMatrix S_in + K_out * K_outᴴ = 1 :=
        subspaceProjMatrix_add_orthogonal S_in
      rw [← Matrix.trace_add, ← Matrix.mul_add, hsum_proj, Matrix.mul_one]
    linarith
  have hnorm_nn : 0 ≤ ∫ q, ‖ψ q‖ ^ 2 ∂μ := integral_nonneg fun q => sq_nonneg _
  have htrace_mul :
      (K_outᴴ * CFC.sqrt M * K_out).trace * ∫ q, ‖ψ q‖ ^ 2 ∂μ
        ≤ (∑ j : Fin m_out, Real.sqrt (lam j)) * ∫ q, ‖ψ q‖ ^ 2 ∂μ := by
    rw [htrace_sqrt_Moo]
    exact mul_le_mul_of_nonneg_right hhansen hnorm_nn
  have htrace_comp_mul :
      ((CFC.sqrt M).trace - (K_outᴴ * CFC.sqrt M * K_out).trace) * ∫ q, ‖ψ q‖ ^ 2 ∂μ
        = (subspaceProjMatrix S_in * CFC.sqrt M * subspaceProjMatrix S_in).trace
            * ∫ q, ‖ψ q‖ ^ 2 ∂μ := by
    rw [htrace_comp]
  linarith

/-- **Lemma 6.3 (`lem:vacuum`, with multiplication potential `V`)**:
Adding any multiplication potential `V : ℝ^d → ℝ` with `V q * ‖ψ q‖²` integrable yields
`½ ∫ |P_in ∇ψ|² + ∫ V |ψ|² - ½ Tr(P_in ω P_in) ∫ |ψ|² ≤ ½ ∫ (|∇ψ|² + (q·ω²q)|ψ|²) - ½ Tr(ω) ∫ |ψ|² + ∫ V |ψ|²`. -/
theorem paperI_lemma_6_3_vacuum {d : ℕ}
    (S_in : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [μ.IsAddHaarMeasure]
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    {ψ : EuclideanSpace ℝ (Fin d) → ℂ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    (1 / 2 : ℝ) * (∑ a : Fin (Module.finrank ℝ S_in),
        ∫ q, ‖fderiv ℝ ψ q (stdOrthonormalBasis ℝ S_in a : EuclideanSpace ℝ (Fin d))‖ ^ 2 ∂μ)
      + ∫ q, V q * ‖ψ q‖ ^ 2 ∂μ
      - (1 / 2 : ℝ) * (subspaceProjMatrix S_in * CFC.sqrt M * subspaceProjMatrix S_in).trace
          * ∫ q, ‖ψ q‖ ^ 2 ∂μ
    ≤ (1 / 2 : ℝ) * ((∑ i : Fin d,
          ∫ q, ‖fderiv ℝ ψ q (EuclideanSpace.basisFun (Fin d) ℝ i)‖ ^ 2 ∂μ)
        + ∫ q, quadForm M q * ‖ψ q‖ ^ 2 ∂μ)
      - (1 / 2 : ℝ) * (CFC.sqrt M).trace * ∫ q, ‖ψ q‖ ^ 2 ∂μ
      + ∫ q, V q * ‖ψ q‖ ^ 2 ∂μ := by
  have h := paperI_lemma_6_3_vacuum_core (μ := μ) S_in hM hψ hc
  linarith

end VacuumSeparation

/-! ### Part 4: Assumption 6.1 (`ass:H`), Steps 1–4, and Theorem 6.2 (`thm:abstractBO`) -/

section AbstractBlockBO

/-- Extended-real block Hardy density `h_Q² / (8 u_Q(q))` in `ℝ≥0∞`:
equals `0` when `h_Q = 0` (even if `u_Q(q) = 0`), `∞` when `h_Q > 0` and `u_Q(q) = 0`,
and `ENNReal.ofReal (h_Q² / (8 u_Q(q)))` when `h_Q > 0` and `u_Q(q) > 0`. -/
noncomputable def blockHardyDensity (h u : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (h ^ 2 / 8) * (ENNReal.ofReal u)⁻¹

lemma blockHardyDensity_eq_zero_of_eq_zero {h u : ℝ} (hh : h = 0) :
    blockHardyDensity h u = 0 := by
  simp [blockHardyDensity, hh]

lemma blockHardyDensity_eq_top_of_pos_of_zero {h : ℝ} (hh : 0 < h) :
    blockHardyDensity h 0 = ⊤ := by
  unfold blockHardyDensity
  have hne : ENNReal.ofReal (h ^ 2 / 8) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (by positivity)).ne'
  simp [ENNReal.ofReal_zero, ENNReal.inv_zero, ENNReal.mul_top hne]

lemma blockHardyDensity_eq_ofReal {h u : ℝ} (hu : 0 < u) :
    blockHardyDensity h u = ENNReal.ofReal (h ^ 2 / (8 * u)) := by
  unfold blockHardyDensity
  rw [← ENNReal.ofReal_inv_of_pos hu, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

lemma coe_blockHardyDensity_eq_ereal {h u : ℝ} (hh : 0 ≤ h) (hu : 0 ≤ u) :
    (blockHardyDensity h u : EReal) = hardyBlockTermEReal h u := by
  by_cases hh0 : h = 0
  · simp [blockHardyDensity, hardyBlockTermEReal, hh0]
  · have hhpos : 0 < h := lt_of_le_of_ne hh (Ne.symm hh0)
    by_cases hu0 : u = 0
    · rw [hu0, blockHardyDensity_eq_top_of_pos_of_zero hhpos]
      simp [hardyBlockTermEReal, hh0]
    · have hupos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      rw [blockHardyDensity_eq_ofReal hupos]
      simp only [hardyBlockTermEReal, hu0, ↓reduceIte]
      rw [EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]

/-- **Theorem 6.2, Step 1 (splitting the oscillator)**:
For `ω² > 0`, `0 ≤ Θ ≤ θ₀ ω²` with `θ₀ < 1`, setting `ω_θ := (ω² - Θ)^{1/2}` and
`D_θ := ½ Tr(ω - ω_θ)`, one has on `C¹_c(ℝ^d, ℂ)`:
`½ ∫ |P_in ∇ψ|² + ½ ∫ (q·Θq)|ψ|² - ½ Tr(P_in ω P_in) ∫ |ψ|² - D_θ ∫ |ψ|²`
`  ≤ ½ ∫ (|∇ψ|² + (q·ω²q)|ψ|²) - ½ Tr(ω) ∫ |ψ|²`. -/
theorem paperI_abstractBO_step1 {d : ℕ}
    (S_in : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    {ω2 Θ : Matrix (Fin d) (Fin d) ℝ} {θ₀ : ℝ}
    (hω2 : ω2.PosDef) (hΘ : Θ.PosSemidef) (hθ₀ : θ₀ < 1) (hΘ_le : Θ ≤ θ₀ • ω2)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [μ.IsAddHaarMeasure]
    {ψ : EuclideanSpace ℝ (Fin d) → ℂ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    (1 / 2 : ℝ) * (∑ a : Fin (Module.finrank ℝ S_in),
        ∫ q, ‖fderiv ℝ ψ q (stdOrthonormalBasis ℝ S_in a : EuclideanSpace ℝ (Fin d))‖ ^ 2 ∂μ)
      + (1 / 2 : ℝ) * ∫ q, quadForm Θ q * ‖ψ q‖ ^ 2 ∂μ
      - (1 / 2 : ℝ) * (subspaceProjMatrix S_in * CFC.sqrt ω2 * subspaceProjMatrix S_in).trace
          * ∫ q, ‖ψ q‖ ^ 2 ∂μ
      - (1 / 2 : ℝ) * (CFC.sqrt ω2 - CFC.sqrt (ω2 - Θ)).trace * ∫ q, ‖ψ q‖ ^ 2 ∂μ
    ≤ (1 / 2 : ℝ) * ((∑ i : Fin d,
          ∫ q, ‖fderiv ℝ ψ q (EuclideanSpace.basisFun (Fin d) ℝ i)‖ ^ 2 ∂μ)
        + ∫ q, quadForm ω2 q * ‖ψ q‖ ^ 2 ∂μ)
      - (1 / 2 : ℝ) * (CFC.sqrt ω2).trace * ∫ q, ‖ψ q‖ ^ 2 ∂μ := by
  have hωθ_pd : (ω2 - Θ).PosDef := (lem_weight_matrix_real hω2 hΘ hθ₀ hΘ_le).1
  have hle_mat : ω2 - Θ ≤ ω2 := by
    change (ω2 - (ω2 - Θ)).PosSemidef
    simpa [sub_sub_cancel] using hΘ
  have hsqrt_le : CFC.sqrt (ω2 - Θ) ≤ CFC.sqrt ω2 :=
    sqrt_le_sqrt_real hωθ_pd.posSemidef hω2.posSemidef hle_mat
  -- Monotonicity of projected trace: `Tr(P_in ω_θ P_in) ≤ Tr(P_in ω P_in)`.
  have hproj_le :
      (subspaceProjMatrix S_in * CFC.sqrt (ω2 - Θ) * subspaceProjMatrix S_in).trace
        ≤ (subspaceProjMatrix S_in * CFC.sqrt ω2 * subspaceProjMatrix S_in).trace := by
    have h1 : (subspaceProjMatrix S_in * CFC.sqrt (ω2 - Θ) * subspaceProjMatrix S_in).trace
        = (subspaceProjMatrix S_in * CFC.sqrt (ω2 - Θ)).trace := by
      rw [Matrix.trace_mul_cycle, subspaceProjMatrix_mul_self]
    have h2 : (subspaceProjMatrix S_in * CFC.sqrt ω2 * subspaceProjMatrix S_in).trace
        = (subspaceProjMatrix S_in * CFC.sqrt ω2).trace := by
      rw [Matrix.trace_mul_cycle, subspaceProjMatrix_mul_self]
    rw [h1, h2]
    simpa [RCLike.re_to_real] using re_trace_mul_le_of_le (subspaceProjMatrix_posSemidef S_in) hsqrt_le
  -- Apply Lemma 6.3 (`lem:vacuum`) with frequency matrix `ω2 - Θ`.
  have hvac := paperI_lemma_6_3_vacuum_core (μ := μ) S_in hωθ_pd hψ hc
  -- Split `∫ (q · ω² q) |ψ|² = ∫ (q · (ω² - Θ) q) |ψ|² + ∫ (q · Θ q) |ψ|²`.
  have hquad_cont : ∀ A : Matrix (Fin d) (Fin d) ℝ, Continuous (quadForm A) := fun A => by
    unfold quadForm; simp only [dotProduct, Matrix.mulVec]; fun_prop
  have hint_ωθ : Integrable (fun q => quadForm (ω2 - Θ) q * ‖ψ q‖ ^ 2) μ :=
    ((hquad_cont (ω2 - Θ)).mul (continuous_norm_sq_bo hψ.continuous)).integrable_of_hasCompactSupport
      (hcs_norm_sq_bo hc).mul_left
  have hint_Θ : Integrable (fun q => quadForm Θ q * ‖ψ q‖ ^ 2) μ :=
    ((hquad_cont Θ).mul (continuous_norm_sq_bo hψ.continuous)).integrable_of_hasCompactSupport
      (hcs_norm_sq_bo hc).mul_left
  have hquad_split : ∫ q, quadForm ω2 q * ‖ψ q‖ ^ 2 ∂μ
      = (∫ q, quadForm (ω2 - Θ) q * ‖ψ q‖ ^ 2 ∂μ) + ∫ q, quadForm Θ q * ‖ψ q‖ ^ 2 ∂μ := by
    rw [← integral_add hint_ωθ hint_Θ]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only
    have hq : quadForm ω2 q = quadForm (ω2 - Θ) q + quadForm Θ q := by
      simp only [quadForm, Matrix.sub_mulVec, dotProduct_sub]; ring
    rw [hq]; ring
  have htr_sub : (CFC.sqrt ω2 - CFC.sqrt (ω2 - Θ)).trace
      = (CFC.sqrt ω2).trace - (CFC.sqrt (ω2 - Θ)).trace := Matrix.trace_sub _ _
  have hnorm_nn : 0 ≤ ∫ q, ‖ψ q‖ ^ 2 ∂μ := integral_nonneg fun q => sq_nonneg _
  have hproj_mul :
      (subspaceProjMatrix S_in * CFC.sqrt (ω2 - Θ) * subspaceProjMatrix S_in).trace * ∫ q, ‖ψ q‖ ^ 2 ∂μ
        ≤ (subspaceProjMatrix S_in * CFC.sqrt ω2 * subspaceProjMatrix S_in).trace * ∫ q, ‖ψ q‖ ^ 2 ∂μ :=
    mul_le_mul_of_nonneg_right hproj_le hnorm_nn
  rw [hquad_split, htr_sub]
  linarith

/-- **Theorem 6.2, Step 2 (block Hardy lower bound in `ℝ≥0∞`)**:
For mutually orthogonal block subspaces `S Q ⊂ ℝ^d` (`Q ∈ P`), linear maps `r Q : ℝ^d →L[ℝ] F`
satisfying `‖G'_Q‖ ≤ 1`, and `h_Q := max (tr G'_Q - 2) 0`, on `C¹_c(ℝ^d, ℂ)`:
`∫⁻ q, (∑ Q ∈ P, blockHardyDensity (h_Q Q) ‖r Q q‖²) * ENNReal.ofReal ‖ψ q‖² ∂μ`
`  ≤ ENNReal.ofReal ((1 / 2) * ∑ a, ∫ ‖Dψ (b_in a)‖²)`. -/
theorem paperI_abstractBO_step2 {d : ℕ} {ι : Type*} {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (P : Finset ι) (S : ι → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (horth : ∀ Q₁ ∈ P, ∀ Q₂ ∈ P, Q₁ ≠ Q₂ → ∀ x ∈ S Q₁, ∀ y ∈ S Q₂, ⟪x, y⟫_ℝ = 0)
    (r : ι → EuclideanSpace ℝ (Fin d) →L[ℝ] F)
    (hG : ∀ Q ∈ P, ∀ y : F,
      ∑ a : Fin (Module.finrank ℝ (S Q)),
        ⟪r Q (stdOrthonormalBasis ℝ (S Q) a : EuclideanSpace ℝ (Fin d)), y⟫_ℝ ^ 2 ≤ ‖y‖ ^ 2)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [μ.IsAddHaarMeasure]
    {ψ : EuclideanSpace ℝ (Fin d) → ℂ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    let h_Q : ι → ℝ := fun Q =>
      max ((∑ a : Fin (Module.finrank ℝ (S Q)),
        ‖r Q (stdOrthonormalBasis ℝ (S Q) a : EuclideanSpace ℝ (Fin d))‖ ^ 2) - 2) 0
    ∫⁻ q, (∑ Q ∈ P, blockHardyDensity (h_Q Q) (‖r Q q‖ ^ 2)) * ENNReal.ofReal (‖ψ q‖ ^ 2) ∂μ
      ≤ ENNReal.ofReal ((1 / 2 : ℝ) * ∑ a : Fin (Module.finrank ℝ ↥(⨆ Q ∈ P, S Q)),
          ∫ q, ‖fderiv ℝ ψ q (stdOrthonormalBasis ℝ ↥(⨆ Q ∈ P, S Q) a : EuclideanSpace ℝ (Fin d))‖ ^ 2 ∂μ) := by
  intro h_Q
  let E := EuclideanSpace ℝ (Fin d)
  set S_in : Submodule ℝ E := ⨆ Q ∈ P, S Q
  have hblock : ∀ Q ∈ P,
      ∫⁻ q, blockHardyDensity (h_Q Q) (‖r Q q‖ ^ 2) * ENNReal.ofReal (‖ψ q‖ ^ 2) ∂μ
        ≤ ENNReal.ofReal ((1 / 2 : ℝ) * ∑ a : Fin (Module.finrank ℝ (S Q)),
            ∫ q, ‖fderiv ℝ ψ q (stdOrthonormalBasis ℝ (S Q) a : E)‖ ^ 2 ∂μ) := by
    intro Q hQ
    by_cases hpos : 0 < h_Q Q
    · have htr : h_Q Q = (∑ a : Fin (Module.finrank ℝ (S Q)),
          ‖r Q (stdOrthonormalBasis ℝ (S Q) a : E)‖ ^ 2) - 2 * 1 := by
        simp only [h_Q, mul_one]
        exact max_eq_left (by
          by_contra hlt
          push Not at hlt
          have h0 : h_Q Q = 0 := max_eq_right hlt.le
          rw [h0] at hpos
          exact lt_irrefl 0 hpos)
      have hH := hardy_field_complex_lintegral (μ := μ)
        (fun a => (stdOrthonormalBasis ℝ (S Q) a : E)) (r Q)
        (Gn := 1) one_pos (by simpa [one_mul] using hG Q hQ) hpos htr hψ hc
      have hmul_half := mul_le_mul_of_nonneg_left hH (zero_le (a := ENNReal.ofReal (1 / 2 : ℝ)))
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hmul_half
      have hconst : ∀ q : E,
          ENNReal.ofReal (1 / 2 : ℝ) *
              (ENNReal.ofReal (h_Q Q ^ 2 / (4 * 1)) * (ENNReal.ofReal (‖r Q q‖ ^ 2))⁻¹ *
                ENNReal.ofReal (‖ψ q‖ ^ 2))
            = blockHardyDensity (h_Q Q) (‖r Q q‖ ^ 2) * ENNReal.ofReal (‖ψ q‖ ^ 2) := by
        intro q
        unfold blockHardyDensity
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 3; ring
      simp_rw [hconst] at hmul_half
      rw [← ENNReal.ofReal_mul (by positivity)] at hmul_half
      exact hmul_half
    · have h0 : h_Q Q = 0 := le_antisymm (not_lt.1 hpos) (le_max_right _ _)
      simp only [blockHardyDensity_eq_zero_of_eq_zero h0, zero_mul, lintegral_zero, zero_le]
  -- Sum over `Q ∈ P` using `lintegral_finsetSum` (measurability from continuity of `r Q`, `ψ`).
  have hmeas_block : ∀ Q ∈ P, Measurable fun q : E =>
      blockHardyDensity (h_Q Q) (‖r Q q‖ ^ 2) * ENNReal.ofReal (‖ψ q‖ ^ 2) := by
    intro Q _
    unfold blockHardyDensity
    have h1 : Measurable fun q : E => (ENNReal.ofReal (‖r Q q‖ ^ 2))⁻¹ :=
      ((ENNReal.continuous_ofReal.comp ((r Q).continuous.norm.pow 2)).measurable).inv
    have h2 : Measurable fun q : E => ENNReal.ofReal (‖ψ q‖ ^ 2) :=
      ENNReal.continuous_ofReal.measurable.comp (continuous_norm_sq_bo hψ.continuous).measurable
    exact (measurable_const.mul h1).mul h2
  have hsum_lint :
      ∫⁻ q, (∑ Q ∈ P, blockHardyDensity (h_Q Q) (‖r Q q‖ ^ 2)) * ENNReal.ofReal (‖ψ q‖ ^ 2) ∂μ
        = ∑ Q ∈ P, ∫⁻ q, blockHardyDensity (h_Q Q) (‖r Q q‖ ^ 2) * ENNReal.ofReal (‖ψ q‖ ^ 2) ∂μ := by
    simp_rw [Finset.sum_mul]
    exact lintegral_finsetSum P hmeas_block
  rw [hsum_lint]
  have hsum_le :
      ∑ Q ∈ P, ∫⁻ q, blockHardyDensity (h_Q Q) (‖r Q q‖ ^ 2) * ENNReal.ofReal (‖ψ q‖ ^ 2) ∂μ
        ≤ ∑ Q ∈ P, ENNReal.ofReal ((1 / 2 : ℝ) * ∑ a : Fin (Module.finrank ℝ (S Q)),
            ∫ q, ‖fderiv ℝ ψ q (stdOrthonormalBasis ℝ (S Q) a : E)‖ ^ 2 ∂μ) :=
    Finset.sum_le_sum hblock
  have hrhs_nn : ∀ Q ∈ P,
      0 ≤ (1 / 2 : ℝ) * ∑ a : Fin (Module.finrank ℝ (S Q)),
        ∫ q, ‖fderiv ℝ ψ q (stdOrthonormalBasis ℝ (S Q) a : E)‖ ^ 2 ∂μ := fun Q _ =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
  rw [← ENNReal.ofReal_sum_of_nonneg hrhs_nn] at hsum_le
  -- Combine block kinetic energies into `S_in` kinetic energy via `sum_norm_clm_apply_sq_blocks`.
  have hint_grad : ∀ v : E, Integrable (fun q => ‖fderiv ℝ ψ q v‖ ^ 2) μ := fun v =>
    (continuous_norm_sq_bo (contDiff_fderiv_apply_bo hψ v)).integrable_of_hasCompactSupport
      (hcs_norm_sq_bo (hcs_fderiv_apply_bo hc v))
  have hgrad_eq :
      ∑ Q ∈ P, (1 / 2 : ℝ) * ∑ a : Fin (Module.finrank ℝ (S Q)),
          ∫ q, ‖fderiv ℝ ψ q (stdOrthonormalBasis ℝ (S Q) a : E)‖ ^ 2 ∂μ
        = (1 / 2 : ℝ) * ∑ a : Fin (Module.finrank ℝ S_in),
            ∫ q, ‖fderiv ℝ ψ q (stdOrthonormalBasis ℝ S_in a : E)‖ ^ 2 ∂μ := by
    rw [← Finset.mul_sum]
    congr 1
    have h1 : ∀ Q ∈ P,
        ∑ a : Fin (Module.finrank ℝ (S Q)),
          ∫ q, ‖fderiv ℝ ψ q (stdOrthonormalBasis ℝ (S Q) a : E)‖ ^ 2 ∂μ
        = ∫ q, ∑ a : Fin (Module.finrank ℝ (S Q)),
            ‖fderiv ℝ ψ q (stdOrthonormalBasis ℝ (S Q) a : E)‖ ^ 2 ∂μ := fun Q _ =>
      (integral_finsetSum _ fun a _ => hint_grad _).symm
    rw [Finset.sum_congr rfl h1,
      ← integral_finsetSum P fun Q _ => integrable_finsetSum _ fun a _ => hint_grad _,
      ← integral_finsetSum _ fun a _ => hint_grad _]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    exact (sum_norm_clm_apply_sq_blocks P S horth (stdOrthonormalBasis ℝ S_in)
      (fun Q => stdOrthonormalBasis ℝ (S Q)) (fderiv ℝ ψ q)).symm
  rwa [hgrad_eq] at hsum_le

/-- **Assumption 6.1 (`ass:H`)**: bundled data and hypotheses for Theorem 6.2 (`thm:abstractBO`). -/
structure AbstractBOHyp (d : ℕ) (ι : Type*) (F : Type*) (S_el : Type*)
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] where
  P : Finset ι
  vol : ι → ℝ
  vol_pos : ∀ Q ∈ P, 0 < vol Q
  ω2 : Matrix (Fin d) (Fin d) ℝ
  ω2_posDef : ω2.PosDef
  -- (H1) Mutually orthogonal block subspaces
  S : ι → Submodule ℝ (EuclideanSpace ℝ (Fin d))
  S_orth : ∀ Q₁ ∈ P, ∀ Q₂ ∈ P, Q₁ ≠ Q₂ → ∀ x ∈ S Q₁, ∀ y ∈ S Q₂, ⟪x, y⟫_ℝ = 0
  -- (H2) Gram maps with `‖G'_Q‖ ≤ 1`
  r : ι → EuclideanSpace ℝ (Fin d) →L[ℝ] F
  G_norm_le_one : ∀ Q ∈ P, ∀ y : F,
    ∑ a : Fin (Module.finrank ℝ (S Q)),
      ⟪r Q (stdOrthonormalBasis ℝ (S Q) a : EuclideanSpace ℝ (Fin d)), y⟫_ℝ ^ 2 ≤ ‖y‖ ^ 2
  -- (H3) Weight matrix and non-negative block gradient energies
  Θ : Matrix (Fin d) (Fin d) ℝ
  θ₀ : ℝ
  θ₀_pos : 0 < θ₀
  θ₀_lt_one : θ₀ < 1
  Θ_posSemidef : Θ.PosSemidef
  Θ_le : Θ ≤ θ₀ • ω2
  E_blk : ι → EuclideanSpace ℝ (Fin d) → ℝ
  E_blk_nonneg : ∀ Q ∈ P, ∀ q, 0 ≤ E_blk Q q
  E_blk_meas : ∀ Q ∈ P, Measurable (E_blk Q)
  c_θ : ℝ
  c_θ_pos : 0 < c_θ
  weight_ge : ∀ q, c_θ * ∑ Q ∈ P, E_blk Q q ≤ (1 / 2 : ℝ) * quadForm Θ q
  -- (H4) Electron states and local energy bound
  el_nonempty : Nonempty S_el
  T_el : S_el → ℝ
  T_el_nonneg : ∀ φ, 0 ≤ T_el φ
  m_el : ι → S_el → ℝ
  m_el_nonneg : ∀ Q ∈ P, ∀ φ, 0 ≤ m_el Q φ
  m_el_sum_le_one : ∀ φ, ∑ Q ∈ P, m_el Q φ ≤ 1
  ν : ℝ
  ν_ge_one : 1 ≤ ν
  f_blk : ι → EuclideanSpace ℝ (Fin d) → ℝ
  f_blk_nonneg : ∀ Q ∈ P, ∀ q, 0 ≤ f_blk Q q
  W : EuclideanSpace ℝ (Fin d) → ℝ
  W_bddBelow : ∃ cW : ℝ, ∀ q, cW ≤ W q
  W_meas : Measurable W
  W_ge : ∀ q, ⨅ φ : S_el, ((1 - 1 / ν ^ 2) * T_el φ + ∑ Q ∈ P, m_el Q φ * f_blk Q q) ≤ W q
  γ : ℝ
  u_b : ℝ
  Υ : ℝ
  γ_pos : 0 < γ
  u_b_pos : 0 < u_b
  Υ_pos : 0 < Υ
  f_blk_ge : ∀ Q ∈ P, ∀ q, E_blk Q q ≤ Υ * ‖r Q q‖ ^ 2 →
    γ * min (‖r Q q‖ ^ 2) u_b / vol Q ≤ f_blk Q q
  cθ_Υ_ge : ∀ Q ∈ P, γ / vol Q ≤ c_θ * Υ

namespace AbstractBOHyp

variable {d : ℕ} {ι F S_el : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Subspace `S_in := ⨆ Q ∈ P, S Q`. -/
def S_in (H : AbstractBOHyp d ι F S_el) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  ⨆ Q ∈ H.P, H.S Q

/-- Block field mass `u_Q(q) := ‖r_Q(q)‖²`. -/
def u_blk (H : AbstractBOHyp d ι F S_el) (Q : ι) (q : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖H.r Q q‖ ^ 2

/-- Gram excess `h_Q := (tr G'_Q - 2)_+`. -/
noncomputable def h_blk (H : AbstractBOHyp d ι F S_el) (Q : ι) : ℝ :=
  max ((∑ a : Fin (Module.finrank ℝ (H.S Q)),
    ‖H.r Q (stdOrthonormalBasis ℝ (H.S Q) a : EuclideanSpace ℝ (Fin d))‖ ^ 2) - 2) 0

lemma h_blk_nonneg (H : AbstractBOHyp d ι F S_el) (Q : ι) : 0 ≤ H.h_blk Q := le_max_right _ _

/-- Block mean electron density `ρ̄_Q(φ) := m_Q(φ) / |Q|`. -/
noncomputable def rhoBar (H : AbstractBOHyp d ι F S_el) (Q : ι) (φ : S_el) : ℝ :=
  H.m_el Q φ / H.vol Q

/-- Vacuum mismatch `D_θ := ½ Tr(ω - ω_θ)`. -/
noncomputable def D_θ (H : AbstractBOHyp d ι F S_el) : ℝ :=
  (1 / 2 : ℝ) * (CFC.sqrt H.ω2 - CFC.sqrt (H.ω2 - H.Θ)).trace

/-- Inner zero-point loss `V_0 := ½ Tr(P_in ω P_in)`. -/
noncomputable def V_0 (H : AbstractBOHyp d ι F S_el) : ℝ :=
  (1 / 2 : ℝ) * (subspaceProjMatrix H.S_in * CFC.sqrt H.ω2 * subspaceProjMatrix H.S_in).trace

/-- Lower-bound constant `Y` of Theorem 6.2 (`thm:abstractBO`). -/
noncomputable def Y_val (H : AbstractBOHyp d ι F S_el) : ℝ :=
  (⨅ φ : S_el,
      ((1 - 1 / H.ν ^ 2) * H.T_el φ
        + ∑ Q ∈ H.P, H.h_blk Q * Real.sqrt (H.γ * H.rhoBar Q φ / 2)))
    - ∑ Q ∈ H.P, H.h_blk Q ^ 2 / (2 * H.u_b)

/-- **Step 3 (case distinction)**: for every block `Q ∈ P`, field `q`, and state `φ`,
`γ ρ̄_Q(φ) min(u_Q(q), u_b) ≤ m_Q(φ) f_Q(q) + c_θ E_Q(q)`. -/
lemma step3_block_case (H : AbstractBOHyp d ι F S_el) {Q : ι} (hQ : Q ∈ H.P)
    (q : EuclideanSpace ℝ (Fin d)) (φ : S_el) :
    H.γ * H.rhoBar Q φ * min (H.u_blk Q q) H.u_b
      ≤ H.m_el Q φ * H.f_blk Q q + H.c_θ * H.E_blk Q q := by
  have hvol := H.vol_pos Q hQ
  have hm_nn := H.m_el_nonneg Q hQ φ
  have hf_nn := H.f_blk_nonneg Q hQ q
  have hE_nn := H.E_blk_nonneg Q hQ q
  have hm_le_one : H.m_el Q φ ≤ 1 := by
    calc H.m_el Q φ ≤ ∑ Q' ∈ H.P, H.m_el Q' φ :=
          Finset.single_le_sum (fun Q' hQ' => H.m_el_nonneg Q' hQ' φ) hQ
      _ ≤ 1 := H.m_el_sum_le_one φ
  by_cases hcase : H.E_blk Q q ≤ H.Υ * H.u_blk Q q
  · have h1 := H.f_blk_ge Q hQ q hcase
    have h2 : H.m_el Q φ * (H.γ * min (H.u_blk Q q) H.u_b / H.vol Q) ≤ H.m_el Q φ * H.f_blk Q q :=
      mul_le_mul_of_nonneg_left h1 hm_nn
    have hrew : H.γ * H.rhoBar Q φ * min (H.u_blk Q q) H.u_b
        = H.m_el Q φ * (H.γ * min (H.u_blk Q q) H.u_b / H.vol Q) := by
      unfold rhoBar; ring
    have h3 : 0 ≤ H.c_θ * H.E_blk Q q := mul_nonneg H.c_θ_pos.le hE_nn
    linarith
  · push Not at hcase
    have hu_nn : 0 ≤ H.u_blk Q q := sq_nonneg _
    have hmin_le : min (H.u_blk Q q) H.u_b ≤ H.u_blk Q q := min_le_left _ _
    have hrho_le : H.rhoBar Q φ ≤ 1 / H.vol Q := by
      unfold rhoBar
      exact div_le_div_of_nonneg_right hm_le_one hvol.le
    have h1 : H.γ * H.rhoBar Q φ * min (H.u_blk Q q) H.u_b ≤ (H.γ / H.vol Q) * H.u_blk Q q := by
      calc H.γ * H.rhoBar Q φ * min (H.u_blk Q q) H.u_b
          ≤ H.γ * H.rhoBar Q φ * H.u_blk Q q :=
            mul_le_mul_of_nonneg_left hmin_le (mul_nonneg H.γ_pos.le (div_nonneg hm_nn hvol.le))
        _ ≤ H.γ * (1 / H.vol Q) * H.u_blk Q q :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrho_le H.γ_pos.le) hu_nn
        _ = (H.γ / H.vol Q) * H.u_blk Q q := by ring
    have h2 : (H.γ / H.vol Q) * H.u_blk Q q ≤ H.c_θ * (H.Υ * H.u_blk Q q) := by
      have := mul_le_mul_of_nonneg_right (H.cθ_Υ_ge Q hQ) hu_nn
      linarith
    have h3 : H.c_θ * (H.Υ * H.u_blk Q q) ≤ H.c_θ * H.E_blk Q q :=
      mul_le_mul_of_nonneg_left hcase.le H.c_θ_pos.le
    have h4 : 0 ≤ H.m_el Q φ * H.f_blk Q q := mul_nonneg hm_nn hf_nn
    linarith

/-- **Step 3 + Step 4 (pointwise lower bound in `ℝ≥0∞`, shifted by `c₀`)**:
For every real `c₀` with `c₀ ≤ H.Y_val` and `∀ q, c₀ ≤ H.W q`, one has pointwise for every `q`:
`ENNReal.ofReal (H.Y_val - c₀) ≤ (∑ Q ∈ H.P, blockHardyDensity (H.h_blk Q) (H.u_blk Q q)) + ENNReal.ofReal (H.W q - c₀ + H.c_θ * ∑ Q ∈ H.P, H.E_blk Q q)`. -/
lemma step34_pointwise_ennreal (H : AbstractBOHyp d ι F S_el) {c₀ : ℝ}
    (hcW : ∀ q, c₀ ≤ H.W q) (q : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal (H.Y_val - c₀)
      ≤ (∑ Q ∈ H.P, blockHardyDensity (H.h_blk Q) (H.u_blk Q q))
        + ENNReal.ofReal (H.W q - c₀ + H.c_θ * ∑ Q ∈ H.P, H.E_blk Q q) := by
  -- If any block has `h_Q > 0` and `u_Q(q) = 0`, the RHS is `⊤` and the bound is trivial.
  by_cases htop : ∃ Q ∈ H.P, 0 < H.h_blk Q ∧ H.u_blk Q q = 0
  · obtain ⟨Q, hQ, hhpos, hu0⟩ := htop
    have hQtop : blockHardyDensity (H.h_blk Q) (H.u_blk Q q) = ⊤ := by
      rw [hu0]; exact blockHardyDensity_eq_top_of_pos_of_zero hhpos
    have hsum_top : (∑ Q' ∈ H.P, blockHardyDensity (H.h_blk Q') (H.u_blk Q' q)) = ⊤ :=
      eq_top_iff.2 (hQtop ▸ Finset.single_le_sum
        (f := fun Q' => blockHardyDensity (H.h_blk Q') (H.u_blk Q' q)) (fun _ _ => zero_le) hQ)
    rw [hsum_top, top_add]
    exact le_top
  · -- Otherwise every block with `h_Q > 0` has `u_Q(q) > 0`, so every Hardy term is finite!
    push Not at htop
    let hardyReal : ι → ℝ := fun Q =>
      if H.h_blk Q = 0 then 0 else H.h_blk Q ^ 2 / (8 * H.u_blk Q q)
    have hhardy_nn : ∀ Q ∈ H.P, 0 ≤ hardyReal Q := by
      intro Q _
      dsimp only [hardyReal]
      split_ifs
      · exact le_rfl
      · exact div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
    have hhardy_eq : ∀ Q ∈ H.P,
        blockHardyDensity (H.h_blk Q) (H.u_blk Q q) = ENNReal.ofReal (hardyReal Q) := by
      intro Q hQ
      dsimp only [hardyReal]
      by_cases hh0 : H.h_blk Q = 0
      · simp [hh0, blockHardyDensity_eq_zero_of_eq_zero]
      · simp only [hh0, ↓reduceIte]
        have hhpos : 0 < H.h_blk Q := lt_of_le_of_ne (H.h_blk_nonneg Q) (Ne.symm hh0)
        have hu_ne : H.u_blk Q q ≠ 0 := htop Q hQ hhpos
        have hupos : 0 < H.u_blk Q q := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hu_ne)
        exact blockHardyDensity_eq_ofReal hupos
    rw [Finset.sum_congr rfl hhardy_eq, ← ENNReal.ofReal_sum_of_nonneg hhardy_nn]
    have hEc_nn : 0 ≤ H.W q - c₀ + H.c_θ * ∑ Q ∈ H.P, H.E_blk Q q := by
      have h1 : 0 ≤ H.W q - c₀ := sub_nonneg.2 (hcW q)
      have h2 : 0 ≤ H.c_θ * ∑ Q ∈ H.P, H.E_blk Q q :=
        mul_nonneg H.c_θ_pos.le (Finset.sum_nonneg fun Q hQ => H.E_blk_nonneg Q hQ q)
      linarith
    rw [← ENNReal.ofReal_add (Finset.sum_nonneg hhardy_nn) hEc_nn]
    apply ENNReal.ofReal_le_ofReal
    -- It remains to prove the pure real inequality:
    -- `H.Y_val ≤ (∑ Q ∈ H.P, hardyReal Q) + H.W q + H.c_θ * ∑ Q ∈ H.P, H.E_blk Q q`.
    suffices hreal :
        H.Y_val ≤ (∑ Q ∈ H.P, hardyReal Q) + H.W q + H.c_θ * ∑ Q ∈ H.P, H.E_blk Q q by linarith
    -- For every state `φ : S_el`, combine Step 3 and Step 4 (`prop_configBO_iii_pointwise`).
    have hphi : ∀ φ : S_el,
        ((1 - 1 / H.ν ^ 2) * H.T_el φ
            + ∑ Q ∈ H.P, H.h_blk Q * Real.sqrt (H.γ * H.rhoBar Q φ / 2))
          - ∑ Q ∈ H.P, H.h_blk Q ^ 2 / (2 * H.u_b)
        ≤ (∑ Q ∈ H.P, hardyReal Q)
          + ((1 - 1 / H.ν ^ 2) * H.T_el φ + ∑ Q ∈ H.P, H.m_el Q φ * H.f_blk Q q)
          + H.c_θ * ∑ Q ∈ H.P, H.E_blk Q q := by
      intro φ
      have hblock_pt : ∀ Q ∈ H.P,
          H.h_blk Q * Real.sqrt (H.γ * H.rhoBar Q φ / 2) - H.h_blk Q ^ 2 / (2 * H.u_b)
            ≤ hardyReal Q + (H.m_el Q φ * H.f_blk Q q + H.c_θ * H.E_blk Q q) := by
        intro Q hQ
        have hstep3 := H.step3_block_case hQ q φ
        have hx_nn : 0 ≤ H.γ * H.rhoBar Q φ :=
          mul_nonneg H.γ_pos.le (div_nonneg (H.m_el_nonneg Q hQ φ) (H.vol_pos Q hQ).le)
        by_cases hh0 : H.h_blk Q = 0
        · simp only [hh0, zero_mul, zero_pow two_ne_zero, zero_div, sub_zero, hardyReal, ↓reduceIte,
            zero_add]
          have : 0 ≤ H.γ * H.rhoBar Q φ * min (H.u_blk Q q) H.u_b :=
            mul_nonneg hx_nn (le_min (sq_nonneg _) H.u_b_pos.le)
          linarith
        · have hhpos : 0 < H.h_blk Q := lt_of_le_of_ne (H.h_blk_nonneg Q) (Ne.symm hh0)
          have hupos : 0 < H.u_blk Q q :=
            lt_of_le_of_ne (sq_nonneg _) (Ne.symm (htop Q hQ hhpos))
          have hstep4 := prop_configBO_iii_pointwise hhpos.le hx_nn hupos H.u_b_pos
          have hind_le : (if 0 < H.γ * H.rhoBar Q φ then H.h_blk Q ^ 2 / (2 * H.u_b) else 0)
              ≤ H.h_blk Q ^ 2 / (2 * H.u_b) := by
            split_ifs
            · exact le_rfl
            · exact div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) H.u_b_pos.le)
          have hhardy_val : hardyReal Q = H.h_blk Q ^ 2 / (8 * H.u_blk Q q) := by
            simp [hardyReal, hh0]
          rw [hhardy_val]
          linarith
      have hsum := Finset.sum_le_sum hblock_pt
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum] at hsum
      linarith
    -- Pass to the infimum over `φ : S_el` using `le_ciInf` and `ciInf_le`.
    have : Nonempty S_el := H.el_nonempty
    have hbdd_Y : BddBelow (Set.range fun φ : S_el =>
        (1 - 1 / H.ν ^ 2) * H.T_el φ
          + ∑ Q ∈ H.P, H.h_blk Q * Real.sqrt (H.γ * H.rhoBar Q φ / 2)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨φ, rfl⟩
      have h1 : 0 ≤ 1 - 1 / H.ν ^ 2 := by
        rw [sub_nonneg, div_le_one (by have := H.ν_ge_one; positivity)]
        nlinarith [H.ν_ge_one]
      exact add_nonneg (mul_nonneg h1 (H.T_el_nonneg φ))
        (Finset.sum_nonneg fun Q _ => mul_nonneg (H.h_blk_nonneg Q) (Real.sqrt_nonneg _))
    have hbdd_W : BddBelow (Set.range fun φ : S_el =>
        (1 - 1 / H.ν ^ 2) * H.T_el φ + ∑ Q ∈ H.P, H.m_el Q φ * H.f_blk Q q) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨φ, rfl⟩
      have h1 : 0 ≤ 1 - 1 / H.ν ^ 2 := by
        rw [sub_nonneg, div_le_one (by have := H.ν_ge_one; positivity)]
        nlinarith [H.ν_ge_one]
      exact add_nonneg (mul_nonneg h1 (H.T_el_nonneg φ))
        (Finset.sum_nonneg fun Q hQ => mul_nonneg (H.m_el_nonneg Q hQ φ) (H.f_blk_nonneg Q hQ q))
    have hinf_le : H.Y_val
        ≤ (∑ Q ∈ H.P, hardyReal Q)
          + (⨅ φ : S_el, ((1 - 1 / H.ν ^ 2) * H.T_el φ + ∑ Q ∈ H.P, H.m_el Q φ * H.f_blk Q q))
          + H.c_θ * ∑ Q ∈ H.P, H.E_blk Q q := by
      have hle_all : ∀ φ : S_el,
          H.Y_val - (∑ Q ∈ H.P, hardyReal Q) - H.c_θ * ∑ Q ∈ H.P, H.E_blk Q q
            ≤ (1 - 1 / H.ν ^ 2) * H.T_el φ + ∑ Q ∈ H.P, H.m_el Q φ * H.f_blk Q q := by
        intro φ
        have hYle : H.Y_val
            ≤ ((1 - 1 / H.ν ^ 2) * H.T_el φ
                + ∑ Q ∈ H.P, H.h_blk Q * Real.sqrt (H.γ * H.rhoBar Q φ / 2))
              - ∑ Q ∈ H.P, H.h_blk Q ^ 2 / (2 * H.u_b) := by
          unfold Y_val
          exact sub_le_sub_right (ciInf_le hbdd_Y φ) _
        linarith [hphi φ]
      have := le_ciInf hle_all
      linarith
    linarith [H.W_ge q]

end AbstractBOHyp

/-- **Theorem 6.2 (`thm:abstractBO` (i))**:
Under Assumption 6.1 (`ass:H`), for every `ψ ∈ C¹_c(ℝ^d, ℂ)` with `W(q) ‖ψ(q)‖²` integrable,
`Y ∫ |ψ|² ≤ ½ ∫ |P_in ∇ψ|² + ∫ W |ψ|² + ½ ∫ (q·Θq)|ψ|²`. -/
theorem paperI_theorem_6_2_abstractBO_i {d : ℕ} {ι F S_el : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (H : AbstractBOHyp d ι F S_el)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [μ.IsAddHaarMeasure]
    {ψ : EuclideanSpace ℝ (Fin d) → ℂ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (hW_int : Integrable (fun q => H.W q * ‖ψ q‖ ^ 2) μ) :
    H.Y_val * ∫ q, ‖ψ q‖ ^ 2 ∂μ
      ≤ (1 / 2 : ℝ) * (∑ a : Fin (Module.finrank ℝ H.S_in),
          ∫ q, ‖fderiv ℝ ψ q (stdOrthonormalBasis ℝ H.S_in a : EuclideanSpace ℝ (Fin d))‖ ^ 2 ∂μ)
        + ∫ q, H.W q * ‖ψ q‖ ^ 2 ∂μ
        + (1 / 2 : ℝ) * ∫ q, quadForm H.Θ q * ‖ψ q‖ ^ 2 ∂μ := by
  obtain ⟨cW, hcW⟩ := H.W_bddBelow
  set c₀ : ℝ := min cW H.Y_val
  have hcW0 : ∀ q, c₀ ≤ H.W q := fun q => le_trans (min_le_left _ _) (hcW q)
  have hcY0 : 0 ≤ H.Y_val - c₀ := sub_nonneg.2 (min_le_right _ _)
  -- Integrate the pointwise `ℝ≥0∞` bound of Steps 3–4 against `‖ψ(q)‖² dμ`.
  have hint_norm : Integrable (fun q => ‖ψ q‖ ^ 2) μ :=
    (continuous_norm_sq_bo hψ.continuous).integrable_of_hasCompactSupport (hcs_norm_sq_bo hc)
  have hnorm_nn : 0 ≤ ∫ q, ‖ψ q‖ ^ 2 ∂μ := integral_nonneg fun q => sq_nonneg _
  have hstep34_int :
      ENNReal.ofReal ((H.Y_val - c₀) * ∫ q, ‖ψ q‖ ^ 2 ∂μ)
        ≤ (∫⁻ q, (∑ Q ∈ H.P, blockHardyDensity (H.h_blk Q) (H.u_blk Q q))
              * ENNReal.ofReal (‖ψ q‖ ^ 2) ∂μ)
          + ∫⁻ q, ENNReal.ofReal ((H.W q - c₀ + H.c_θ * ∑ Q ∈ H.P, H.E_blk Q q) * ‖ψ q‖ ^ 2) ∂μ := by
    have hlhs : ENNReal.ofReal ((H.Y_val - c₀) * ∫ q, ‖ψ q‖ ^ 2 ∂μ)
        = ∫⁻ q, ENNReal.ofReal (H.Y_val - c₀) * ENNReal.ofReal (‖ψ q‖ ^ 2) ∂μ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hcY0,
        ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_norm
          (Eventually.of_forall fun q => sq_nonneg _)]
    rw [hlhs]
    have hmeas1 : Measurable fun q : EuclideanSpace ℝ (Fin d) =>
        (∑ Q ∈ H.P, blockHardyDensity (H.h_blk Q) (H.u_blk Q q)) * ENNReal.ofReal (‖ψ q‖ ^ 2) := by
      refine (Finset.measurable_sum H.P fun Q _ => ?_).mul
        (ENNReal.continuous_ofReal.comp (continuous_norm_sq_bo hψ.continuous)).measurable
      unfold blockHardyDensity AbstractBOHyp.u_blk
      exact measurable_const.mul ((ENNReal.continuous_ofReal.comp ((H.r Q).continuous.norm.pow 2)).measurable).inv
    have hmeas2 : Measurable fun q : EuclideanSpace ℝ (Fin d) =>
        ENNReal.ofReal ((H.W q - c₀ + H.c_θ * ∑ Q ∈ H.P, H.E_blk Q q) * ‖ψ q‖ ^ 2) := by
      refine ENNReal.continuous_ofReal.measurable.comp ?_
      refine ((H.W_meas.sub measurable_const).add
        (measurable_const.mul (Finset.measurable_sum H.P fun Q hQ => H.E_blk_meas Q hQ))).mul
        (continuous_norm_sq_bo hψ.continuous).measurable
    rw [← lintegral_add_left hmeas1]
    refine lintegral_mono fun q => ?_
    have hpt := H.step34_pointwise_ennreal hcW0 q
    have hmul := mul_le_mul_of_nonneg_right hpt (zero_le (a := ENNReal.ofReal (‖ψ q‖ ^ 2)))
    rw [add_mul] at hmul
    have hEc_nn : 0 ≤ H.W q - c₀ + H.c_θ * ∑ Q ∈ H.P, H.E_blk Q q := by
      have h1 : 0 ≤ H.W q - c₀ := sub_nonneg.2 (hcW0 q)
      have h2 : 0 ≤ H.c_θ * ∑ Q ∈ H.P, H.E_blk Q q :=
        mul_nonneg H.c_θ_pos.le (Finset.sum_nonneg fun Q hQ => H.E_blk_nonneg Q hQ q)
      linarith
    rw [← ENNReal.ofReal_mul hEc_nn] at hmul
    exact hmul
  -- Bound the first term by Step 2 (Hardy inequality in each block).
  have hstep2 := paperI_abstractBO_step2 (μ := μ) H.P H.S H.S_orth H.r H.G_norm_le_one hψ hc
  -- Bound the second term using `c_θ ∑ E_Q(q) ≤ ½ q · Θ q`.
  have hΘ_cont : Continuous (quadForm H.Θ) := by
    unfold quadForm; simp only [dotProduct, Matrix.mulVec]; fun_prop
  have hint_Θ : Integrable (fun q => (1 / 2 : ℝ) * (quadForm H.Θ q * ‖ψ q‖ ^ 2)) μ :=
    ((hΘ_cont.mul (continuous_norm_sq_bo hψ.continuous)).integrable_of_hasCompactSupport
      (hcs_norm_sq_bo hc).mul_left).const_mul (1 / 2 : ℝ)
  have hint_W_sub : Integrable (fun q => (H.W q - c₀) * ‖ψ q‖ ^ 2) μ := by
    have heq : (fun q => (H.W q - c₀) * ‖ψ q‖ ^ 2) = fun q => H.W q * ‖ψ q‖ ^ 2 - c₀ * ‖ψ q‖ ^ 2 := by
      funext q; ring
    rw [heq]
    exact hW_int.sub (hint_norm.const_mul c₀)
  have hsecond :
      ∫⁻ q, ENNReal.ofReal ((H.W q - c₀ + H.c_θ * ∑ Q ∈ H.P, H.E_blk Q q) * ‖ψ q‖ ^ 2) ∂μ
        ≤ ENNReal.ofReal ((∫ q, H.W q * ‖ψ q‖ ^ 2 ∂μ) - c₀ * (∫ q, ‖ψ q‖ ^ 2 ∂μ)
            + (1 / 2 : ℝ) * ∫ q, quadForm H.Θ q * ‖ψ q‖ ^ 2 ∂μ) := by
    have hmono :
        ∫⁻ q, ENNReal.ofReal ((H.W q - c₀ + H.c_θ * ∑ Q ∈ H.P, H.E_blk Q q) * ‖ψ q‖ ^ 2) ∂μ
          ≤ ∫⁻ q, ENNReal.ofReal ((H.W q - c₀) * ‖ψ q‖ ^ 2
              + (1 / 2 : ℝ) * (quadForm H.Θ q * ‖ψ q‖ ^ 2)) ∂μ := by
      refine lintegral_mono fun q => ENNReal.ofReal_le_ofReal ?_
      have hw := H.weight_ge q
      have hmul := mul_le_mul_of_nonneg_right hw (sq_nonneg ‖ψ q‖)
      linarith
    have hnn_rhs : ∀ q, 0 ≤ (H.W q - c₀) * ‖ψ q‖ ^ 2 + (1 / 2 : ℝ) * (quadForm H.Θ q * ‖ψ q‖ ^ 2) := by
      intro q
      have h1 : 0 ≤ (H.W q - c₀) * ‖ψ q‖ ^ 2 := mul_nonneg (sub_nonneg.2 (hcW0 q)) (sq_nonneg _)
      have h2 : 0 ≤ quadForm H.Θ q := by
        simpa [quadForm] using H.Θ_posSemidef.dotProduct_mulVec_nonneg q.ofLp
      have h3 : 0 ≤ (1 / 2 : ℝ) * (quadForm H.Θ q * ‖ψ q‖ ^ 2) := by positivity
      linarith
    have hint_sum : Integrable (fun q => (H.W q - c₀) * ‖ψ q‖ ^ 2
        + (1 / 2 : ℝ) * (quadForm H.Θ q * ‖ψ q‖ ^ 2)) μ := hint_W_sub.add hint_Θ
    have hofReal := (MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      hint_sum (Eventually.of_forall hnn_rhs)).symm
    have heval : ∫ q, ((H.W q - c₀) * ‖ψ q‖ ^ 2 + (1 / 2 : ℝ) * (quadForm H.Θ q * ‖ψ q‖ ^ 2)) ∂μ
        = (∫ q, H.W q * ‖ψ q‖ ^ 2 ∂μ) - c₀ * (∫ q, ‖ψ q‖ ^ 2 ∂μ)
          + (1 / 2 : ℝ) * ∫ q, quadForm H.Θ q * ‖ψ q‖ ^ 2 ∂μ := by
      rw [integral_add hint_W_sub hint_Θ, integral_const_mul]
      have hWsub_eq : ∫ q, (H.W q - c₀) * ‖ψ q‖ ^ 2 ∂μ
          = (∫ q, H.W q * ‖ψ q‖ ^ 2 ∂μ) - c₀ * ∫ q, ‖ψ q‖ ^ 2 ∂μ := by
        have heq : (fun q => (H.W q - c₀) * ‖ψ q‖ ^ 2)
            = fun q => H.W q * ‖ψ q‖ ^ 2 - c₀ * ‖ψ q‖ ^ 2 := by funext q; ring
        rw [heq, integral_sub hW_int (hint_norm.const_mul c₀), integral_const_mul]
      rw [hWsub_eq]
    rw [heval] at hofReal
    exact hmono.trans_eq hofReal
  -- Combine `hstep34_int`, `hstep2`, and `hsecond` and cancel `c₀ ∫ |ψ|²`.
  have hkin_nn : 0 ≤ (1 / 2 : ℝ) * ∑ a : Fin (Module.finrank ℝ ↥(⨆ Q ∈ H.P, H.S Q)),
      ∫ q, ‖fderiv ℝ ψ q (stdOrthonormalBasis ℝ ↥(⨆ Q ∈ H.P, H.S Q) a : EuclideanSpace ℝ (Fin d))‖ ^ 2 ∂μ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
  have hsec_nn : 0 ≤ (∫ q, H.W q * ‖ψ q‖ ^ 2 ∂μ) - c₀ * (∫ q, ‖ψ q‖ ^ 2 ∂μ)
      + (1 / 2 : ℝ) * ∫ q, quadForm H.Θ q * ‖ψ q‖ ^ 2 ∂μ := by
    have h1 : 0 ≤ ∫ q, (H.W q - c₀) * ‖ψ q‖ ^ 2 ∂μ :=
      integral_nonneg fun q => mul_nonneg (sub_nonneg.2 (hcW0 q)) (sq_nonneg _)
    have h1' : ∫ q, (H.W q - c₀) * ‖ψ q‖ ^ 2 ∂μ
        = (∫ q, H.W q * ‖ψ q‖ ^ 2 ∂μ) - c₀ * ∫ q, ‖ψ q‖ ^ 2 ∂μ := by
      have heq : (fun q => (H.W q - c₀) * ‖ψ q‖ ^ 2)
          = fun q => H.W q * ‖ψ q‖ ^ 2 - c₀ * ‖ψ q‖ ^ 2 := by funext q; ring
      rw [heq, integral_sub hW_int (hint_norm.const_mul c₀), integral_const_mul]
    have h2 : 0 ≤ ∫ q, quadForm H.Θ q * ‖ψ q‖ ^ 2 ∂μ :=
      integral_nonneg fun q => mul_nonneg
        (by simpa [quadForm] using H.Θ_posSemidef.dotProduct_mulVec_nonneg q.ofLp) (sq_nonneg _)
    linarith
  have hcomb := le_trans hstep34_int (add_le_add hstep2 hsecond)
  rw [← ENNReal.ofReal_add hkin_nn hsec_nn,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg hkin_nn hsec_nn)] at hcomb
  change H.Y_val * ∫ q, ‖ψ q‖ ^ 2 ∂μ
    ≤ (1 / 2 : ℝ) * (∑ a : Fin (Module.finrank ℝ ↥(⨆ Q ∈ H.P, H.S Q)),
        ∫ q, ‖fderiv ℝ ψ q (stdOrthonormalBasis ℝ ↥(⨆ Q ∈ H.P, H.S Q) a : EuclideanSpace ℝ (Fin d))‖ ^ 2 ∂μ)
      + ∫ q, H.W q * ‖ψ q‖ ^ 2 ∂μ
      + (1 / 2 : ℝ) * ∫ q, quadForm H.Θ q * ‖ψ q‖ ^ 2 ∂μ
  linarith

/-- **Theorem 6.2 (`thm:abstractBO` (ii))**:
Under Assumption 6.1 (`ass:H`), for every `ψ ∈ C¹_c(ℝ^d, ℂ)` with `W(q) ‖ψ(q)‖²` integrable,
`(Y - ½ Tr(P_in ω P_in) - D_θ) ∫ |ψ|²`
`  ≤ ½ ∫ (|∇ψ|² + (q·ω²q)|ψ|²) - ½ Tr(ω) ∫ |ψ|² + ∫ W |ψ|²`. -/
theorem paperI_theorem_6_2_abstractBO_ii {d : ℕ} {ι F S_el : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (H : AbstractBOHyp d ι F S_el)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [μ.IsAddHaarMeasure]
    {ψ : EuclideanSpace ℝ (Fin d) → ℂ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (hW_int : Integrable (fun q => H.W q * ‖ψ q‖ ^ 2) μ) :
    (H.Y_val - H.V_0 - H.D_θ) * ∫ q, ‖ψ q‖ ^ 2 ∂μ
      ≤ (1 / 2 : ℝ) * ((∑ i : Fin d,
            ∫ q, ‖fderiv ℝ ψ q (EuclideanSpace.basisFun (Fin d) ℝ i)‖ ^ 2 ∂μ)
          + ∫ q, quadForm H.ω2 q * ‖ψ q‖ ^ 2 ∂μ)
        - (1 / 2 : ℝ) * (CFC.sqrt H.ω2).trace * ∫ q, ‖ψ q‖ ^ 2 ∂μ
        + ∫ q, H.W q * ‖ψ q‖ ^ 2 ∂μ := by
  have hi := paperI_theorem_6_2_abstractBO_i (μ := μ) H hψ hc hW_int
  have h1 := paperI_abstractBO_step1 (μ := μ) H.S_in H.ω2_posDef H.Θ_posSemidef H.θ₀_lt_one H.Θ_le
    hψ hc
  unfold AbstractBOHyp.V_0 AbstractBOHyp.D_θ
  linarith

end AbstractBlockBO

/-! ### Part 5: Tonelli translation-averaging helpers for Proposition 6.9(v) -/

section TranslationAveraging

/-- **Tonelli form-averaging lemma (for Proposition 6.9(v))**:
If `ν` is a probability measure on `T`, `μ` is `σ`-finite on `E`, `A : T → E → ℝ≥0∞` is jointly
measurable, `w : E → ℝ≥0∞` is measurable, and `∫⁻ q, A τ q * w q ∂μ ≤ C` for every `τ : T`,
then `∫⁻ q, (∫⁻ τ, A τ q ∂ν) * w q ∂μ ≤ C`. -/
theorem lintegral_avg_mul_le {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    {ν : Measure T} [IsProbabilityMeasure ν] {μ : Measure E} [SigmaFinite μ]
    {A : T → E → ℝ≥0∞} (hA : Measurable (Function.uncurry A))
    {w : E → ℝ≥0∞} (hw : Measurable w) {C : ℝ≥0∞}
    (hle : ∀ τ : T, ∫⁻ q, A τ q * w q ∂μ ≤ C) :
    ∫⁻ q, (∫⁻ τ, A τ q ∂ν) * w q ∂μ ≤ C := by
  have hmeas_prod : Measurable fun p : E × T => A p.2 p.1 * w p.1 :=
    (hA.comp measurable_swap).mul (hw.comp measurable_fst)
  have h1 : ∫⁻ q, (∫⁻ τ, A τ q ∂ν) * w q ∂μ = ∫⁻ q, ∫⁻ τ, A τ q * w q ∂ν ∂μ := by
    refine lintegral_congr fun q => ?_
    exact (lintegral_mul_const _ (hA.comp (measurable_id.prodMk measurable_const))).symm
  rw [h1, lintegral_lintegral_swap hmeas_prod.aemeasurable]
  calc ∫⁻ τ, ∫⁻ q, A τ q * w q ∂μ ∂ν
      ≤ ∫⁻ _, C ∂ν := lintegral_mono hle
    _ = C * ν Set.univ := lintegral_const C
    _ = C := by rw [measure_univ, mul_one]

/-- **Pointwise translation-averaged infimum bound (for Proposition 6.9(v))**:
If `W ≥ ⨅ ψ, (T₀ ψ + ∫ τ, F τ ψ ∂ν)` (with `ν` a probability measure) and
`G τ ψ ≤ T₀ ψ + B τ + F τ ψ` for every `τ, ψ` (with integrable pieces), then
`⨅ ψ, ∫ τ, G τ ψ ∂ν ≤ W + ∫ τ, B τ ∂ν`. -/
theorem avg_inf_lower_bound {T S : Type*} [MeasurableSpace T] [Nonempty S]
    {ν : Measure T} [IsProbabilityMeasure ν]
    {W : ℝ} {T₀ : S → ℝ} {B : T → ℝ} {F G : T → S → ℝ}
    (hB_int : Integrable B ν)
    (hF_int : ∀ ψ, Integrable (fun τ => F τ ψ) ν)
    (hG_int : ∀ ψ, Integrable (fun τ => G τ ψ) ν)
    (hG_bdd : BddBelow (Set.range fun ψ => ∫ τ, G τ ψ ∂ν))
    (hW : ⨅ ψ : S, (T₀ ψ + ∫ τ, F τ ψ ∂ν) ≤ W)
    (hpt : ∀ τ ψ, G τ ψ ≤ T₀ ψ + B τ + F τ ψ) :
    (⨅ ψ : S, ∫ τ, G τ ψ ∂ν) ≤ W + ∫ τ, B τ ∂ν := by
  have hle_all : ∀ ψ : S, (⨅ ψ' : S, ∫ τ, G τ ψ' ∂ν) - ∫ τ, B τ ∂ν ≤ T₀ ψ + ∫ τ, F τ ψ ∂ν := by
    intro ψ
    have hint_12 : Integrable (fun τ => T₀ ψ + B τ) ν := (integrable_const (T₀ ψ)).add hB_int
    have hint_rhs : Integrable (fun τ => (T₀ ψ + B τ) + F τ ψ) ν := hint_12.add (hF_int ψ)
    have hmono := integral_mono (hG_int ψ) hint_rhs (fun τ => hpt τ ψ)
    rw [integral_add hint_12 (hF_int ψ), integral_add (integrable_const (T₀ ψ)) hB_int,
      integral_const, probReal_univ, one_smul] at hmono
    have hinf := ciInf_le hG_bdd ψ
    linarith
  have := le_ciInf hle_all
  linarith

end TranslationAveraging

end PauliFierzUV.PaperI
