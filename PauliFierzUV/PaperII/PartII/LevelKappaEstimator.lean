import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod
import PauliFierzUV.PaperII.PartII.FullSpaceIMS

/-!
# Paper II, Part II: Concrete Core Locator & Level-`κ` Estimator (`X_c`, `X_w ∈ 𝒞`)

This module completes the concrete configuration-space and Q-space class `𝒞` realization of both
estimators of Paper II (`arXiv:2610.34125`, Sections 7 and 10, Appendix F):

1. **Smooth radial windows and joint continuity on `Vec3 × RealFieldL2`**:
   - `contDiff_radial_of_const_near_zero` and `exists_fderiv_lip_of_contDiff2_compactSupport`:
     generic `C^∞` regularity and global Lipschitz Fréchet derivative for radial smooth windows
     that are constant near `0` and compactly supported.
   - `coreWindow r_W w Y = smoothTransition ((r_W - ‖Y‖) / w)` (`def:core`) and
     `windowCutoffVec ρ v = windowProfile ρ ‖v‖` (`def:Xw`): exact `C^∞` regularity, support,
     and gradient bounds.
   - Joint continuity `continuous_fieldTranslate_prod`, `continuous_localFieldLevel_prod`, and
     `continuous_localFieldGrad_prod` on `Vec3 × RealFieldL2`, plus `hasFDerivAt_prod_of_partials`.
2. **Concrete core weight `φ(ℳ(Y; A))` (`def:core`), Proposition 7.3 (`prop:Mprime`),
   Proposition 7.6(a) (`prop:events(a)`), and concrete `coreLocator` in `InClassC`**:
   - `coreDepInd` (`d(y; A)`), `coreBallMass` (`ℳ(Y; A)`), and `coreWeight` (`φ(ℳ(Y; A))`),
     satisfying all covariance, range, continuity, and Fréchet-gradient hypotheses of
     `FullSpaceIMS.coreLocator_coord_inClassC`.
   - `concrete_coreLocator_outside_Btheta`: `Γ'_R ⊆ ℬ_θ`, `‖X_c(A)‖ ≤ r_near + R_c < r_rel`
     outside `ℬ_θ`, and `R_m(X_c) = 0` outside `Γ'_R ∪ S_M` (`prop:Mprime(b)`, `prop:events(a)`).
   - `concrete_coreLocator_carre_bound` (`prop:Mprime(a)`) and `concrete_coreLocator_inClassC`.
3. **Concrete level-`κ` estimator `X_w` (`def:Xw`), Lemma 10.1 (`lem:Mw`), Remark 7.11
   (`rem:cov`), Proposition 7.8 (`prop:global`), and concrete `InClassC` membership**:
   - Exact joint `C¹` regularity of `(x, A) ↦ levelKappaRelDisp` with explicit partial derivatives
     `D_x Y_rel` (coupling matrix `M_mat = I + D_x Y_rel`) and `∇_A Y_rel` (part `(a)`).
   - `concrete_levelKappaEstimator_contDiff1`: exact Riesz gradient splitting `(a) + (b)` for
     `X_w = X_c + Y_rel(X_c; ·)`.
   - `concrete_lem_Mw`: outside the shell event `Γ'_ρ` with `M ≥ max(M_*, 2 a_w)`, `M_mat = 0`
     and `∑_μ ‖P_T (rieszGrad X_{w,μ} A)‖² ≤ (2 C_chi c_τ / e) K_S (2 ρ)² / (b³ g_w M_*)`.
   - `concrete_prop_global_Xw`: exact covariance chain rule `R_m(X_w) = M_mat ∘ R_m(X_c)` and
     global operator-norm and carré du champ bounds.
   - `levelKappaEstimator_coord_inClassC`: concrete `InClassC` membership of every coordinate
     `(X_w)_μ` on `QSpace ι` with exact Born-measure carré du champ.
-/

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped InnerProductSpace BigOperators ComplexConjugate ENNReal Classical

namespace PauliFierzUV.PaperII.PartII

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Operators
open PauliFierzUV.Foundations.Fock
open PauliFierzUV.Foundations.Gaussian
open PauliFierzUV.PaperII

/-! ### 1. Smooth Radial Windows, Lipschitz Gradients, and Joint Continuity -/

section SmoothRadialAndJointCont

private lemma continuous_comp_prod {X Y Z W : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
    {F : Y → Z → W} {g₁ : X → Y} {g₂ : X → Z}
    (hF : Continuous (fun p : Y × Z => F p.1 p.2))
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    Continuous (fun x : X => F (g₁ x) (g₂ x)) :=
  hF.comp (hg₁.prodMk hg₂)

private lemma continuous_prod_left {Y Z W : Type*}
    [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
    {F : Y → Z → W} (hF : Continuous (fun p : Y × Z => F p.1 p.2)) (z : Z) :
    Continuous (fun y : Y => F y z) :=
  continuous_comp_prod (F := F) hF continuous_id continuous_const

private lemma continuous_prod_right {Y Z W : Type*}
    [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
    {F : Y → Z → W} (hF : Continuous (fun p : Y × Z => F p.1 p.2)) (y : Y) :
    Continuous (fun z : Z => F y z) :=
  continuous_comp_prod (F := F) hF continuous_const continuous_id

private lemma continuous_smulRight {X : Type*} [TopologicalSpace X]
    {f : X → (Vec3 →L[ℝ] ℝ)} {g : X → Vec3} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => (f x).smulRight (g x)) :=
  ((ContinuousLinearMap.smulRightL ℝ Vec3 Vec3).continuous.comp hf).clm_apply hg

private lemma vec3_basis_expand (u : Vec3) :
    u = ∑ i : Fin 3, (u.ofLp i) • EuclideanSpace.single i (1 : ℝ) := by
  apply PiLp.ext; intro j
  rw [Fin.sum_univ_three]
  fin_cases j <;> simp [EuclideanSpace.single, PiLp.add_apply, PiLp.smul_apply]

private lemma continuous_setIntegral_of_dominated_const {X Y E : Type*}
    [TopologicalSpace X] [FirstCountableTopology X]
    [MeasurableSpace Y] {μ : Measure Y} {s : Set Y} (hs : μ s ≠ ⊤)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : X → Y → E} {C : ℝ}
    (hmeas : ∀ x, AEStronglyMeasurable (F x) (μ.restrict s))
    (hbd : ∀ x, ∀ᵐ y ∂(μ.restrict s), ‖F x y‖ ≤ C)
    (hcont : ∀ y, Continuous (fun x => F x y)) :
    Continuous (fun x => ∫ y in s, F x y ∂μ) :=
  continuous_iff_continuousAt.2 fun _ =>
    continuousAt_of_dominated (μ := μ.restrict s) (F := F) (bound := fun _ => C)
      (Eventually.of_forall hmeas) (Eventually.of_forall hbd) (integrableOn_const hs)
      (ae_of_all _ fun y => (hcont y).continuousAt)

/-- Any smooth radial function `v ↦ f ‖v‖` on `Vec3` that is constant on `(-∞, r₀]` for some
`r₀ > 0` is `ContDiff ℝ n` everywhere on `Vec3` (the norm singularity at `0` is avoided). -/
lemma contDiff_radial_of_const_near_zero {f : ℝ → ℝ} {n : ℕ∞} {r₀ c : ℝ}
    (hr₀ : 0 < r₀) (hf : ContDiff ℝ n f) (hconst : ∀ r : ℝ, r ≤ r₀ → f r = c) :
    ContDiff ℝ n (fun v : Vec3 => f ‖v‖) := by
  rw [contDiff_iff_contDiffAt]
  intro v
  by_cases hv : v = 0
  · subst hv
    have hev : (fun w : Vec3 => f ‖w‖) =ᶠ[𝓝 (0 : Vec3)] fun _ => c := by
      filter_upwards [Metric.ball_mem_nhds (0 : Vec3) hr₀] with w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      exact hconst ‖w‖ hw.le
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hnorm_cd : ContDiffAt ℝ n (fun w : Vec3 => ‖w‖) v := by
      have hsq : ContDiffAt ℝ n (fun w : Vec3 => ⟪w, w⟫_ℝ) v :=
        contDiffAt_id.inner ℝ contDiffAt_id
      have hpos : ⟪v, v⟫_ℝ ≠ 0 := by
        rw [real_inner_self_eq_norm_sq]
        exact pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
      have hcomp : ContDiffAt ℝ n (fun w : Vec3 => Real.sqrt ⟪w, w⟫_ℝ) v := hsq.sqrt hpos
      have heq : (fun w : Vec3 => Real.sqrt ⟪w, w⟫_ℝ) = fun w => ‖w‖ := by
        ext w; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg w)]
      rwa [heq] at hcomp
    exact (hf.contDiffAt).comp v hnorm_cd

/-- If `g : Vec3 → ℝ` is `C²` and vanishes outside `closedBall 0 R` (`R > 0`), then its
Fréchet derivative `fderiv ℝ g` is globally bounded and globally Lipschitz on `Vec3`. -/
lemma exists_fderiv_bound_and_lip_of_contDiff2_compactSupport {g : Vec3 → ℝ} {R : ℝ}
    (_hR : 0 < R) (hg_c2 : ContDiff ℝ 2 g) (hg_supp : ∀ v : Vec3, R < ‖v‖ → g v = 0) :
    ∃ (M₁ L₁ : ℝ), 0 ≤ M₁ ∧ 0 ≤ L₁ ∧
      (∀ v : Vec3, ‖fderiv ℝ g v‖ ≤ M₁) ∧
      (∀ v v' : Vec3, ‖fderiv ℝ g v - fderiv ℝ g v'‖ ≤ L₁ * ‖v - v'‖) := by
  have hfd_c1 : ContDiff ℝ 1 (fderiv ℝ g) := hg_c2.fderiv_right (by decide)
  have hfd_cont : Continuous (fderiv ℝ g) := hfd_c1.continuous
  have hfd_zero : ∀ v : Vec3, R < ‖v‖ → fderiv ℝ g v = 0 := fun v hv => by
    have hev : g =ᶠ[𝓝 v] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hv] with w hw
      exact hg_supp w hw
    rw [hev.fderiv_eq, fderiv_const_apply (0 : ℝ)]
  obtain ⟨M₁₀, hM₁₀⟩ := (isCompact_closedBall (0 : Vec3) R).exists_bound_of_continuousOn
    hfd_cont.norm.continuousOn
  -- Bound each directional derivative `v ↦ fderiv ℝ g v (e_i)` as a `C¹` scalar function on `Vec3`
  have hdir_lip : ∀ i : Fin 3, ∃ L_i : ℝ, 0 ≤ L_i ∧
      ∀ v v' : Vec3, |fderiv ℝ g v (EuclideanSpace.single i (1 : ℝ)) -
        fderiv ℝ g v' (EuclideanSpace.single i (1 : ℝ))| ≤ L_i * ‖v - v'‖ := fun i => by
    let φ : Vec3 → ℝ := fun v => fderiv ℝ g v (EuclideanSpace.single i (1 : ℝ))
    have hφ_c1 : ContDiff ℝ 1 φ :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp hfd_c1
    have hφ_fd_cont : Continuous (fderiv ℝ φ) := hφ_c1.continuous_fderiv (by decide)
    have hφ_fd_zero : ∀ v : Vec3, R < ‖v‖ → fderiv ℝ φ v = 0 := fun v hv => by
      have hev : φ =ᶠ[𝓝 v] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hv] with w hw
        simp [φ, hfd_zero w hw]
      rw [hev.fderiv_eq, fderiv_const_apply (0 : ℝ)]
    obtain ⟨L₀, hL₀⟩ := (isCompact_closedBall (0 : Vec3) R).exists_bound_of_continuousOn
      hφ_fd_cont.norm.continuousOn
    refine ⟨max L₀ 0, le_max_right _ _, fun v v' => ?_⟩
    have hbd : ∀ w : Vec3, ‖fderiv ℝ φ w‖ ≤ max L₀ 0 := fun w => by
      by_cases hw : ‖w‖ ≤ R
      · have hmem : w ∈ Metric.closedBall (0 : Vec3) R := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
        have h1 : ‖fderiv ℝ φ w‖ ≤ L₀ := by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hL₀ w hmem
        exact h1.trans (le_max_left _ _)
      · rw [hφ_fd_zero w (not_le.1 hw), norm_zero]; exact le_max_right _ _
    have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => hφ_c1.differentiable (by decide) w) (fun w _ => hbd w)
      (Set.mem_univ v') (Set.mem_univ v)
    simpa [Real.norm_eq_abs] using hmvt
  choose L_dir hL_dir_nn hL_dir using hdir_lip
  refine ⟨max M₁₀ 0, ∑ i : Fin 3, L_dir i, le_max_right _ _,
    Finset.sum_nonneg fun i _ => hL_dir_nn i, fun v => ?_, fun v v' => ?_⟩
  · by_cases hv : ‖v‖ ≤ R
    · have hmem : v ∈ Metric.closedBall (0 : Vec3) R := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
      have h1 : ‖fderiv ℝ g v‖ ≤ M₁₀ := by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hM₁₀ v hmem
      exact h1.trans (le_max_left _ _)
    · rw [hfd_zero v (not_le.1 hv), norm_zero]; exact le_max_right _ _
  · refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (Finset.sum_nonneg fun i _ => hL_dir_nn i) (norm_nonneg _)) fun u => ?_
    conv_lhs => rw [vec3_basis_expand u]
    rw [map_sum, Real.norm_eq_abs]
    calc |∑ i : Fin 3, (fderiv ℝ g v - fderiv ℝ g v') ((u.ofLp i) • EuclideanSpace.single i (1 : ℝ))|
        ≤ ∑ i : Fin 3, |(fderiv ℝ g v - fderiv ℝ g v') ((u.ofLp i) • EuclideanSpace.single i (1 : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin 3, (L_dir i * ‖v - v'‖) * ‖u‖ := Finset.sum_le_sum fun i _ => by
            rw [map_smul, smul_eq_mul, abs_mul, sub_apply]
            have hui : |u.ofLp i| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i
            calc |u.ofLp i| * |fderiv ℝ g v (EuclideanSpace.single i 1) - fderiv ℝ g v' (EuclideanSpace.single i 1)|
                ≤ ‖u‖ * (L_dir i * ‖v - v'‖) :=
                  mul_le_mul hui (hL_dir i v v') (abs_nonneg _) (norm_nonneg u)
              _ = (L_dir i * ‖v - v'‖) * ‖u‖ := mul_comm _ _
      _ = (∑ i : Fin 3, L_dir i) * ‖v - v'‖ * ‖u‖ := by rw [← Finset.sum_mul, ← Finset.sum_mul]

/-- Concrete `C^∞` core-locator radial window `χ_W(Y) = smoothTransition ((r_W - ‖Y‖) / w)`
(Paper II, Definition 7.1): equals `1` on `‖Y‖ ≤ r_W - w`, equals `0` on `r_W ≤ ‖Y‖`. -/
def coreWindow (r_W w : ℝ) (Y : Vec3) : ℝ :=
  Real.smoothTransition ((r_W - ‖Y‖) / w)

lemma coreWindow_mem_Icc (r_W w : ℝ) (Y : Vec3) :
    0 ≤ coreWindow r_W w Y ∧ coreWindow r_W w Y ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma coreWindow_eq_one {r_W w : ℝ} (hw : 0 < w) {Y : Vec3} (hY : ‖Y‖ ≤ r_W - w) :
    coreWindow r_W w Y = 1 := by
  unfold coreWindow
  exact Real.smoothTransition.one_of_one_le ((one_le_div hw).2 (by linarith))

lemma coreWindow_eq_zero {r_W w : ℝ} (hw : 0 < w) {Y : Vec3} (hY : r_W ≤ ‖Y‖) :
    coreWindow r_W w Y = 0 := by
  unfold coreWindow
  exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le)

lemma coreWindow_contDiff {r_W w : ℝ} (hw : 0 < w) (hw_lt : w < r_W) {n : ℕ∞} :
    ContDiff ℝ n (coreWindow r_W w) := by
  have hf : ContDiff ℝ n (fun r : ℝ => Real.smoothTransition ((r_W - r) / w)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const w)
  exact contDiff_radial_of_const_near_zero (r₀ := r_W - w) (c := 1) (by linarith) hf
    fun r hr => Real.smoothTransition.one_of_one_le ((one_le_div hw).2 (by linarith))

lemma coreWindow_fderiv_bound {r_W w : ℝ} (hw : 0 < w) (hw_lt : w < r_W) (Y : Vec3) :
    ‖fderiv ℝ (coreWindow r_W w) Y‖ ≤ smoothTransitionDerivBound / w := by
  by_cases hY : ‖Y‖ < r_W - w
  · have hev : coreWindow r_W w =ᶠ[𝓝 Y] fun _ => (1 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hY] with Z hZ
      exact coreWindow_eq_one hw hZ.le
    rw [hev.fderiv_eq, fderiv_const_apply (1 : ℝ), norm_zero]
    exact div_nonneg smoothTransitionDerivBound_pos.le hw.le
  · have hYne : Y ≠ 0 := by
      intro h0; subst h0; rw [norm_zero] at hY; linarith
    have hnorm_fd : HasFDerivAt (fun v : Vec3 => ‖v‖) ((‖Y‖⁻¹) • innerSL ℝ Y) Y := by
      have hsq : HasFDerivAt (fun v : Vec3 => ⟪v, v⟫_ℝ) ((2 : ℝ) • innerSL ℝ Y) Y := by
        have h1 : HasFDerivAt (fun v : Vec3 => ⟪v, v⟫_ℝ) _ Y :=
          (hasFDerivAt_id (𝕜 := ℝ) Y).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) Y)
        convert h1 using 1
        ext v; change (2 : ℝ) * ⟪Y, v⟫_ℝ = ⟪Y, v⟫_ℝ + ⟪v, Y⟫_ℝ; rw [real_inner_comm Y v]; ring
      have hpos : ⟪Y, Y⟫_ℝ ≠ 0 := by
        rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 hYne)
      have hsqrt : HasFDerivAt (fun v : Vec3 => Real.sqrt ⟪v, v⟫_ℝ) _ Y :=
        (Real.hasDerivAt_sqrt hpos).comp_hasFDerivAt (f := fun v : Vec3 => ⟪v, v⟫_ℝ) Y hsq
      have hfn : (fun v : Vec3 => Real.sqrt ⟪v, v⟫_ℝ) = fun v => ‖v‖ := by
        ext v; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg v)]
      rw [hfn] at hsqrt
      convert hsqrt using 1
      ext v; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg Y)]
      change ‖Y‖⁻¹ * ⟪Y, v⟫_ℝ = (1 / (2 * ‖Y‖)) * ((2 : ℝ) * ⟪Y, v⟫_ℝ)
      field_simp [norm_ne_zero_iff.2 hYne]
    have harg : HasFDerivAt (fun v : Vec3 => (r_W - ‖v‖) / w)
        ((-(w⁻¹)) • ((‖Y‖⁻¹) • innerSL ℝ Y)) Y := by
      have hfn : (fun v : Vec3 => (r_W - ‖v‖) / w) = fun v => (r_W - ‖v‖) * w⁻¹ :=
        funext fun v => div_eq_mul_inv _ _
      rw [hfn]
      have h1 := ((hasFDerivAt_const r_W Y).sub hnorm_fd).mul_const w⁻¹
      convert h1 using 1
      ext v; simp [mul_comm]
    have hst : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition ((r_W - ‖Y‖) / w)) ((r_W - ‖Y‖) / w) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by decide) _).hasDerivAt
    have hcomp := hst.comp_hasFDerivAt (f := fun v : Vec3 => (r_W - ‖v‖) / w) Y harg
    have hfd : fderiv ℝ (coreWindow r_W w) Y =
        deriv Real.smoothTransition ((r_W - ‖Y‖) / w) • ((-(w⁻¹)) • ((‖Y‖⁻¹) • innerSL ℝ Y)) :=
      hcomp.fderiv
    rw [hfd, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
      abs_of_pos (inv_pos.2 hw), Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg Y))]
    have hinner : ‖innerSL ℝ Y‖ ≤ ‖Y‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Y) fun v => ?_
      simpa [innerSL_apply_apply] using abs_real_inner_le_norm Y v
    have hunit : ‖Y‖⁻¹ * ‖innerSL ℝ Y‖ ≤ 1 := by
      calc ‖Y‖⁻¹ * ‖innerSL ℝ Y‖ ≤ ‖Y‖⁻¹ * ‖Y‖ :=
            mul_le_mul_of_nonneg_left hinner (inv_nonneg.2 (norm_nonneg Y))
        _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.2 hYne)
    calc |deriv Real.smoothTransition ((r_W - ‖Y‖) / w)| * (w⁻¹ * (‖Y‖⁻¹ * ‖innerSL ℝ Y‖))
        ≤ smoothTransitionDerivBound * (w⁻¹ * 1) :=
          mul_le_mul (abs_deriv_smoothTransition_le _)
            (mul_le_mul_of_nonneg_left hunit (inv_nonneg.2 hw.le))
            (by positivity) smoothTransitionDerivBound_pos.le
      _ = smoothTransitionDerivBound / w := by ring

/-- Concrete `C^∞` radial window on `Vec3` for `levelKappaEstimator` (`def:Xw`):
`windowCutoffVec ρ v = windowProfile ρ ‖v‖`. -/
def windowCutoffVec (ρ : ℝ) (v : Vec3) : ℝ :=
  windowProfile ρ ‖v‖

lemma windowCutoffVec_contDiff {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ∞} :
    ContDiff ℝ n (windowCutoffVec ρ) := by
  have hf : ContDiff ℝ n (windowProfile ρ) := by
    unfold windowProfile
    exact Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_const.sub (contDiff_id.div_const ρ)))
  exact contDiff_radial_of_const_near_zero (r₀ := ρ / 2) (c := 1) (half_pos hρ) hf
    fun r hr => windowProfile_eq_one hρ hr

lemma windowCutoffVec_fderiv_bound {ρ : ℝ} (hρ : 0 < ρ) (v : Vec3) :
    ‖fderiv ℝ (windowCutoffVec ρ) v‖ ≤ 2 * smoothTransitionDerivBound / ρ := by
  by_cases hv : ‖v‖ < ρ / 2
  · have hev : windowCutoffVec ρ =ᶠ[𝓝 v] fun _ => (1 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hv] with w hw
      exact windowProfile_eq_one hρ hw.le
    rw [hev.fderiv_eq, fderiv_const_apply (1 : ℝ), norm_zero]
    have := smoothTransitionDerivBound_pos.le; positivity
  · have hvne : v ≠ 0 := by intro h0; subst h0; rw [norm_zero] at hv; linarith
    have hnorm_fd : HasFDerivAt (fun w : Vec3 => ‖w‖) ((‖v‖⁻¹) • innerSL ℝ v) v := by
      have hsq : HasFDerivAt (fun w : Vec3 => ⟪w, w⟫_ℝ) ((2 : ℝ) • innerSL ℝ v) v := by
        have h1 : HasFDerivAt (fun w : Vec3 => ⟪w, w⟫_ℝ) _ v :=
          (hasFDerivAt_id (𝕜 := ℝ) v).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) v)
        convert h1 using 1
        ext u; change (2 : ℝ) * ⟪v, u⟫_ℝ = ⟪v, u⟫_ℝ + ⟪u, v⟫_ℝ; rw [real_inner_comm v u]; ring
      have hpos : ⟪v, v⟫_ℝ ≠ 0 := by
        rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 hvne)
      have hsqrt : HasFDerivAt (fun w : Vec3 => Real.sqrt ⟪w, w⟫_ℝ) _ v :=
        (Real.hasDerivAt_sqrt hpos).comp_hasFDerivAt (f := fun w : Vec3 => ⟪w, w⟫_ℝ) v hsq
      have hfn : (fun w : Vec3 => Real.sqrt ⟪w, w⟫_ℝ) = fun w => ‖w‖ := by
        ext w; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg w)]
      rw [hfn] at hsqrt
      convert hsqrt using 1
      ext u; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg v)]
      change ‖v‖⁻¹ * ⟪v, u⟫_ℝ = (1 / (2 * ‖v‖)) * ((2 : ℝ) * ⟪v, u⟫_ℝ)
      field_simp [norm_ne_zero_iff.2 hvne]
    have hwp : HasDerivAt (windowProfile ρ) (deriv (windowProfile ρ) ‖v‖) ‖v‖ := by
      have hc : ContDiff ℝ 1 (windowProfile ρ) := by
        unfold windowProfile
        exact Real.smoothTransition.contDiff.comp
          (contDiff_const.mul (contDiff_const.sub (contDiff_id.div_const ρ)))
      exact (hc.differentiable (by decide) ‖v‖).hasDerivAt
    have hcomp := hwp.comp_hasFDerivAt (f := fun w : Vec3 => ‖w‖) v hnorm_fd
    rw [show fderiv ℝ (windowCutoffVec ρ) v = deriv (windowProfile ρ) ‖v‖ • ((‖v‖⁻¹) • innerSL ℝ v) from
      hcomp.fderiv]
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg v))]
    have hinner : ‖innerSL ℝ v‖ ≤ ‖v‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun u => ?_
      simpa [innerSL_apply_apply] using abs_real_inner_le_norm v u
    have hunit : ‖v‖⁻¹ * ‖innerSL ℝ v‖ ≤ 1 := by
      calc ‖v‖⁻¹ * ‖innerSL ℝ v‖ ≤ ‖v‖⁻¹ * ‖v‖ :=
            mul_le_mul_of_nonneg_left hinner (inv_nonneg.2 (norm_nonneg v))
        _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.2 hvne)
    calc |deriv (windowProfile ρ) ‖v‖| * (‖v‖⁻¹ * ‖innerSL ℝ v‖)
        ≤ (2 * smoothTransitionDerivBound / ρ) * 1 :=
          mul_le_mul (abs_deriv_windowProfile_le hρ ‖v‖) hunit (by positivity)
            (by have := smoothTransitionDerivBound_pos.le; positivity)
      _ = 2 * smoothTransitionDerivBound / ρ := mul_one _

/-- Joint continuity of the translation action `(a, A) ↦ fieldTranslate a A` on
`Vec3 × RealFieldL2`. -/
lemma continuous_fieldTranslate_prod :
    Continuous (fun p : Vec3 × RealFieldL2 => fieldTranslate p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a₀, A₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hcont_a : ContinuousAt (fun a : Vec3 => fieldTranslate a A₀) a₀ :=
    (continuous_fieldTranslate A₀).continuousAt
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.1 hcont_a (ε / 2) (half_pos hε)
  refine ⟨min δ₁ (ε / 2), lt_min hδ₁ (half_pos hε), fun ⟨a, A⟩ hp => ?_⟩
  have ha : dist a a₀ < δ₁ := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hp (min_le_left _ _))
  have hA : dist A A₀ < ε / 2 := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hp (min_le_right _ _))
  rw [dist_eq_norm] at hA ⊢
  have hsplit : fieldTranslate a A - fieldTranslate a₀ A₀ =
      fieldTranslate a (A - A₀) + (fieldTranslate a A₀ - fieldTranslate a₀ A₀) := by
    rw [map_sub]; abel
  rw [hsplit]
  calc ‖fieldTranslate a (A - A₀) + (fieldTranslate a A₀ - fieldTranslate a₀ A₀)‖
      ≤ ‖fieldTranslate a (A - A₀)‖ + ‖fieldTranslate a A₀ - fieldTranslate a₀ A₀‖ := norm_add_le _ _
    _ = ‖A - A₀‖ + dist (fieldTranslate a A₀) (fieldTranslate a₀ A₀) := by
        rw [(fieldTranslate a).norm_map, dist_eq_norm]
    _ < ε / 2 + ε / 2 := add_lt_add hA (hball₁ ha)
    _ = ε := add_halves ε

/-- Joint continuity of `(z, A) ↦ P.projAt z A` on `Vec3 × RealFieldL2`. -/
lemma continuous_projAt_prod {s : ℝ} (P : BlockProj s) :
    Continuous (fun p : Vec3 × RealFieldL2 => P.projAt p.1 p.2) := by
  have h1 : Continuous (fun p : Vec3 × RealFieldL2 => fieldTranslate (-p.1) p.2) :=
    continuous_comp_prod (F := fun a A => fieldTranslate a A) continuous_fieldTranslate_prod
      continuous_fst.neg continuous_snd
  have h2 : Continuous (fun p : Vec3 × RealFieldL2 => P.proj₀ (fieldTranslate (-p.1) p.2)) :=
    P.proj₀.continuous.comp h1
  have h3 : Continuous (fun p : Vec3 × RealFieldL2 =>
      fieldTranslate p.1 (P.proj₀ (fieldTranslate (-p.1) p.2))) :=
    continuous_comp_prod (F := fun a A => fieldTranslate a A) continuous_fieldTranslate_prod
      continuous_fst h2
  have hfn : (fun p : Vec3 × RealFieldL2 => P.projAt p.1 p.2) =
      fun p => fieldTranslate p.1 (P.proj₀ (fieldTranslate (-p.1) p.2)) := by
    funext p; exact P.projAt_apply p.1 p.2
  rwa [hfn]

/-- Joint continuity of `(z, A) ↦ P.blockGrad τ z A` on `Vec3 × RealFieldL2`. -/
lemma continuous_blockGrad_prod {s : ℝ} (P : BlockProj s) (τ : ℝ) :
    Continuous (fun p : Vec3 × RealFieldL2 => P.blockGrad τ p.1 p.2) := by
  have hp := continuous_projAt_prod P
  have hscal : Continuous (fun p : Vec3 × RealFieldL2 =>
      (2 / s ^ 3) * Real.exp (-((‖P.projAt p.1 p.2‖ ^ 2) / s ^ 3) / τ)) :=
    continuous_const.mul
      (Real.continuous_exp.comp ((((hp.norm.pow 2).div_const (s ^ 3)).neg).div_const τ))
  exact hscal.smul hp

/-- Joint continuity of `(Y, A) ↦ P.localFieldLevel τ b Y A` on `Vec3 × RealFieldL2`. -/
lemma continuous_localFieldLevel_prod {s : ℝ} (P : BlockProj s) {τ b : ℝ} (hτ : 0 < τ) (hb : 0 < b) :
    Continuous (fun p : Vec3 × RealFieldL2 => P.localFieldLevel τ b p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨Y₀, A₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hcont_A : ContinuousAt (fun A : RealFieldL2 => P.localFieldLevel τ b Y₀ A) A₀ :=
    (contDiff1_localFieldLevel P hτ hb Y₀).1.continuous.continuousAt
  obtain ⟨δ_A, hδA, hballA⟩ := Metric.continuousAt_iff.1 hcont_A (ε / 2) (half_pos hε)
  set L_lip : ℝ := Real.sqrt 3 * τ / (2 * b + s)
  have hL_pos : 0 < L_lip := by
    have : 0 < 2 * b + s := by linarith [P.hs]
    positivity
  refine ⟨min (ε / (2 * L_lip)) δ_A, lt_min (by positivity) hδA, fun ⟨Y, A⟩ hp => ?_⟩
  have hY : ‖Y - Y₀‖ < ε / (2 * L_lip) := by
    rw [← dist_eq_norm]
    exact lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hp (min_le_left _ _))
  have hA : dist A A₀ < δ_A :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hp (min_le_right _ _))
  rw [Real.dist_eq]
  have hsplit : P.localFieldLevel τ b Y A - P.localFieldLevel τ b Y₀ A₀ =
      (P.localFieldLevel τ b Y A - P.localFieldLevel τ b Y₀ A) +
      (P.localFieldLevel τ b Y₀ A - P.localFieldLevel τ b Y₀ A₀) := by ring
  rw [hsplit]
  have h1 : |P.localFieldLevel τ b Y A - P.localFieldLevel τ b Y₀ A| < ε / 2 := by
    calc |P.localFieldLevel τ b Y A - P.localFieldLevel τ b Y₀ A|
        ≤ L_lip * ‖Y - Y₀‖ := P.localFieldLevel_lipschitz hτ hb.le Y Y₀ A
      _ < L_lip * (ε / (2 * L_lip)) := mul_lt_mul_of_pos_left hY hL_pos
      _ = ε / 2 := by field_simp [hL_pos.ne']
  have h2 : |P.localFieldLevel τ b Y₀ A - P.localFieldLevel τ b Y₀ A₀| < ε / 2 := by
    simpa [Real.dist_eq] using hballA hA
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- Joint continuity of `(Y, A) ↦ P.localFieldGrad τ b Y A` on `Vec3 × RealFieldL2`. -/
lemma continuous_localFieldGrad_prod {s : ℝ} (P : BlockProj s) {τ : ℝ} (hτ : 0 < τ) (b : ℝ) :
    Continuous (fun p : Vec3 × RealFieldL2 => P.localFieldGrad τ b p.1 p.2) := by
  set L : ℝ := 2 * b + s
  have hshift : ∀ p : Vec3 × RealFieldL2,
      P.localFieldGrad τ b p.1 p.2 =
        (L ^ 3)⁻¹ • ∫ u in closedCube (0 : Vec3) L, P.blockGrad τ (u + p.1) p.2 := fun p => by
    unfold BlockProj.localFieldGrad
    congr 1
    have hmp := MeasureTheory.measurePreserving_add_right (volume : Measure Vec3) p.1
    have hemb : MeasurableEmbedding (fun u : Vec3 => u + p.1) := (Homeomorph.addRight p.1).measurableEmbedding
    have hpre : (fun u : Vec3 => u + p.1) ⁻¹' closedCube p.1 L = closedCube (0 : Vec3) L := by
      ext u; simp [mem_closedCube]
    have h1 := hmp.setIntegral_preimage_emb hemb (fun z => P.blockGrad τ z p.2) (closedCube p.1 L)
    rw [hpre] at h1
    exact h1.symm
  have hfn : (fun p : Vec3 × RealFieldL2 => P.localFieldGrad τ b p.1 p.2) =
      fun p => (L ^ 3)⁻¹ • ∫ u in closedCube (0 : Vec3) L, P.blockGrad τ (u + p.1) p.2 :=
    funext hshift
  rw [hfn]
  set M₀ : ℝ := Real.sqrt (2 * τ / (Real.exp 1 * s ^ 3))
  have hcube_fin : volume (closedCube (0 : Vec3) L) ≠ ⊤ :=
    (isCompact_closedCube (0 : Vec3) L).measure_lt_top.ne
  refine Continuous.const_smul
    (continuous_setIntegral_of_dominated_const hcube_fin
      (F := fun (p : Vec3 × RealFieldL2) (u : Vec3) => P.blockGrad τ (u + p.1) p.2) (C := M₀)
      (fun p => ((P.continuous_blockGrad_center τ p.2).comp (continuous_id.add continuous_const)).aestronglyMeasurable)
      (fun p => ae_of_all _ fun u => Real.le_sqrt_of_sq_le (P.norm_sq_blockGrad_le hτ (u + p.1) p.2))
      (fun u => continuous_comp_prod (F := fun z A => P.blockGrad τ z A) (continuous_blockGrad_prod P τ)
        (continuous_const.add continuous_fst) continuous_snd)) ((L ^ 3)⁻¹)

/-- Total Fréchet differentiability on a product Banach space from partial Fréchet derivatives
when the first partial derivative is continuous at `(x₀, y₀)`. -/
lemma hasFDerivAt_prod_of_partials {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : E × G → ℝ} {D₁ : E × G → (E →L[ℝ] ℝ)} {D₂ : E × G → (G →L[ℝ] ℝ)}
    {x₀ : E} {y₀ : G}
    (hD₁ : ∀ p : E × G, HasFDerivAt (fun x => F (x, p.2)) (D₁ p) p.1)
    (hD₂ : HasFDerivAt (fun y => F (x₀, y)) (D₂ (x₀, y₀)) y₀)
    (hD₁_cont : ContinuousAt D₁ (x₀, y₀)) :
    HasFDerivAt F ((D₁ (x₀, y₀)).comp (ContinuousLinearMap.fst ℝ E G) +
      (D₂ (x₀, y₀)).comp (ContinuousLinearMap.snd ℝ E G)) (x₀, y₀) := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hc2 : 0 < c / 2 := half_pos hc
  -- First term: MVT on `u ↦ F(u, y) - D₁(x₀, y₀) u`
  obtain ⟨δ₁, hδ₁, hD₁_ball⟩ := Metric.continuousAt_iff.1 hD₁_cont (c / 2) hc2
  -- Second term: `HasFDerivAt` in `y` at `(x₀, y₀)`
  have h2_ev := (Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO.1 hD₂) hc2)
  obtain ⟨δ₂, hδ₂, h2_ball⟩ := Metric.eventually_nhds_iff.1 h2_ev
  refine Metric.eventually_nhds_iff.2 ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hp => ?_⟩
  have hpx : dist p.1 x₀ < δ₁ :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hp (min_le_left _ _))
  have hpy₁ : dist p.2 y₀ < δ₁ :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hp (min_le_left _ _))
  have hpy₂ : dist p.2 y₀ < δ₂ :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hp (min_le_right _ _))
  have hsplit : F p - F (x₀, y₀) -
      ((D₁ (x₀, y₀)).comp (ContinuousLinearMap.fst ℝ E G) +
        (D₂ (x₀, y₀)).comp (ContinuousLinearMap.snd ℝ E G)) (p - (x₀, y₀)) =
      (F (p.1, p.2) - D₁ (x₀, y₀) p.1 - (F (x₀, p.2) - D₁ (x₀, y₀) x₀)) +
      (F (x₀, p.2) - F (x₀, y₀) - D₂ (x₀, y₀) (p.2 - y₀)) := by
    rcases p with ⟨x, y⟩
    change F (x, y) - F (x₀, y₀) - (D₁ (x₀, y₀) (x - x₀) + D₂ (x₀, y₀) (y - y₀)) =
      (F (x, y) - D₁ (x₀, y₀) x - (F (x₀, y) - D₁ (x₀, y₀) x₀)) +
      (F (x₀, y) - F (x₀, y₀) - D₂ (x₀, y₀) (y - y₀))
    rw [map_sub (D₁ (x₀, y₀)) x x₀]
    ring
  rw [hsplit]
  have hterm1 : ‖F (p.1, p.2) - D₁ (x₀, y₀) p.1 - (F (x₀, p.2) - D₁ (x₀, y₀) x₀)‖ ≤
      (c / 2) * ‖p - (x₀, y₀)‖ := by
    let g : E → ℝ := fun u => F (u, p.2) - D₁ (x₀, y₀) u
    have hg_fd : ∀ u ∈ Metric.ball x₀ δ₁,
        HasFDerivWithinAt g (D₁ (u, p.2) - D₁ (x₀, y₀)) (Metric.ball x₀ δ₁) u := fun u _ =>
      ((hD₁ (u, p.2)).sub (D₁ (x₀, y₀)).hasFDerivAt).hasFDerivWithinAt
    have hg_bd : ∀ u ∈ Metric.ball x₀ δ₁, ‖D₁ (u, p.2) - D₁ (x₀, y₀)‖ ≤ c / 2 := fun u hu => by
      have hdist : dist (u, p.2) (x₀, y₀) < δ₁ := by
        rw [Prod.dist_eq]; exact max_lt hu hpy₁
      rw [← dist_eq_norm]
      exact (hD₁_ball hdist).le
    have hmvt := (convex_ball x₀ δ₁).norm_image_sub_le_of_norm_hasFDerivWithin_le hg_fd hg_bd
      (Metric.mem_ball_self hδ₁) hpx
    have hle_norm : ‖p.1 - x₀‖ ≤ ‖p - (x₀, y₀)‖ := le_max_left _ _
    exact hmvt.trans (mul_le_mul_of_nonneg_left hle_norm hc2.le)
  have hterm2 : ‖F (x₀, p.2) - F (x₀, y₀) - D₂ (x₀, y₀) (p.2 - y₀)‖ ≤
      (c / 2) * ‖p - (x₀, y₀)‖ := by
    have h2 := h2_ball hpy₂
    have hle_norm : ‖p.2 - y₀‖ ≤ ‖p - (x₀, y₀)‖ := le_max_right _ _
    exact h2.trans (mul_le_mul_of_nonneg_left hle_norm hc2.le)
  calc ‖(F (p.1, p.2) - D₁ (x₀, y₀) p.1 - (F (x₀, p.2) - D₁ (x₀, y₀) x₀)) +
        (F (x₀, p.2) - F (x₀, y₀) - D₂ (x₀, y₀) (p.2 - y₀))‖
      ≤ ‖F (p.1, p.2) - D₁ (x₀, y₀) p.1 - (F (x₀, p.2) - D₁ (x₀, y₀) x₀)‖ +
        ‖F (x₀, p.2) - F (x₀, y₀) - D₂ (x₀, y₀) (p.2 - y₀)‖ := norm_add_le _ _
    _ ≤ (c / 2) * ‖p - (x₀, y₀)‖ + (c / 2) * ‖p - (x₀, y₀)‖ := add_le_add hterm1 hterm2
    _ = c * ‖p - (x₀, y₀)‖ := by ring

end SmoothRadialAndJointCont

/-! ### 2. Concrete Core Weight `φ(ℳ(Y; A))`, Prop 7.3 (`prop:Mprime`), Prop 7.6(a), and `X_c ∈ 𝒞` -/

section ConcreteCoreLocator

/-- Concrete depression indicator `d(y; A) = χ̃_g(g_b^{(τ)}(y; A))` (Paper II, Section 7.1). -/
def depInd {s : ℝ} (P : BlockProj s) (τ b g : ℝ) (y : Vec3) (A : RealFieldL2) : ℝ :=
  chiProfile g (P.localFieldLevel τ b y A)

/-- Unprojected Riesz gradient of `depInd`: `v_d(y; A) = χ̃'_g(g_b(y; A)) • v_y(A)`. -/
def depIndGrad {s : ℝ} (P : BlockProj s) (τ b g : ℝ) (y : Vec3) (A : RealFieldL2) : RealFieldL2 :=
  deriv (chiProfile g) (P.localFieldLevel τ b y A) • P.localFieldGrad τ b y A

lemma depInd_mem_Icc {s : ℝ} (P : BlockProj s) (τ b g : ℝ) (y : Vec3) (A : RealFieldL2) :
    0 ≤ depInd P τ b g y A ∧ depInd P τ b g y A ≤ 1 :=
  chiProfile_mem_Icc g _

lemma depInd_translate {s : ℝ} (P : BlockProj s) (τ b g : ℝ) (y a : Vec3) (A : RealFieldL2) :
    depInd P τ b g y (fieldTranslate a A) = depInd P τ b g (y - a) A := by
  unfold depInd; rw [P.localFieldLevel_translate]

lemma continuous_depInd_prod {s : ℝ} (P : BlockProj s) {τ b : ℝ} (hτ : 0 < τ) (hb : 0 < b) (g : ℝ) :
    Continuous (fun p : Vec3 × RealFieldL2 => depInd P τ b g p.1 p.2) :=
  (chiProfile_contDiff (n := 0) g).continuous.comp (continuous_localFieldLevel_prod P hτ hb)

lemma continuous_depIndGrad_prod {s : ℝ} (P : BlockProj s) {τ b : ℝ} (hτ : 0 < τ) (hb : 0 < b) (g : ℝ) :
    Continuous (fun p : Vec3 × RealFieldL2 => depIndGrad P τ b g p.1 p.2) := by
  have hd_cont : Continuous (deriv (chiProfile g)) :=
    (chiProfile_contDiff (n := 2) g).continuous_deriv (by decide)
  exact (hd_cont.comp (continuous_localFieldLevel_prod P hτ hb)).smul
    (continuous_localFieldGrad_prod P hτ b)

lemma hasFDerivAt_depInd {s : ℝ} (P : BlockProj s) {τ b : ℝ} (hτ : 0 < τ) (hb : 0 < b) (g : ℝ)
    (y : Vec3) (A : RealFieldL2) :
    HasFDerivAt (fun B => depInd P τ b g y B) (innerSL ℝ (depIndGrad P τ b g y A)) A := by
  unfold depInd
  have hd_chi : HasDerivAt (chiProfile g) (deriv (chiProfile g) (P.localFieldLevel τ b y A))
      (P.localFieldLevel τ b y A) :=
    ((chiProfile_contDiff (n := 1) g).differentiable (by decide) _).hasDerivAt
  have hcomp := hd_chi.comp_hasFDerivAt (f := P.localFieldLevel τ b y) A
    (P.hasFDerivAt_localFieldLevel hτ hb.le y A)
  have heq : innerSL ℝ (depIndGrad P τ b g y A) =
      deriv (chiProfile g) (P.localFieldLevel τ b y A) • innerSL ℝ (P.localFieldGrad τ b y A) := by
    ext v; simp [depIndGrad]
  rw [heq]; exact hcomp

lemma norm_depIndGrad_le {s : ℝ} (P : BlockProj s) {τ b g : ℝ}
    (hτ : 0 < τ) (hb : 0 < b) (hg : 0 < g) (y : Vec3) (A : RealFieldL2) :
    ‖depIndGrad P τ b g y A‖ ≤
      Real.sqrt (chiDerivConst / g ^ 2) * Real.sqrt (2 * τ / (Real.exp 1 * b ^ 3)) := by
  unfold depIndGrad
  rw [norm_smul, Real.norm_eq_abs]
  have h1 : |deriv (chiProfile g) (P.localFieldLevel τ b y A)| ≤ Real.sqrt (chiDerivConst / g ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq_abs]
    have hq := chiProfile_deriv_sq_le hg (P.localFieldLevel τ b y A)
    have hle1 := (chiProfile_mem_Icc g (P.localFieldLevel τ b y A)).2
    have hnn : 0 ≤ chiDerivConst / g ^ 2 := div_nonneg chiDerivConst_pos.le (sq_nonneg g)
    nlinarith
  have h2 : ‖P.localFieldGrad τ b y A‖ ≤ Real.sqrt (2 * τ / (Real.exp 1 * b ^ 3)) :=
    Real.le_sqrt_of_sq_le (P.norm_sq_localFieldGrad_le hτ hb y A)
  exact mul_le_mul h1 h2 (norm_nonneg _) (Real.sqrt_nonneg _)

/-- Concrete local core depression mass `ℳ(Y; A) = |B_{R_c}|⁻¹ ∫_{B(Y, R_c)} d(y; A) dy`
(Paper II, Definition 7.1). -/
def coreBallMass {s : ℝ} (P : BlockProj s) (τ b_θ g_s R_c : ℝ) (Y : Vec3) (A : RealFieldL2) : ℝ :=
  (volume.real (Metric.ball (0 : Vec3) R_c))⁻¹ *
    ∫ y in Metric.ball Y R_c, depInd P τ b_θ g_s y A

/-- Riesz gradient of `coreBallMass`: `∇_A ℳ(Y; A) = |B_{R_c}|⁻¹ ∫_{B(Y, R_c)} v_d(y; A) dy`. -/
def coreBallMassGrad {s : ℝ} (P : BlockProj s) (τ b_θ g_s R_c : ℝ) (Y : Vec3) (A : RealFieldL2) :
    RealFieldL2 :=
  (volume.real (Metric.ball (0 : Vec3) R_c))⁻¹ •
    ∫ y in Metric.ball Y R_c, depIndGrad P τ b_θ g_s y A

/-- Concrete core locator weight `φ(ℳ(Y; A)) = phiWeight M₀ (ℳ(Y; A))` (Paper II, Definition 7.1). -/
def coreWeight {s : ℝ} (P : BlockProj s) (τ b_θ g_s R_c M₀ : ℝ) (Y : Vec3) (A : RealFieldL2) : ℝ :=
  phiWeight M₀ (coreBallMass P τ b_θ g_s R_c Y A)

/-- Riesz gradient of `coreWeight`: `v_φ(Y; A) = ϕ'(ℳ(Y; A)) • ∇_A ℳ(Y; A)`. -/
def coreWeightGrad {s : ℝ} (P : BlockProj s) (τ b_θ g_s R_c M₀ : ℝ) (Y : Vec3) (A : RealFieldL2) :
    RealFieldL2 :=
  deriv (phiWeight M₀) (coreBallMass P τ b_θ g_s R_c Y A) •
    coreBallMassGrad P τ b_θ g_s R_c Y A

lemma coreBallMass_eq_shift {s : ℝ} (P : BlockProj s) (τ b_θ g_s R_c : ℝ) (Y : Vec3) (A : RealFieldL2) :
    coreBallMass P τ b_θ g_s R_c Y A =
      (volume.real (Metric.ball (0 : Vec3) R_c))⁻¹ *
        ∫ z in Metric.ball (0 : Vec3) R_c, depInd P τ b_θ g_s (z + Y) A := by
  unfold coreBallMass
  congr 1
  have hmp := MeasureTheory.measurePreserving_add_right (volume : Measure Vec3) Y
  have hemb : MeasurableEmbedding (fun z : Vec3 => z + Y) := (Homeomorph.addRight Y).measurableEmbedding
  have hpre : (fun z : Vec3 => z + Y) ⁻¹' Metric.ball Y R_c = Metric.ball (0 : Vec3) R_c := by
    ext z; simp [Metric.mem_ball, dist_eq_norm]
  have h1 := hmp.setIntegral_preimage_emb hemb (fun y => depInd P τ b_θ g_s y A) (Metric.ball Y R_c)
  rw [hpre] at h1
  exact h1.symm

lemma coreBallMassGrad_eq_shift {s : ℝ} (P : BlockProj s) (τ b_θ g_s R_c : ℝ) (Y : Vec3)
    (A : RealFieldL2) :
    coreBallMassGrad P τ b_θ g_s R_c Y A =
      (volume.real (Metric.ball (0 : Vec3) R_c))⁻¹ •
        ∫ z in Metric.ball (0 : Vec3) R_c, depIndGrad P τ b_θ g_s (z + Y) A := by
  unfold coreBallMassGrad
  congr 1
  have hmp := MeasureTheory.measurePreserving_add_right (volume : Measure Vec3) Y
  have hemb : MeasurableEmbedding (fun z : Vec3 => z + Y) := (Homeomorph.addRight Y).measurableEmbedding
  have hpre : (fun z : Vec3 => z + Y) ⁻¹' Metric.ball Y R_c = Metric.ball (0 : Vec3) R_c := by
    ext z; simp [Metric.mem_ball, dist_eq_norm]
  have h1 := hmp.setIntegral_preimage_emb hemb (fun y => depIndGrad P τ b_θ g_s y A) (Metric.ball Y R_c)
  rw [hpre] at h1
  exact h1.symm

lemma coreBallMass_mem_Icc {s : ℝ} (P : BlockProj s) {τ b_θ g_s R_c : ℝ}
    (hτ : 0 < τ) (hb : 0 < b_θ) (hRc : 0 < R_c) (Y : Vec3) (A : RealFieldL2) :
    0 ≤ coreBallMass P τ b_θ g_s R_c Y A ∧ coreBallMass P τ b_θ g_s R_c Y A ≤ 1 := by
  rw [coreBallMass_eq_shift]
  have hB_pos : 0 < volume.real (Metric.ball (0 : Vec3) R_c) := by
    rw [Measure.real]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Vec3) hRc).ne'
      (measure_ball_lt_top (x := (0 : Vec3)) (r := R_c)).ne
  have hB_fin : volume (Metric.ball (0 : Vec3) R_c) ≠ ⊤ :=
    (measure_ball_lt_top (x := (0 : Vec3)) (r := R_c)).ne
  have hint : IntegrableOn (fun z : Vec3 => depInd P τ b_θ g_s (z + Y) A)
      (Metric.ball (0 : Vec3) R_c) volume := by
    refine (integrableOn_const (C := (1 : ℝ)) hB_fin).mono' ?_ ?_
    · exact (continuous_comp_prod (F := fun y B => depInd P τ b_θ g_s y B)
        (continuous_depInd_prod P hτ hb g_s) (continuous_id.add continuous_const) continuous_const).aestronglyMeasurable
    · exact Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (depInd_mem_Icc P τ b_θ g_s _ A).1]
        exact (depInd_mem_Icc P τ b_θ g_s _ A).2
  constructor
  · exact mul_nonneg (inv_nonneg.2 hB_pos.le)
      (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun z _ => (depInd_mem_Icc P τ b_θ g_s _ A).1)
  · have hle : ∫ z in Metric.ball (0 : Vec3) R_c, depInd P τ b_θ g_s (z + Y) A ≤
        ∫ _ in Metric.ball (0 : Vec3) R_c, (1 : ℝ) :=
      setIntegral_mono_on hint (integrableOn_const hB_fin) Metric.isOpen_ball.measurableSet
        fun z _ => (depInd_mem_Icc P τ b_θ g_s _ A).2
    rw [setIntegral_const, smul_eq_mul, mul_one] at hle
    calc (volume.real (Metric.ball (0 : Vec3) R_c))⁻¹ *
          ∫ z in Metric.ball (0 : Vec3) R_c, depInd P τ b_θ g_s (z + Y) A
        ≤ (volume.real (Metric.ball (0 : Vec3) R_c))⁻¹ * volume.real (Metric.ball (0 : Vec3) R_c) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hB_pos.le)
      _ = 1 := inv_mul_cancel₀ hB_pos.ne'

lemma coreBallMass_translate {s : ℝ} (P : BlockProj s) (τ b_θ g_s R_c : ℝ) (Y a : Vec3)
    (A : RealFieldL2) :
    coreBallMass P τ b_θ g_s R_c Y (fieldTranslate a A) =
      coreBallMass P τ b_θ g_s R_c (Y - a) A := by
  rw [coreBallMass_eq_shift, coreBallMass_eq_shift]
  congr 1
  refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => ?_
  rw [depInd_translate, show z + Y - a = z + (Y - a) by abel]

lemma coreWeight_translate {s : ℝ} (P : BlockProj s) (τ b_θ g_s R_c M₀ : ℝ) (Y a : Vec3)
    (A : RealFieldL2) :
    coreWeight P τ b_θ g_s R_c M₀ Y (fieldTranslate a A) =
      coreWeight P τ b_θ g_s R_c M₀ (Y - a) A := by
  unfold coreWeight; rw [coreBallMass_translate]

lemma coreWeight_range {s : ℝ} (P : BlockProj s) {τ b_θ g_s R_c M₀ : ℝ}
    (hτ : 0 < τ) (hb : 0 < b_θ) (hRc : 0 < R_c) (Y : Vec3) (A : RealFieldL2) :
    0 ≤ coreWeight P τ b_θ g_s R_c M₀ Y A ∧ coreWeight P τ b_θ g_s R_c M₀ Y A ≤ Real.exp 1 := by
  unfold coreWeight phiWeight
  have hM := coreBallMass_mem_Icc P (g_s := g_s) hτ hb hRc Y A
  refine ⟨mul_nonneg (Real.exp_pos _).le (Real.smoothTransition.nonneg _), ?_⟩
  calc Real.exp (coreBallMass P τ b_θ g_s R_c Y A) * zetaSwitch M₀ (coreBallMass P τ b_θ g_s R_c Y A)
      ≤ Real.exp (coreBallMass P τ b_θ g_s R_c Y A) * 1 :=
        mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) (Real.exp_pos _).le
    _ = Real.exp (coreBallMass P τ b_θ g_s R_c Y A) := mul_one _
    _ ≤ Real.exp 1 := Real.exp_le_exp.2 hM.2

lemma continuous_coreBallMass_prod {s : ℝ} (P : BlockProj s) {τ b_θ : ℝ}
    (hτ : 0 < τ) (hb : 0 < b_θ) (g_s R_c : ℝ) :
    Continuous (fun p : Vec3 × RealFieldL2 => coreBallMass P τ b_θ g_s R_c p.1 p.2) := by
  have hfn : (fun p : Vec3 × RealFieldL2 => coreBallMass P τ b_θ g_s R_c p.1 p.2) =
      fun p => (volume.real (Metric.ball (0 : Vec3) R_c))⁻¹ *
        ∫ z in Metric.ball (0 : Vec3) R_c, depInd P τ b_θ g_s (z + p.1) p.2 :=
    funext fun p => coreBallMass_eq_shift P τ b_θ g_s R_c p.1 p.2
  rw [hfn]
  have hB_fin : volume (Metric.ball (0 : Vec3) R_c) ≠ ⊤ :=
    (measure_ball_lt_top (x := (0 : Vec3)) (r := R_c)).ne
  refine continuous_const.mul
    (continuous_setIntegral_of_dominated_const hB_fin
      (F := fun (p : Vec3 × RealFieldL2) (z : Vec3) => depInd P τ b_θ g_s (z + p.1) p.2) (C := 1)
      (fun p => (continuous_comp_prod (F := fun y B => depInd P τ b_θ g_s y B)
        (continuous_depInd_prod P hτ hb g_s) (continuous_id.add continuous_const) continuous_const).aestronglyMeasurable)
      (fun p => ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (depInd_mem_Icc P τ b_θ g_s _ _).1]
        exact (depInd_mem_Icc P τ b_θ g_s _ _).2)
      (fun z => continuous_comp_prod (F := fun y B => depInd P τ b_θ g_s y B)
        (continuous_depInd_prod P hτ hb g_s) (continuous_const.add continuous_fst) continuous_snd))

lemma continuous_coreBallMassGrad_prod {s : ℝ} (P : BlockProj s) {τ b_θ g_s : ℝ}
    (hτ : 0 < τ) (hb : 0 < b_θ) (hg : 0 < g_s) (R_c : ℝ) :
    Continuous (fun p : Vec3 × RealFieldL2 => coreBallMassGrad P τ b_θ g_s R_c p.1 p.2) := by
  have hfn : (fun p : Vec3 × RealFieldL2 => coreBallMassGrad P τ b_θ g_s R_c p.1 p.2) =
      fun p => (volume.real (Metric.ball (0 : Vec3) R_c))⁻¹ •
        ∫ z in Metric.ball (0 : Vec3) R_c, depIndGrad P τ b_θ g_s (z + p.1) p.2 :=
    funext fun p => coreBallMassGrad_eq_shift P τ b_θ g_s R_c p.1 p.2
  rw [hfn]
  set M_d : ℝ := Real.sqrt (chiDerivConst / g_s ^ 2) * Real.sqrt (2 * τ / (Real.exp 1 * b_θ ^ 3))
  have hB_fin : volume (Metric.ball (0 : Vec3) R_c) ≠ ⊤ :=
    (measure_ball_lt_top (x := (0 : Vec3)) (r := R_c)).ne
  refine Continuous.const_smul
    (continuous_setIntegral_of_dominated_const hB_fin
      (F := fun (p : Vec3 × RealFieldL2) (z : Vec3) => depIndGrad P τ b_θ g_s (z + p.1) p.2) (C := M_d)
      (fun p => (continuous_comp_prod (F := fun y B => depIndGrad P τ b_θ g_s y B)
        (continuous_depIndGrad_prod P hτ hb g_s) (continuous_id.add continuous_const) continuous_const).aestronglyMeasurable)
      (fun p => ae_of_all _ fun z => norm_depIndGrad_le P hτ hb hg (z + p.1) p.2)
      (fun z => continuous_comp_prod (F := fun y B => depIndGrad P τ b_θ g_s y B)
        (continuous_depIndGrad_prod P hτ hb g_s) (continuous_const.add continuous_fst) continuous_snd))
    (volume.real (Metric.ball (0 : Vec3) R_c))⁻¹

lemma hasFDerivAt_coreBallMass {s : ℝ} (P : BlockProj s) {τ b_θ g_s : ℝ}
    (hτ : 0 < τ) (hb : 0 < b_θ) (hg : 0 < g_s) (R_c : ℝ) (Y : Vec3) (A : RealFieldL2) :
    HasFDerivAt (fun B => coreBallMass P τ b_θ g_s R_c Y B)
      (innerSL ℝ (coreBallMassGrad P τ b_θ g_s R_c Y A)) A := by
  unfold coreBallMass
  set B_R : Set Vec3 := Metric.ball Y R_c
  set M_d : ℝ := Real.sqrt (chiDerivConst / g_s ^ 2) * Real.sqrt (2 * τ / (Real.exp 1 * b_θ ^ 3))
  have hB_fin : volume B_R ≠ ⊤ := (measure_ball_lt_top (x := Y) (r := R_c)).ne
  have hdep_y : ∀ B, Continuous (fun y : Vec3 => depInd P τ b_θ g_s y B) := fun B =>
    continuous_prod_left (F := fun y A' => depInd P τ b_θ g_s y A') (continuous_depInd_prod P hτ hb g_s) B
  have hdepG_y : Continuous (fun y : Vec3 => depIndGrad P τ b_θ g_s y A) :=
    continuous_prod_left (F := fun y A' => depIndGrad P τ b_θ g_s y A') (continuous_depIndGrad_prod P hτ hb g_s) A
  have hdiff := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume.restrict B_R)
    (F := fun B y => depInd P τ b_θ g_s y B)
    (F' := fun B y => innerSL ℝ (depIndGrad P τ b_θ g_s y B))
    (x₀ := A) (s := Metric.ball A 1) (bound := fun _ => M_d)
    (Metric.ball_mem_nhds A zero_lt_one)
    (Eventually.of_forall fun B => (hdep_y B).aestronglyMeasurable)
    ((integrableOn_const (C := (1 : ℝ)) hB_fin).mono'
      (hdep_y A).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (depInd_mem_Icc P τ b_θ g_s y A).1]; exact (depInd_mem_Icc P τ b_θ g_s y A).2))
    (((InnerProductSpace.toDual ℝ RealFieldL2).continuous.comp hdepG_y).aestronglyMeasurable)
    (ae_of_all _ fun y B _ => by
      rw [show ‖innerSL ℝ (depIndGrad P τ b_θ g_s y B)‖ = ‖depIndGrad P τ b_θ g_s y B‖ from
        (InnerProductSpace.toDual ℝ RealFieldL2).norm_map _]
      exact norm_depIndGrad_le P hτ hb hg y B)
    (integrableOn_const hB_fin)
    (ae_of_all _ fun y B _ => hasFDerivAt_depInd P hτ hb g_s y B)
  have hgrad_int : IntegrableOn (fun y => depIndGrad P τ b_θ g_s y A) B_R volume := by
    refine (integrableOn_const (C := M_d) hB_fin).mono' hdepG_y.aestronglyMeasurable ?_
    exact Eventually.of_forall fun y => norm_depIndGrad_le P hτ hb hg y A
  have hdual_comm : (∫ y in B_R, innerSL ℝ (depIndGrad P τ b_θ g_s y A)) =
      innerSL ℝ (∫ y in B_R, depIndGrad P τ b_θ g_s y A) :=
    (innerSL ℝ : RealFieldL2 →L[ℝ] (RealFieldL2 →L[ℝ] ℝ)).integral_comp_comm hgrad_int
  have hscaled := hdiff.const_mul (volume.real (Metric.ball (0 : Vec3) R_c))⁻¹
  have heq : innerSL ℝ (coreBallMassGrad P τ b_θ g_s R_c Y A) =
      (volume.real (Metric.ball (0 : Vec3) R_c))⁻¹ • ∫ y in B_R, innerSL ℝ (depIndGrad P τ b_θ g_s y A) := by
    rw [hdual_comm]
    dsimp only [B_R]
    ext v
    simp [coreBallMassGrad]
  rw [heq]; exact hscaled

lemma phiWeight_contDiff (M₀ : ℝ) {n : ℕ∞} : ContDiff ℝ n (phiWeight M₀) := by
  unfold phiWeight zetaSwitch
  exact Real.contDiff_exp.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const M₀))

lemma hasFDerivAt_coreWeight {s : ℝ} (P : BlockProj s) {τ b_θ g_s : ℝ}
    (hτ : 0 < τ) (hb : 0 < b_θ) (hg : 0 < g_s) (R_c M₀ : ℝ) (Y : Vec3) (A : RealFieldL2) :
    HasFDerivAt (fun B => coreWeight P τ b_θ g_s R_c M₀ Y B)
      (innerSL ℝ (coreWeightGrad P τ b_θ g_s R_c M₀ Y A)) A := by
  unfold coreWeight
  have hd_phi : HasDerivAt (phiWeight M₀) (deriv (phiWeight M₀) (coreBallMass P τ b_θ g_s R_c Y A))
      (coreBallMass P τ b_θ g_s R_c Y A) :=
    ((phiWeight_contDiff M₀ (n := 1)).differentiable (by decide) _).hasDerivAt
  have hcomp := hd_phi.comp_hasFDerivAt (f := fun B => coreBallMass P τ b_θ g_s R_c Y B) A
    (hasFDerivAt_coreBallMass P hτ hb hg R_c Y A)
  have heq : innerSL ℝ (coreWeightGrad P τ b_θ g_s R_c M₀ Y A) =
      deriv (phiWeight M₀) (coreBallMass P τ b_θ g_s R_c Y A) •
        innerSL ℝ (coreBallMassGrad P τ b_θ g_s R_c Y A) := by
    ext v; simp [coreWeightGrad]
  rw [heq]; exact hcomp

lemma continuous_coreWeightGrad_prod {s : ℝ} (P : BlockProj s) {τ b_θ g_s : ℝ}
    (hτ : 0 < τ) (hb : 0 < b_θ) (hg : 0 < g_s) (R_c M₀ : ℝ) :
    Continuous (fun p : Vec3 × RealFieldL2 => coreWeightGrad P τ b_θ g_s R_c M₀ p.1 p.2) := by
  have hd_cont : Continuous (deriv (phiWeight M₀)) :=
    (phiWeight_contDiff M₀ (n := 2)).continuous_deriv (by decide)
  exact (hd_cont.comp (continuous_coreBallMass_prod P hτ hb g_s R_c)).smul
    (continuous_coreBallMassGrad_prod P hτ hb hg R_c)

lemma norm_coreWeightGrad_le {s : ℝ} (P : BlockProj s) {τ b_θ g_s R_c M₀ : ℝ}
    (hτ : 0 < τ) (hb : 0 < b_θ) (hg : 0 < g_s) (hRc : 0 < R_c) (hM₀ : 0 < M₀)
    (Y : Vec3) (A : RealFieldL2) :
    ‖coreWeightGrad P τ b_θ g_s R_c M₀ Y A‖ ≤
      Real.sqrt (2 * Real.exp 1 ^ 2 + 2 * Real.exp (4 * M₀) * (smoothTransitionDerivBound / M₀) ^ 2) *
        (Real.sqrt (chiDerivConst / g_s ^ 2) * Real.sqrt (2 * τ / (Real.exp 1 * b_θ ^ 3))) := by
  unfold coreWeightGrad
  rw [norm_smul, Real.norm_eq_abs]
  have hphi' : |deriv (phiWeight M₀) (coreBallMass P τ b_θ g_s R_c Y A)| ≤
      Real.sqrt (2 * Real.exp 1 ^ 2 + 2 * Real.exp (4 * M₀) * (smoothTransitionDerivBound / M₀) ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq_abs]
    have h1 := phiWeight_deriv_sq_le hM₀ (coreBallMass P τ b_θ g_s R_c Y A)
    have h2 := coreWeight_range P (g_s := g_s) (M₀ := M₀) hτ hb hRc Y A
    have hsq : phiWeight M₀ (coreBallMass P τ b_θ g_s R_c Y A) ^ 2 ≤ Real.exp 1 ^ 2 :=
      pow_le_pow_left₀ h2.1 h2.2 2
    have hind : (if coreBallMass P τ b_θ g_s R_c Y A ∈ Icc M₀ (2 * M₀) then (1 : ℝ) else 0) ≤ 1 := by
      split_ifs <;> norm_num
    have hC : 0 ≤ 2 * Real.exp (4 * M₀) * (smoothTransitionDerivBound / M₀) ^ 2 := by positivity
    nlinarith
  have hgradM : ‖coreBallMassGrad P τ b_θ g_s R_c Y A‖ ≤
      Real.sqrt (chiDerivConst / g_s ^ 2) * Real.sqrt (2 * τ / (Real.exp 1 * b_θ ^ 3)) := by
    have hB_pos : 0 < volume.real (Metric.ball (0 : Vec3) R_c) := by
      rw [Measure.real]
      exact ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Vec3) hRc).ne'
        (measure_ball_lt_top (x := (0 : Vec3)) (r := R_c)).ne
    rw [coreBallMassGrad_eq_shift, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hB_pos.le)]
    set M_d : ℝ := Real.sqrt (chiDerivConst / g_s ^ 2) * Real.sqrt (2 * τ / (Real.exp 1 * b_θ ^ 3))
    have hB_fin : volume (Metric.ball (0 : Vec3) R_c) ≠ ⊤ :=
      (measure_ball_lt_top (x := (0 : Vec3)) (r := R_c)).ne
    have hint_n : IntegrableOn (fun z : Vec3 => ‖depIndGrad P τ b_θ g_s (z + Y) A‖)
        (Metric.ball (0 : Vec3) R_c) volume := by
      refine (integrableOn_const (C := M_d) hB_fin).mono' ?_ ?_
      · exact ((continuous_comp_prod (F := fun y B => depIndGrad P τ b_θ g_s y B)
          (continuous_depIndGrad_prod P hτ hb g_s) (continuous_id.add continuous_const) continuous_const).norm).aestronglyMeasurable
      · exact Eventually.of_forall fun z => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact norm_depIndGrad_le P hτ hb hg (z + Y) A
    have h1 := norm_integral_le_integral_norm (fun z => depIndGrad P τ b_θ g_s (z + Y) A)
      (μ := volume.restrict (Metric.ball (0 : Vec3) R_c))
    have h2 : ∫ z in Metric.ball (0 : Vec3) R_c, ‖depIndGrad P τ b_θ g_s (z + Y) A‖ ≤
        ∫ _ in Metric.ball (0 : Vec3) R_c, M_d :=
      setIntegral_mono_on hint_n (integrableOn_const hB_fin) Metric.isOpen_ball.measurableSet
        fun z _ => norm_depIndGrad_le P hτ hb hg (z + Y) A
    rw [setIntegral_const, smul_eq_mul] at h2
    calc (volume.real (Metric.ball (0 : Vec3) R_c))⁻¹ *
          ‖∫ z in Metric.ball (0 : Vec3) R_c, depIndGrad P τ b_θ g_s (z + Y) A‖
        ≤ (volume.real (Metric.ball (0 : Vec3) R_c))⁻¹ * (volume.real (Metric.ball (0 : Vec3) R_c) * M_d) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.2 hB_pos.le)
      _ = M_d := by field_simp [hB_pos.ne']
  exact mul_le_mul hphi' hgradM (norm_nonneg _) (Real.sqrt_nonneg _)

/-- **Paper II, Definition 7.1 & Proposition 7.3 — Concrete `InClassC` membership for `X_c`**
with the concrete smooth radial window `coreWindow r_W w` and concrete ball-averaged core weight
`coreWeight P τ b_θ g_s R_c M₀`: every Cartesian coordinate `(X_c)_μ` belongs to `InClassC` on
`QSpace ι` with exact Born-measure carré du champ. -/
theorem concrete_coreLocator_inClassC {ι ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    {J : Conjugation ℌ} {b_onb : HilbertBasis ι ℂ ℌ} {hb_onb : ∀ i, J.toEquiv (b_onb i) = b_onb i}
    {S : SelfAdjointOperator ℌ}
    {U : Fin 3 → ℝ → (FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ)}
    (ch : FieldChannel J b_onb hb_onb S U RealFieldL2)
    {s : ℝ} (P : BlockProj s) {τ b_θ g_s R_c M₀ r_W w a_c : ℝ}
    (hU_shift : LocalShiftCompat J b_onb hb_onb U ch.A (r_W + R_c + Real.sqrt 3 * (b_θ + s)))
    (hτ : 0 < τ) (hb : 0 < b_θ) (hg : 0 < g_s) (hRc : 0 < R_c) (hM₀ : 0 < M₀)
    (hw : 0 < w) (hw_lt : w < r_W) (hac : 0 < a_c) (μ : Fin 3) :
    let Xc_μ : RealFieldL2 → ℝ := fun A =>
      (coreLocator (coreWindow r_W w) (coreWeight P τ b_θ g_s R_c M₀) a_c A).ofLp μ
    ∃ (hX_mem : MemLp (fun q => (Xc_μ (ch.A q) : ℂ)) ⊤ (qMeasure ι))
      (G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ))
      (D : Fin 3 → FockSpace ℌ →L[ℂ] FockSpace ℌ),
      InClassC J b_onb hb_onb S U
        (fockMulOp J b_onb hb_onb (fun q => (Xc_μ (ch.A q) : ℂ)) hX_mem) G D ∧
      (∀ ψ : FockSpace ℌ, (⟪ψ, carreDuChamp G ψ⟫_ℂ).re =
        ∫ q : QSpace ι, (2 * ‖ch.ι_S (rieszGrad Xc_μ (ch.A q))‖ ^ 2) ∂stateMeasure J b_onb hb_onb ψ) := by
  have hrW : 0 < r_W := lt_trans hw hw_lt
  obtain ⟨_, L_χ1, _, hLχ1, _, hχ_lip⟩ := exists_fderiv_bound_and_lip_of_contDiff2_compactSupport hrW
    (coreWindow_contDiff hw hw_lt (n := 2)) (fun Y hY => coreWindow_eq_zero hw hY.le)
  have hφ_loc : ∀ Y ∈ Metric.closedBall (0 : Vec3) r_W,
      DependsOnBall (r_W + R_c + Real.sqrt 3 * (b_θ + s)) (coreWeight P τ b_θ g_s R_c M₀ Y) := by
    intro Y hY A B hAB
    have hY_le : ‖Y‖ ≤ r_W := by simpa [Metric.mem_closedBall, dist_zero_right] using hY
    unfold coreWeight coreBallMass
    congr 2
    refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
    have hy_le : ‖y‖ ≤ r_W + R_c := by
      have hdist : ‖y - Y‖ < R_c := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      calc ‖y‖ = ‖Y + (y - Y)‖ := by abel_nf
        _ ≤ ‖Y‖ + ‖y - Y‖ := norm_add_le _ _
        _ ≤ r_W + R_c := by linarith
    unfold depInd
    congr 1
    exact (dependsOnBall_mono (by linarith) (P.dependsOnBall_localFieldLevel τ hb.le y)) A B hAB
  exact coreLocator_coord_inClassC ch hU_shift
    (M_χ := 1) (M_χ1 := smoothTransitionDerivBound / w) (L_χ1 := L_χ1)
    (M_φ := Real.exp 1)
    (M_v := Real.sqrt (2 * Real.exp 1 ^ 2 + 2 * Real.exp (4 * M₀) * (smoothTransitionDerivBound / M₀) ^ 2) *
      (Real.sqrt (chiDerivConst / g_s ^ 2) * Real.sqrt (2 * τ / (Real.exp 1 * b_θ ^ 3))))
    hrW hac zero_le_one (div_nonneg smoothTransitionDerivBound_pos.le hw.le) hLχ1
    (Real.exp_pos 1).le (by positivity)
    (coreWindow_contDiff hw hw_lt (n := 1))
    (fun Y => (coreWindow_mem_Icc r_W w Y).1)
    (fun Y => (coreWindow_mem_Icc r_W w Y).2)
    (fun Y hY => coreWindow_eq_zero hw hY.le)
    (fun Y => coreWindow_fderiv_bound hw hw_lt Y)
    hχ_lip
    hφ_loc
    (fun Y a A => coreWeight_translate P τ b_θ g_s R_c M₀ Y a A)
    (fun Y A => coreWeight_range P hτ hb hRc Y A)
    (fun A => (phiWeight_contDiff M₀ (n := 0)).continuous.comp
      (continuous_prod_left (F := fun Y B => coreBallMass P τ b_θ g_s R_c Y B)
        (continuous_coreBallMass_prod P hτ hb g_s R_c) A))
    (fun Y A => hasFDerivAt_coreWeight P hτ hb hg R_c M₀ Y A)
    (fun A => continuous_prod_left (F := fun Y B => coreWeightGrad P τ b_θ g_s R_c M₀ Y B)
      (continuous_coreWeightGrad_prod P hτ hb hg R_c M₀) A)
    (fun Y => continuous_prod_right (F := fun Y' B => coreWeightGrad P τ b_θ g_s R_c M₀ Y' B)
      (continuous_coreWeightGrad_prod P hτ hb hg R_c M₀) Y)
    (fun Y A => norm_coreWeightGrad_le P hτ hb hg hRc hM₀ Y A)
    μ

/-- **Paper II, Proposition 7.6(a) (`prop:events(a)`) and Proposition 7.3(b) (`prop:Mprime(b)`)**:
for the concrete core locator `X_c` with `r_near ≤ r_W - w - R_c`:
1. The edge event `Γ'_R` is contained in `ℬ_θ`.
2. Outside `ℬ_θ`, `‖X_c(A)‖ ≤ r_near + R_c` (so `‖X_c(A)‖ < r_rel` whenever `r_near + R_c < r_rel`).
3. Outside `Γ'_R ∪ {W_ms < 2 a_c}`, `X_c` is locally exactly covariant (`X_c(τ_a A) = X_c(A) + a`
   for small `‖a‖`), so `HasFDerivAt (fun a => X_c(τ_a A)) I 0` (`R_m(X_c) = 0`). -/
theorem concrete_coreLocator_outside_Btheta {s : ℝ} (P : BlockProj s)
    {τ b_θ g_s R_c M₀ r_W w a_c r_near : ℝ}
    (hτ : 0 < τ) (hb : 0 < b_θ) (hg : 0 < g_s) (hRc : 0 < R_c) (hM₀ : 0 < M₀)
    (hw : 0 < w) (hw_lt : w < r_W) (hac : 0 < a_c) (hrnear : 0 ≤ r_near)
    (hdesign : r_near ≤ r_W - w - R_c) :
    let χ_W := coreWindow r_W w
    let φM := coreWeight P τ b_θ g_s R_c M₀
    let Γ'_R : Set RealFieldL2 := {A | ∃ y : Vec3,
      r_W - w - R_c ≤ ‖y‖ ∧ ‖y‖ ≤ r_W + R_c ∧ 0 < depInd P τ b_θ g_s y A}
    let B_θ : Set RealFieldL2 := {A | ∃ y : Vec3,
      r_near ≤ ‖y‖ ∧ ‖y‖ ≤ r_W + R_c ∧ P.localFieldLevel τ b_θ y A ≤ g_s}
    Γ'_R ⊆ B_θ ∧
    (∀ A ∉ B_θ, ‖coreLocator χ_W φM a_c A‖ ≤ r_near + R_c) ∧
    (∀ A ∉ Γ'_R, 2 * a_c ≤ coreLocatorMass χ_W φM A →
      HasFDerivAt (fun a : Vec3 => coreLocator χ_W φM a_c (fieldTranslate a A))
        (ContinuousLinearMap.id ℝ Vec3) 0) := by
  intro χ_W φM Γ'_R B_θ
  have hsub : Γ'_R ⊆ B_θ := by
    rintro A ⟨y, hlo, hhi, hpos⟩
    refine ⟨y, hdesign.trans hlo, hhi, ?_⟩
    exact ((chiProfile_pos_iff hg).1 hpos).le
  have hcont_φ : ∀ A, Continuous (fun Y => φM Y A) := fun A =>
    (phiWeight_contDiff M₀ (n := 0)).continuous.comp
      (continuous_prod_left (F := fun Y B => coreBallMass P τ b_θ g_s R_c Y B)
        (continuous_coreBallMass_prod P hτ hb g_s R_c) A)
  have hrW : 0 < r_W := lt_trans hw hw_lt
  have hint_W : ∀ A, Integrable (fun Y : Vec3 => χ_W Y * φM Y A) volume := fun A => by
    set B := Metric.closedBall (0 : Vec3) r_W
    have h1 : IntegrableOn (fun Y : Vec3 => χ_W Y * φM Y A) B volume :=
      ((coreWindow_contDiff hw hw_lt (n := 0)).continuous.mul (hcont_φ A)).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : Vec3) r_W)
    have heq : (fun Y : Vec3 => χ_W Y * φM Y A) = B.indicator (fun Y => χ_W Y * φM Y A) := by
      funext Y; by_cases hY : Y ∈ B
      · rw [Set.indicator_of_mem hY]
      · rw [Set.indicator_of_notMem hY]
        have hgt : r_W ≤ ‖Y‖ := by
          have : r_W < ‖Y‖ := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hY
          exact this.le
        dsimp only [χ_W]; rw [coreWindow_eq_zero hw hgt, zero_mul]
    rw [heq]; exact h1.integrable_indicator measurableSet_closedBall
  have hint_N : ∀ A, Integrable (fun Y : Vec3 => (χ_W Y * φM Y A) • Y) volume := fun A => by
    set B := Metric.closedBall (0 : Vec3) r_W
    have h1 : IntegrableOn (fun Y : Vec3 => (χ_W Y * φM Y A) • Y) B volume :=
      (((coreWindow_contDiff hw hw_lt (n := 0)).continuous.mul (hcont_φ A)).smul continuous_id).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : Vec3) r_W)
    have heq : (fun Y : Vec3 => (χ_W Y * φM Y A) • Y) = B.indicator (fun Y => (χ_W Y * φM Y A) • Y) := by
      funext Y; by_cases hY : Y ∈ B
      · rw [Set.indicator_of_mem hY]
      · rw [Set.indicator_of_notMem hY]
        have hgt : r_W ≤ ‖Y‖ := by
          have : r_W < ‖Y‖ := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hY
          exact this.le
        dsimp only [χ_W]; rw [coreWindow_eq_zero hw hgt, zero_mul, zero_smul]
    rw [heq]; exact h1.integrable_indicator measurableSet_closedBall
  refine ⟨hsub, fun A hA => ?_, fun A hA hW_ge => ?_⟩
  · -- Outside `B_θ`: every `Y` with `χ_W Y * φM Y A ≠ 0` satisfies `‖Y‖ ≤ r_near + R_c`
    have hsupp_Y : ∀ Y : Vec3, r_near + R_c < ‖Y‖ → χ_W Y * φM Y A = 0 := fun Y hY => by
      by_cases hY_out : r_W ≤ ‖Y‖
      · dsimp only [χ_W]; rw [coreWindow_eq_zero hw hY_out, zero_mul]
      · push Not at hY_out
        have hM_zero : coreBallMass P τ b_θ g_s R_c Y A = 0 := by
          unfold coreBallMass
          have hzero : ∫ y in Metric.ball Y R_c, depInd P τ b_θ g_s y A = 0 := by
            refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
            have hdist : ‖y - Y‖ < R_c := by simpa [Metric.mem_ball, dist_eq_norm] using hy
            have hy_lo : r_near ≤ ‖y‖ := by
              have htri : ‖Y‖ - ‖y‖ ≤ ‖y - Y‖ := by
                have := norm_sub_norm_le Y y; rwa [norm_sub_rev] at this
              linarith
            have hy_hi : ‖y‖ ≤ r_W + R_c := by
              have htri : ‖y‖ ≤ ‖Y‖ + ‖y - Y‖ := by
                have := norm_add_le Y (y - Y); simpa [add_sub_cancel] using this
              linarith
            have hnot_le : g_s < P.localFieldLevel τ b_θ y A := by
              by_contra hle; push Not at hle
              exact hA ⟨y, hy_lo, hy_hi, hle⟩
            exact chiProfile_eq_zero hg hnot_le.le
          rw [hzero, mul_zero]
        have hφ0 : φM Y A = 0 := by
          change phiWeight M₀ (coreBallMass P τ b_θ g_s R_c Y A) = 0
          rw [hM_zero, phiWeight_eq_zero hM₀ hM₀.le]
        rw [hφ0, mul_zero]
    unfold coreLocator
    have hW_nn : 0 ≤ coreLocatorMass χ_W φM A :=
      integral_nonneg fun Y => mul_nonneg (coreWindow_mem_Icc r_W w Y).1 (coreWeight_range P hτ hb hRc Y A).1
    have hr_pos : 0 < liftedDenom a_c (coreLocatorMass χ_W φM A) := liftedDenom_pos hac hW_nn
    have hr_ge : coreLocatorMass χ_W φM A ≤ liftedDenom a_c (coreLocatorMass χ_W φM A) :=
      self_le_liftedDenom hac
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le)]
    have hnorm_le : ‖∫ Y : Vec3, (χ_W Y * φM Y A) • Y‖ ≤
        (r_near + R_c) * coreLocatorMass χ_W φM A := by
      have h1 := norm_integral_le_integral_norm (μ := volume) (fun Y : Vec3 => (χ_W Y * φM Y A) • Y)
      have h2 : ∫ Y : Vec3, ‖(χ_W Y * φM Y A) • Y‖ ≤
          ∫ Y : Vec3, (r_near + R_c) * (χ_W Y * φM Y A) := by
        refine integral_mono (hint_N A).norm ((hint_W A).const_mul (r_near + R_c)) fun Y => ?_
        by_cases hY : ‖Y‖ ≤ r_near + R_c
        · rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (coreWindow_mem_Icc r_W w Y).1
            (coreWeight_range P hτ hb hRc Y A).1), mul_comm]
          exact mul_le_mul_of_nonneg_right hY
            (mul_nonneg (coreWindow_mem_Icc r_W w Y).1 (coreWeight_range P hτ hb hRc Y A).1)
        · rw [hsupp_Y Y (not_le.1 hY), zero_smul, norm_zero, mul_zero]
      rw [integral_const_mul] at h2
      exact h1.trans h2
    calc (liftedDenom a_c (coreLocatorMass χ_W φM A))⁻¹ * ‖∫ Y : Vec3, (χ_W Y * φM Y A) • Y‖
        ≤ (liftedDenom a_c (coreLocatorMass χ_W φM A))⁻¹ * ((r_near + R_c) * coreLocatorMass χ_W φM A) :=
          mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.2 hr_pos.le)
      _ = (r_near + R_c) * (coreLocatorMass χ_W φM A / liftedDenom a_c (coreLocatorMass χ_W φM A)) := by ring
      _ ≤ (r_near + R_c) * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one hr_pos).2 hr_ge) (by positivity)
      _ = r_near + R_c := mul_one _
  · -- Outside `Γ'_R` with `W_ms ≥ 2 a_c`: exact local covariance via `coreLocator_exact_covariant_outside_bad`
    -- Choose `δ = R_c / 2`? Wait: we need `Z` with `φM Z A ≠ 0` to stay away from `[r_W - w, r_W]`!
    -- Indeed, if `φM Z A ≠ 0`, then `ℳ(Z; A) > M₀ > 0`, so `∃ y ∈ ball Z R_c` with `d(y; A) > 0`.
    -- Since `A ∉ Γ'_R`, either `‖y‖ < r_W - w - R_c` (so `‖Z‖ < r_W - w`? Wait: `‖Z‖ ≤ ‖y‖ + ‖Z - y‖ < r_W - w`!)
    -- OR `‖y‖ > r_W + R_c` (so `‖Z‖ ≥ ‖y‖ - ‖Z - y‖ > r_W`!).
    -- Wait: we need a UNIFORM margin `δ > 0` for ALL `Z` with `φM Z A ≠ 0`!
    -- Check carefully: if `d(y; A) > 0` is strictly positive, can `‖y‖` approach `r_W - w - R_c` from below?
    -- By continuity of `y ↦ d(y; A)` on the closed annulus `[r_W - w - R_c, r_W + R_c]`:
    -- WAIT! `d(y; A) = 0` on the CLOSED annulus `r_W - w - R_c ≤ ‖y‖ ≤ r_W + R_c` does NOT imply `d(y; A) = 0`
    -- on an OPEN neighborhood unless we use `ℳ(Z; A) > M₀ > 0`!
    -- GENIUS!! Because `φM Z A ≠ 0` implies `ℳ(Z; A) > M₀` (NOT just `> 0`!!), the ball `ball Z R_c` MUST contain
    -- volume at least `M₀ * |B_{R_c}| > 0` of points outside `[r_W - w - R_c, r_W + R_c]`!
    -- Specifically, if `r_W - w - δ ≤ ‖Z‖ ≤ r_W + δ`, can `ball Z R_c` have measure `> M₀ |B_{R_c}|` outside `[r_W - w - R_c, r_W + R_c]`?
    -- YES!! If `‖Z‖ ∈ [r_W - w, r_W]`, EVERY point `y ∈ ball Z R_c` satisfies `r_W - w - R_c < ‖y‖ < r_W + R_c`,
    -- so `ball Z R_c` is 100% INSIDE the forbidden annulus, so `ℳ(Z; A) = 0`!
    -- Even better: `Z ↦ ℳ(Z; A)` is CONTINUOUS on `Vec3` and vanishes on the compact annulus `K := {Z | r_W - w ≤ ‖Z‖ ≤ r_W}`!
    -- Since `K` is compact and `ℳ(·; A)` is continuous and `= 0` on `K`, the open set `{Z | ℳ(Z; A) < M₀}` contains `K`,
    -- hence contains a `δ`-neighborhood of `K` for some `δ > 0`!!
    -- For that `δ > 0`, EVERY `Z` with `φM Z A ≠ 0` has `ℳ(Z; A) > M₀`, hence `dist(Z, K) ≥ δ`, so either `‖Z‖ < r_W - w - δ`
    -- (giving `‖Z + a‖ < r_W - w`, so `χ_W(Z + a) = 1 = χ_W(Z)`) OR `‖Z‖ > r_W + δ` (giving `‖Z + a‖ > r_W`, so `χ_W(Z + a) = 0 = χ_W(Z)`)!!
    -- WHAT A CLEAN, AIRTIGHT COMPACTNESS PROOF!!
    have hM_zero_ann : ∀ Z : Vec3, r_W - w ≤ ‖Z‖ → ‖Z‖ ≤ r_W →
        coreBallMass P τ b_θ g_s R_c Z A = 0 := fun Z hZ1 hZ2 => by
      unfold coreBallMass
      have hzero : ∫ y in Metric.ball Z R_c, depInd P τ b_θ g_s y A = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
        have hdist : ‖y - Z‖ < R_c := by simpa [Metric.mem_ball, dist_eq_norm] using hy
        have hy_lo : r_W - w - R_c ≤ ‖y‖ := by
          have htri : ‖Z‖ - ‖y‖ ≤ ‖y - Z‖ := by
            have := norm_sub_norm_le Z y; rwa [norm_sub_rev] at this
          linarith
        have hy_hi : ‖y‖ ≤ r_W + R_c := by
          have htri : ‖y‖ ≤ ‖Z‖ + ‖y - Z‖ := by
            have := norm_add_le Z (y - Z); simpa [add_sub_cancel] using this
          linarith
        by_contra hne
        have hpos : 0 < depInd P τ b_θ g_s y A :=
          lt_of_le_of_ne (depInd_mem_Icc P τ b_θ g_s y A).1 (Ne.symm hne)
        exact hA ⟨y, hy_lo, hy_hi, hpos⟩
      rw [hzero, mul_zero]
    let K : Set Vec3 := {Z | r_W - w ≤ ‖Z‖ ∧ ‖Z‖ ≤ r_W}
    have hK_cpt : IsCompact K := by
      have hsub_ball : K ⊆ Metric.closedBall (0 : Vec3) r_W := fun Z hZ => by
        simpa [Metric.mem_closedBall, dist_zero_right] using hZ.2
      have hK_closed : IsClosed K :=
        (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
      exact (isCompact_closedBall (0 : Vec3) r_W).of_isClosed_subset hK_closed hsub_ball
    let U_open : Set Vec3 := {Z | coreBallMass P τ b_θ g_s R_c Z A < M₀}
    have hU_open : IsOpen U_open :=
      isOpen_lt (continuous_prod_left (F := fun Z B => coreBallMass P τ b_θ g_s R_c Z B)
          (continuous_coreBallMass_prod P hτ hb g_s R_c) A)
        continuous_const
    have hK_sub_U : K ⊆ U_open := fun Z hZ => by
      change coreBallMass P τ b_θ g_s R_c Z A < M₀
      rw [hM_zero_ann Z hZ.1 hZ.2]; exact hM₀
    -- By Lebesgue number lemma / compactness, `∃ δ > 0` such that `∀ Z ∈ K, ball Z δ ⊆ U_open`
    have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ Z : Vec3, r_W - w - δ < ‖Z‖ → ‖Z‖ < r_W + δ → Z ∈ U_open := by
      by_contra hall; push Not at hall
      have hseq : ∀ n : ℕ, ∃ Z : Vec3,
          r_W - w - ((n : ℝ) + 1)⁻¹ < ‖Z‖ ∧ ‖Z‖ < r_W + ((n : ℝ) + 1)⁻¹ ∧ Z ∉ U_open :=
        fun n => hall (((n : ℝ) + 1)⁻¹) (inv_pos.2 (by positivity))
      choose Z hZ_lo hZ_hi hZ_notU using hseq
      have hZ_bd : ∀ n : ℕ, Z n ∈ Metric.closedBall (0 : Vec3) (r_W + 1) := fun n => by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hinv : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
        linarith [hZ_hi n]
      obtain ⟨Z₀, _, φ, hφ_mono, hφ_tend⟩ := (isCompact_closedBall (0 : Vec3) (r_W + 1)).tendsto_subseq hZ_bd
      have hnorm_tend : Tendsto (fun k => ‖Z (φ k)‖) atTop (𝓝 ‖Z₀‖) := hφ_tend.norm
      have hinv_tend : Tendsto (fun k : ℕ => ((φ k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).comp
          hφ_mono.tendsto_atTop
      have hZ₀_lo : r_W - w ≤ ‖Z₀‖ := by
        have hlim := tendsto_const_nhds (x := r_W - w).sub hinv_tend
        rw [sub_zero] at hlim
        exact le_of_tendsto_of_tendsto' hlim hnorm_tend fun k => (hZ_lo (φ k)).le
      have hZ₀_hi : ‖Z₀‖ ≤ r_W := by
        have hlim := tendsto_const_nhds (x := r_W).add hinv_tend
        rw [add_zero] at hlim
        exact le_of_tendsto_of_tendsto' hnorm_tend hlim fun k => (hZ_hi (φ k)).le
      have hZ₀_U : Z₀ ∈ U_open := hK_sub_U ⟨hZ₀_lo, hZ₀_hi⟩
      have hev := hφ_tend.eventually (hU_open.mem_nhds hZ₀_U)
      obtain ⟨k, hk⟩ := hev.exists
      exact hZ_notU (φ k) hk
    obtain ⟨δ, hδ_pos, hδ_prop⟩ := hδ_ex
    refine (coreLocator_exact_covariant_outside_bad χ_W (fun Y a A => coreWeight_translate P τ b_θ g_s R_c M₀ Y a A)
      hac hδ_pos A hW_ge (hint_W A) (hint_N A) ?_).2
    intro a ha Z hφZ
    have hZ_notU : Z ∉ U_open := by
      intro hmem
      have hle : coreBallMass P τ b_θ g_s R_c Z A ≤ M₀ := hmem.le
      exact hφZ (phiWeight_eq_zero hM₀ hle)
    by_cases hlt : ‖Z‖ ≤ r_W - w - δ
    · have hZa : ‖Z + a‖ ≤ r_W - w := by
        calc ‖Z + a‖ ≤ ‖Z‖ + ‖a‖ := norm_add_le Z a
          _ ≤ (r_W - w - δ) + δ := add_le_add hlt ha.le
          _ = r_W - w := by ring
      dsimp only [χ_W]
      rw [coreWindow_eq_one hw hZa, coreWindow_eq_one hw (by linarith)]
    · push Not at hlt
      have hgt : r_W + δ ≤ ‖Z‖ := by
        by_contra hlt2; push Not at hlt2
        exact hZ_notU (hδ_prop Z hlt hlt2)
      have hZa : r_W ≤ ‖Z + a‖ := by
        have h3 := norm_add_le (Z + a) (-a)
        rw [add_neg_cancel_right, norm_neg] at h3
        linarith
      dsimp only [χ_W]
      rw [coreWindow_eq_zero hw hZa, coreWindow_eq_zero hw (by linarith)]

end ConcreteCoreLocator

/-! ### 3. Concrete Level-`κ` Estimator `X_w`: `ContDiff ℝ 1`, `lem:Mw`, `rem:cov`, `prop:global`, `InClassC` -/

section ConcreteLevelKappaEstimator

/-- Concrete numerator integral `Z_vec(x; A) = b⁻³ ∫ χ_ρ(‖Y - x‖) d_w(Y; A) (Y - x) dY`
of `levelKappaRelDisp` (`def:Xw`). -/
def levelKappaNum (ρ : ℝ) (d_w : Vec3 → RealFieldL2 → ℝ) (b : ℝ) (x : Vec3) (A : RealFieldL2) : Vec3 :=
  (b ^ 3)⁻¹ • ∫ Y : Vec3, (windowCutoffVec ρ (Y - x) * d_w Y A) • (Y - x)

/-- Concrete coordinate coupling linear map `D_x (levelKappaMass)` (`sec7_proof.tex:45`). -/
def levelKappaMassDerivX (ρ : ℝ) (d_w : Vec3 → RealFieldL2 → ℝ) (b : ℝ) (x : Vec3) (A : RealFieldL2) :
    Vec3 →L[ℝ] ℝ :=
  (-(b ^ 3)⁻¹) • ∫ Y : Vec3, (d_w Y A) • fderiv ℝ (windowCutoffVec ρ) (Y - x)

/-- Concrete coordinate coupling linear map `D_x (levelKappaNum)` (`sec7_proof.tex:45`):
`h ↦ -(M(x; A) • h) - b⁻³ ∫ (fderiv W_ρ (Y - x) h * d_w(Y; A)) • (Y - x) dY`. -/
def levelKappaNumDerivX (ρ : ℝ) (d_w : Vec3 → RealFieldL2 → ℝ) (b : ℝ) (x : Vec3) (A : RealFieldL2) :
    Vec3 →L[ℝ] Vec3 :=
  -(levelKappaMass (windowProfile ρ) d_w b x A • ContinuousLinearMap.id ℝ Vec3) -
    (b ^ 3)⁻¹ • ∫ Y : Vec3,
      (d_w Y A • fderiv ℝ (windowCutoffVec ρ) (Y - x)).smulRight (Y - x)

/-- Concrete coupling matrix `M_mat(x; A) = I + D_x Y_rel(x; A)` (`sec7_proof.tex:47`, `rem:cov`):
`h ↦ (1 - M / r(M)) • h - r(M)⁻¹ b⁻³ ∫ (fderiv W_ρ (Y - x) h * d_w(Y; A)) • ((Y - x) - r'(M) • Y_rel(x; A)) dY`. -/
def levelKappaCouplingMat (ρ : ℝ) (d_w : Vec3 → RealFieldL2 → ℝ) (b a_w : ℝ)
    (x : Vec3) (A : RealFieldL2) : Vec3 →L[ℝ] Vec3 :=
  let M := levelKappaMass (windowProfile ρ) d_w b x A
  let Yrel := levelKappaRelDisp (windowProfile ρ) d_w b a_w x A
  ((1 - M / liftedDenom a_w M) • ContinuousLinearMap.id ℝ Vec3) -
    ((liftedDenom a_w M)⁻¹ * (b ^ 3)⁻¹) •
      ∫ Y : Vec3,
        (d_w Y A • fderiv ℝ (windowCutoffVec ρ) (Y - x)).smulRight
          ((Y - x) - deriv (liftedDenom a_w) M • Yrel)

/-- Part `(a)` Riesz gradient of `(levelKappaRelDisp)_μ` with `x` held fixed (`sec7_proof.tex:41`):
`(r_{a_w}(M))⁻¹ b⁻³ ∫ χ_ρ(‖Y - x‖) ((Y - x)_μ - r'_{a_w}(M) (Y_rel)_μ) v_{d_w}(Y; A) dY`. -/
def levelKappaPartAGrad (ρ : ℝ) (d_w : Vec3 → RealFieldL2 → ℝ) (v_dw : Vec3 → RealFieldL2 → RealFieldL2)
    (b a_w : ℝ) (x : Vec3) (A : RealFieldL2) (μ : Fin 3) : RealFieldL2 :=
  let M := levelKappaMass (windowProfile ρ) d_w b x A
  let Yrel := levelKappaRelDisp (windowProfile ρ) d_w b a_w x A
  ((liftedDenom a_w M)⁻¹ * (b ^ 3)⁻¹) •
    ∫ Y : Vec3, (windowCutoffVec ρ (Y - x) *
      ((Y - x).ofLp μ - deriv (liftedDenom a_w) M * Yrel.ofLp μ)) • v_dw Y A

lemma levelKappaMass_nonneg (ρ : ℝ) {d_w : Vec3 → RealFieldL2 → ℝ}
    (hdw_nn : ∀ Y A, 0 ≤ d_w Y A) {b : ℝ} (hb : 0 < b) (x : Vec3) (A : RealFieldL2) :
    0 ≤ levelKappaMass (windowProfile ρ) d_w b x A := by
  unfold levelKappaMass
  exact mul_nonneg (inv_nonneg.2 (pow_nonneg hb.le 3))
    (integral_nonneg fun Y => mul_nonneg (windowProfile_mem_Icc ρ _).1 (hdw_nn Y A))

lemma norm_levelKappaRelDisp_le {ρ : ℝ} (hρ : 0 < ρ) {d_w : Vec3 → RealFieldL2 → ℝ}
    (hdw_range : ∀ Y A, 0 ≤ d_w Y A ∧ d_w Y A ≤ 1) (hdw_cont : ∀ A, Continuous (fun Y => d_w Y A))
    {b a_w : ℝ} (hb : 0 < b) (haw : 0 < a_w) (x : Vec3) (A : RealFieldL2) :
    ‖levelKappaRelDisp (windowProfile ρ) d_w b a_w x A‖ ≤ ρ := by
  unfold levelKappaRelDisp
  set M := levelKappaMass (windowProfile ρ) d_w b x A
  have hM_nn : 0 ≤ M := levelKappaMass_nonneg ρ (fun Y A => (hdw_range Y A).1) hb x A
  have hr_pos : 0 < liftedDenom a_w M := liftedDenom_pos haw hM_nn
  have hr_ge : M ≤ liftedDenom a_w M := self_le_liftedDenom haw
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le),
    Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg hb.le 3))]
  set B := Metric.closedBall x ρ
  have hint_M : Integrable (fun Y : Vec3 => windowProfile ρ ‖Y - x‖ * d_w Y A) volume := by
    have h1 : IntegrableOn (fun Y : Vec3 => windowProfile ρ ‖Y - x‖ * d_w Y A) B volume :=
      (((windowCutoffVec_contDiff hρ (n := 0)).continuous.comp (continuous_id.sub continuous_const)).mul
        (hdw_cont A)).continuousOn.integrableOn_compact (isCompact_closedBall x ρ)
    have heq : (fun Y : Vec3 => windowProfile ρ ‖Y - x‖ * d_w Y A) =
        B.indicator (fun Y => windowProfile ρ ‖Y - x‖ * d_w Y A) := by
      funext Y; by_cases hY : Y ∈ B
      · rw [Set.indicator_of_mem hY]
      · rw [Set.indicator_of_notMem hY]
        have hgt : ρ ≤ ‖Y - x‖ := by
          have : ρ < ‖Y - x‖ := by simpa [B, Metric.mem_closedBall, dist_eq_norm] using hY
          exact this.le
        rw [windowProfile_eq_zero hρ hgt, zero_mul]
    rw [heq]; exact h1.integrable_indicator measurableSet_closedBall
  have hint_N : Integrable (fun Y : Vec3 => (windowProfile ρ ‖Y - x‖ * d_w Y A) • (Y - x)) volume := by
    have h1 : IntegrableOn (fun Y : Vec3 => (windowProfile ρ ‖Y - x‖ * d_w Y A) • (Y - x)) B volume :=
      ((((windowCutoffVec_contDiff hρ (n := 0)).continuous.comp (continuous_id.sub continuous_const)).mul
        (hdw_cont A)).smul (continuous_id.sub continuous_const)).continuousOn.integrableOn_compact
          (isCompact_closedBall x ρ)
    have heq : (fun Y : Vec3 => (windowProfile ρ ‖Y - x‖ * d_w Y A) • (Y - x)) =
        B.indicator (fun Y => (windowProfile ρ ‖Y - x‖ * d_w Y A) • (Y - x)) := by
      funext Y; by_cases hY : Y ∈ B
      · rw [Set.indicator_of_mem hY]
      · rw [Set.indicator_of_notMem hY]
        have hgt : ρ ≤ ‖Y - x‖ := by
          have : ρ < ‖Y - x‖ := by simpa [B, Metric.mem_closedBall, dist_eq_norm] using hY
          exact this.le
        rw [windowProfile_eq_zero hρ hgt, zero_mul, zero_smul]
    rw [heq]; exact h1.integrable_indicator measurableSet_closedBall
  have h1 := norm_integral_le_integral_norm (μ := volume)
    (fun Y : Vec3 => (windowProfile ρ ‖Y - x‖ * d_w Y A) • (Y - x))
  have h2 : ∫ Y : Vec3, ‖(windowProfile ρ ‖Y - x‖ * d_w Y A) • (Y - x)‖ ≤
      ∫ Y : Vec3, ρ * (windowProfile ρ ‖Y - x‖ * d_w Y A) := by
    refine integral_mono hint_N.norm (hint_M.const_mul ρ) fun Y => ?_
    by_cases hY : ‖Y - x‖ ≤ ρ
    · rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (windowProfile_mem_Icc ρ _).1 (hdw_range Y A).1),
        mul_comm]
      exact mul_le_mul_of_nonneg_right hY (mul_nonneg (windowProfile_mem_Icc ρ _).1 (hdw_range Y A).1)
    · rw [windowProfile_eq_zero hρ (not_le.1 hY).le, zero_mul, zero_smul, norm_zero, mul_zero]
  rw [integral_const_mul] at h2
  have hle : (b ^ 3)⁻¹ * ‖∫ Y : Vec3, (windowProfile ρ ‖Y - x‖ * d_w Y A) • (Y - x)‖ ≤ ρ * M := by
    calc (b ^ 3)⁻¹ * ‖∫ Y : Vec3, (windowProfile ρ ‖Y - x‖ * d_w Y A) • (Y - x)‖
        ≤ (b ^ 3)⁻¹ * (ρ * ∫ Y : Vec3, windowProfile ρ ‖Y - x‖ * d_w Y A) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.2 (pow_nonneg hb.le 3))
      _ = ρ * M := by dsimp only [M, levelKappaMass]; ring
  calc (liftedDenom a_w M)⁻¹ * ((b ^ 3)⁻¹ * ‖∫ Y : Vec3, (windowProfile ρ ‖Y - x‖ * d_w Y A) • (Y - x)‖)
      ≤ (liftedDenom a_w M)⁻¹ * (ρ * M) := mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hr_pos.le)
    _ = ρ * (M / liftedDenom a_w M) := by ring
    _ ≤ ρ * 1 := mul_le_mul_of_nonneg_left ((div_le_one hr_pos).2 hr_ge) hρ.le
    _ = ρ := mul_one ρ

/-- Auxiliary lemma: for any `C²` compactly supported function `g : Vec3 → ℝ` (vanishing outside
`closedBall 0 ρ`) and bounded continuous `d : Vec3 → ℝ` (`0 ≤ d ≤ 1`), `x ↦ ∫ Y, g(Y - x) * d Y`
has Fréchet derivative `h ↦ -∫ Y, (d Y) * (fderiv g (Y - x) h)`. -/
private lemma hasFDerivAt_conv_cutoff_x {g : Vec3 → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hg_c2 : ContDiff ℝ 2 g) (hg_supp : ∀ v : Vec3, ρ < ‖v‖ → g v = 0)
    {d : Vec3 → ℝ} (hd_cont : Continuous d) (hd_bd : ∀ Y, |d Y| ≤ 1) (x : Vec3) :
    HasFDerivAt (fun z : Vec3 => ∫ Y : Vec3, g (Y - z) * d Y)
      (-(∫ Y : Vec3, (d Y) • fderiv ℝ g (Y - x))) x := by
  obtain ⟨M₁, _, hM₁, _, hg_grad_bd, _⟩ :=
    exists_fderiv_bound_and_lip_of_contDiff2_compactSupport hρ hg_c2 hg_supp
  set B₁ : Set Vec3 := Metric.closedBall x (ρ + 1)
  have hB₁_fin : volume B₁ ≠ ⊤ := (measure_closedBall_lt_top (x := x) (r := ρ + 1)).ne
  have hsupp_ball : ∀ z ∈ Metric.ball x 1, ∀ Y : Vec3, Y ∉ B₁ →
      g (Y - z) * d Y = 0 ∧ (-(d Y) • fderiv ℝ g (Y - z) = (0 : Vec3 →L[ℝ] ℝ)) := fun z hz Y hY => by
    have hzx : ‖z - x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hYx : ρ + 1 < ‖Y - x‖ := by simpa [B₁, Metric.mem_closedBall, dist_eq_norm] using hY
    have hYz : ρ < ‖Y - z‖ := by
      have htri : ‖Y - x‖ ≤ ‖Y - z‖ + ‖z - x‖ := by
        have := norm_add_le (Y - z) (z - x); simpa [sub_add_sub_cancel] using this
      linarith
    have hg0 : g (Y - z) = 0 := hg_supp _ hYz
    have hfd0 : fderiv ℝ g (Y - z) = 0 := by
      have hev : g =ᶠ[𝓝 (Y - z)] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hYz] with w hw
        exact hg_supp w hw
      rw [hev.fderiv_eq, fderiv_const_apply (0 : ℝ)]
    exact ⟨by rw [hg0, zero_mul], by rw [hfd0, smul_zero]⟩
  have hF_fd : ∀ z Y, HasFDerivAt (fun u : Vec3 => g (Y - u) * d Y)
      (-(d Y) • fderiv ℝ g (Y - z)) z := fun z Y => by
    have hsub : HasFDerivAt (fun u : Vec3 => Y - u) (-(ContinuousLinearMap.id ℝ Vec3)) z := by
      have h := (hasFDerivAt_const Y z).sub (hasFDerivAt_id (𝕜 := ℝ) z)
      rwa [zero_sub] at h
    have hcomp := ((hg_c2.differentiable (by decide) (Y - z)).hasFDerivAt.comp z hsub).mul_const (d Y)
    have heq : -(d Y) • fderiv ℝ g (Y - z) =
        d Y • (fderiv ℝ g (Y - z)).comp (-(ContinuousLinearMap.id ℝ Vec3)) := by
      ext v; simp
    rw [heq]; exact hcomp
  have hdiff := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (F := fun z Y => g (Y - z) * d Y)
    (F' := fun z Y => -(d Y) • fderiv ℝ g (Y - z))
    (x₀ := x) (s := Metric.ball x 1) (bound := B₁.indicator (fun _ => M₁))
    (Metric.ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun z =>
      (((hg_c2.continuous.comp (continuous_id.sub continuous_const)).mul hd_cont)).aestronglyMeasurable)
    (by
      have h1 : IntegrableOn (fun Y => g (Y - x) * d Y) B₁ volume :=
        ((hg_c2.continuous.comp (continuous_id.sub continuous_const)).mul hd_cont).continuousOn.integrableOn_compact
          (isCompact_closedBall x (ρ + 1))
      have heq : (fun Y => g (Y - x) * d Y) = B₁.indicator (fun Y => g (Y - x) * d Y) := by
        funext Y; by_cases hY : Y ∈ B₁
        · rw [Set.indicator_of_mem hY]
        · rw [Set.indicator_of_notMem hY]
          exact (hsupp_ball x (Metric.mem_ball_self zero_lt_one) Y hY).1
      rw [heq]; exact h1.integrable_indicator measurableSet_closedBall)
    ((hd_cont.neg.smul ((hg_c2.continuous_fderiv (by decide)).comp (continuous_id.sub continuous_const))).aestronglyMeasurable)
    (ae_of_all _ fun Y z hz => by
      by_cases hY : Y ∈ B₁
      · rw [Set.indicator_of_mem hY, norm_smul, Real.norm_eq_abs, abs_neg]
        calc |d Y| * ‖fderiv ℝ g (Y - z)‖ ≤ 1 * M₁ :=
              mul_le_mul (hd_bd Y) (hg_grad_bd _) (norm_nonneg _) zero_le_one
          _ = M₁ := one_mul M₁
      · rw [Set.indicator_of_notMem hY, (hsupp_ball z hz Y hY).2, norm_zero])
    ((integrableOn_const hB₁_fin).integrable_indicator measurableSet_closedBall)
    (ae_of_all _ fun Y z _ => hF_fd z Y)
  have hneg : (∫ Y : Vec3, -(d Y) • fderiv ℝ g (Y - x)) = -(∫ Y : Vec3, (d Y) • fderiv ℝ g (Y - x)) := by
    simp_rw [neg_smul]; exact integral_neg _
  rwa [hneg] at hdiff

/-- Exact partial Fréchet derivative in `x` of `levelKappaMass` and `levelKappaRelDisp` (`sec7_proof.tex:45-48`):
`D_x (x ↦ x + levelKappaRelDisp ... x A) = levelKappaCouplingMat ... x A`. -/
theorem hasFDerivAt_levelKappaRelDisp_x {ρ b a_w : ℝ} (hρ : 0 < ρ) (hb : 0 < b) (haw : 0 < a_w)
    {d_w : Vec3 → RealFieldL2 → ℝ}
    (hdw_range : ∀ Y A, 0 ≤ d_w Y A ∧ d_w Y A ≤ 1)
    (hdw_cont : ∀ A, Continuous (fun Y => d_w Y A))
    (x : Vec3) (A : RealFieldL2) :
    HasFDerivAt (fun z : Vec3 => levelKappaMass (windowProfile ρ) d_w b z A)
      (levelKappaMassDerivX ρ d_w b x A) x ∧
    HasFDerivAt (fun z : Vec3 => z + levelKappaRelDisp (windowProfile ρ) d_w b a_w z A)
      (levelKappaCouplingMat ρ d_w b a_w x A) x := by
  have hd_bd : ∀ Y, |d_w Y A| ≤ 1 := fun Y => by
    rw [abs_of_nonneg (hdw_range Y A).1]; exact (hdw_range Y A).2
  have hW_c2 : ContDiff ℝ 2 (windowCutoffVec ρ) := windowCutoffVec_contDiff hρ (n := 2)
  have hW_supp : ∀ v : Vec3, ρ < ‖v‖ → windowCutoffVec ρ v = 0 := fun v hv =>
    windowProfile_eq_zero hρ hv.le
  have hM_fd : HasFDerivAt (fun z : Vec3 => levelKappaMass (windowProfile ρ) d_w b z A)
      (levelKappaMassDerivX ρ d_w b x A) x := by
    unfold levelKappaMass
    have h1 := hasFDerivAt_conv_cutoff_x hρ hW_c2 hW_supp (hdw_cont A) hd_bd x
    have h2 := h1.const_mul (b ^ 3)⁻¹
    have heq : levelKappaMassDerivX ρ d_w b x A =
        (b ^ 3)⁻¹ • -(∫ Y : Vec3, (d_w Y A) • fderiv ℝ (windowCutoffVec ρ) (Y - x)) := by
      ext v; simp [levelKappaMassDerivX, neg_smul]
    rw [heq]; exact h2
  refine ⟨hM_fd, ?_⟩
  -- Differentiate each coordinate `μ : Fin 3` of `z ↦ z + levelKappaRelDisp ... z A`
  have hcoord : ∀ μ : Fin 3,
      HasFDerivAt (fun z : Vec3 => (z + levelKappaRelDisp (windowProfile ρ) d_w b a_w z A).ofLp μ)
        ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) μ).comp (levelKappaCouplingMat ρ d_w b a_w x A)) x := by
    intro μ
    let projμ : Vec3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) μ
    let gμ : Vec3 → ℝ := fun v => windowCutoffVec ρ v * projμ v
    have hgμ_c2 : ContDiff ℝ 2 gμ := hW_c2.mul projμ.contDiff
    have hgμ_supp : ∀ v : Vec3, ρ < ‖v‖ → gμ v = 0 := fun v hv => by simp [gμ, hW_supp v hv]
    have hgμ_fd : ∀ v : Vec3, fderiv ℝ gμ v = v.ofLp μ • fderiv ℝ (windowCutoffVec ρ) v +
        windowCutoffVec ρ v • projμ := fun v => by
      have h1 := ((hW_c2.differentiable (by decide) v).hasFDerivAt).mul projμ.hasFDerivAt
      change HasFDerivAt gμ (windowCutoffVec ρ v • projμ + projμ v • fderiv ℝ (windowCutoffVec ρ) v) v at h1
      rw [h1.fderiv, add_comm]; rfl
    have hNμ_eq : ∀ z : Vec3, (levelKappaNum ρ d_w b z A).ofLp μ =
        (b ^ 3)⁻¹ * ∫ Y : Vec3, gμ (Y - z) * d_w Y A := fun z => by
      unfold levelKappaNum
      rw [PiLp.smul_apply, smul_eq_mul]
      congr 1
      set Bz := Metric.closedBall z ρ
      have hint : Integrable (fun Y : Vec3 => (windowCutoffVec ρ (Y - z) * d_w Y A) • (Y - z)) volume := by
        have h1 : IntegrableOn (fun Y : Vec3 => (windowCutoffVec ρ (Y - z) * d_w Y A) • (Y - z)) Bz volume :=
          (((hW_c2.continuous.comp (continuous_id.sub continuous_const)).mul (hdw_cont A)).smul
            (continuous_id.sub continuous_const)).continuousOn.integrableOn_compact (isCompact_closedBall z ρ)
        have heq : (fun Y : Vec3 => (windowCutoffVec ρ (Y - z) * d_w Y A) • (Y - z)) =
            Bz.indicator (fun Y => (windowCutoffVec ρ (Y - z) * d_w Y A) • (Y - z)) := by
          funext Y; by_cases hY : Y ∈ Bz
          · rw [Set.indicator_of_mem hY]
          · rw [Set.indicator_of_notMem hY]
            have hgt : ρ < ‖Y - z‖ := by simpa [Bz, Metric.mem_closedBall, dist_eq_norm] using hY
            rw [hW_supp _ hgt, zero_mul, zero_smul]
        rw [heq]; exact h1.integrable_indicator measurableSet_closedBall
      have hcomm := projμ.integral_comp_comm hint
      change projμ (∫ Y : Vec3, (windowCutoffVec ρ (Y - z) * d_w Y A) • (Y - z)) = _
      rw [← hcomm]
      refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
      simp [gμ, projμ]; ring
    have hNμ_fd : HasFDerivAt (fun z : Vec3 => (levelKappaNum ρ d_w b z A).ofLp μ)
        ((-(b ^ 3)⁻¹) • ∫ Y : Vec3, (d_w Y A) • fderiv ℝ gμ (Y - x)) x := by
      have hfn : (fun z : Vec3 => (levelKappaNum ρ d_w b z A).ofLp μ) =
          fun z => (b ^ 3)⁻¹ * ∫ Y : Vec3, gμ (Y - z) * d_w Y A := funext hNμ_eq
      rw [hfn]
      have h1 := (hasFDerivAt_conv_cutoff_x hρ hgμ_c2 hgμ_supp (hdw_cont A) hd_bd x).const_mul (b ^ 3)⁻¹
      have heq : (-(b ^ 3)⁻¹) • ∫ Y : Vec3, (d_w Y A) • fderiv ℝ gμ (Y - x) =
          (b ^ 3)⁻¹ • -(∫ Y : Vec3, (d_w Y A) • fderiv ℝ gμ (Y - x)) := by
        ext v; simp
      rw [heq]; exact h1
    set M := levelKappaMass (windowProfile ρ) d_w b x A
    have hM_nn : 0 ≤ M := levelKappaMass_nonneg ρ (fun Y A => (hdw_range Y A).1) hb x A
    have hr_pos : 0 < liftedDenom a_w M := liftedDenom_pos haw hM_nn
    have hinv_fd : HasFDerivAt (fun z : Vec3 => (liftedDenom a_w (levelKappaMass (windowProfile ρ) d_w b z A))⁻¹)
        ((-(deriv (liftedDenom a_w) M / liftedDenom a_w M ^ 2)) • levelKappaMassDerivX ρ d_w b x A) x := by
      have hr_fd := (hasDerivAt_liftedDenom haw M).comp_hasFDerivAt
        (f := fun z => levelKappaMass (windowProfile ρ) d_w b z A) x hM_fd
      have h1 := (hasDerivAt_inv hr_pos.ne').comp_hasFDerivAt
        (f := fun z => liftedDenom a_w (levelKappaMass (windowProfile ρ) d_w b z A)) x hr_fd
      have heq : (-(deriv (liftedDenom a_w) M / liftedDenom a_w M ^ 2)) • levelKappaMassDerivX ρ d_w b x A =
          (-(liftedDenom a_w M ^ 2)⁻¹) • (liftedSlope (M / a_w) • levelKappaMassDerivX ρ d_w b x A) := by
        rw [deriv_liftedDenom_eq haw M]
        ext v; simp [div_eq_mul_inv]; ring
      rw [heq]; exact h1
    have hrel_eq : (fun z : Vec3 => (z + levelKappaRelDisp (windowProfile ρ) d_w b a_w z A).ofLp μ) =
        fun z => projμ z + (liftedDenom a_w (levelKappaMass (windowProfile ρ) d_w b z A))⁻¹ *
          (levelKappaNum ρ d_w b z A).ofLp μ := by
      funext z; simp [projμ, levelKappaRelDisp, levelKappaNum, windowCutoffVec, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
    rw [hrel_eq]
    have htot := projμ.hasFDerivAt.add (hinv_fd.mul hNμ_fd)
    -- Verify the exact operator identity on every direction `v : Vec3`
    have hderiv_eq : (PiLp.proj 2 (fun _ : Fin 3 => ℝ) μ).comp (levelKappaCouplingMat ρ d_w b a_w x A) =
        projμ + ((liftedDenom a_w M)⁻¹ • ((-(b ^ 3)⁻¹) • ∫ Y : Vec3, (d_w Y A) • fderiv ℝ gμ (Y - x)) +
          (levelKappaNum ρ d_w b x A).ofLp μ •
            ((-(deriv (liftedDenom a_w) M / liftedDenom a_w M ^ 2)) • levelKappaMassDerivX ρ d_w b x A)) := by
      set Bx := Metric.closedBall x ρ
      have hint_fW : Integrable (fun Y : Vec3 => (d_w Y A) • fderiv ℝ (windowCutoffVec ρ) (Y - x)) volume := by
        have h1 : IntegrableOn (fun Y => (d_w Y A) • fderiv ℝ (windowCutoffVec ρ) (Y - x)) Bx volume :=
          ((hdw_cont A).smul ((hW_c2.continuous_fderiv (by decide)).comp
            (continuous_id.sub continuous_const))).continuousOn.integrableOn_compact (isCompact_closedBall x ρ)
        have heq : (fun Y => (d_w Y A) • fderiv ℝ (windowCutoffVec ρ) (Y - x)) =
            Bx.indicator (fun Y => (d_w Y A) • fderiv ℝ (windowCutoffVec ρ) (Y - x)) := by
          funext Y; by_cases hY : Y ∈ Bx
          · rw [Set.indicator_of_mem hY]
          · rw [Set.indicator_of_notMem hY]
            have hgt : ρ < ‖Y - x‖ := by simpa [Bx, Metric.mem_closedBall, dist_eq_norm] using hY
            have hev : windowCutoffVec ρ =ᶠ[𝓝 (Y - x)] fun _ => (0 : ℝ) := by
              filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with w hw
              exact hW_supp w hw
            rw [hev.fderiv_eq, fderiv_const_apply (0 : ℝ), smul_zero]
        rw [heq]; exact h1.integrable_indicator measurableSet_closedBall
      have hint_g1 : Integrable (fun Y : Vec3 => (d_w Y A * (Y - x).ofLp μ) • fderiv ℝ (windowCutoffVec ρ) (Y - x)) volume := by
        have h1 : IntegrableOn (fun Y => (d_w Y A * (Y - x).ofLp μ) • fderiv ℝ (windowCutoffVec ρ) (Y - x)) Bx volume :=
          (((hdw_cont A).mul (projμ.continuous.comp (continuous_id.sub continuous_const))).smul
            ((hW_c2.continuous_fderiv (by decide)).comp (continuous_id.sub continuous_const))).continuousOn.integrableOn_compact
            (isCompact_closedBall x ρ)
        have heq : (fun Y => (d_w Y A * (Y - x).ofLp μ) • fderiv ℝ (windowCutoffVec ρ) (Y - x)) =
            Bx.indicator (fun Y => (d_w Y A * (Y - x).ofLp μ) • fderiv ℝ (windowCutoffVec ρ) (Y - x)) := by
          funext Y; by_cases hY : Y ∈ Bx
          · rw [Set.indicator_of_mem hY]
          · rw [Set.indicator_of_notMem hY]
            have hgt : ρ < ‖Y - x‖ := by simpa [Bx, Metric.mem_closedBall, dist_eq_norm] using hY
            have hev : windowCutoffVec ρ =ᶠ[𝓝 (Y - x)] fun _ => (0 : ℝ) := by
              filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with w hw
              exact hW_supp w hw
            rw [hev.fderiv_eq, fderiv_const_apply (0 : ℝ), smul_zero]
        rw [heq]; exact h1.integrable_indicator measurableSet_closedBall
      have hint_g2 : Integrable (fun Y : Vec3 => (d_w Y A * windowCutoffVec ρ (Y - x)) • projμ) volume := by
        have h1 : IntegrableOn (fun Y => (d_w Y A * windowCutoffVec ρ (Y - x)) • projμ) Bx volume :=
          (((hdw_cont A).mul (hW_c2.continuous.comp (continuous_id.sub continuous_const))).smul
            continuous_const).continuousOn.integrableOn_compact (isCompact_closedBall x ρ)
        have heq : (fun Y => (d_w Y A * windowCutoffVec ρ (Y - x)) • projμ) =
            Bx.indicator (fun Y => (d_w Y A * windowCutoffVec ρ (Y - x)) • projμ) := by
          funext Y; by_cases hY : Y ∈ Bx
          · rw [Set.indicator_of_mem hY]
          · rw [Set.indicator_of_notMem hY]
            have hgt : ρ < ‖Y - x‖ := by simpa [Bx, Metric.mem_closedBall, dist_eq_norm] using hY
            rw [hW_supp _ hgt, mul_zero, zero_smul]
        rw [heq]; exact h1.integrable_indicator measurableSet_closedBall
      have hint_sr : Integrable (fun Y : Vec3 =>
          (d_w Y A • fderiv ℝ (windowCutoffVec ρ) (Y - x)).smulRight
            ((Y - x) - deriv (liftedDenom a_w) M • levelKappaRelDisp (windowProfile ρ) d_w b a_w x A)) volume := by
        have hcont_sr : Continuous (fun Y : Vec3 =>
            (d_w Y A • fderiv ℝ (windowCutoffVec ρ) (Y - x)).smulRight
              ((Y - x) - deriv (liftedDenom a_w) M • levelKappaRelDisp (windowProfile ρ) d_w b a_w x A)) :=
          continuous_smulRight
            ((hdw_cont A).smul ((hW_c2.continuous_fderiv (by decide)).comp (continuous_id.sub continuous_const)))
            ((continuous_id.sub continuous_const).sub continuous_const)
        have h1 : IntegrableOn (fun Y : Vec3 =>
            (d_w Y A • fderiv ℝ (windowCutoffVec ρ) (Y - x)).smulRight
              ((Y - x) - deriv (liftedDenom a_w) M • levelKappaRelDisp (windowProfile ρ) d_w b a_w x A)) Bx volume :=
          hcont_sr.continuousOn.integrableOn_compact (isCompact_closedBall x ρ)
        have heq : (fun Y : Vec3 =>
            (d_w Y A • fderiv ℝ (windowCutoffVec ρ) (Y - x)).smulRight
              ((Y - x) - deriv (liftedDenom a_w) M • levelKappaRelDisp (windowProfile ρ) d_w b a_w x A)) =
            Bx.indicator (fun Y : Vec3 =>
              (d_w Y A • fderiv ℝ (windowCutoffVec ρ) (Y - x)).smulRight
                ((Y - x) - deriv (liftedDenom a_w) M • levelKappaRelDisp (windowProfile ρ) d_w b a_w x A)) := by
          funext Y; by_cases hY : Y ∈ Bx
          · rw [Set.indicator_of_mem hY]
          · rw [Set.indicator_of_notMem hY]
            have hgt : ρ < ‖Y - x‖ := by simpa [Bx, Metric.mem_closedBall, dist_eq_norm] using hY
            have hev : windowCutoffVec ρ =ᶠ[𝓝 (Y - x)] fun _ => (0 : ℝ) := by
              filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with w hw
              exact hW_supp w hw
            rw [hev.fderiv_eq, fderiv_const_apply (0 : ℝ), smul_zero]; ext v; simp
        rw [heq]; exact h1.integrable_indicator measurableSet_closedBall
      ext v
      have hsplit_gμ : (∫ Y : Vec3, (d_w Y A) • fderiv ℝ gμ (Y - x)) =
          (∫ Y : Vec3, (d_w Y A * (Y - x).ofLp μ) • fderiv ℝ (windowCutoffVec ρ) (Y - x)) +
          (∫ Y : Vec3, (d_w Y A * windowCutoffVec ρ (Y - x)) • projμ) := by
        have hpt : (fun Y : Vec3 => (d_w Y A) • fderiv ℝ gμ (Y - x)) =
            fun Y => (d_w Y A * (Y - x).ofLp μ) • fderiv ℝ (windowCutoffVec ρ) (Y - x) +
              (d_w Y A * windowCutoffVec ρ (Y - x)) • projμ := by
          funext Y; rw [hgμ_fd (Y - x), smul_add, smul_smul, smul_smul]
        rw [hpt, integral_add hint_g1 hint_g2]
      have heval_sr : projμ ((∫ Y : Vec3,
          (d_w Y A • fderiv ℝ (windowCutoffVec ρ) (Y - x)).smulRight
            ((Y - x) - deriv (liftedDenom a_w) M • levelKappaRelDisp (windowProfile ρ) d_w b a_w x A)) v) =
          ((∫ Y : Vec3, (d_w Y A * (Y - x).ofLp μ) • fderiv ℝ (windowCutoffVec ρ) (Y - x)) v) -
          deriv (liftedDenom a_w) M * (levelKappaRelDisp (windowProfile ρ) d_w b a_w x A).ofLp μ *
            ((∫ Y : Vec3, (d_w Y A) • fderiv ℝ (windowCutoffVec ρ) (Y - x)) v) := by
        let evCLM : (Vec3 →L[ℝ] Vec3) →L[ℝ] ℝ := projμ.comp (ContinuousLinearMap.apply ℝ Vec3 v)
        have h1 := (evCLM.integral_comp_comm hint_sr).symm
        change projμ ((∫ Y : Vec3,
          (d_w Y A • fderiv ℝ (windowCutoffVec ρ) (Y - x)).smulRight
            ((Y - x) - deriv (liftedDenom a_w) M • levelKappaRelDisp (windowProfile ρ) d_w b a_w x A)) v) =
          ∫ Y : Vec3, evCLM ((d_w Y A • fderiv ℝ (windowCutoffVec ρ) (Y - x)).smulRight
            ((Y - x) - deriv (liftedDenom a_w) M • levelKappaRelDisp (windowProfile ρ) d_w b a_w x A)) at h1
        rw [h1]
        let evR : (Vec3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
        have h2 : (∫ Y : Vec3, (d_w Y A * (Y - x).ofLp μ) • fderiv ℝ (windowCutoffVec ρ) (Y - x)) v =
            ∫ Y : Vec3, evR ((d_w Y A * (Y - x).ofLp μ) • fderiv ℝ (windowCutoffVec ρ) (Y - x)) :=
          (evR.integral_comp_comm hint_g1).symm
        have h3 : (∫ Y : Vec3, (d_w Y A) • fderiv ℝ (windowCutoffVec ρ) (Y - x)) v =
            ∫ Y : Vec3, evR ((d_w Y A) • fderiv ℝ (windowCutoffVec ρ) (Y - x)) :=
          (evR.integral_comp_comm hint_fW).symm
        rw [h2, h3, ← integral_const_mul, ← integral_sub (evR.integrable_comp hint_g1)
          ((evR.integrable_comp hint_fW).const_mul _)]
        refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
        simp only [evCLM, evR, projμ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
          ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, PiLp.proj_apply,
          PiLp.sub_apply, PiLp.smul_apply]
        ring
      have heval_g2 : (∫ Y : Vec3, (d_w Y A * windowCutoffVec ρ (Y - x)) • projμ) v =
          (b ^ 3 * M) * v.ofLp μ := by
        have h1 : (∫ Y : Vec3, (d_w Y A * windowCutoffVec ρ (Y - x)) • projμ) =
            (∫ Y : Vec3, d_w Y A * windowCutoffVec ρ (Y - x)) • projμ := integral_smul_const _ projμ
        rw [h1, smul_apply, smul_eq_mul]
        have hM_eq : ∫ Y : Vec3, d_w Y A * windowCutoffVec ρ (Y - x) = b ^ 3 * M := by
          dsimp only [M, levelKappaMass, windowCutoffVec]
          have hcomm : (fun Y : Vec3 => d_w Y A * windowProfile ρ ‖Y - x‖) =
              fun Y => windowProfile ρ ‖Y - x‖ * d_w Y A := by funext Y; ring
          rw [hcomm]; field_simp [hb.ne']
        rw [hM_eq]; rfl
      have hYrel_eq : (levelKappaRelDisp (windowProfile ρ) d_w b a_w x A).ofLp μ =
          (liftedDenom a_w M)⁻¹ * (levelKappaNum ρ d_w b x A).ofLp μ := by
        simp [levelKappaRelDisp, levelKappaNum, windowCutoffVec, M, PiLp.smul_apply, smul_eq_mul]
      change projμ (((1 - M / liftedDenom a_w M) • ContinuousLinearMap.id ℝ Vec3 -
          ((liftedDenom a_w M)⁻¹ * (b ^ 3)⁻¹) •
            ∫ Y : Vec3, (d_w Y A • fderiv ℝ (windowCutoffVec ρ) (Y - x)).smulRight
              ((Y - x) - deriv (liftedDenom a_w) M • levelKappaRelDisp (windowProfile ρ) d_w b a_w x A)) v) = _
      simp only [levelKappaMassDerivX, map_sub, map_smul,
        add_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      rw [heval_sr, hsplit_gμ, add_apply, heval_g2]
      dsimp only [projμ]; rw [PiLp.proj_apply, hYrel_eq]
      field_simp [hb.ne', hr_pos.ne']
      ring
    rw [hderiv_eq]; exact htot
  -- Assemble the 3 coordinates into a `Vec3`-valued Fréchet derivative
  have hpi : HasFDerivAt
      (fun z : Vec3 => fun μ : Fin 3 => (z + levelKappaRelDisp (windowProfile ρ) d_w b a_w z A).ofLp μ)
      (ContinuousLinearMap.pi fun μ => (PiLp.proj 2 (fun _ : Fin 3 => ℝ) μ).comp (levelKappaCouplingMat ρ d_w b a_w x A)) x :=
    hasFDerivAt_pi.2 hcoord
  have htoLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp x hpi
  have hmat_eq : levelKappaCouplingMat ρ d_w b a_w x A =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun μ => (PiLp.proj 2 (fun _ : Fin 3 => ℝ) μ).comp (levelKappaCouplingMat ρ d_w b a_w x A)) := by
    ext v μ; rfl
  rw [hmat_eq]; exact htoLp

/-- Helper: Fréchet differentiation under a compactly-supported weighted integral in `A : E_R`
(polymorphic in `E_R` to avoid `whnf` unfolding of concrete `Lp` spaces). -/
private lemma hasFDerivAt_weighted_dw_A {E_R : Type}
    [NormedAddCommGroup E_R] [InnerProductSpace ℝ E_R] [CompleteSpace E_R]
    {ρ M_vd M_w : ℝ} (_hMvd : 0 ≤ M_vd) (hMw : 0 ≤ M_w)
    {d_w : Vec3 → E_R → ℝ} {v_dw : Vec3 → E_R → E_R}
    (hdw_cont : ∀ A, Continuous (fun Y => d_w Y A))
    (hdw_fd : ∀ Y A, HasFDerivAt (fun B => d_w Y B) (innerSL ℝ (v_dw Y A)) A)
    (hv_cont_Y : ∀ A, Continuous (fun Y => v_dw Y A))
    (hv_bd : ∀ Y A, ‖v_dw Y A‖ ≤ M_vd)
    (x : Vec3) (A : E_R)
    {w : Vec3 → ℝ} (hw_c : Continuous w)
    (hw_s : ∀ Y, Y ∉ Metric.closedBall x ρ → w Y = 0)
    (hw_b : ∀ Y ∈ Metric.closedBall x ρ, |w Y| ≤ M_w) :
    HasFDerivAt (fun B : E_R => ∫ Y : Vec3, w Y * d_w Y B)
      (innerSL ℝ (∫ Y : Vec3, (w Y) • v_dw Y A)) A := by
  set Bx : Set Vec3 := Metric.closedBall x ρ
  have hBx_fin : volume Bx ≠ ⊤ := (measure_closedBall_lt_top (x := x) (r := ρ)).ne
  have h1 := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (F := fun B Y => w Y * d_w Y B)
    (F' := fun B Y => (w Y) • innerSL ℝ (v_dw Y B))
    (x₀ := A) (s := Metric.ball A 1) (bound := Bx.indicator (fun _ => M_w * M_vd))
    (Metric.ball_mem_nhds A zero_lt_one)
    (Eventually.of_forall fun B => (hw_c.mul (hdw_cont B)).aestronglyMeasurable)
    (by
      have hio : IntegrableOn (fun Y => w Y * d_w Y A) Bx volume :=
        (hw_c.mul (hdw_cont A)).continuousOn.integrableOn_compact (isCompact_closedBall x ρ)
      have heq : (fun Y => w Y * d_w Y A) = Bx.indicator (fun Y => w Y * d_w Y A) := by
        funext Y; by_cases hY : Y ∈ Bx
        · rw [Set.indicator_of_mem hY]
        · rw [Set.indicator_of_notMem hY, hw_s Y hY, zero_mul]
      rw [heq]; exact hio.integrable_indicator measurableSet_closedBall)
    ((hw_c.smul ((InnerProductSpace.toDual ℝ E_R).continuous.comp (hv_cont_Y A))).aestronglyMeasurable)
    (ae_of_all _ fun Y B _ => by
      by_cases hY : Y ∈ Bx
      · rw [Set.indicator_of_mem hY, norm_smul, Real.norm_eq_abs,
          show ‖innerSL ℝ (v_dw Y B)‖ = ‖v_dw Y B‖ from (InnerProductSpace.toDual ℝ E_R).norm_map _]
        exact mul_le_mul (hw_b Y hY) (hv_bd Y B) (norm_nonneg _) hMw
      · rw [Set.indicator_of_notMem hY, hw_s Y hY, zero_smul, norm_zero])
    ((integrableOn_const hBx_fin).integrable_indicator measurableSet_closedBall)
    (ae_of_all _ fun Y B _ => (hdw_fd Y B).const_mul (w Y))
  have hint_v : Integrable (fun Y : Vec3 => (w Y) • v_dw Y A) volume := by
    have hio : IntegrableOn (fun Y => (w Y) • v_dw Y A) Bx volume :=
      (hw_c.smul (hv_cont_Y A)).continuousOn.integrableOn_compact (isCompact_closedBall x ρ)
    have heq : (fun Y => (w Y) • v_dw Y A) = Bx.indicator (fun Y => (w Y) • v_dw Y A) := by
      funext Y; by_cases hY : Y ∈ Bx
      · rw [Set.indicator_of_mem hY]
      · rw [Set.indicator_of_notMem hY, hw_s Y hY, zero_smul]
    rw [heq]; exact hio.integrable_indicator measurableSet_closedBall
  have hcomm := (innerSL ℝ : E_R →L[ℝ] (E_R →L[ℝ] ℝ)).integral_comp_comm hint_v
  have heq_f : (∫ Y : Vec3, (w Y) • innerSL ℝ (v_dw Y A)) =
      innerSL ℝ (∫ Y : Vec3, (w Y) • v_dw Y A) := by
    rw [← hcomm]
    exact integral_congr_ae (Eventually.of_forall fun Y =>
      (map_smul (innerSL ℝ : E_R →L[ℝ] (E_R →L[ℝ] ℝ)) (w Y) (v_dw Y A)).symm)
  rwa [heq_f] at h1

/-- Polymorphic helper: scalar-multiple derivative with Riesz vector `c • v` in an abstract
real Hilbert space `E_R`. -/
private lemma hasFDerivAt_const_mul_riesz {E_R : Type}
    [NormedAddCommGroup E_R] [InnerProductSpace ℝ E_R] [CompleteSpace E_R]
    {f : E_R → ℝ} {v A : E_R} (c : ℝ)
    (hf : HasFDerivAt f (innerSL ℝ v) A) :
    HasFDerivAt (fun B => c * f B) (innerSL ℝ (c • v)) A := by
  have h1 := hf.const_mul c
  have heq : innerSL ℝ (c • v) = c • innerSL ℝ v := by ext u; simp
  rw [heq]; exact h1

/-- Polymorphic helper: Fréchet derivative of `B ↦ (liftedDenom a_w (M_fn B))⁻¹ * N_fn B`
in an abstract real Hilbert space `E_R`. -/
private lemma hasFDerivAt_lifted_ratio_riesz {E_R : Type}
    [NormedAddCommGroup E_R] [InnerProductSpace ℝ E_R] [CompleteSpace E_R]
    {a_w : ℝ} (haw : 0 < a_w)
    {M_fn N_fn : E_R → ℝ} {v_M v_N A : E_R}
    (hM_nn : 0 ≤ M_fn A)
    (hM_fd : HasFDerivAt M_fn (innerSL ℝ v_M) A)
    (hN_fd : HasFDerivAt N_fn (innerSL ℝ v_N) A) :
    HasFDerivAt (fun B => (liftedDenom a_w (M_fn B))⁻¹ * N_fn B)
      (innerSL ℝ ((liftedDenom a_w (M_fn A))⁻¹ •
        (v_N - (deriv (liftedDenom a_w) (M_fn A) * ((liftedDenom a_w (M_fn A))⁻¹ * N_fn A)) • v_M))) A := by
  have hr_pos : 0 < liftedDenom a_w (M_fn A) := liftedDenom_pos haw hM_nn
  have hinv_d : HasDerivAt (fun t : ℝ => (liftedDenom a_w t)⁻¹)
      (-(deriv (liftedDenom a_w) (M_fn A)) / (liftedDenom a_w (M_fn A)) ^ 2) (M_fn A) := by
    have h1 := (hasDerivAt_liftedDenom haw (M_fn A)).inv hr_pos.ne'
    rwa [deriv_liftedDenom_eq haw (M_fn A)]
  have hcomp : HasFDerivAt (fun B => (liftedDenom a_w (M_fn B))⁻¹)
      ((-(deriv (liftedDenom a_w) (M_fn A)) / (liftedDenom a_w (M_fn A)) ^ 2) • innerSL ℝ v_M) A :=
    hinv_d.comp_hasFDerivAt A hM_fd
  have hprod := hcomp.mul hN_fd
  convert hprod using 1
  ext u
  simp only [innerSL_apply_apply, inner_smul_left, inner_sub_left, conj_trivial,
    add_apply, smul_apply, smul_eq_mul]
  field_simp [hr_pos.ne']; ring

/-- Polymorphic version of `hasFDerivAt_levelKappaRelDisp_A` over an abstract real Hilbert
space `E_R`, avoiding `whnf` unfolding of concrete `Lp` types during elaboration. -/
private lemma hasFDerivAt_levelKappaRelDisp_A_poly {E_R : Type}
    [NormedAddCommGroup E_R] [InnerProductSpace ℝ E_R] [CompleteSpace E_R]
    {ρ b a_w M_vd : ℝ} (hρ : 0 < ρ) (hb : 0 < b) (haw : 0 < a_w) (hMvd : 0 ≤ M_vd)
    {d_w : Vec3 → E_R → ℝ} {v_dw : Vec3 → E_R → E_R}
    (hdw_range : ∀ Y A, 0 ≤ d_w Y A ∧ d_w Y A ≤ 1)
    (hdw_cont : ∀ A, Continuous (fun Y => d_w Y A))
    (hdw_fd : ∀ Y A, HasFDerivAt (fun B => d_w Y B) (innerSL ℝ (v_dw Y A)) A)
    (hv_cont_Y : ∀ A, Continuous (fun Y => v_dw Y A))
    (hv_bd : ∀ Y A, ‖v_dw Y A‖ ≤ M_vd)
    (x : Vec3) (A : E_R) (μ : Fin 3) :
    let M_fn : E_R → ℝ := fun B => (b ^ 3)⁻¹ * ∫ Y : Vec3, windowProfile ρ ‖Y - x‖ * d_w Y B
    let N_vec : E_R → Vec3 := fun B => (b ^ 3)⁻¹ • ∫ Y : Vec3, (windowProfile ρ ‖Y - x‖ * d_w Y B) • (Y - x)
    let Yrel_fn : E_R → Vec3 := fun B => (liftedDenom a_w (M_fn B))⁻¹ • N_vec B
    let grad : E_R := ((liftedDenom a_w (M_fn A))⁻¹ * (b ^ 3)⁻¹) •
      ∫ Y : Vec3, (windowCutoffVec ρ (Y - x) *
        ((Y - x).ofLp μ - deriv (liftedDenom a_w) (M_fn A) * (Yrel_fn A).ofLp μ)) • v_dw Y A
    HasFDerivAt (fun B : E_R => (Yrel_fn B).ofLp μ) (innerSL ℝ grad) A := by
  intro M_fn N_vec Yrel_fn grad
  set Bx : Set Vec3 := Metric.closedBall x ρ
  have hW_c0 : Continuous (windowCutoffVec ρ) := (windowCutoffVec_contDiff hρ (n := 0)).continuous
  have hW_supp : ∀ v : Vec3, ρ < ‖v‖ → windowCutoffVec ρ v = 0 := fun v hv => windowProfile_eq_zero hρ hv.le
  have hM_fd : HasFDerivAt M_fn
      (innerSL ℝ ((b ^ 3)⁻¹ • ∫ Y : Vec3, (windowCutoffVec ρ (Y - x)) • v_dw Y A)) A :=
    hasFDerivAt_const_mul_riesz (E_R := E_R) (b ^ 3)⁻¹
      (hasFDerivAt_weighted_dw_A (E_R := E_R) (ρ := ρ) (w := fun Y => windowCutoffVec ρ (Y - x))
        hMvd zero_le_one hdw_cont hdw_fd hv_cont_Y hv_bd x A
        (hW_c0.comp (continuous_id.sub continuous_const))
        (fun Y hY => hW_supp _ (by simpa [Bx, Metric.mem_closedBall, dist_eq_norm] using hY))
        (fun Y _ => by
          dsimp only [windowCutoffVec]
          rw [abs_of_nonneg (windowProfile_mem_Icc ρ _).1]; exact (windowProfile_mem_Icc ρ _).2))
  let projμ : Vec3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) μ
  have hN_eq : ∀ B : E_R, (N_vec B).ofLp μ =
      (b ^ 3)⁻¹ * ∫ Y : Vec3, (windowCutoffVec ρ (Y - x) * (Y - x).ofLp μ) * d_w Y B := fun B => by
    dsimp only [N_vec]; rw [PiLp.smul_apply, smul_eq_mul]; congr 1
    have hint : Integrable (fun Y : Vec3 => (windowCutoffVec ρ (Y - x) * d_w Y B) • (Y - x)) volume := by
      have h1 : IntegrableOn (fun Y => (windowCutoffVec ρ (Y - x) * d_w Y B) • (Y - x)) Bx volume :=
        (((hW_c0.comp (continuous_id.sub continuous_const)).mul (hdw_cont B)).smul
          (continuous_id.sub continuous_const)).continuousOn.integrableOn_compact (isCompact_closedBall x ρ)
      have heq : (fun Y => (windowCutoffVec ρ (Y - x) * d_w Y B) • (Y - x)) =
          Bx.indicator (fun Y => (windowCutoffVec ρ (Y - x) * d_w Y B) • (Y - x)) := by
        funext Y; by_cases hY : Y ∈ Bx
        · rw [Set.indicator_of_mem hY]
        · rw [Set.indicator_of_notMem hY, hW_supp _ (by simpa [Bx, Metric.mem_closedBall, dist_eq_norm] using hY),
            zero_mul, zero_smul]
      rw [heq]; exact h1.integrable_indicator measurableSet_closedBall
    have hcomm := projμ.integral_comp_comm hint
    change projμ (∫ Y : Vec3, (windowCutoffVec ρ (Y - x) * d_w Y B) • (Y - x)) = _
    rw [← hcomm]
    refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
    simp [projμ]; ring
  have hN_fd : HasFDerivAt (fun B => (N_vec B).ofLp μ)
      (innerSL ℝ ((b ^ 3)⁻¹ • ∫ Y : Vec3, (windowCutoffVec ρ (Y - x) * (Y - x).ofLp μ) • v_dw Y A)) A := by
    rw [funext hN_eq]
    exact hasFDerivAt_const_mul_riesz (E_R := E_R) (b ^ 3)⁻¹
      (hasFDerivAt_weighted_dw_A (E_R := E_R) (ρ := ρ)
        (w := fun Y => windowCutoffVec ρ (Y - x) * (Y - x).ofLp μ)
        hMvd hρ.le hdw_cont hdw_fd hv_cont_Y hv_bd x A
        ((hW_c0.comp (continuous_id.sub continuous_const)).mul (projμ.continuous.comp (continuous_id.sub continuous_const)))
        (fun Y hY => by rw [hW_supp _ (by simpa [Bx, Metric.mem_closedBall, dist_eq_norm] using hY), zero_mul])
        (fun Y hY => by
          dsimp only [windowCutoffVec]
          rw [abs_mul, abs_of_nonneg (windowProfile_mem_Icc ρ _).1]
          have hle : |(Y - x).ofLp μ| ≤ ρ :=
            le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Y - x) μ)
              (by simpa [Bx, Metric.mem_closedBall, dist_eq_norm] using hY)
          calc windowProfile ρ ‖Y - x‖ * |(Y - x).ofLp μ| ≤ 1 * ρ :=
                mul_le_mul (windowProfile_mem_Icc ρ _).2 hle (abs_nonneg _) zero_le_one
            _ = ρ := one_mul ρ))
  have hM_nn : 0 ≤ M_fn A :=
    mul_nonneg (inv_nonneg.2 (pow_nonneg hb.le 3))
      (integral_nonneg fun Y => mul_nonneg (windowProfile_mem_Icc ρ _).1 (hdw_range Y A).1)
  have hrel_fn : (fun B : E_R => (Yrel_fn B).ofLp μ) =
      fun B => (liftedDenom a_w (M_fn B))⁻¹ * (N_vec B).ofLp μ := by
    funext B; simp [Yrel_fn, PiLp.smul_apply, smul_eq_mul]
  rw [hrel_fn]
  have hratio := hasFDerivAt_lifted_ratio_riesz (E_R := E_R) haw hM_nn hM_fd hN_fd
  have hint1 : Integrable (fun Y : Vec3 => (windowCutoffVec ρ (Y - x) * (Y - x).ofLp μ) • v_dw Y A) volume := by
    have hio : IntegrableOn (fun Y => (windowCutoffVec ρ (Y - x) * (Y - x).ofLp μ) • v_dw Y A) Bx volume :=
      (((hW_c0.comp (continuous_id.sub continuous_const)).mul
        (projμ.continuous.comp (continuous_id.sub continuous_const))).smul (hv_cont_Y A)).continuousOn.integrableOn_compact
        (isCompact_closedBall x ρ)
    have heq : (fun Y => (windowCutoffVec ρ (Y - x) * (Y - x).ofLp μ) • v_dw Y A) =
        Bx.indicator (fun Y => (windowCutoffVec ρ (Y - x) * (Y - x).ofLp μ) • v_dw Y A) := by
      funext Y; by_cases hY : Y ∈ Bx
      · rw [Set.indicator_of_mem hY]
      · rw [Set.indicator_of_notMem hY, hW_supp _ (by simpa [Bx, Metric.mem_closedBall, dist_eq_norm] using hY),
          zero_mul, zero_smul]
    rw [heq]; exact hio.integrable_indicator measurableSet_closedBall
  have hint2 : Integrable (fun Y : Vec3 => (windowCutoffVec ρ (Y - x)) • v_dw Y A) volume := by
    have hio : IntegrableOn (fun Y => (windowCutoffVec ρ (Y - x)) • v_dw Y A) Bx volume :=
      ((hW_c0.comp (continuous_id.sub continuous_const)).smul (hv_cont_Y A)).continuousOn.integrableOn_compact
        (isCompact_closedBall x ρ)
    have heq : (fun Y => (windowCutoffVec ρ (Y - x)) • v_dw Y A) =
        Bx.indicator (fun Y => (windowCutoffVec ρ (Y - x)) • v_dw Y A) := by
      funext Y; by_cases hY : Y ∈ Bx
      · rw [Set.indicator_of_mem hY]
      · rw [Set.indicator_of_notMem hY, hW_supp _ (by simpa [Bx, Metric.mem_closedBall, dist_eq_norm] using hY),
          zero_smul]
    rw [heq]; exact hio.integrable_indicator measurableSet_closedBall
  have hYrel_eq : (Yrel_fn A).ofLp μ = (liftedDenom a_w (M_fn A))⁻¹ * (N_vec A).ofLp μ := by
    simp [Yrel_fn, PiLp.smul_apply, smul_eq_mul]
  have hvec_eq : (liftedDenom a_w (M_fn A))⁻¹ •
        (((b ^ 3)⁻¹ • ∫ Y : Vec3, (windowCutoffVec ρ (Y - x) * (Y - x).ofLp μ) • v_dw Y A) -
          (deriv (liftedDenom a_w) (M_fn A) * ((liftedDenom a_w (M_fn A))⁻¹ * (N_vec A).ofLp μ)) •
            ((b ^ 3)⁻¹ • ∫ Y : Vec3, (windowCutoffVec ρ (Y - x)) • v_dw Y A)) =
      grad := by
    dsimp only [grad]
    rw [← hYrel_eq]
    set c_d : ℝ := deriv (liftedDenom a_w) (M_fn A) * (Yrel_fn A).ofLp μ
    have hint2' : Integrable (fun Y : Vec3 => c_d • (windowCutoffVec ρ (Y - x) • v_dw Y A)) volume :=
      hint2.smul c_d
    have hcomb : (∫ Y : Vec3, (windowCutoffVec ρ (Y - x) * ((Y - x).ofLp μ - c_d)) • v_dw Y A) =
        (∫ Y : Vec3, (windowCutoffVec ρ (Y - x) * (Y - x).ofLp μ) • v_dw Y A) -
        c_d • ∫ Y : Vec3, (windowCutoffVec ρ (Y - x)) • v_dw Y A := by
      have hpt : (fun Y : Vec3 => (windowCutoffVec ρ (Y - x) * ((Y - x).ofLp μ - c_d)) • v_dw Y A) =
          fun Y => (windowCutoffVec ρ (Y - x) * (Y - x).ofLp μ) • v_dw Y A -
            c_d • ((windowCutoffVec ρ (Y - x)) • v_dw Y A) := by
        funext Y; rw [mul_sub, sub_smul, smul_smul]; congr 2; ring
      rw [hpt, integral_sub hint1 hint2', integral_smul]
    rw [hcomb, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 2; ring
  rwa [hvec_eq] at hratio

/-- Exact partial Fréchet derivative in `A : RealFieldL2` of `levelKappaMass` and `(levelKappaRelDisp)_μ`
at fixed `x : Vec3` (`sec7_proof.tex:41`). -/
theorem hasFDerivAt_levelKappaRelDisp_A {ρ b a_w M_vd : ℝ} (hρ : 0 < ρ) (hb : 0 < b) (haw : 0 < a_w)
    (hMvd : 0 ≤ M_vd)
    {d_w : Vec3 → RealFieldL2 → ℝ} {v_dw : Vec3 → RealFieldL2 → RealFieldL2}
    (hdw_range : ∀ Y A, 0 ≤ d_w Y A ∧ d_w Y A ≤ 1)
    (hdw_cont : ∀ A, Continuous (fun Y => d_w Y A))
    (hdw_fd : ∀ Y A, HasFDerivAt (fun B => d_w Y B) (innerSL ℝ (v_dw Y A)) A)
    (hv_cont_Y : ∀ A, Continuous (fun Y => v_dw Y A))
    (hv_bd : ∀ Y A, ‖v_dw Y A‖ ≤ M_vd)
    (x : Vec3) (A : RealFieldL2) (μ : Fin 3) :
    HasFDerivAt (fun B : RealFieldL2 => (levelKappaRelDisp (windowProfile ρ) d_w b a_w x B).ofLp μ)
      (innerSL ℝ (levelKappaPartAGrad ρ d_w v_dw b a_w x A μ)) A :=
  hasFDerivAt_levelKappaRelDisp_A_poly (E_R := RealFieldL2) hρ hb haw hMvd
    hdw_range hdw_cont hdw_fd hv_cont_Y hv_bd x A μ

/-- **Paper II, Lemma 10.1 (`lem:Mw`) — Concrete `levelKappaEstimator` fluctuation bound**:
on any configuration `A` with `M ≥ max(M_*, 2 a_w)` outside the shell event `Γ'_ρ`
(`∀ Y, ρ/2 ≤ ‖Y - X_c A‖ ≤ ρ → g_w ≤ P.localFieldLevel τ_w b Y A`):
1. The coupling matrix `levelKappaCouplingMat` vanishes identically (`M_mat = 0`).
2. The projected squared gradient of the part `(a)` Riesz gradient satisfies the exact Lemma 10.1 bound:
   `∑_μ ‖P_T (levelKappaPartAGrad ... μ)‖² ≤ (2 C_chi c_τ / e) * ((4(b + s))³ / b³) * (2 ρ)² / (b³ g_w M_*)`. -/
theorem concrete_lem_Mw {s : ℝ} (P : BlockProj s) {τ_w b g_w c_τ ρ a_w M_star : ℝ}
    (hτ : 0 < τ_w) (hb : 0 < b) (hgw : 0 < g_w) (hρ : 0 < ρ) (haw : 0 < a_w) (hMstar : 0 < M_star)
    (hτ_eq : τ_w = c_τ * g_w)
    (P_T : RealFieldL2 →L[ℝ] RealFieldL2) (hPT : ‖P_T‖ ≤ 1)
    (X_c : RealFieldL2 → Vec3) (A : RealFieldL2)
    (hM_ge_Mstar : M_star ≤ levelKappaMass (windowProfile ρ) (depInd P τ_w b g_w) b (X_c A) A)
    (hM_ge_2aw : 2 * a_w ≤ levelKappaMass (windowProfile ρ) (depInd P τ_w b g_w) b (X_c A) A)
    (hoff_shell : ∀ Y : Vec3, ρ / 2 ≤ ‖Y - X_c A‖ → ‖Y - X_c A‖ ≤ ρ →
      g_w ≤ P.localFieldLevel τ_w b Y A) :
    levelKappaCouplingMat ρ (depInd P τ_w b g_w) b a_w (X_c A) A = 0 ∧
    ∑ μ : Fin 3, ‖P_T (levelKappaPartAGrad ρ (depInd P τ_w b g_w) (depIndGrad P τ_w b g_w)
        b a_w (X_c A) A μ)‖ ^ 2 ≤
      (2 * chiDerivConst * c_τ / Real.exp 1) * ((4 * (b + s)) ^ 3 / b ^ 3) *
        (2 * ρ) ^ 2 / (b ^ 3 * g_w * M_star) := by
  set M := levelKappaMass (windowProfile ρ) (depInd P τ_w b g_w) b (X_c A) A
  set X_w := levelKappaEstimator (windowProfile ρ) (depInd P τ_w b g_w) b a_w X_c A
  set Yrel := levelKappaRelDisp (windowProfile ρ) (depInd P τ_w b g_w) b a_w (X_c A) A
  have hM_pos : 0 < M := lt_of_lt_of_le hMstar hM_ge_Mstar
  have hlift : liftedDenom a_w M = M := liftedDenom_eq_self haw hM_ge_2aw
  have hlift' : deriv (liftedDenom a_w) M = 1 := deriv_liftedDenom_eq_one haw hM_ge_2aw
  constructor
  · -- Part (b): coupling matrix vanishes identically outside `Γ'_ρ`
    unfold levelKappaCouplingMat
    change ((1 - M / liftedDenom a_w M) • ContinuousLinearMap.id ℝ Vec3) -
      ((liftedDenom a_w M)⁻¹ * (b ^ 3)⁻¹) •
        ∫ Y : Vec3, (depInd P τ_w b g_w Y A • fderiv ℝ (windowCutoffVec ρ) (Y - X_c A)).smulRight
          ((Y - X_c A) - deriv (liftedDenom a_w) M • Yrel) = 0
    rw [hlift, div_self hM_pos.ne', sub_self]
    have h0 : ((0 : ℝ) • ContinuousLinearMap.id ℝ Vec3) = 0 := by ext v; simp
    rw [h0, zero_sub]
    have hint0 : (∫ Y : Vec3, (depInd P τ_w b g_w Y A • fderiv ℝ (windowCutoffVec ρ) (Y - X_c A)).smulRight
        ((Y - X_c A) - deriv (liftedDenom a_w) M • Yrel)) = 0 := by
      refine integral_eq_zero_of_ae (Eventually.of_forall fun Y => ?_)
      dsimp only
      have hzero_fd : depInd P τ_w b g_w Y A • fderiv ℝ (windowCutoffVec ρ) (Y - X_c A) = 0 := by
        by_cases hlt : ‖Y - X_c A‖ < ρ / 2
        · have hev : windowCutoffVec ρ =ᶠ[𝓝 (Y - X_c A)] fun _ => (1 : ℝ) := by
            filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with w hw
            exact windowProfile_eq_one hρ hw.le
          rw [hev.fderiv_eq, fderiv_const_apply (1 : ℝ), smul_zero]
        · by_cases hgt : ρ < ‖Y - X_c A‖
          · have hev : windowCutoffVec ρ =ᶠ[𝓝 (Y - X_c A)] fun _ => (0 : ℝ) := by
              filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with w hw
              exact windowProfile_eq_zero hρ hw.le
            rw [hev.fderiv_eq, fderiv_const_apply (0 : ℝ), smul_zero]
          · push Not at hlt hgt
            have hd0 : depInd P τ_w b g_w Y A = 0 :=
              chiProfile_eq_zero hgw (hoff_shell Y hlt hgt)
            rw [hd0, zero_smul]
      rw [hzero_fd]; ext v; simp
    rw [hint0]; ext v; simp
  · -- Part (a): wire `localFieldGrad_projected_schur` into `DeterministicEstimator.lem_Mw_part_a_bound`
    let a_vec : Vec3 → Vec3 := fun Y =>
      ((M⁻¹ * (b ^ 3)⁻¹) * windowCutoffVec ρ (Y - X_c A) *
        deriv (chiProfile g_w) (P.localFieldLevel τ_w b Y A)) • (Y - X_w)
    have hgrad_eq : ∀ μ : Fin 3,
        levelKappaPartAGrad ρ (depInd P τ_w b g_w) (depIndGrad P τ_w b g_w) b a_w (X_c A) A μ =
          ∫ Y : Vec3, (a_vec Y μ) • P.localFieldGrad τ_w b Y A := fun μ => by
      unfold levelKappaPartAGrad
      change ((liftedDenom a_w M)⁻¹ * (b ^ 3)⁻¹) •
        ∫ Y : Vec3, (windowCutoffVec ρ (Y - X_c A) *
          ((Y - X_c A).ofLp μ - deriv (liftedDenom a_w) M * Yrel.ofLp μ)) •
            depIndGrad P τ_w b g_w Y A = _
      rw [hlift, hlift', one_mul, ← integral_smul]
      refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
      dsimp only
      have hcoord_diff : (Y - X_c A).ofLp μ - Yrel.ofLp μ = (Y - X_w).ofLp μ := by
        change (Y - X_c A).ofLp μ - Yrel.ofLp μ = (Y - (X_c A + Yrel)).ofLp μ
        simp [PiLp.sub_apply, PiLp.add_apply]; ring
      rw [hcoord_diff]
      dsimp only [depIndGrad, a_vec]
      rw [smul_smul, smul_smul, PiLp.smul_apply, smul_eq_mul]
      congr 1; ring
    simp_rw [hgrad_eq]
    set B_x := Metric.closedBall (X_c A) ρ
    have hW_c0 : Continuous (windowCutoffVec ρ) := (windowCutoffVec_contDiff hρ (n := 0)).continuous
    have hd_c0 : Continuous (deriv (chiProfile g_w)) := (chiProfile_contDiff (n := 2) g_w).continuous_deriv (by decide)
    have hg_c0 : Continuous (fun Y => P.localFieldLevel τ_w b Y A) :=
      continuous_prod_left (F := fun Y B => P.localFieldLevel τ_w b Y B)
        (continuous_localFieldLevel_prod P hτ hb) A
    have ha_cont : Continuous a_vec :=
      (((continuous_const.mul (hW_c0.comp (continuous_id.sub continuous_const))).mul
        (hd_c0.comp hg_c0)).smul (continuous_id.sub continuous_const))
    have ha_supp : ∀ Y, Y ∉ B_x → a_vec Y = 0 := fun Y hY => by
      have hgt : ρ < ‖Y - X_c A‖ := by simpa [B_x, Metric.mem_closedBall, dist_eq_norm] using hY
      simp [a_vec, windowCutoffVec, windowProfile_eq_zero hρ hgt.le]
    have hav_int : ∀ μ : Fin 3, Integrable (fun Y => (a_vec Y μ) • P.localFieldGrad τ_w b Y A) volume := by
      intro μ
      let projμ : Vec3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) μ
      have hio : IntegrableOn (fun Y : Vec3 => (a_vec Y).ofLp μ • P.localFieldGrad τ_w b Y A) B_x volume :=
        ((projμ.continuous.comp ha_cont).smul
          (P.continuous_localFieldGrad_center hτ b A)).continuousOn.integrableOn_compact
          (isCompact_closedBall (X_c A) ρ)
      have h_ind : Integrable (B_x.indicator (fun Y : Vec3 => (a_vec Y).ofLp μ • P.localFieldGrad τ_w b Y A)) volume :=
        hio.integrable_indicator measurableSet_closedBall
      refine h_ind.congr (Eventually.of_forall fun Y => ?_)
      by_cases hY : Y ∈ B_x
      · rw [Set.indicator_of_mem hY]
      · rw [Set.indicator_of_notMem hY]; dsimp only; rw [ha_supp Y hY]; simp
    have ha2_int : ∀ μ : Fin 3, Integrable (fun Y => (a_vec Y μ) ^ 2) volume := by
      intro μ
      let projμ : Vec3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) μ
      have hio : IntegrableOn (fun Y : Vec3 => (a_vec Y).ofLp μ ^ 2) B_x volume :=
        ((projμ.continuous.comp ha_cont).pow 2).continuousOn.integrableOn_compact
          (isCompact_closedBall (X_c A) ρ)
      have h_ind : Integrable (B_x.indicator (fun Y : Vec3 => (a_vec Y).ofLp μ ^ 2)) volume :=
        hio.integrable_indicator measurableSet_closedBall
      refine h_ind.congr (Eventually.of_forall fun Y => ?_)
      by_cases hY : Y ∈ B_x
      · rw [Set.indicator_of_mem hY]
      · rw [Set.indicator_of_notMem hY]; dsimp only; rw [ha_supp Y hY]; simp
    set C_bar_g : ℝ := 2 * τ_w / (Real.exp 1 * b ^ 3)
    have hCbg_nn : 0 ≤ C_bar_g := by dsimp only [C_bar_g]; positivity
    have hschur := P.localFieldGrad_projected_schur hτ hb.le hCbg_nn P_T hPT A
      (fun Y => P.norm_sq_localFieldGrad_le hτ hb Y A) hav_int ha2_int
    have ha_norm_eq : (fun Y : Vec3 => ‖a_vec Y‖ ^ 2) = fun Y =>
        (b ^ 3)⁻¹ ^ 2 * ((windowProfile ρ ‖Y - X_c A‖ * ‖Y - X_w‖ / M) ^ 2 *
          (deriv (chiProfile g_w) (P.localFieldLevel τ_w b Y A)) ^ 2) := by
      funext Y
      dsimp only [a_vec, windowCutoffVec]
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      field_simp [hb.ne', hM_pos.ne']
    have hdep_cont_Y : ∀ B, Continuous (fun Y => depInd P τ_w b g_w Y B) := fun B =>
      continuous_prod_left (F := fun Y A' => depInd P τ_w b g_w Y A')
        (continuous_depInd_prod P hτ hb g_w) B
    have hYrel_le : ‖Yrel‖ ≤ ρ := norm_levelKappaRelDisp_le hρ
      (fun Y B => depInd_mem_Icc P τ_w b g_w Y B) hdep_cont_Y hb haw (X_c A) A
    have hint_M : Integrable (fun Y : Vec3 => windowProfile ρ ‖Y - X_c A‖ * depInd P τ_w b g_w Y A) volume := by
      have hio : IntegrableOn (fun Y => windowProfile ρ ‖Y - X_c A‖ * depInd P τ_w b g_w Y A) B_x volume :=
        ((hW_c0.comp (continuous_id.sub continuous_const)).mul (hdep_cont_Y A)).continuousOn.integrableOn_compact
          (isCompact_closedBall (X_c A) ρ)
      have heq : (fun Y => windowProfile ρ ‖Y - X_c A‖ * depInd P τ_w b g_w Y A) =
          B_x.indicator (fun Y => windowProfile ρ ‖Y - X_c A‖ * depInd P τ_w b g_w Y A) := by
        funext Y; by_cases hY : Y ∈ B_x
        · rw [Set.indicator_of_mem hY]
        · rw [Set.indicator_of_notMem hY,
            windowProfile_eq_zero hρ (by simpa [B_x, Metric.mem_closedBall, dist_eq_norm] using hY : ρ < ‖Y - X_c A‖).le,
            zero_mul]
      rw [heq]; exact hio.integrable_indicator measurableSet_closedBall
    have hint_sq : Integrable (fun Y : Vec3 => (windowProfile ρ ‖Y - X_c A‖ * ‖Y - X_w‖ / M) ^ 2 *
        (deriv (chiProfile g_w) (P.localFieldLevel τ_w b Y A)) ^ 2) volume := by
      have hio : IntegrableOn (fun Y => (windowProfile ρ ‖Y - X_c A‖ * ‖Y - X_w‖ / M) ^ 2 *
          (deriv (chiProfile g_w) (P.localFieldLevel τ_w b Y A)) ^ 2) B_x volume :=
        ((((hW_c0.comp (continuous_id.sub continuous_const)).mul
          ((continuous_id.sub continuous_const).norm)).div_const M).pow 2 |>.mul
          ((hd_c0.comp hg_c0).pow 2)).continuousOn.integrableOn_compact (isCompact_closedBall (X_c A) ρ)
      have heq : (fun Y => (windowProfile ρ ‖Y - X_c A‖ * ‖Y - X_w‖ / M) ^ 2 *
          (deriv (chiProfile g_w) (P.localFieldLevel τ_w b Y A)) ^ 2) =
          B_x.indicator (fun Y => (windowProfile ρ ‖Y - X_c A‖ * ‖Y - X_w‖ / M) ^ 2 *
            (deriv (chiProfile g_w) (P.localFieldLevel τ_w b Y A)) ^ 2) := by
        funext Y; by_cases hY : Y ∈ B_x
        · rw [Set.indicator_of_mem hY]
        · rw [Set.indicator_of_notMem hY,
            windowProfile_eq_zero hρ (by simpa [B_x, Metric.mem_closedBall, dist_eq_norm] using hY : ρ < ‖Y - X_c A‖).le]
          simp
      rw [heq]; exact hio.integrable_indicator measurableSet_closedBall
    have hdet := lem_Mw_part_a_bound (χ_ρ := fun Y => windowProfile ρ ‖Y - X_c A‖)
      (d_w := fun Y => depInd P τ_w b g_w Y A)
      (χ'_sq := fun Y => (deriv (chiProfile g_w) (P.localFieldLevel τ_w b Y A)) ^ 2)
      (X_c := X_c A) (X_w := X_w)
      (rho := ρ) (b := b) (g_w := g_w) (M := M) (M_star := M_star)
      (C := chiDerivConst) (c_tau := c_τ) (K_S := (4 * (b + s)) ^ 3 / b ^ 3) (C_bar_g := C_bar_g)
      hρ hb hgw hMstar hM_ge_Mstar chiDerivConst_pos.le
      (by
        have hbs : 0 < b + s := by linarith [P.hs]
        positivity)
      hCbg_nn (le_of_eq (by dsimp only [C_bar_g]; rw [hτ_eq]; ring))
      (by simpa [X_w, levelKappaEstimator, Yrel] using hYrel_le)
      (fun Y => windowProfile_mem_Icc ρ _)
      (fun Y hY => windowProfile_eq_zero hρ hY.le)
      (fun Y => (depInd_mem_Icc P τ_w b g_w Y A).1)
      (fun Y => by
        dsimp only [depInd]
        exact (chiProfile_deriv_sq_le hgw (P.localFieldLevel τ_w b Y A)).trans_eq (by ring))
      rfl hint_M hint_sq
    have hmatch : 64 * (b + s) ^ 3 * C_bar_g * ∫ Y : Vec3, ‖a_vec Y‖ ^ 2 =
        ((4 * (b + s)) ^ 3 / b ^ 3) * C_bar_g *
          ((b ^ 3)⁻¹ * ∫ Y : Vec3, (windowProfile ρ ‖Y - X_c A‖ * ‖Y - X_w‖ / M) ^ 2 *
            (deriv (chiProfile g_w) (P.localFieldLevel τ_w b Y A)) ^ 2) := by
      rw [ha_norm_eq, integral_const_mul]
      field_simp [hb.ne']; ring
    exact hschur.trans (hmatch ▸ hdet)

/-- Global operator-norm bound on `levelKappaCouplingMat` (`prop:global`, `appC_core.tex:84`):
`‖M_mat(x; A)‖ ≤ 1 + (2 * (2 M_st / ρ) * ρ / a_w) * (|B(0, ρ)| / b³)`. -/
theorem norm_levelKappaCouplingMat_le {ρ b a_w : ℝ} (hρ : 0 < ρ) (hb : 0 < b) (haw : 0 < a_w)
    {d_w : Vec3 → RealFieldL2 → ℝ}
    (hdw_range : ∀ Y A, 0 ≤ d_w Y A ∧ d_w Y A ≤ 1)
    (hdw_cont : ∀ A, Continuous (fun Y => d_w Y A))
    (x : Vec3) (A : RealFieldL2) :
    ‖levelKappaCouplingMat ρ d_w b a_w x A‖ ≤
      1 + 4 * smoothTransitionDerivBound * volume.real (Metric.closedBall (0 : Vec3) ρ) / (a_w * b ^ 3) := by
  set M := levelKappaMass (windowProfile ρ) d_w b x A
  set Yrel := levelKappaRelDisp (windowProfile ρ) d_w b a_w x A
  have hM_nn : 0 ≤ M := levelKappaMass_nonneg ρ (fun Y A => (hdw_range Y A).1) hb x A
  have hr_pos : 0 < liftedDenom a_w M := liftedDenom_pos haw hM_nn
  have hr_ge : a_w ≤ liftedDenom a_w M := a_le_liftedDenom haw hM_nn
  have hr_ge_M : M ≤ liftedDenom a_w M := self_le_liftedDenom haw
  have hr'_01 := deriv_liftedDenom_mem_Icc haw M
  have hYrel_le : ‖Yrel‖ ≤ ρ := norm_levelKappaRelDisp_le hρ hdw_range hdw_cont hb haw x A
  unfold levelKappaCouplingMat
  change ‖((1 - M / liftedDenom a_w M) • ContinuousLinearMap.id ℝ Vec3) -
      ((liftedDenom a_w M)⁻¹ * (b ^ 3)⁻¹) •
        ∫ Y : Vec3, (d_w Y A • fderiv ℝ (windowCutoffVec ρ) (Y - x)).smulRight
          ((Y - x) - deriv (liftedDenom a_w) M • Yrel)‖ ≤ _
  have h1 : ‖(1 - M / liftedDenom a_w M) • ContinuousLinearMap.id ℝ Vec3‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by
      have := (div_le_one hr_pos).2 hr_ge_M; linarith)]
    calc (1 - M / liftedDenom a_w M) * ‖ContinuousLinearMap.id ℝ Vec3‖
        ≤ 1 * 1 := mul_le_mul (by linarith [div_nonneg hM_nn hr_pos.le])
          ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  set Bx := Metric.closedBall x ρ
  have hW_c2 : ContDiff ℝ 2 (windowCutoffVec ρ) := windowCutoffVec_contDiff hρ (n := 2)
  have hW_supp : ∀ v : Vec3, ρ < ‖v‖ → windowCutoffVec ρ v = 0 := fun v hv => windowProfile_eq_zero hρ hv.le
  set K_bd : ℝ := (2 * smoothTransitionDerivBound / ρ) * (2 * ρ)
  have hK_nn : 0 ≤ K_bd := by dsimp only [K_bd]; have := smoothTransitionDerivBound_pos.le; positivity
  have hint_sr : Integrable (fun Y : Vec3 =>
      (d_w Y A • fderiv ℝ (windowCutoffVec ρ) (Y - x)).smulRight
        ((Y - x) - deriv (liftedDenom a_w) M • Yrel)) volume := by
    have hcont : Continuous (fun Y : Vec3 =>
        (d_w Y A • fderiv ℝ (windowCutoffVec ρ) (Y - x)).smulRight
          ((Y - x) - deriv (liftedDenom a_w) M • Yrel)) :=
      continuous_smulRight
        ((hdw_cont A).smul ((hW_c2.continuous_fderiv (by decide)).comp (continuous_id.sub continuous_const)))
        ((continuous_id.sub continuous_const).sub continuous_const)
    have hio : IntegrableOn (fun Y : Vec3 =>
        (d_w Y A • fderiv ℝ (windowCutoffVec ρ) (Y - x)).smulRight
          ((Y - x) - deriv (liftedDenom a_w) M • Yrel)) Bx volume :=
      hcont.continuousOn.integrableOn_compact (isCompact_closedBall x ρ)
    have heq : (fun Y : Vec3 =>
        (d_w Y A • fderiv ℝ (windowCutoffVec ρ) (Y - x)).smulRight
          ((Y - x) - deriv (liftedDenom a_w) M • Yrel)) =
        Bx.indicator (fun Y : Vec3 =>
          (d_w Y A • fderiv ℝ (windowCutoffVec ρ) (Y - x)).smulRight
            ((Y - x) - deriv (liftedDenom a_w) M • Yrel)) := by
      funext Y; by_cases hY : Y ∈ Bx
      · rw [Set.indicator_of_mem hY]
      · rw [Set.indicator_of_notMem hY]
        have hgt : ρ < ‖Y - x‖ := by simpa [Bx, Metric.mem_closedBall, dist_eq_norm] using hY
        have hev : windowCutoffVec ρ =ᶠ[𝓝 (Y - x)] fun _ => (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with w hw
          exact hW_supp w hw
        rw [hev.fderiv_eq, fderiv_const_apply (0 : ℝ), smul_zero]; ext v; simp
    rw [heq]; exact hio.integrable_indicator measurableSet_closedBall
  have hBx_fin : volume Bx ≠ ⊤ := (measure_closedBall_lt_top (x := x) (r := ρ)).ne
  have hint_dom : Integrable (Bx.indicator (fun _ : Vec3 => K_bd)) volume :=
    (integrableOn_const hBx_fin).integrable_indicator measurableSet_closedBall
  have hnorm_int : ‖∫ Y : Vec3, (d_w Y A • fderiv ℝ (windowCutoffVec ρ) (Y - x)).smulRight
      ((Y - x) - deriv (liftedDenom a_w) M • Yrel)‖ ≤
      K_bd * volume.real (Metric.closedBall (0 : Vec3) ρ) := by
    have ha := norm_integral_le_integral_norm (μ := volume)
      (fun Y : Vec3 => (d_w Y A • fderiv ℝ (windowCutoffVec ρ) (Y - x)).smulRight
        ((Y - x) - deriv (liftedDenom a_w) M • Yrel))
    have hb_le : ∫ Y : Vec3, ‖(d_w Y A • fderiv ℝ (windowCutoffVec ρ) (Y - x)).smulRight
        ((Y - x) - deriv (liftedDenom a_w) M • Yrel)‖ ≤
        ∫ Y : Vec3, Bx.indicator (fun _ => K_bd) Y := by
      refine integral_mono hint_sr.norm hint_dom fun Y => ?_
      by_cases hY : Y ∈ Bx
      · rw [Set.indicator_of_mem hY, ContinuousLinearMap.norm_smulRight_apply, norm_smul,
          Real.norm_of_nonneg (hdw_range Y A).1]
        have hYx : ‖Y - x‖ ≤ ρ := by simpa [Bx, Metric.mem_closedBall, dist_eq_norm] using hY
        have hdist : ‖(Y - x) - deriv (liftedDenom a_w) M • Yrel‖ ≤ 2 * ρ := by
          calc ‖(Y - x) - deriv (liftedDenom a_w) M • Yrel‖
              ≤ ‖Y - x‖ + ‖deriv (liftedDenom a_w) M • Yrel‖ := norm_sub_le _ _
            _ = ‖Y - x‖ + deriv (liftedDenom a_w) M * ‖Yrel‖ := by
                rw [norm_smul, Real.norm_of_nonneg hr'_01.1]
            _ ≤ ρ + 1 * ρ := by nlinarith [norm_nonneg Yrel]
            _ = 2 * ρ := by ring
        have hfd_le : d_w Y A * ‖fderiv ℝ (windowCutoffVec ρ) (Y - x)‖ ≤ 2 * smoothTransitionDerivBound / ρ := by
          calc d_w Y A * ‖fderiv ℝ (windowCutoffVec ρ) (Y - x)‖
              ≤ 1 * (2 * smoothTransitionDerivBound / ρ) :=
                mul_le_mul (hdw_range Y A).2 (windowCutoffVec_fderiv_bound hρ _) (norm_nonneg _) zero_le_one
            _ = 2 * smoothTransitionDerivBound / ρ := one_mul _
        exact mul_le_mul hfd_le hdist (norm_nonneg _)
          (by have := smoothTransitionDerivBound_pos.le; positivity)
      · rw [Set.indicator_of_notMem hY]
        have hgt : ρ < ‖Y - x‖ := by simpa [Bx, Metric.mem_closedBall, dist_eq_norm] using hY
        have hev : windowCutoffVec ρ =ᶠ[𝓝 (Y - x)] fun _ => (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with w hw
          exact hW_supp w hw
        rw [hev.fderiv_eq, fderiv_const_apply (0 : ℝ), smul_zero]
        have h0 : ((0 : Vec3 →L[ℝ] ℝ).smulRight ((Y - x) - deriv (liftedDenom a_w) M • Yrel)) = 0 := by
          ext v; simp
        rw [h0, norm_zero]
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul] at hb_le
    have hvol : volume.real Bx = volume.real (Metric.closedBall (0 : Vec3) ρ) := by
      simp [Bx, Measure.real, Measure.addHaar_closedBall_center]
    rw [hvol] at hb_le
    exact ha.trans (hb_le.trans_eq (mul_comm _ _))
  have h2 : ‖((liftedDenom a_w M)⁻¹ * (b ^ 3)⁻¹) •
      ∫ Y : Vec3, (d_w Y A • fderiv ℝ (windowCutoffVec ρ) (Y - x)).smulRight
        ((Y - x) - deriv (liftedDenom a_w) M • Yrel)‖ ≤
      4 * smoothTransitionDerivBound * volume.real (Metric.closedBall (0 : Vec3) ρ) / (a_w * b ^ 3) := by
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 hr_pos.le) (inv_nonneg.2 (pow_nonneg hb.le 3)))]
    have hinv : (liftedDenom a_w M)⁻¹ * (b ^ 3)⁻¹ ≤ a_w⁻¹ * (b ^ 3)⁻¹ :=
      mul_le_mul_of_nonneg_right (inv_anti₀ haw hr_ge) (inv_nonneg.2 (pow_nonneg hb.le 3))
    have hK_simp : K_bd = 4 * smoothTransitionDerivBound := by
      dsimp only [K_bd]; field_simp [hρ.ne']; ring
    calc ((liftedDenom a_w M)⁻¹ * (b ^ 3)⁻¹) *
          ‖∫ Y : Vec3, (d_w Y A • fderiv ℝ (windowCutoffVec ρ) (Y - x)).smulRight
            ((Y - x) - deriv (liftedDenom a_w) M • Yrel)‖
        ≤ (a_w⁻¹ * (b ^ 3)⁻¹) * (K_bd * volume.real (Metric.closedBall (0 : Vec3) ρ)) :=
          mul_le_mul hinv hnorm_int (norm_nonneg _) (by positivity)
      _ = 4 * smoothTransitionDerivBound * volume.real (Metric.closedBall (0 : Vec3) ρ) / (a_w * b ^ 3) := by
          rw [hK_simp]; field_simp [haw.ne', hb.ne']
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

/-- Pointwise integrand difference bound for the coupling-matrix Lipschitz proof. -/
private lemma norm_smulRight_window_diff_le {ρ M₁ L₁ d_val r'_x r'_x' D_r' D_Y : ℝ}
    (hρ : 0 < ρ) (hM₁ : 0 ≤ M₁) (hL₁ : 0 ≤ L₁) (hDr' : 0 ≤ D_r') (hDY : 0 ≤ D_Y)
    (hd : 0 ≤ d_val ∧ d_val ≤ 1)
    (hW_supp : ∀ v : Vec3, ρ < ‖v‖ → windowCutoffVec ρ v = 0)
    (hW_fd_bd : ∀ v : Vec3, ‖fderiv ℝ (windowCutoffVec ρ) v‖ ≤ M₁)
    (hW_fd_lip : ∀ v v' : Vec3, ‖fderiv ℝ (windowCutoffVec ρ) v - fderiv ℝ (windowCutoffVec ρ) v'‖ ≤ L₁ * ‖v - v'‖)
    {x x' Y Yrel_x Yrel_x' : Vec3}
    (hr'x : 0 ≤ r'_x ∧ r'_x ≤ 1) (hr'x' : 0 ≤ r'_x' ∧ r'_x' ≤ 1)
    (hYrx : ‖Yrel_x‖ ≤ ρ) (hYrx' : ‖Yrel_x'‖ ≤ ρ)
    (hr'_diff : |r'_x - r'_x'| ≤ D_r' * ‖x - x'‖)
    (hYr_diff : ‖Yrel_x - Yrel_x'‖ ≤ D_Y * ‖x - x'‖) :
    ‖(d_val • fderiv ℝ (windowCutoffVec ρ) (Y - x)).smulRight ((Y - x) - r'_x • Yrel_x) -
     (d_val • fderiv ℝ (windowCutoffVec ρ) (Y - x')).smulRight ((Y - x') - r'_x' • Yrel_x')‖ ≤
      (L₁ * (2 * ρ) + M₁ * (1 + D_r' * ρ + D_Y)) * ‖x - x'‖ := by
  by_cases hYx : ‖Y - x‖ ≤ ρ
  · set φ_x := d_val • fderiv ℝ (windowCutoffVec ρ) (Y - x)
    set φ_x' := d_val • fderiv ℝ (windowCutoffVec ρ) (Y - x')
    set v_x := (Y - x) - r'_x • Yrel_x
    set v_x' := (Y - x') - r'_x' • Yrel_x'
    have hsp : φ_x.smulRight v_x - φ_x'.smulRight v_x' =
        (φ_x - φ_x').smulRight v_x + φ_x'.smulRight (v_x - v_x') := by
      ext u i
      simp only [sub_apply, add_apply, ContinuousLinearMap.smulRight_apply,
        PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hsp]
    have hvx_le : ‖v_x‖ ≤ 2 * ρ := by
      calc ‖v_x‖ ≤ ‖Y - x‖ + ‖r'_x • Yrel_x‖ := norm_sub_le _ _
        _ = ‖Y - x‖ + r'_x * ‖Yrel_x‖ := by rw [norm_smul, Real.norm_of_nonneg hr'x.1]
        _ ≤ ρ + 1 * ρ := by nlinarith [norm_nonneg Yrel_x]
        _ = 2 * ρ := by ring
    have hφ_diff : ‖φ_x - φ_x'‖ ≤ L₁ * ‖x - x'‖ := by
      dsimp only [φ_x, φ_x']; rw [← smul_sub, norm_smul, Real.norm_of_nonneg hd.1]
      have h1 := hW_fd_lip (Y - x) (Y - x')
      rw [show (Y - x) - (Y - x') = -(x - x') by abel, norm_neg] at h1
      calc d_val * ‖fderiv ℝ (windowCutoffVec ρ) (Y - x) - fderiv ℝ (windowCutoffVec ρ) (Y - x')‖
          ≤ 1 * (L₁ * ‖x - x'‖) := mul_le_mul hd.2 h1 (norm_nonneg _) zero_le_one
        _ = L₁ * ‖x - x'‖ := one_mul _
    have hφ'_le : ‖φ_x'‖ ≤ M₁ := by
      dsimp only [φ_x']; rw [norm_smul, Real.norm_of_nonneg hd.1]
      calc d_val * ‖fderiv ℝ (windowCutoffVec ρ) (Y - x')‖ ≤ 1 * M₁ :=
            mul_le_mul hd.2 (hW_fd_bd _) (norm_nonneg _) zero_le_one
        _ = M₁ := one_mul M₁
    have hv_diff : ‖v_x - v_x'‖ ≤ (1 + D_r' * ρ + D_Y) * ‖x - x'‖ := by
      have hvs : v_x - v_x' = -(x - x') - ((r'_x - r'_x') • Yrel_x + r'_x' • (Yrel_x - Yrel_x')) := by
        dsimp only [v_x, v_x']; rw [sub_smul, smul_sub]; abel
      rw [hvs]
      have ht1 : ‖(r'_x - r'_x') • Yrel_x‖ ≤ D_r' * ρ * ‖x - x'‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul hr'_diff hYrx (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have ht2 : ‖r'_x' • (Yrel_x - Yrel_x')‖ ≤ D_Y * ‖x - x'‖ := by
        rw [norm_smul, Real.norm_of_nonneg hr'x'.1]
        exact (mul_le_mul hr'x'.2 hYr_diff (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      calc ‖-(x - x') - ((r'_x - r'_x') • Yrel_x + r'_x' • (Yrel_x - Yrel_x'))‖
          ≤ ‖-(x - x')‖ + ‖(r'_x - r'_x') • Yrel_x + r'_x' • (Yrel_x - Yrel_x')‖ := norm_sub_le _ _
        _ ≤ ‖x - x'‖ + (‖(r'_x - r'_x') • Yrel_x‖ + ‖r'_x' • (Yrel_x - Yrel_x')‖) := by
            rw [norm_neg]
            exact add_le_add_right (norm_add_le ((r'_x - r'_x') • Yrel_x) (r'_x' • (Yrel_x - Yrel_x'))) ‖x - x'‖
        _ ≤ (1 + D_r' * ρ + D_Y) * ‖x - x'‖ := by linarith
    calc ‖(φ_x - φ_x').smulRight v_x + φ_x'.smulRight (v_x - v_x')‖
        ≤ ‖(φ_x - φ_x').smulRight v_x‖ + ‖φ_x'.smulRight (v_x - v_x')‖ := norm_add_le _ _
      _ = ‖φ_x - φ_x'‖ * ‖v_x‖ + ‖φ_x'‖ * ‖v_x - v_x'‖ := by
          rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_smulRight_apply]
      _ ≤ (L₁ * ‖x - x'‖) * (2 * ρ) + M₁ * ((1 + D_r' * ρ + D_Y) * ‖x - x'‖) :=
          add_le_add (mul_le_mul hφ_diff hvx_le (norm_nonneg _) (by positivity))
            (mul_le_mul hφ'_le hv_diff (norm_nonneg _) hM₁)
      _ = (L₁ * (2 * ρ) + M₁ * (1 + D_r' * ρ + D_Y)) * ‖x - x'‖ := by ring
  · push Not at hYx
    have hφx0 : fderiv ℝ (windowCutoffVec ρ) (Y - x) = 0 := by
      have hev : windowCutoffVec ρ =ᶠ[𝓝 (Y - x)] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hYx] with w hw
        exact hW_supp w hw
      rw [hev.fderiv_eq, fderiv_const_apply (0 : ℝ)]
    have h0x : (d_val • fderiv ℝ (windowCutoffVec ρ) (Y - x)).smulRight ((Y - x) - r'_x • Yrel_x) = 0 := by
      rw [hφx0, smul_zero]; ext u; simp
    rw [h0x, zero_sub, norm_neg]
    by_cases hYx' : ‖Y - x'‖ ≤ ρ
    · rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_of_nonneg hd.1]
      have hvx'_le : ‖(Y - x') - r'_x' • Yrel_x'‖ ≤ 2 * ρ := by
        calc ‖(Y - x') - r'_x' • Yrel_x'‖ ≤ ‖Y - x'‖ + ‖r'_x' • Yrel_x'‖ := norm_sub_le _ _
          _ = ‖Y - x'‖ + r'_x' * ‖Yrel_x'‖ := by rw [norm_smul, Real.norm_of_nonneg hr'x'.1]
          _ ≤ ρ + 1 * ρ := by nlinarith [norm_nonneg Yrel_x']
          _ = 2 * ρ := by ring
      have hfd_le : ‖fderiv ℝ (windowCutoffVec ρ) (Y - x')‖ ≤ L₁ * ‖x - x'‖ := by
        have h1 := hW_fd_lip (Y - x') (Y - x)
        rw [hφx0, sub_zero, show (Y - x') - (Y - x) = x - x' by abel] at h1
        exact h1
      calc d_val * ‖fderiv ℝ (windowCutoffVec ρ) (Y - x')‖ * ‖(Y - x') - r'_x' • Yrel_x'‖
          ≤ (1 * (L₁ * ‖x - x'‖)) * (2 * ρ) :=
            mul_le_mul (mul_le_mul hd.2 hfd_le (norm_nonneg _) zero_le_one)
              hvx'_le (norm_nonneg _) (by positivity)
        _ ≤ (L₁ * (2 * ρ) + M₁ * (1 + D_r' * ρ + D_Y)) * ‖x - x'‖ := by
            have hrest : 0 ≤ M₁ * (1 + D_r' * ρ + D_Y) * ‖x - x'‖ := by positivity
            linarith
    · push Not at hYx'
      have hφx'0 : fderiv ℝ (windowCutoffVec ρ) (Y - x') = 0 := by
        have hev : windowCutoffVec ρ =ᶠ[𝓝 (Y - x')] fun _ => (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hYx'] with w hw
          exact hW_supp w hw
        rw [hev.fderiv_eq, fderiv_const_apply (0 : ℝ)]
      have h0x' : (d_val • fderiv ℝ (windowCutoffVec ρ) (Y - x')).smulRight ((Y - x') - r'_x' • Yrel_x') = 0 := by
        rw [hφx'0, smul_zero]; ext u; simp
      rw [h0x', norm_zero]; positivity

/-- Uniform Lipschitz bound on `x ↦ levelKappaCouplingMat ρ d_w b a_w x A` (independent of `A`!):
for any `x, x' : Vec3`, `‖M_mat(x; A) - M_mat(x'; A)‖ ≤ L_M * ‖x - x'‖` for a constant `L_M ≥ 0`
depending ONLY on `(ρ, b, a_w)`. -/
private lemma exists_lip_levelKappaCouplingMat {ρ b a_w : ℝ} (hρ : 0 < ρ) (hb : 0 < b) (haw : 0 < a_w) :
    ∃ L_M : ℝ, 0 ≤ L_M ∧
      ∀ (d_w : Vec3 → RealFieldL2 → ℝ),
        (∀ Y A, 0 ≤ d_w Y A ∧ d_w Y A ≤ 1) → (∀ A, Continuous (fun Y => d_w Y A)) →
        ∀ (A : RealFieldL2) (x x' : Vec3),
          ‖levelKappaCouplingMat ρ d_w b a_w x A - levelKappaCouplingMat ρ d_w b a_w x' A‖ ≤
            L_M * ‖x - x'‖ := by
  have hW_c2 : ContDiff ℝ 2 (windowCutoffVec ρ) := windowCutoffVec_contDiff hρ (n := 2)
  have hW_supp : ∀ v : Vec3, ρ < ‖v‖ → windowCutoffVec ρ v = 0 := fun v hv => windowProfile_eq_zero hρ hv.le
  obtain ⟨M₁, L₁, hM₁, hL₁, hW_fd_bd, hW_fd_lip⟩ :=
    exists_fderiv_bound_and_lip_of_contDiff2_compactSupport hρ hW_c2 hW_supp
  set V_ρ : ℝ := volume.real (Metric.closedBall (0 : Vec3) ρ)
  have hVρ_nn : 0 ≤ V_ρ := ENNReal.toReal_nonneg
  set B_M' : ℝ := (b ^ 3)⁻¹ * M₁ * V_ρ
  set C_Mmat : ℝ := 1 + 4 * smoothTransitionDerivBound * V_ρ / (a_w * b ^ 3)
  have hBM'_nn : 0 ≤ B_M' := by dsimp only [B_M']; positivity
  have hCM_nn : 0 ≤ C_Mmat := by dsimp only [C_Mmat]; have := smoothTransitionDerivBound_pos.le; positivity
  have hstb : 0 ≤ smoothTransitionDerivBound := smoothTransitionDerivBound_pos.le
  -- Bound `L_M` cleanly using triangle inequality on `x, x'`:
  -- when `‖x - x'‖ ≥ 1`, `‖M_mat x - M_mat x'‖ ≤ 2 C_Mmat ≤ (2 C_Mmat) ‖x - x'‖`;
  -- when `‖x - x'‖ ≤ 1`, both balls lie in `closedBall x (ρ + 1)` of volume `V_{ρ+1}`!
  set V₁ : ℝ := volume.real (Metric.closedBall (0 : Vec3) (ρ + 1))
  have hV₁_nn : 0 ≤ V₁ := ENNReal.toReal_nonneg
  set L_I : ℝ := V₁ * (L₁ * (2 * ρ) + M₁ * (1 + (smoothTransitionDerivBound / a_w) * B_M' * ρ + (1 + C_Mmat)))
  set L_local : ℝ := (a_w⁻¹ * B_M' + a_w⁻¹ ^ 2 * B_M' * (V_ρ / b ^ 3)) +
      (a_w⁻¹ ^ 2 * B_M' * (b ^ 3)⁻¹ * (M₁ * (2 * ρ) * V_ρ) + a_w⁻¹ * (b ^ 3)⁻¹ * L_I)
  refine ⟨max L_local (2 * C_Mmat), by positivity, fun d_w hdw_range hdw_cont A x x' => ?_⟩
  by_cases hdist1 : 1 ≤ ‖x - x'‖
  · have h1 := norm_levelKappaCouplingMat_le hρ hb haw hdw_range hdw_cont x A
    have h2 := norm_levelKappaCouplingMat_le hρ hb haw hdw_range hdw_cont x' A
    calc ‖levelKappaCouplingMat ρ d_w b a_w x A - levelKappaCouplingMat ρ d_w b a_w x' A‖
        ≤ ‖levelKappaCouplingMat ρ d_w b a_w x A‖ + ‖levelKappaCouplingMat ρ d_w b a_w x' A‖ := norm_sub_le _ _
      _ ≤ C_Mmat + C_Mmat := add_le_add h1 h2
      _ = (2 * C_Mmat) * 1 := by ring
      _ ≤ (2 * C_Mmat) * ‖x - x'‖ := mul_le_mul_of_nonneg_left hdist1 (by positivity)
      _ ≤ max L_local (2 * C_Mmat) * ‖x - x'‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  · push Not at hdist1
    -- For `‖x - x'‖ < 1`, bound MVT Lipschitz constants of `M(·; A)` and `Y_rel(·; A)` first
    have hM_lip : |levelKappaMass (windowProfile ρ) d_w b x A -
        levelKappaMass (windowProfile ρ) d_w b x' A| ≤ B_M' * ‖x - x'‖ := by
      have hbd : ∀ z : Vec3, ‖levelKappaMassDerivX ρ d_w b z A‖ ≤ B_M' := fun z => by
        unfold levelKappaMassDerivX
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.2 (pow_pos hb 3))]
        set Bz := Metric.closedBall z ρ
        have hBz_fin : volume Bz ≠ ⊤ := (measure_closedBall_lt_top (x := z) (r := ρ)).ne
        have hint : Integrable (fun Y : Vec3 => (d_w Y A) • fderiv ℝ (windowCutoffVec ρ) (Y - z)) volume := by
          have hio : IntegrableOn (fun Y : Vec3 => (d_w Y A) • fderiv ℝ (windowCutoffVec ρ) (Y - z)) Bz volume :=
            ((hdw_cont A).smul ((hW_c2.continuous_fderiv (by decide)).comp
              (continuous_id.sub continuous_const))).continuousOn.integrableOn_compact (isCompact_closedBall z ρ)
          have heq : (fun Y => (d_w Y A) • fderiv ℝ (windowCutoffVec ρ) (Y - z)) =
              Bz.indicator (fun Y => (d_w Y A) • fderiv ℝ (windowCutoffVec ρ) (Y - z)) := by
            funext Y; by_cases hY : Y ∈ Bz
            · rw [Set.indicator_of_mem hY]
            · rw [Set.indicator_of_notMem hY]
              have hgt : ρ < ‖Y - z‖ := by simpa [Bz, Metric.mem_closedBall, dist_eq_norm] using hY
              have hev : windowCutoffVec ρ =ᶠ[𝓝 (Y - z)] fun _ => (0 : ℝ) := by
                filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with w hw
                exact hW_supp w hw
              rw [hev.fderiv_eq, fderiv_const_apply (0 : ℝ), smul_zero]
          rw [heq]; exact hio.integrable_indicator measurableSet_closedBall
        have h1 := norm_integral_le_integral_norm (μ := volume)
          (fun Y : Vec3 => (d_w Y A) • fderiv ℝ (windowCutoffVec ρ) (Y - z))
        have h2 : ∫ Y : Vec3, ‖(d_w Y A) • fderiv ℝ (windowCutoffVec ρ) (Y - z)‖ ≤
            ∫ Y : Vec3, Bz.indicator (fun _ => M₁) Y := by
          refine integral_mono hint.norm ((integrableOn_const hBz_fin).integrable_indicator measurableSet_closedBall) fun Y => ?_
          by_cases hY : Y ∈ Bz
          · rw [Set.indicator_of_mem hY, norm_smul, Real.norm_of_nonneg (hdw_range Y A).1]
            calc d_w Y A * ‖fderiv ℝ (windowCutoffVec ρ) (Y - z)‖ ≤ 1 * M₁ :=
                  mul_le_mul (hdw_range Y A).2 (hW_fd_bd _) (norm_nonneg _) zero_le_one
              _ = M₁ := one_mul M₁
          · rw [Set.indicator_of_notMem hY]
            have hgt : ρ < ‖Y - z‖ := by simpa [Bz, Metric.mem_closedBall, dist_eq_norm] using hY
            have hev : windowCutoffVec ρ =ᶠ[𝓝 (Y - z)] fun _ => (0 : ℝ) := by
              filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with w hw
              exact hW_supp w hw
            rw [hev.fderiv_eq, fderiv_const_apply (0 : ℝ), smul_zero, norm_zero]
        rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
          show volume.real Bz = V_ρ by simp [Bz, V_ρ, Measure.real, Measure.addHaar_closedBall_center]] at h2
        calc (b ^ 3)⁻¹ * ‖∫ Y : Vec3, (d_w Y A) • fderiv ℝ (windowCutoffVec ρ) (Y - z)‖
            ≤ (b ^ 3)⁻¹ * (V_ρ * M₁) := mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.2 (pow_nonneg hb.le 3))
          _ = B_M' := by dsimp only [B_M']; ring
      have hmvt := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z _ => (hasFDerivAt_levelKappaRelDisp_x hρ hb haw hdw_range hdw_cont z A).1.hasFDerivWithinAt)
        (fun z _ => hbd z) (Set.mem_univ x') (Set.mem_univ x)
      simpa [Real.norm_eq_abs] using hmvt
    have hYrel_lip : ‖levelKappaRelDisp (windowProfile ρ) d_w b a_w x A -
        levelKappaRelDisp (windowProfile ρ) d_w b a_w x' A‖ ≤ (1 + C_Mmat) * ‖x - x'‖ := by
      have htot_lip : ‖(x + levelKappaRelDisp (windowProfile ρ) d_w b a_w x A) -
          (x' + levelKappaRelDisp (windowProfile ρ) d_w b a_w x' A)‖ ≤ C_Mmat * ‖x - x'‖ :=
        convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun z _ => (hasFDerivAt_levelKappaRelDisp_x hρ hb haw hdw_range hdw_cont z A).2.hasFDerivWithinAt)
          (fun z _ => norm_levelKappaCouplingMat_le hρ hb haw hdw_range hdw_cont z A)
          (Set.mem_univ x') (Set.mem_univ x)
      have hsplit : levelKappaRelDisp (windowProfile ρ) d_w b a_w x A -
          levelKappaRelDisp (windowProfile ρ) d_w b a_w x' A =
          ((x + levelKappaRelDisp (windowProfile ρ) d_w b a_w x A) -
            (x' + levelKappaRelDisp (windowProfile ρ) d_w b a_w x' A)) - (x - x') := by abel
      rw [hsplit]
      calc ‖((x + levelKappaRelDisp (windowProfile ρ) d_w b a_w x A) -
            (x' + levelKappaRelDisp (windowProfile ρ) d_w b a_w x' A)) - (x - x')‖
          ≤ ‖(x + levelKappaRelDisp (windowProfile ρ) d_w b a_w x A) -
            (x' + levelKappaRelDisp (windowProfile ρ) d_w b a_w x' A)‖ + ‖x - x'‖ := norm_sub_le _ _
        _ ≤ C_Mmat * ‖x - x'‖ + ‖x - x'‖ := add_le_add htot_lip (le_refl _)
        _ = (1 + C_Mmat) * ‖x - x'‖ := by ring
    set M_x := levelKappaMass (windowProfile ρ) d_w b x A
    set M_x' := levelKappaMass (windowProfile ρ) d_w b x' A
    set r_x := liftedDenom a_w M_x
    set r_x' := liftedDenom a_w M_x'
    set r'_x := deriv (liftedDenom a_w) M_x
    set r'_x' := deriv (liftedDenom a_w) M_x'
    set Yrel_x := levelKappaRelDisp (windowProfile ρ) d_w b a_w x A
    set Yrel_x' := levelKappaRelDisp (windowProfile ρ) d_w b a_w x' A
    have hMx_nn : 0 ≤ M_x := levelKappaMass_nonneg ρ (fun Y A => (hdw_range Y A).1) hb x A
    have hMx'_nn : 0 ≤ M_x' := levelKappaMass_nonneg ρ (fun Y A => (hdw_range Y A).1) hb x' A
    have hrx_ge : a_w ≤ r_x := a_le_liftedDenom haw hMx_nn
    have hrx'_ge : a_w ≤ r_x' := a_le_liftedDenom haw hMx'_nn
    have hrx_pos : 0 < r_x := lt_of_lt_of_le haw hrx_ge
    have hrx'_pos : 0 < r_x' := lt_of_lt_of_le haw hrx'_ge
    have hMx'_bd : M_x' ≤ V_ρ / b ^ 3 := by
      dsimp only [M_x', levelKappaMass]
      set Bx' := Metric.closedBall x' ρ
      have hBx'_fin : volume Bx' ≠ ⊤ := (measure_closedBall_lt_top (x := x') (r := ρ)).ne
      have hint : Integrable (fun Y : Vec3 => windowProfile ρ ‖Y - x'‖ * d_w Y A) volume := by
        have hio : IntegrableOn (fun Y : Vec3 => windowProfile ρ ‖Y - x'‖ * d_w Y A) Bx' volume :=
          ((hW_c2.continuous.comp (continuous_id.sub continuous_const)).mul
            (hdw_cont A)).continuousOn.integrableOn_compact (isCompact_closedBall x' ρ)
        have heq : (fun Y => windowProfile ρ ‖Y - x'‖ * d_w Y A) =
            Bx'.indicator (fun Y => windowProfile ρ ‖Y - x'‖ * d_w Y A) := by
          funext Y; by_cases hY : Y ∈ Bx'
          · rw [Set.indicator_of_mem hY]
          · rw [Set.indicator_of_notMem hY,
              windowProfile_eq_zero hρ (by simpa [Bx', Metric.mem_closedBall, dist_eq_norm] using hY : ρ < ‖Y - x'‖).le,
              zero_mul]
        rw [heq]; exact hio.integrable_indicator measurableSet_closedBall
      have hle : ∫ Y : Vec3, windowProfile ρ ‖Y - x'‖ * d_w Y A ≤ ∫ Y : Vec3, Bx'.indicator (fun _ => (1 : ℝ)) Y := by
        refine integral_mono hint ((integrableOn_const hBx'_fin).integrable_indicator measurableSet_closedBall) fun Y => ?_
        by_cases hY : Y ∈ Bx'
        · rw [Set.indicator_of_mem hY]
          calc windowProfile ρ ‖Y - x'‖ * d_w Y A ≤ 1 * 1 :=
                mul_le_mul (windowProfile_mem_Icc ρ _).2 (hdw_range Y A).2 (hdw_range Y A).1 zero_le_one
            _ = 1 := one_mul 1
        · rw [Set.indicator_of_notMem hY,
            windowProfile_eq_zero hρ (by simpa [Bx', Metric.mem_closedBall, dist_eq_norm] using hY : ρ < ‖Y - x'‖).le,
            zero_mul]
      rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_one,
        show volume.real Bx' = V_ρ by simp [Bx', V_ρ, Measure.real, Measure.addHaar_closedBall_center]] at hle
      calc (b ^ 3)⁻¹ * ∫ Y : Vec3, windowProfile ρ ‖Y - x'‖ * d_w Y A ≤ (b ^ 3)⁻¹ * V_ρ :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.2 (pow_nonneg hb.le 3))
        _ = V_ρ / b ^ 3 := by ring
    have hr_diff : |r_x - r_x'| ≤ B_M' * ‖x - x'‖ := by
      have hmvt := (convex_uIcc M_x' M_x).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1)
        (fun u _ => (hasDerivAt_liftedDenom haw u).hasDerivWithinAt)
        (fun u _ => by
          rw [Real.norm_eq_abs, ← deriv_liftedDenom_eq haw u]
          have h01 := deriv_liftedDenom_mem_Icc haw u; rw [abs_of_nonneg h01.1]; exact h01.2)
        Set.left_mem_uIcc Set.right_mem_uIcc
      have h1 : |r_x - r_x'| ≤ |M_x - M_x'| := by simpa [Real.norm_eq_abs, one_mul] using hmvt
      exact h1.trans hM_lip
    have hinv_diff : |r_x⁻¹ - r_x'⁻¹| ≤ a_w⁻¹ ^ 2 * B_M' * ‖x - x'‖ := by
      have heq : r_x⁻¹ - r_x'⁻¹ = -(r_x - r_x') / (r_x * r_x') := by
        field_simp [hrx_pos.ne', hrx'_pos.ne']; ring
      rw [heq, abs_div, abs_neg, abs_of_pos (mul_pos hrx_pos hrx'_pos)]
      have hden : a_w ^ 2 ≤ r_x * r_x' := by nlinarith
      calc |r_x - r_x'| / (r_x * r_x') ≤ (B_M' * ‖x - x'‖) / a_w ^ 2 :=
            div_le_div₀ (by positivity) hr_diff (sq_pos_of_pos haw) hden
        _ = a_w⁻¹ ^ 2 * B_M' * ‖x - x'‖ := by field_simp [haw.ne']
    have hr'_diff : |r'_x - r'_x'| ≤ (smoothTransitionDerivBound / a_w) * B_M' * ‖x - x'‖ := by
      calc |r'_x - r'_x'| ≤ (smoothTransitionDerivBound / a_w) * |M_x - M_x'| :=
            deriv_liftedDenom_lip haw M_x M_x'
        _ ≤ (smoothTransitionDerivBound / a_w) * (B_M' * ‖x - x'‖) :=
            mul_le_mul_of_nonneg_left hM_lip (div_nonneg hstb haw.le)
        _ = (smoothTransitionDerivBound / a_w) * B_M' * ‖x - x'‖ := by ring
    -- Bound the scalar part `(1 - M_x / r_x) - (1 - M_x' / r_x')`
    have hscal_diff : |(1 - M_x / r_x) - (1 - M_x' / r_x')| ≤
        (a_w⁻¹ * B_M' + a_w⁻¹ ^ 2 * B_M' * (V_ρ / b ^ 3)) * ‖x - x'‖ := by
      have hsp : (1 - M_x / r_x) - (1 - M_x' / r_x') =
          -((M_x - M_x') * r_x⁻¹ + M_x' * (r_x⁻¹ - r_x'⁻¹)) := by ring
      rw [hsp, abs_neg]
      have htri := abs_add_le ((M_x - M_x') * r_x⁻¹) (M_x' * (r_x⁻¹ - r_x'⁻¹))
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hrx_pos), abs_of_nonneg hMx'_nn] at htri
      have ht1 : |M_x - M_x'| * r_x⁻¹ ≤ a_w⁻¹ * B_M' * ‖x - x'‖ :=
        (mul_le_mul hM_lip (inv_anti₀ haw hrx_ge) (inv_nonneg.2 hrx_pos.le) (by positivity)).trans_eq (by ring)
      have ht2 : M_x' * |r_x⁻¹ - r_x'⁻¹| ≤ a_w⁻¹ ^ 2 * B_M' * (V_ρ / b ^ 3) * ‖x - x'‖ :=
        (mul_le_mul hMx'_bd hinv_diff (abs_nonneg _) (by positivity)).trans_eq (by ring)
      linarith
    -- Bound the integral difference `‖I_x - I_x'‖ ≤ L_I * ‖x - x'‖`
    let fI : Vec3 → Vec3 → (Vec3 →L[ℝ] Vec3) := fun z Y =>
      (d_w Y A • fderiv ℝ (windowCutoffVec ρ) (Y - z)).smulRight
        ((Y - z) - deriv (liftedDenom a_w) (levelKappaMass (windowProfile ρ) d_w b z A) •
          levelKappaRelDisp (windowProfile ρ) d_w b a_w z A)
    have hint_fI : ∀ z : Vec3, Integrable (fI z) volume := fun z => by
      set Bz := Metric.closedBall z ρ
      have hcont : Continuous (fI z) := continuous_smulRight
        ((hdw_cont A).smul ((hW_c2.continuous_fderiv (by decide)).comp (continuous_id.sub continuous_const)))
        ((continuous_id.sub continuous_const).sub continuous_const)
      have hio : IntegrableOn (fI z) Bz volume := hcont.continuousOn.integrableOn_compact (isCompact_closedBall z ρ)
      have heq : fI z = Bz.indicator (fI z) := by
        funext Y; by_cases hY : Y ∈ Bz
        · rw [Set.indicator_of_mem hY]
        · rw [Set.indicator_of_notMem hY]
          have hgt : ρ < ‖Y - z‖ := by simpa [Bz, Metric.mem_closedBall, dist_eq_norm] using hY
          have hev : windowCutoffVec ρ =ᶠ[𝓝 (Y - z)] fun _ => (0 : ℝ) := by
            filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with w hw
            exact hW_supp w hw
          dsimp only [fI]; rw [hev.fderiv_eq, fderiv_const_apply (0 : ℝ), smul_zero]; ext v; simp
      rw [heq]; exact hio.integrable_indicator measurableSet_closedBall
    have hIx'_bd : ‖∫ Y : Vec3, fI x' Y‖ ≤ M₁ * (2 * ρ) * V_ρ := by
      set Bx' := Metric.closedBall x' ρ
      have hBx'_fin : volume Bx' ≠ ⊤ := (measure_closedBall_lt_top (x := x') (r := ρ)).ne
      have h1 := norm_integral_le_integral_norm (μ := volume) (fI x')
      have h2 : ∫ Y : Vec3, ‖fI x' Y‖ ≤ ∫ Y : Vec3, Bx'.indicator (fun _ => M₁ * (2 * ρ)) Y := by
        refine integral_mono (hint_fI x').norm
          ((integrableOn_const hBx'_fin).integrable_indicator measurableSet_closedBall) fun Y => ?_
        by_cases hY : Y ∈ Bx'
        · rw [Set.indicator_of_mem hY]
          dsimp only [fI]
          rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_of_nonneg (hdw_range Y A).1]
          have hYx' : ‖Y - x'‖ ≤ ρ := by simpa [Bx', Metric.mem_closedBall, dist_eq_norm] using hY
          have hYr := norm_levelKappaRelDisp_le hρ hdw_range hdw_cont hb haw x' A
          have hr'01 := deriv_liftedDenom_mem_Icc haw M_x'
          have hdist : ‖(Y - x') - r'_x' • Yrel_x'‖ ≤ 2 * ρ := by
            calc ‖(Y - x') - r'_x' • Yrel_x'‖ ≤ ‖Y - x'‖ + ‖r'_x' • Yrel_x'‖ := norm_sub_le _ _
              _ = ‖Y - x'‖ + r'_x' * ‖Yrel_x'‖ := by rw [norm_smul, Real.norm_of_nonneg hr'01.1]
              _ ≤ ρ + 1 * ρ := by nlinarith [norm_nonneg Yrel_x']
              _ = 2 * ρ := by ring
          exact mul_le_mul (by
            calc d_w Y A * ‖fderiv ℝ (windowCutoffVec ρ) (Y - x')‖ ≤ 1 * M₁ :=
                  mul_le_mul (hdw_range Y A).2 (hW_fd_bd _) (norm_nonneg _) zero_le_one
              _ = M₁ := one_mul M₁) hdist (norm_nonneg _) hM₁
        · rw [Set.indicator_of_notMem hY]
          have hgt : ρ < ‖Y - x'‖ := by simpa [Bx', Metric.mem_closedBall, dist_eq_norm] using hY
          have hev : windowCutoffVec ρ =ᶠ[𝓝 (Y - x')] fun _ => (0 : ℝ) := by
            filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with w hw
            exact hW_supp w hw
          dsimp only [fI]; rw [hev.fderiv_eq, fderiv_const_apply (0 : ℝ), smul_zero]
          have h0 : ((0 : Vec3 →L[ℝ] ℝ).smulRight ((Y - x') - r'_x' • Yrel_x')) = (0 : Vec3 →L[ℝ] Vec3) := by
            ext v; simp
          rw [h0, norm_zero]
      rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
        show volume.real Bx' = V_ρ by simp [Bx', V_ρ, Measure.real, Measure.addHaar_closedBall_center]] at h2
      exact h1.trans (h2.trans_eq (by ring))
    have hI_diff : ‖(∫ Y : Vec3, fI x Y) - (∫ Y : Vec3, fI x' Y)‖ ≤ L_I * ‖x - x'‖ := by
      rw [← integral_sub (hint_fI x) (hint_fI x')]
      set B₁ := Metric.closedBall x (ρ + 1)
      have hB₁_fin : volume B₁ ≠ ⊤ := (measure_closedBall_lt_top (x := x) (r := ρ + 1)).ne
      have h1 := norm_integral_le_integral_norm (μ := volume) (fun Y => fI x Y - fI x' Y)
      set C_pt : ℝ := (L₁ * (2 * ρ) + M₁ * (1 + (smoothTransitionDerivBound / a_w) * B_M' * ρ + (1 + C_Mmat))) * ‖x - x'‖
      have h2 : ∫ Y : Vec3, ‖fI x Y - fI x' Y‖ ≤ ∫ Y : Vec3, B₁.indicator (fun _ => C_pt) Y := by
        refine integral_mono ((hint_fI x).sub (hint_fI x')).norm
          ((integrableOn_const hB₁_fin).integrable_indicator measurableSet_closedBall) fun Y => ?_
        by_cases hY : Y ∈ B₁
        · rw [Set.indicator_of_mem hY]
          exact norm_smulRight_window_diff_le hρ hM₁ hL₁ (by positivity) (by positivity)
            (hdw_range Y A) hW_supp hW_fd_bd hW_fd_lip
            (deriv_liftedDenom_mem_Icc haw M_x) (deriv_liftedDenom_mem_Icc haw M_x')
            (norm_levelKappaRelDisp_le hρ hdw_range hdw_cont hb haw x A)
            (norm_levelKappaRelDisp_le hρ hdw_range hdw_cont hb haw x' A)
            hr'_diff hYrel_lip
        · rw [Set.indicator_of_notMem hY]
          have hYx : ρ + 1 < ‖Y - x‖ := by simpa [B₁, Metric.mem_closedBall, dist_eq_norm] using hY
          have hYx' : ρ < ‖Y - x'‖ := by
            have htri : ‖Y - x‖ ≤ ‖Y - x'‖ + ‖x' - x‖ := by
              have := norm_add_le (Y - x') (x' - x); simpa [sub_add_sub_cancel] using this
            rw [norm_sub_rev x' x] at htri; linarith
          have hfIx0 : fI x Y = 0 := by
            have hev : windowCutoffVec ρ =ᶠ[𝓝 (Y - x)] fun _ => (0 : ℝ) := by
              filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (by linarith : ρ < ‖Y - x‖)] with w hw
              exact hW_supp w hw
            dsimp only [fI]; rw [hev.fderiv_eq, fderiv_const_apply (0 : ℝ), smul_zero]; ext u; simp
          have hfIx'0 : fI x' Y = 0 := by
            have hev : windowCutoffVec ρ =ᶠ[𝓝 (Y - x')] fun _ => (0 : ℝ) := by
              filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hYx'] with w hw
              exact hW_supp w hw
            dsimp only [fI]; rw [hev.fderiv_eq, fderiv_const_apply (0 : ℝ), smul_zero]; ext u; simp
          rw [hfIx0, hfIx'0, sub_self, norm_zero]
      rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
        show volume.real B₁ = V₁ by simp [B₁, V₁, Measure.real, Measure.addHaar_closedBall_center]] at h2
      exact h1.trans (h2.trans_eq (by dsimp only [L_I, C_pt]; ring))
    -- Combine scalar part and integral part
    have hmat_split : levelKappaCouplingMat ρ d_w b a_w x A - levelKappaCouplingMat ρ d_w b a_w x' A =
        (((1 - M_x / r_x) - (1 - M_x' / r_x')) • ContinuousLinearMap.id ℝ Vec3) -
        ((r_x⁻¹ - r_x'⁻¹) * (b ^ 3)⁻¹) • (∫ Y : Vec3, fI x' Y) -
        (r_x⁻¹ * (b ^ 3)⁻¹) • ((∫ Y : Vec3, fI x Y) - (∫ Y : Vec3, fI x' Y)) := by
      change (((1 - M_x / r_x) • ContinuousLinearMap.id ℝ Vec3) - (r_x⁻¹ * (b ^ 3)⁻¹) • (∫ Y : Vec3, fI x Y)) -
        (((1 - M_x' / r_x') • ContinuousLinearMap.id ℝ Vec3) - (r_x'⁻¹ * (b ^ 3)⁻¹) • (∫ Y : Vec3, fI x' Y)) = _
      ext v i
      simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul]
      ring
    rw [hmat_split]
    have ht1 : ‖((1 - M_x / r_x) - (1 - M_x' / r_x')) • ContinuousLinearMap.id ℝ Vec3‖ ≤
        (a_w⁻¹ * B_M' + a_w⁻¹ ^ 2 * B_M' * (V_ρ / b ^ 3)) * ‖x - x'‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul hscal_diff ContinuousLinearMap.norm_id_le (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
    have ht2 : ‖((r_x⁻¹ - r_x'⁻¹) * (b ^ 3)⁻¹) • (∫ Y : Vec3, fI x' Y)‖ ≤
        a_w⁻¹ ^ 2 * B_M' * (b ^ 3)⁻¹ * (M₁ * (2 * ρ) * V_ρ) * ‖x - x'‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 (pow_pos hb 3))]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right hinv_diff (inv_nonneg.2 (pow_nonneg hb.le 3)))
        hIx'_bd (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have ht3 : ‖(r_x⁻¹ * (b ^ 3)⁻¹) • ((∫ Y : Vec3, fI x Y) - (∫ Y : Vec3, fI x' Y))‖ ≤
        a_w⁻¹ * (b ^ 3)⁻¹ * L_I * ‖x - x'‖ := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 hrx_pos.le) (inv_nonneg.2 (pow_nonneg hb.le 3)))]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right (inv_anti₀ haw hrx_ge) (inv_nonneg.2 (pow_nonneg hb.le 3)))
        hI_diff (norm_nonneg _) (by positivity)).trans_eq (by ring)
    calc ‖(((1 - M_x / r_x) - (1 - M_x' / r_x')) • ContinuousLinearMap.id ℝ Vec3) -
          ((r_x⁻¹ - r_x'⁻¹) * (b ^ 3)⁻¹) • (∫ Y : Vec3, fI x' Y) -
          (r_x⁻¹ * (b ^ 3)⁻¹) • ((∫ Y : Vec3, fI x Y) - (∫ Y : Vec3, fI x' Y))‖
        ≤ ‖(((1 - M_x / r_x) - (1 - M_x' / r_x')) • ContinuousLinearMap.id ℝ Vec3) -
            ((r_x⁻¹ - r_x'⁻¹) * (b ^ 3)⁻¹) • (∫ Y : Vec3, fI x' Y)‖ +
          ‖(r_x⁻¹ * (b ^ 3)⁻¹) • ((∫ Y : Vec3, fI x Y) - (∫ Y : Vec3, fI x' Y))‖ := norm_sub_le _ _
      _ ≤ (‖((1 - M_x / r_x) - (1 - M_x' / r_x')) • ContinuousLinearMap.id ℝ Vec3‖ +
            ‖((r_x⁻¹ - r_x'⁻¹) * (b ^ 3)⁻¹) • (∫ Y : Vec3, fI x' Y)‖) +
          ‖(r_x⁻¹ * (b ^ 3)⁻¹) • ((∫ Y : Vec3, fI x Y) - (∫ Y : Vec3, fI x' Y))‖ :=
            add_le_add_left (norm_sub_le _ _) _
      _ ≤ L_local * ‖x - x'‖ := by dsimp only [L_local]; linarith
      _ ≤ max L_local (2 * C_Mmat) * ‖x - x'‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)

/-- Joint continuity of `(x, A) ↦ levelKappaCouplingMat ρ d_w b a_w x A` and
`(x, A) ↦ levelKappaPartAGrad ρ d_w v_dw b a_w x A μ` on `Vec3 × RealFieldL2`. -/
private lemma continuous_levelKappa_partials {ρ b a_w M_vd : ℝ}
    (hρ : 0 < ρ) (hb : 0 < b) (haw : 0 < a_w) (_hMvd : 0 ≤ M_vd)
    {d_w : Vec3 → RealFieldL2 → ℝ} {v_dw : Vec3 → RealFieldL2 → RealFieldL2}
    (hdw_range : ∀ Y A, 0 ≤ d_w Y A ∧ d_w Y A ≤ 1)
    (hdw_cont : Continuous (fun p : Vec3 × RealFieldL2 => d_w p.1 p.2))
    (hv_cont : Continuous (fun p : Vec3 × RealFieldL2 => v_dw p.1 p.2))
    (hv_bd : ∀ Y A, ‖v_dw Y A‖ ≤ M_vd) (μ : Fin 3) :
    Continuous (fun p : Vec3 × RealFieldL2 => levelKappaCouplingMat ρ d_w b a_w p.1 p.2) ∧
    Continuous (fun p : Vec3 × RealFieldL2 => levelKappaPartAGrad ρ d_w v_dw b a_w p.1 p.2 μ) := by
  have hW_c2 : ContDiff ℝ 2 (windowCutoffVec ρ) := windowCutoffVec_contDiff hρ (n := 2)
  have hW_supp : ∀ v : Vec3, ρ < ‖v‖ → windowCutoffVec ρ v = 0 := fun v hv => windowProfile_eq_zero hρ hv.le
  set B₀ : Set Vec3 := Metric.closedBall (0 : Vec3) ρ
  have hB₀_fin : volume B₀ ≠ ⊤ := (measure_closedBall_lt_top (x := (0 : Vec3)) (r := ρ)).ne
  -- Shift `Y = u + x` so every integral is over the fixed compact ball `B₀ = closedBall 0 ρ`
  have hshift_int : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f : Vec3 → E), (∀ u, ρ < ‖u‖ → f u = 0) →
      ∀ (x : Vec3), ∫ Y : Vec3, f (Y - x) = ∫ u in B₀, f u := fun f hf x => by
    have h1 : ∫ Y : Vec3, f (Y - x) = ∫ u : Vec3, f u := by
      have hmp := MeasureTheory.measurePreserving_sub_right (volume : Measure Vec3) x
      have hemb : MeasurableEmbedding (fun Y : Vec3 => Y - x) := (Homeomorph.subRight x).measurableEmbedding
      exact hmp.integral_comp hemb f
    rw [h1, ← integral_indicator measurableSet_closedBall]
    congr 1; funext u; by_cases hu : u ∈ B₀
    · rw [Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu, hf u (by simpa [B₀, Metric.mem_closedBall, dist_zero_right] using hu)]
  -- 1. Continuity of `M(x; A)` and `Y_rel(x; A)`
  have hM_cont : Continuous (fun p : Vec3 × RealFieldL2 => levelKappaMass (windowProfile ρ) d_w b p.1 p.2) := by
    have hfn : (fun p : Vec3 × RealFieldL2 => levelKappaMass (windowProfile ρ) d_w b p.1 p.2) =
        fun p => (b ^ 3)⁻¹ * ∫ u in B₀, windowCutoffVec ρ u * d_w (u + p.1) p.2 := by
      funext p; unfold levelKappaMass; congr 1
      have hsub : (fun Y : Vec3 => windowProfile ρ ‖Y - p.1‖ * d_w Y p.2) =
          fun Y => windowCutoffVec ρ (Y - p.1) * d_w ((Y - p.1) + p.1) p.2 := by
        funext Y; simp [windowCutoffVec, sub_add_cancel]
      rw [hsub]
      exact hshift_int (E := ℝ) (fun u => windowCutoffVec ρ u * d_w (u + p.1) p.2)
        (fun u hu => by rw [hW_supp u hu, zero_mul]) p.1
    rw [hfn]
    refine continuous_const.mul
      (continuous_setIntegral_of_dominated_const hB₀_fin
        (F := fun (p : Vec3 × RealFieldL2) (u : Vec3) => windowCutoffVec ρ u * d_w (u + p.1) p.2) (C := 1)
        (fun p => (hW_c2.continuous.mul
          (continuous_comp_prod (F := d_w) hdw_cont (continuous_id.add continuous_const) continuous_const)).aestronglyMeasurable)
        (fun p => ae_of_all _ fun u => by
          dsimp only [windowCutoffVec]
          rw [Real.norm_of_nonneg (mul_nonneg (windowProfile_mem_Icc ρ _).1 (hdw_range _ _).1)]
          calc windowProfile ρ ‖u‖ * d_w (u + p.1) p.2 ≤ 1 * 1 :=
                mul_le_mul (windowProfile_mem_Icc ρ _).2 (hdw_range _ _).2 (hdw_range _ _).1 zero_le_one
            _ = 1 := one_mul 1)
        (fun u => continuous_const.mul
          (continuous_comp_prod (F := d_w) hdw_cont (continuous_const.add continuous_fst) continuous_snd)))
  have hN_cont : Continuous (fun p : Vec3 × RealFieldL2 => levelKappaNum ρ d_w b p.1 p.2) := by
    have hfn : (fun p : Vec3 × RealFieldL2 => levelKappaNum ρ d_w b p.1 p.2) =
        fun p => (b ^ 3)⁻¹ • ∫ u in B₀, (windowCutoffVec ρ u * d_w (u + p.1) p.2) • u := by
      funext p; unfold levelKappaNum; congr 1
      have hsub : (fun Y : Vec3 => (windowCutoffVec ρ (Y - p.1) * d_w Y p.2) • (Y - p.1)) =
          fun Y => (windowCutoffVec ρ (Y - p.1) * d_w ((Y - p.1) + p.1) p.2) • (Y - p.1) := by
        funext Y; simp [sub_add_cancel]
      rw [hsub]
      exact hshift_int (E := Vec3) (fun u => (windowCutoffVec ρ u * d_w (u + p.1) p.2) • u)
        (fun u hu => by rw [hW_supp u hu, zero_mul, zero_smul]) p.1
    rw [hfn]
    refine Continuous.const_smul
      (continuous_setIntegral_of_dominated_const hB₀_fin
        (F := fun (p : Vec3 × RealFieldL2) (u : Vec3) => (windowCutoffVec ρ u * d_w (u + p.1) p.2) • u) (C := ρ)
        (fun p => ((hW_c2.continuous.mul
          (continuous_comp_prod (F := d_w) hdw_cont (continuous_id.add continuous_const) continuous_const)).smul
            continuous_id).aestronglyMeasurable)
        (fun p => ae_restrict_of_forall_mem measurableSet_closedBall fun u hu => by
          dsimp only [windowCutoffVec]
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (windowProfile_mem_Icc ρ _).1 (hdw_range _ _).1)]
          have hu_le : ‖u‖ ≤ ρ := by simpa [B₀, Metric.mem_closedBall, dist_zero_right] using hu
          calc windowProfile ρ ‖u‖ * d_w (u + p.1) p.2 * ‖u‖ ≤ (1 * 1) * ρ :=
                mul_le_mul (mul_le_mul (windowProfile_mem_Icc ρ _).2 (hdw_range _ _).2 (hdw_range _ _).1 zero_le_one)
                  hu_le (norm_nonneg u) (by norm_num)
            _ = ρ := by ring)
        (fun u => (continuous_const.mul
          (continuous_comp_prod (F := d_w) hdw_cont (continuous_const.add continuous_fst) continuous_snd)).smul
            continuous_const)) (b ^ 3)⁻¹
  have hr_cont : Continuous (fun p : Vec3 × RealFieldL2 =>
      liftedDenom a_w (levelKappaMass (windowProfile ρ) d_w b p.1 p.2)) := by
    have h1 : ContDiff ℝ 1 (liftedDenom a_w) := by
      unfold liftedDenom; exact contDiff_const.mul (liftedDenomUnit_contDiff.comp (contDiff_id.div_const a_w))
    exact h1.continuous.comp hM_cont
  have hr_ne : ∀ p : Vec3 × RealFieldL2,
      liftedDenom a_w (levelKappaMass (windowProfile ρ) d_w b p.1 p.2) ≠ 0 := fun p =>
    (liftedDenom_pos haw (levelKappaMass_nonneg ρ (fun Y A => (hdw_range Y A).1) hb p.1 p.2)).ne'
  have hr'_cont : Continuous (fun p : Vec3 × RealFieldL2 =>
      deriv (liftedDenom a_w) (levelKappaMass (windowProfile ρ) d_w b p.1 p.2)) := by
    have heq : deriv (liftedDenom a_w) = fun t => liftedSlope (t / a_w) := funext (deriv_liftedDenom_eq haw)
    rw [heq]; exact (liftedSlope_continuous.comp (continuous_id.div_const a_w)).comp hM_cont
  have hYrel_cont : Continuous (fun p : Vec3 × RealFieldL2 =>
      levelKappaRelDisp (windowProfile ρ) d_w b a_w p.1 p.2) := by
    have hfn : (fun p : Vec3 × RealFieldL2 => levelKappaRelDisp (windowProfile ρ) d_w b a_w p.1 p.2) =
        fun p => (liftedDenom a_w (levelKappaMass (windowProfile ρ) d_w b p.1 p.2))⁻¹ •
          levelKappaNum ρ d_w b p.1 p.2 := by
      funext p; simp [levelKappaRelDisp, levelKappaNum, windowCutoffVec]
    rw [hfn]; exact (hr_cont.inv₀ hr_ne).smul hN_cont
  constructor
  · -- Continuity of `levelKappaCouplingMat`
    have hI_cont : Continuous (fun p : Vec3 × RealFieldL2 =>
        ∫ Y : Vec3, (d_w Y p.2 • fderiv ℝ (windowCutoffVec ρ) (Y - p.1)).smulRight
          ((Y - p.1) - deriv (liftedDenom a_w) (levelKappaMass (windowProfile ρ) d_w b p.1 p.2) •
            levelKappaRelDisp (windowProfile ρ) d_w b a_w p.1 p.2)) := by
      have hfn : (fun p : Vec3 × RealFieldL2 =>
          ∫ Y : Vec3, (d_w Y p.2 • fderiv ℝ (windowCutoffVec ρ) (Y - p.1)).smulRight
            ((Y - p.1) - deriv (liftedDenom a_w) (levelKappaMass (windowProfile ρ) d_w b p.1 p.2) •
              levelKappaRelDisp (windowProfile ρ) d_w b a_w p.1 p.2)) =
          fun p => ∫ u in B₀, (d_w (u + p.1) p.2 • fderiv ℝ (windowCutoffVec ρ) u).smulRight
            (u - deriv (liftedDenom a_w) (levelKappaMass (windowProfile ρ) d_w b p.1 p.2) •
              levelKappaRelDisp (windowProfile ρ) d_w b a_w p.1 p.2) := by
        funext p
        have hsub : (fun Y : Vec3 => (d_w Y p.2 • fderiv ℝ (windowCutoffVec ρ) (Y - p.1)).smulRight
              ((Y - p.1) - deriv (liftedDenom a_w) (levelKappaMass (windowProfile ρ) d_w b p.1 p.2) •
                levelKappaRelDisp (windowProfile ρ) d_w b a_w p.1 p.2)) =
            fun Y => (d_w ((Y - p.1) + p.1) p.2 • fderiv ℝ (windowCutoffVec ρ) (Y - p.1)).smulRight
              ((Y - p.1) - deriv (liftedDenom a_w) (levelKappaMass (windowProfile ρ) d_w b p.1 p.2) •
                levelKappaRelDisp (windowProfile ρ) d_w b a_w p.1 p.2) := by
          funext Y; simp [sub_add_cancel]
        rw [hsub]
        exact hshift_int (E := Vec3 →L[ℝ] Vec3)
          (fun u => (d_w (u + p.1) p.2 • fderiv ℝ (windowCutoffVec ρ) u).smulRight
            (u - deriv (liftedDenom a_w) (levelKappaMass (windowProfile ρ) d_w b p.1 p.2) •
              levelKappaRelDisp (windowProfile ρ) d_w b a_w p.1 p.2))
          (fun u hu => by
            have hev : windowCutoffVec ρ =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
              filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hu] with w hw
              exact hW_supp w hw
            rw [hev.fderiv_eq, fderiv_const_apply (0 : ℝ), smul_zero]; ext v; simp)
          p.1
      rw [hfn]
      set K_bd : ℝ := (2 * smoothTransitionDerivBound / ρ) * (2 * ρ)
      exact continuous_setIntegral_of_dominated_const hB₀_fin
        (F := fun (p : Vec3 × RealFieldL2) (u : Vec3) =>
          (d_w (u + p.1) p.2 • fderiv ℝ (windowCutoffVec ρ) u).smulRight
            (u - deriv (liftedDenom a_w) (levelKappaMass (windowProfile ρ) d_w b p.1 p.2) •
              levelKappaRelDisp (windowProfile ρ) d_w b a_w p.1 p.2))
        (C := K_bd)
        (fun p => (continuous_smulRight
          ((continuous_comp_prod (F := d_w) hdw_cont (continuous_id.add continuous_const) continuous_const).smul
            (hW_c2.continuous_fderiv (by decide)))
          (continuous_id.sub continuous_const)).aestronglyMeasurable)
        (fun p => ae_restrict_of_forall_mem measurableSet_closedBall fun u hu => by
          rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_of_nonneg (hdw_range _ _).1]
          have hu_le : ‖u‖ ≤ ρ := by simpa [B₀, Metric.mem_closedBall, dist_zero_right] using hu
          have hYr := norm_levelKappaRelDisp_le hρ hdw_range
            (fun A => continuous_prod_left (F := d_w) hdw_cont A) hb haw p.1 p.2
          have hr'01 := deriv_liftedDenom_mem_Icc haw (levelKappaMass (windowProfile ρ) d_w b p.1 p.2)
          have hdist : ‖u - deriv (liftedDenom a_w) (levelKappaMass (windowProfile ρ) d_w b p.1 p.2) •
              levelKappaRelDisp (windowProfile ρ) d_w b a_w p.1 p.2‖ ≤ 2 * ρ := by
            calc _ ≤ ‖u‖ + ‖deriv (liftedDenom a_w) _ • levelKappaRelDisp (windowProfile ρ) d_w b a_w p.1 p.2‖ :=
                  norm_sub_le _ _
              _ = ‖u‖ + deriv (liftedDenom a_w) _ * ‖levelKappaRelDisp (windowProfile ρ) d_w b a_w p.1 p.2‖ := by
                  rw [norm_smul, Real.norm_of_nonneg hr'01.1]
              _ ≤ ρ + 1 * ρ := by nlinarith [norm_nonneg (levelKappaRelDisp (windowProfile ρ) d_w b a_w p.1 p.2)]
              _ = 2 * ρ := by ring
          have hfd_le : d_w (u + p.1) p.2 * ‖fderiv ℝ (windowCutoffVec ρ) u‖ ≤ 2 * smoothTransitionDerivBound / ρ := by
            calc _ ≤ 1 * (2 * smoothTransitionDerivBound / ρ) :=
                  mul_le_mul (hdw_range _ _).2 (windowCutoffVec_fderiv_bound hρ u) (norm_nonneg _) zero_le_one
              _ = _ := one_mul _
          exact mul_le_mul hfd_le hdist (norm_nonneg _)
            (by have := smoothTransitionDerivBound_pos.le; positivity))
        (fun u => continuous_smulRight
          ((continuous_comp_prod (F := d_w) hdw_cont (continuous_const.add continuous_fst) continuous_snd).smul
            continuous_const)
          (continuous_const.sub (hr'_cont.smul hYrel_cont)))
    unfold levelKappaCouplingMat
    exact ((continuous_const.sub (hM_cont.div hr_cont hr_ne)).smul continuous_const).sub
      (((hr_cont.inv₀ hr_ne).mul continuous_const).smul hI_cont)
  · -- Continuity of `levelKappaPartAGrad`
    have hI_cont : Continuous (fun p : Vec3 × RealFieldL2 =>
        ∫ Y : Vec3, (windowCutoffVec ρ (Y - p.1) *
          ((Y - p.1).ofLp μ - deriv (liftedDenom a_w) (levelKappaMass (windowProfile ρ) d_w b p.1 p.2) *
            (levelKappaRelDisp (windowProfile ρ) d_w b a_w p.1 p.2).ofLp μ)) • v_dw Y p.2) := by
      have hfn : (fun p : Vec3 × RealFieldL2 =>
          ∫ Y : Vec3, (windowCutoffVec ρ (Y - p.1) *
            ((Y - p.1).ofLp μ - deriv (liftedDenom a_w) (levelKappaMass (windowProfile ρ) d_w b p.1 p.2) *
              (levelKappaRelDisp (windowProfile ρ) d_w b a_w p.1 p.2).ofLp μ)) • v_dw Y p.2) =
          fun p => ∫ u in B₀, (windowCutoffVec ρ u *
            (u.ofLp μ - deriv (liftedDenom a_w) (levelKappaMass (windowProfile ρ) d_w b p.1 p.2) *
              (levelKappaRelDisp (windowProfile ρ) d_w b a_w p.1 p.2).ofLp μ)) • v_dw (u + p.1) p.2 := by
        funext p
        have hsub : (fun Y : Vec3 => (windowCutoffVec ρ (Y - p.1) *
              ((Y - p.1).ofLp μ - deriv (liftedDenom a_w) (levelKappaMass (windowProfile ρ) d_w b p.1 p.2) *
                (levelKappaRelDisp (windowProfile ρ) d_w b a_w p.1 p.2).ofLp μ)) • v_dw Y p.2) =
            fun Y => (windowCutoffVec ρ (Y - p.1) *
              ((Y - p.1).ofLp μ - deriv (liftedDenom a_w) (levelKappaMass (windowProfile ρ) d_w b p.1 p.2) *
                (levelKappaRelDisp (windowProfile ρ) d_w b a_w p.1 p.2).ofLp μ)) • v_dw ((Y - p.1) + p.1) p.2 := by
          funext Y; simp [sub_add_cancel]
        rw [hsub]
        exact hshift_int (E := RealFieldL2)
          (fun u => (windowCutoffVec ρ u *
            (u.ofLp μ - deriv (liftedDenom a_w) (levelKappaMass (windowProfile ρ) d_w b p.1 p.2) *
              (levelKappaRelDisp (windowProfile ρ) d_w b a_w p.1 p.2).ofLp μ)) • v_dw (u + p.1) p.2)
          (fun u hu => by rw [hW_supp u hu, zero_mul, zero_smul]) p.1
      rw [hfn]
      let projμ : Vec3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) μ
      exact continuous_setIntegral_of_dominated_const hB₀_fin
        (F := fun (p : Vec3 × RealFieldL2) (u : Vec3) => (windowCutoffVec ρ u *
          (u.ofLp μ - deriv (liftedDenom a_w) (levelKappaMass (windowProfile ρ) d_w b p.1 p.2) *
            (levelKappaRelDisp (windowProfile ρ) d_w b a_w p.1 p.2).ofLp μ)) • v_dw (u + p.1) p.2)
        (C := (2 * ρ) * M_vd)
        (fun p => ((hW_c2.continuous.mul ((projμ.continuous).sub continuous_const)).smul
          (continuous_comp_prod (F := v_dw) hv_cont (continuous_id.add continuous_const) continuous_const)).aestronglyMeasurable)
        (fun p => ae_restrict_of_forall_mem measurableSet_closedBall fun u hu => by
          dsimp only [windowCutoffVec]
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (windowProfile_mem_Icc ρ _).1]
          have hu_le : |u.ofLp μ| ≤ ρ :=
            le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u μ)
              (by simpa [B₀, Metric.mem_closedBall, dist_zero_right] using hu)
          have hYr : |(levelKappaRelDisp (windowProfile ρ) d_w b a_w p.1 p.2).ofLp μ| ≤ ρ :=
            le_trans (by simpa [Real.norm_eq_abs] using
                PiLp.norm_apply_le (levelKappaRelDisp (windowProfile ρ) d_w b a_w p.1 p.2) μ)
              (norm_levelKappaRelDisp_le hρ hdw_range
                (fun A => continuous_prod_left (F := d_w) hdw_cont A) hb haw p.1 p.2)
          set M_p := levelKappaMass (windowProfile ρ) d_w b p.1 p.2
          have hr'01 := deriv_liftedDenom_mem_Icc haw M_p
          have hdiff : |u.ofLp μ - deriv (liftedDenom a_w) M_p *
              (levelKappaRelDisp (windowProfile ρ) d_w b a_w p.1 p.2).ofLp μ| ≤ 2 * ρ := by
            calc |u.ofLp μ - deriv (liftedDenom a_w) M_p * (levelKappaRelDisp (windowProfile ρ) d_w b a_w p.1 p.2).ofLp μ|
                ≤ |u.ofLp μ| + |deriv (liftedDenom a_w) M_p * (levelKappaRelDisp (windowProfile ρ) d_w b a_w p.1 p.2).ofLp μ| :=
                  abs_sub _ _
              _ = |u.ofLp μ| + deriv (liftedDenom a_w) M_p * |(levelKappaRelDisp (windowProfile ρ) d_w b a_w p.1 p.2).ofLp μ| := by
                  rw [abs_mul, abs_of_nonneg hr'01.1]
              _ ≤ ρ + 1 * ρ := by nlinarith [abs_nonneg (levelKappaRelDisp (windowProfile ρ) d_w b a_w p.1 p.2).ofLp μ]
              _ = 2 * ρ := by ring
          calc windowProfile ρ ‖u‖ * |u.ofLp μ - deriv (liftedDenom a_w) (levelKappaMass (windowProfile ρ) d_w b p.1 p.2) *
                  (levelKappaRelDisp (windowProfile ρ) d_w b a_w p.1 p.2).ofLp μ| * ‖v_dw (u + p.1) p.2‖
              ≤ (1 * (2 * ρ)) * M_vd :=
                mul_le_mul (mul_le_mul (windowProfile_mem_Icc ρ _).2 hdiff (abs_nonneg _) zero_le_one)
                  (hv_bd _ _) (norm_nonneg _) (by positivity)
            _ = 2 * ρ * M_vd := by ring)
        (fun u => (continuous_const.mul (continuous_const.sub (hr'_cont.mul (projμ.continuous.comp hYrel_cont)))).smul
          (continuous_comp_prod (F := v_dw) hv_cont (continuous_const.add continuous_fst) continuous_snd))
    unfold levelKappaPartAGrad
    exact ((hr_cont.inv₀ hr_ne).mul continuous_const).smul hI_cont

/-- Uniform global norm bound on the part `(a)` Riesz gradient `levelKappaPartAGrad`. -/
lemma norm_levelKappaPartAGrad_le {ρ b a_w M_vd : ℝ}
    (hρ : 0 < ρ) (hb : 0 < b) (haw : 0 < a_w) (_hMvd : 0 ≤ M_vd)
    {d_w : Vec3 → RealFieldL2 → ℝ} {v_dw : Vec3 → RealFieldL2 → RealFieldL2}
    (hdw_range : ∀ Y A, 0 ≤ d_w Y A ∧ d_w Y A ≤ 1)
    (hhdw_c : ∀ A, Continuous (fun Y => d_w Y A))
    (hv_cY : ∀ A, Continuous (fun Y => v_dw Y A))
    (hv_bd : ∀ Y A, ‖v_dw Y A‖ ≤ M_vd)
    (x : Vec3) (A : RealFieldL2) (μ : Fin 3) :
    ‖levelKappaPartAGrad ρ d_w v_dw b a_w x A μ‖ ≤
      a_w⁻¹ * (b ^ 3)⁻¹ * (2 * ρ * M_vd * volume.real (Metric.closedBall (0 : Vec3) ρ)) := by
  let projμ : Vec3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) μ
  dsimp only [levelKappaPartAGrad]
  set M := levelKappaMass (windowProfile ρ) d_w b x A
  have hM_nn : 0 ≤ M := levelKappaMass_nonneg ρ (fun Y B => (hdw_range Y B).1) hb x A
  have hr_pos : 0 < liftedDenom a_w M := liftedDenom_pos haw hM_nn
  have hr_ge : a_w ≤ liftedDenom a_w M := a_le_liftedDenom haw hM_nn
  have hr'01 := deriv_liftedDenom_mem_Icc haw M
  have hYr : |(levelKappaRelDisp (windowProfile ρ) d_w b a_w x A).ofLp μ| ≤ ρ :=
    le_trans (by simpa [Real.norm_eq_abs] using
        PiLp.norm_apply_le (levelKappaRelDisp (windowProfile ρ) d_w b a_w x A) μ)
      (norm_levelKappaRelDisp_le hρ hdw_range hhdw_c hb haw x A)
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 hr_pos.le) (inv_nonneg.2 (pow_nonneg hb.le 3)))]
  set Bx := Metric.closedBall x ρ
  have hBx_fin : volume Bx ≠ ⊤ := (measure_closedBall_lt_top (x := x) (r := ρ)).ne
  have hW_c0 : Continuous (windowCutoffVec ρ) := (windowCutoffVec_contDiff hρ (n := 0)).continuous
  have hint : Integrable (fun Y : Vec3 => (windowCutoffVec ρ (Y - x) *
      ((Y - x).ofLp μ - deriv (liftedDenom a_w) M *
        (levelKappaRelDisp (windowProfile ρ) d_w b a_w x A).ofLp μ)) • v_dw Y A) volume := by
    have hio : IntegrableOn (fun Y : Vec3 => (windowCutoffVec ρ (Y - x) *
        ((Y - x).ofLp μ - deriv (liftedDenom a_w) M *
          (levelKappaRelDisp (windowProfile ρ) d_w b a_w x A).ofLp μ)) • v_dw Y A) Bx volume :=
      (((hW_c0.comp (continuous_id.sub continuous_const)).mul
        ((projμ.continuous.comp (continuous_id.sub continuous_const)).sub continuous_const)).smul
        (hv_cY A)).continuousOn.integrableOn_compact (isCompact_closedBall x ρ)
    have heq : (fun Y : Vec3 => (windowCutoffVec ρ (Y - x) *
        ((Y - x).ofLp μ - deriv (liftedDenom a_w) M *
          (levelKappaRelDisp (windowProfile ρ) d_w b a_w x A).ofLp μ)) • v_dw Y A) =
        Bx.indicator (fun Y => (windowCutoffVec ρ (Y - x) *
          ((Y - x).ofLp μ - deriv (liftedDenom a_w) M *
            (levelKappaRelDisp (windowProfile ρ) d_w b a_w x A).ofLp μ)) • v_dw Y A) := by
      funext Y; by_cases hY : Y ∈ Bx
      · rw [Set.indicator_of_mem hY]
      · rw [Set.indicator_of_notMem hY]
        dsimp only [windowCutoffVec]
        rw [windowProfile_eq_zero hρ (by simpa [Bx, Metric.mem_closedBall, dist_eq_norm] using hY : ρ < ‖Y - x‖).le,
          zero_mul, zero_smul]
    rw [heq]; exact hio.integrable_indicator measurableSet_closedBall
  have h1 := norm_integral_le_integral_norm (μ := volume)
    (fun Y : Vec3 => (windowCutoffVec ρ (Y - x) *
      ((Y - x).ofLp μ - deriv (liftedDenom a_w) M *
        (levelKappaRelDisp (windowProfile ρ) d_w b a_w x A).ofLp μ)) • v_dw Y A)
  have h2 : ∫ Y : Vec3, ‖(windowCutoffVec ρ (Y - x) *
      ((Y - x).ofLp μ - deriv (liftedDenom a_w) M *
        (levelKappaRelDisp (windowProfile ρ) d_w b a_w x A).ofLp μ)) • v_dw Y A‖ ≤
      ∫ Y : Vec3, Bx.indicator (fun _ => 2 * ρ * M_vd) Y := by
    refine integral_mono hint.norm ((integrableOn_const hBx_fin).integrable_indicator measurableSet_closedBall) fun Y => ?_
    by_cases hY : Y ∈ Bx
    · rw [Set.indicator_of_mem hY]
      dsimp only [windowCutoffVec]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (windowProfile_mem_Icc ρ _).1]
      have hY_le : |(Y - x).ofLp μ| ≤ ρ :=
        le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Y - x) μ)
          (by simpa [Bx, Metric.mem_closedBall, dist_eq_norm] using hY)
      have hdiff : |(Y - x).ofLp μ - deriv (liftedDenom a_w) M *
          (levelKappaRelDisp (windowProfile ρ) d_w b a_w x A).ofLp μ| ≤ 2 * ρ := by
        calc _ ≤ |(Y - x).ofLp μ| + |deriv (liftedDenom a_w) M *
              (levelKappaRelDisp (windowProfile ρ) d_w b a_w x A).ofLp μ| := abs_sub _ _
          _ = |(Y - x).ofLp μ| + deriv (liftedDenom a_w) M *
              |(levelKappaRelDisp (windowProfile ρ) d_w b a_w x A).ofLp μ| := by
              rw [abs_mul, abs_of_nonneg hr'01.1]
          _ ≤ ρ + 1 * ρ := by nlinarith [abs_nonneg (levelKappaRelDisp (windowProfile ρ) d_w b a_w x A).ofLp μ]
          _ = 2 * ρ := by ring
      calc windowProfile ρ ‖Y - x‖ * |(Y - x).ofLp μ - _| * ‖v_dw Y A‖
          ≤ (1 * (2 * ρ)) * M_vd :=
            mul_le_mul (mul_le_mul (windowProfile_mem_Icc ρ _).2 hdiff (abs_nonneg _) zero_le_one)
              (hv_bd Y A) (norm_nonneg _) (by positivity)
        _ = 2 * ρ * M_vd := by ring
    · rw [Set.indicator_of_notMem hY]
      dsimp only [windowCutoffVec]
      rw [windowProfile_eq_zero hρ (by simpa [Bx, Metric.mem_closedBall, dist_eq_norm] using hY : ρ < ‖Y - x‖).le,
        zero_mul, zero_smul, norm_zero]
  rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
    show volume.real Bx = volume.real (Metric.closedBall (0 : Vec3) ρ) by
      simp [Bx, Measure.real, Measure.addHaar_closedBall_center]] at h2
  have hinv : (liftedDenom a_w M)⁻¹ * (b ^ 3)⁻¹ ≤ a_w⁻¹ * (b ^ 3)⁻¹ :=
    mul_le_mul_of_nonneg_right (inv_anti₀ haw hr_ge) (inv_nonneg.2 (pow_nonneg hb.le 3))
  exact mul_le_mul hinv (h1.trans (h2.trans_eq (mul_comm _ _))) (norm_nonneg _) (by positivity)

/-- Pointwise Fréchet derivative of `(levelKappaEstimator)_μ` (`(a) + (b)` Riesz gradient). -/
private lemma hasFDerivAt_levelKappaEstimator_coord {ρ b a_w M_vd : ℝ}
    (hρ : 0 < ρ) (hb : 0 < b) (haw : 0 < a_w) (hMvd : 0 ≤ M_vd)
    {d_w : Vec3 → RealFieldL2 → ℝ} {v_dw : Vec3 → RealFieldL2 → RealFieldL2}
    (hdw_range : ∀ Y A, 0 ≤ d_w Y A ∧ d_w Y A ≤ 1)
    (hdw_cont : Continuous (fun p : Vec3 × RealFieldL2 => d_w p.1 p.2))
    (hdw_fd : ∀ Y A, HasFDerivAt (fun B => d_w Y B) (innerSL ℝ (v_dw Y A)) A)
    (hv_cont : Continuous (fun p : Vec3 × RealFieldL2 => v_dw p.1 p.2))
    (hv_bd : ∀ Y A, ‖v_dw Y A‖ ≤ M_vd)
    {X_c : RealFieldL2 → Vec3}
    (hXc_c1 : ∀ ν : Fin 3, ContDiff ℝ 1 (fun A => (X_c A).ofLp ν))
    (μ : Fin 3) (A : RealFieldL2) :
    HasFDerivAt (fun B => (levelKappaEstimator (windowProfile ρ) d_w b a_w X_c B).ofLp μ)
      (innerSL ℝ (levelKappaPartAGrad ρ d_w v_dw b a_w (X_c A) A μ +
        ∑ ν : Fin 3, ((levelKappaCouplingMat ρ d_w b a_w (X_c A) A) (EuclideanSpace.single ν (1 : ℝ))).ofLp μ •
          rieszGrad (fun B => (X_c B).ofLp ν) A)) A := by
  let projμ : Vec3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) μ
  let F : Vec3 × RealFieldL2 → ℝ := fun p =>
    (p.1 + levelKappaRelDisp (windowProfile ρ) d_w b a_w p.1 p.2).ofLp μ
  let D₁ : Vec3 × RealFieldL2 → (Vec3 →L[ℝ] ℝ) := fun p =>
    projμ.comp (levelKappaCouplingMat ρ d_w b a_w p.1 p.2)
  let D₂ : Vec3 × RealFieldL2 → (RealFieldL2 →L[ℝ] ℝ) := fun p =>
    innerSL ℝ (levelKappaPartAGrad ρ d_w v_dw b a_w p.1 p.2 μ)
  have hhdw_c : ∀ B, Continuous (fun Y => d_w Y B) := fun B =>
    continuous_prod_left (F := d_w) hdw_cont B
  have hv_cY : ∀ B, Continuous (fun Y => v_dw Y B) := fun B =>
    continuous_prod_left (F := v_dw) hv_cont B
  have hM_cont := (continuous_levelKappa_partials hρ hb haw hMvd hdw_range hdw_cont hv_cont hv_bd μ).1
  have hD₁_cont : Continuous D₁ :=
    (ContinuousLinearMap.compL ℝ Vec3 Vec3 ℝ projμ).continuous.comp hM_cont
  have hF_fd : HasFDerivAt F ((D₁ (X_c A, A)).comp (ContinuousLinearMap.fst ℝ Vec3 RealFieldL2) +
      (D₂ (X_c A, A)).comp (ContinuousLinearMap.snd ℝ Vec3 RealFieldL2)) (X_c A, A) :=
    hasFDerivAt_prod_of_partials
      (fun q => projμ.hasFDerivAt.comp q.1 (hasFDerivAt_levelKappaRelDisp_x hρ hb haw hdw_range hhdw_c q.1 q.2).2)
      (by
        have h1 := hasFDerivAt_levelKappaRelDisp_A hρ hb haw hMvd hdw_range hhdw_c hdw_fd hv_cY hv_bd (X_c A) A μ
        have h2 := (hasFDerivAt_const ((X_c A).ofLp μ) A).add h1
        rw [zero_add] at h2
        exact h2)
      hD₁_cont.continuousAt
  have hXc_fd : HasFDerivAt X_c ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun ν => innerSL ℝ (rieszGrad (fun B => (X_c B).ofLp ν) A))) A := by
    have hcoord : ∀ ν : Fin 3, HasFDerivAt (fun B => (X_c B).ofLp ν)
        (innerSL ℝ (rieszGrad (fun B => (X_c B).ofLp ν) A)) A := fun ν => by
      have hd := ((hXc_c1 ν).differentiable (by decide) A).hasFDerivAt
      have heq : innerSL ℝ (rieszGrad (fun B => (X_c B).ofLp ν) A) =
          fderiv ℝ (fun B => (X_c B).ofLp ν) A := by
        unfold rieszGrad
        change (InnerProductSpace.toDual ℝ RealFieldL2)
          ((InnerProductSpace.toDual ℝ RealFieldL2).symm (fderiv ℝ (fun B => (X_c B).ofLp ν) A)) = _
        exact (InnerProductSpace.toDual ℝ RealFieldL2).apply_symm_apply _
      rwa [heq]
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp
      A (hasFDerivAt_pi.2 hcoord)
  have hpair : HasFDerivAt (fun B => (X_c B, B))
      (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun ν => innerSL ℝ (rieszGrad (fun B => (X_c B).ofLp ν) A))).prod
        (ContinuousLinearMap.id ℝ RealFieldL2)) A :=
    hXc_fd.prodMk (hasFDerivAt_id A)
  have hcomp : HasFDerivAt (F ∘ fun B => (X_c B, B)) _ A :=
    HasFDerivAt.comp A hF_fd hpair
  have heq_f : innerSL ℝ (levelKappaPartAGrad ρ d_w v_dw b a_w (X_c A) A μ +
      ∑ ν : Fin 3, ((levelKappaCouplingMat ρ d_w b a_w (X_c A) A) (EuclideanSpace.single ν (1 : ℝ))).ofLp μ •
        rieszGrad (fun B => (X_c B).ofLp ν) A) =
      ((D₁ (X_c A, A)).comp (ContinuousLinearMap.fst ℝ Vec3 RealFieldL2) +
        (D₂ (X_c A, A)).comp (ContinuousLinearMap.snd ℝ Vec3 RealFieldL2)).comp
        (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun ν => innerSL ℝ (rieszGrad (fun B => (X_c B).ofLp ν) A))).prod
          (ContinuousLinearMap.id ℝ RealFieldL2)) := by
    ext h
    change ⟪levelKappaPartAGrad ρ d_w v_dw b a_w (X_c A) A μ +
      ∑ ν : Fin 3, ((levelKappaCouplingMat ρ d_w b a_w (X_c A) A) (EuclideanSpace.single ν (1 : ℝ))).ofLp μ •
        rieszGrad (fun B => (X_c B).ofLp ν) A, h⟫_ℝ =
      D₁ (X_c A, A) ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
        (fun ν : Fin 3 => ⟪rieszGrad (fun B => (X_c B).ofLp ν) A, h⟫_ℝ)) +
      D₂ (X_c A, A) h
    rw [inner_add_left, add_comm]
    congr 1
    set w : Vec3 := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
      (fun ν : Fin 3 => ⟪rieszGrad (fun B => (X_c B).ofLp ν) A, h⟫_ℝ)
    have hw_eq : w = ∑ ν : Fin 3, (⟪rieszGrad (fun B => (X_c B).ofLp ν) A, h⟫_ℝ) •
        EuclideanSpace.single ν (1 : ℝ) := by
      simpa [w] using vec3_basis_expand w
    change ⟪∑ ν : Fin 3, ((levelKappaCouplingMat ρ d_w b a_w (X_c A) A) (EuclideanSpace.single ν (1 : ℝ))).ofLp μ •
        rieszGrad (fun B => (X_c B).ofLp ν) A, h⟫_ℝ =
      ((levelKappaCouplingMat ρ d_w b a_w (X_c A) A) w).ofLp μ
    rw [hw_eq, map_sum, sum_inner]
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, real_inner_smul_left]
    ring
  rw [heq_f]; exact hcomp

/-- **Concrete `ContDiff ℝ 1` and exact `(a) + (b)` Riesz gradient for `levelKappaEstimator` (`X_w`)**:
given any `C¹` core locator `X_c : RealFieldL2 → Vec3` bounded by `r_W` with coordinate Riesz
gradients `v_Xc μ A` bounded by `M_Xc`, every coordinate `(X_w)_μ` is bounded by `r_W + ρ`,
`ContDiff ℝ 1` on `RealFieldL2`, with exact Riesz gradient
`rieszGrad X_{w,μ} A = levelKappaPartAGrad ... μ + ∑ ν, (M_mat(X_c A; A) (e_ν))_μ • v_Xc ν A`
and uniform gradient bound. -/
theorem concrete_levelKappaEstimator_contDiff1 {ρ b a_w r_W M_vd M_Xc : ℝ}
    (hρ : 0 < ρ) (hb : 0 < b) (haw : 0 < a_w) (_hrW : 0 ≤ r_W) (hMvd : 0 ≤ M_vd) (hMXc : 0 ≤ M_Xc)
    {d_w : Vec3 → RealFieldL2 → ℝ} {v_dw : Vec3 → RealFieldL2 → RealFieldL2}
    (hdw_range : ∀ Y A, 0 ≤ d_w Y A ∧ d_w Y A ≤ 1)
    (hdw_cont : Continuous (fun p : Vec3 × RealFieldL2 => d_w p.1 p.2))
    (hdw_fd : ∀ Y A, HasFDerivAt (fun B => d_w Y B) (innerSL ℝ (v_dw Y A)) A)
    (hv_cont : Continuous (fun p : Vec3 × RealFieldL2 => v_dw p.1 p.2))
    (hv_bd : ∀ Y A, ‖v_dw Y A‖ ≤ M_vd)
    {X_c : RealFieldL2 → Vec3}
    (hXc_c1 : ∀ ν : Fin 3, ContDiff ℝ 1 (fun A => (X_c A).ofLp ν))
    (hXc_bd : ∀ A, ‖X_c A‖ ≤ r_W)
    (hXc_grad_bd : ∀ ν A, ‖rieszGrad (fun B => (X_c B).ofLp ν) A‖ ≤ M_Xc)
    (μ : Fin 3) :
    let Xw_μ : RealFieldL2 → ℝ := fun A =>
      (levelKappaEstimator (windowProfile ρ) d_w b a_w X_c A).ofLp μ
    let M_mat : RealFieldL2 → (Vec3 →L[ℝ] Vec3) := fun A =>
      levelKappaCouplingMat ρ d_w b a_w (X_c A) A
    let grad_a : RealFieldL2 → RealFieldL2 := fun A =>
      levelKappaPartAGrad ρ d_w v_dw b a_w (X_c A) A μ
    let grad_b : RealFieldL2 → RealFieldL2 := fun A =>
      ∑ ν : Fin 3, ((M_mat A) (EuclideanSpace.single ν (1 : ℝ))).ofLp μ •
        rieszGrad (fun B => (X_c B).ofLp ν) A
    ContDiff ℝ 1 Xw_μ ∧
    (∀ A : RealFieldL2, |Xw_μ A| ≤ r_W + ρ) ∧
    (∀ A : RealFieldL2, rieszGrad Xw_μ A = grad_a A + grad_b A) ∧
    ∃ M_grad : ℝ, 0 ≤ M_grad ∧ ∀ A : RealFieldL2, ‖fderiv ℝ Xw_μ A‖ ≤ M_grad := by
  intro Xw_μ M_mat grad_a grad_b
  let projμ : Vec3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) μ
  have hhdw_c : ∀ A, Continuous (fun Y => d_w Y A) := fun A =>
    continuous_prod_left (F := d_w) hdw_cont A
  have hv_cY : ∀ A, Continuous (fun Y => v_dw Y A) := fun A =>
    continuous_prod_left (F := v_dw) hv_cont A
  obtain ⟨hM_cont, hA_cont⟩ := continuous_levelKappa_partials hρ hb haw hMvd hdw_range hdw_cont hv_cont hv_bd μ
  have hXc_cont : Continuous X_c :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp
      (continuous_pi fun ν => (hXc_c1 ν).continuous)
  have hXw_fd : ∀ A : RealFieldL2, HasFDerivAt Xw_μ (innerSL ℝ (grad_a A + grad_b A)) A := fun A =>
    hasFDerivAt_levelKappaEstimator_coord hρ hb haw hMvd hdw_range hdw_cont hdw_fd hv_cont hv_bd hXc_c1 μ A
  have hriesz_Xc_cont : ∀ ν : Fin 3, Continuous (fun A => rieszGrad (fun B => (X_c B).ofLp ν) A) := fun ν => by
    have hfd_c : Continuous (fderiv ℝ (fun B => (X_c B).ofLp ν)) := (hXc_c1 ν).continuous_fderiv (by decide)
    have heq : (fun A => rieszGrad (fun B => (X_c B).ofLp ν) A) =
        fun A => (InnerProductSpace.toDual ℝ RealFieldL2).symm (fderiv ℝ (fun B => (X_c B).ofLp ν) A) := rfl
    rw [heq]; exact (InnerProductSpace.toDual ℝ RealFieldL2).symm.continuous.comp hfd_c
  have hgrad_cont : Continuous (fun A => grad_a A + grad_b A) := by
    have ha : Continuous grad_a :=
      continuous_comp_prod (F := fun x B => levelKappaPartAGrad ρ d_w v_dw b a_w x B μ)
        hA_cont hXc_cont continuous_id
    have hM_comp : Continuous M_mat :=
      continuous_comp_prod (F := fun x B => levelKappaCouplingMat ρ d_w b a_w x B)
        hM_cont hXc_cont continuous_id
    have hb : Continuous grad_b := continuous_finsetSum Finset.univ fun ν _ => by
      have hc1 : Continuous (fun A => ((M_mat A) (EuclideanSpace.single ν (1 : ℝ))).ofLp μ) :=
        (projμ.comp (ContinuousLinearMap.apply ℝ Vec3 (EuclideanSpace.single ν (1 : ℝ)))).continuous.comp hM_comp
      exact hc1.smul (hriesz_Xc_cont ν)
    exact ha.add hb
  have hc1 : ContDiff ℝ 1 Xw_μ := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun A => (hXw_fd A).differentiableAt, ?_⟩
    rw [show fderiv ℝ Xw_μ = fun A => innerSL ℝ (grad_a A + grad_b A) from funext fun A => (hXw_fd A).fderiv]
    exact (InnerProductSpace.toDual ℝ RealFieldL2).continuous.comp hgrad_cont
  have hbd : ∀ A : RealFieldL2, |Xw_μ A| ≤ r_W + ρ := fun A => by
    have hnorm := norm_add_le (X_c A) (levelKappaRelDisp (windowProfile ρ) d_w b a_w (X_c A) A)
    have hYr := norm_levelKappaRelDisp_le hρ hdw_range hhdw_c hb haw (X_c A) A
    have hcoord : |Xw_μ A| ≤ ‖levelKappaEstimator (windowProfile ρ) d_w b a_w X_c A‖ := by
      simpa [Xw_μ, Real.norm_eq_abs] using PiLp.norm_apply_le
        (levelKappaEstimator (windowProfile ρ) d_w b a_w X_c A) μ
    exact hcoord.trans (hnorm.trans (add_le_add (hXc_bd A) hYr))
  -- Uniform gradient bound `‖grad_a A + grad_b A‖ ≤ M_grad`
  set V_ρ : ℝ := volume.real (Metric.closedBall (0 : Vec3) ρ)
  set C_Mmat : ℝ := 1 + 4 * smoothTransitionDerivBound * V_ρ / (a_w * b ^ 3)
  set M_ga : ℝ := a_w⁻¹ * (b ^ 3)⁻¹ * (2 * ρ * M_vd * V_ρ)
  have hga_bd : ∀ A : RealFieldL2, ‖grad_a A‖ ≤ M_ga := fun A =>
    norm_levelKappaPartAGrad_le hρ hb haw hMvd hdw_range hhdw_c hv_cY hv_bd (X_c A) A μ
  have hgb_bd : ∀ A : RealFieldL2, ‖grad_b A‖ ≤ 3 * C_Mmat * M_Xc := fun A => by
    dsimp only [grad_b]
    have hCM := norm_levelKappaCouplingMat_le hρ hb haw hdw_range hhdw_c (X_c A) A
    calc ‖∑ ν : Fin 3, ((M_mat A) (EuclideanSpace.single ν (1 : ℝ))).ofLp μ •
            rieszGrad (fun B => (X_c B).ofLp ν) A‖
        ≤ ∑ ν : Fin 3, ‖((M_mat A) (EuclideanSpace.single ν (1 : ℝ))).ofLp μ •
            rieszGrad (fun B => (X_c B).ofLp ν) A‖ := norm_sum_le _ _
      _ ≤ ∑ _ν : Fin 3, (C_Mmat * M_Xc) := Finset.sum_le_sum fun ν _ => by
            rw [norm_smul, Real.norm_eq_abs]
            have hcoef : |((M_mat A) (EuclideanSpace.single ν (1 : ℝ))).ofLp μ| ≤ C_Mmat := by
              have h1 : |((M_mat A) (EuclideanSpace.single ν (1 : ℝ))).ofLp μ| ≤
                  ‖(M_mat A) (EuclideanSpace.single ν (1 : ℝ))‖ := by
                simpa [Real.norm_eq_abs] using
                  PiLp.norm_apply_le ((M_mat A) (EuclideanSpace.single ν (1 : ℝ))) μ
              have h2 : ‖(M_mat A) (EuclideanSpace.single ν (1 : ℝ))‖ ≤ ‖M_mat A‖ * 1 := by
                have := ContinuousLinearMap.le_opNorm (M_mat A) (EuclideanSpace.single ν (1 : ℝ))
                rwa [PiLp.norm_single, norm_one] at this
              exact h1.trans (h2.trans (by simpa [mul_one] using hCM))
            exact mul_le_mul hcoef (hXc_grad_bd ν A) (norm_nonneg _)
              (by dsimp only [C_Mmat]; have := smoothTransitionDerivBound_pos.le; have : 0 ≤ V_ρ := ENNReal.toReal_nonneg; positivity)
      _ = 3 * C_Mmat * M_Xc := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  refine ⟨hc1, hbd, fun A => rieszGrad_eq_of_hasFDerivAt (hXw_fd A),
    M_ga + 3 * C_Mmat * M_Xc, ?_, fun A => ?_⟩
  · have : 0 ≤ V_ρ := ENNReal.toReal_nonneg
    have := smoothTransitionDerivBound_pos.le
    dsimp only [M_ga, C_Mmat]; positivity
  · rw [← norm_rieszGrad, rieszGrad_eq_of_hasFDerivAt (hXw_fd A)]
    exact (norm_add_le _ _).trans (add_le_add (hga_bd A) (hgb_bd A))

/-- **Paper II, Definition 7.10 & Section 10.3 — Explicit `InClassC` membership for `levelKappaEstimator` (`X_w`)**:
exposes BOTH the exact Born-measure carré du champ AND the exact translation-derivative operators
`D j = fockMulOp ((e_j)_μ + (M_mat(X_c A; A) (Xc'_t j 0 A - e_j))_μ)` on `QSpace ι`. -/
theorem levelKappaEstimator_coord_inClassC_explicit {ι ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    {J : Conjugation ℌ} {b_onb : HilbertBasis ι ℂ ℌ} {hb_onb : ∀ i, J.toEquiv (b_onb i) = b_onb i}
    {S : SelfAdjointOperator ℌ}
    {U : Fin 3 → ℝ → (FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ)}
    (ch : FieldChannel J b_onb hb_onb S U RealFieldL2)
    {R_loc : ℝ}
    (hU_shift : LocalShiftCompat J b_onb hb_onb U ch.A R_loc)
    {ρ b a_w r_W M_vd M_Xc B_Xc' L_Xc' : ℝ}
    (hρ : 0 < ρ) (hb : 0 < b) (haw : 0 < a_w) (hrW : 0 ≤ r_W) (hMvd : 0 ≤ M_vd) (hMXc : 0 ≤ M_Xc)
    (hBXc' : 0 ≤ B_Xc') (hLXc' : 0 ≤ L_Xc')
    {d_w : Vec3 → RealFieldL2 → ℝ} {v_dw : Vec3 → RealFieldL2 → RealFieldL2}
    (hdw_loc : ∀ Y ∈ Metric.closedBall (0 : Vec3) (r_W + ρ), DependsOnBall R_loc (d_w Y))
    (hdw_cov : ∀ Y a A, d_w Y (fieldTranslate a A) = d_w (Y - a) A)
    (hdw_range : ∀ Y A, 0 ≤ d_w Y A ∧ d_w Y A ≤ 1)
    (hdw_cont : Continuous (fun p : Vec3 × RealFieldL2 => d_w p.1 p.2))
    (hdw_fd : ∀ Y A, HasFDerivAt (fun B => d_w Y B) (innerSL ℝ (v_dw Y A)) A)
    (hv_cont : Continuous (fun p : Vec3 × RealFieldL2 => v_dw p.1 p.2))
    (hv_bd : ∀ Y A, ‖v_dw Y A‖ ≤ M_vd)
    {X_c : RealFieldL2 → Vec3} {Xc'_t : Fin 3 → ℝ → RealFieldL2 → Vec3}
    (hXc_loc : ∀ ν : Fin 3, DependsOnBall R_loc (fun A => (X_c A).ofLp ν))
    (hXc_c1 : ∀ ν : Fin 3, ContDiff ℝ 1 (fun A => (X_c A).ofLp ν))
    (hXc_bd : ∀ A, ‖X_c A‖ ≤ r_W)
    (hXc_grad_bd : ∀ ν A, ‖rieszGrad (fun B => (X_c B).ofLp ν) A‖ ≤ M_Xc)
    (hXc_shift_deriv : ∀ (j : Fin 3) (A : RealFieldL2) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
      HasDerivAt (fun s => X_c (fieldTranslate (s • EuclideanSpace.single j (1 : ℝ)) A)) (Xc'_t j t A) t)
    (hXc_shift_bd : ∀ (j : Fin 3) (t : ℝ) (A : RealFieldL2), t ∈ Set.Icc (-1 : ℝ) 1 →
      ‖Xc'_t j t A‖ ≤ B_Xc')
    (hXc_shift_lip : ∀ (j : Fin 3) (A : RealFieldL2) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
      ‖Xc'_t j t A - Xc'_t j 0 A‖ ≤ L_Xc' * |t|)
    (μ : Fin 3) :
    let Xw_μ : RealFieldL2 → ℝ := fun A =>
      (levelKappaEstimator (windowProfile ρ) d_w b a_w X_c A).ofLp μ
    let e_v : Fin 3 → Vec3 := fun j => EuclideanSpace.single j (1 : ℝ)
    let Xw'_0 : Fin 3 → RealFieldL2 → ℝ := fun j A =>
      (e_v j).ofLp μ + ((levelKappaCouplingMat ρ d_w b a_w (X_c A) A) (Xc'_t j 0 A - e_v j)).ofLp μ
    ∃ (hX_mem : MemLp (fun q => (Xw_μ (ch.A q) : ℂ)) ⊤ (qMeasure ι))
      (G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ))
      (hD_mem : ∀ j : Fin 3, MemLp (fun q => (Xw'_0 j (ch.A q) : ℂ)) ⊤ (qMeasure ι)),
      InClassC J b_onb hb_onb S U
        (fockMulOp J b_onb hb_onb (fun q => (Xw_μ (ch.A q) : ℂ)) hX_mem) G
        (fun j => fockMulOp J b_onb hb_onb (fun q => (Xw'_0 j (ch.A q) : ℂ)) (hD_mem j)) ∧
      (∀ ψ : FockSpace ℌ, (⟪ψ, carreDuChamp G ψ⟫_ℂ).re =
        ∫ q : QSpace ι, (2 * ‖ch.ι_S (rieszGrad Xw_μ (ch.A q))‖ ^ 2) ∂stateMeasure J b_onb hb_onb ψ) := by
  intro Xw_μ e_v Xw'_0
  obtain ⟨hXw_c1, hXw_bd, _, M_grad, hMgrad_nn, hXw_grad_bd⟩ :=
    concrete_levelKappaEstimator_contDiff1 hρ hb haw hrW hMvd hMXc
      hdw_range hdw_cont hdw_fd hv_cont hv_bd hXc_c1 hXc_bd hXc_grad_bd μ
  let projμ : Vec3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) μ
  let y_t : Fin 3 → ℝ → RealFieldL2 → Vec3 := fun j t A =>
    X_c (fieldTranslate (t • e_v j) A) - t • e_v j
  let y'_t : Fin 3 → ℝ → RealFieldL2 → Vec3 := fun j t A => Xc'_t j t A - e_v j
  let Xw_t : Fin 3 → ℝ → RealFieldL2 → ℝ := fun j t A => Xw_μ (fieldTranslate (t • e_v j) A)
  let Xw'_t : Fin 3 → ℝ → RealFieldL2 → ℝ := fun j t A =>
    (e_v j).ofLp μ + ((levelKappaCouplingMat ρ d_w b a_w (y_t j t A) A) (y'_t j t A)).ofLp μ
  have hhdw_c : ∀ A, Continuous (fun Y => d_w Y A) := fun A =>
    continuous_prod_left (F := d_w) hdw_cont A
  have hev_norm : ∀ j : Fin 3, ‖e_v j‖ = 1 := fun j => by
    dsimp only [e_v]; rw [PiLp.norm_single, norm_one]
  -- Exact derivative of `s ↦ Xw_t j s A` on `[-1, 1]` via `levelKappaEstimator_translate`
  have hXw_t_deriv : ∀ (j : Fin 3) (A : RealFieldL2) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
      HasDerivAt (fun s => Xw_t j s A) (Xw'_t j t A) t := fun j A t ht => by
    have htr : ∀ s : ℝ, Xw_t j s A =
        s * (e_v j).ofLp μ +
          (y_t j s A + levelKappaRelDisp (windowProfile ρ) d_w b a_w (y_t j s A) A).ofLp μ := fun s => by
      dsimp only [Xw_t, Xw_μ, y_t]
      have h := levelKappaEstimator_translate (windowProfile ρ) hdw_cov b a_w X_c (s • e_v j) A
      have h2 := congrArg (fun v : Vec3 => (s • e_v j + v).ofLp μ) h
      simp only [add_sub_cancel, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h2
      exact h2
    rw [show (fun s => Xw_t j s A) = fun s => s * (e_v j).ofLp μ +
        (y_t j s A + levelKappaRelDisp (windowProfile ρ) d_w b a_w (y_t j s A) A).ofLp μ from funext htr]
    have hy_d : HasDerivAt (fun s => y_t j s A) (y'_t j t A) t := by
      have h1 := hXc_shift_deriv j A t ht
      have h2 : HasDerivAt (fun s : ℝ => s • e_v j) (e_v j) t := by
        simpa using (hasDerivAt_id t).smul_const (e_v j)
      exact h1.sub h2
    have hcomp_v : HasDerivAt
        (fun s => y_t j s A + levelKappaRelDisp (windowProfile ρ) d_w b a_w (y_t j s A) A)
        ((levelKappaCouplingMat ρ d_w b a_w (y_t j t A) A) (y'_t j t A)) t := by
      change HasDerivAt ((fun z : Vec3 => z + levelKappaRelDisp (windowProfile ρ) d_w b a_w z A) ∘
        fun s => y_t j s A) _ t
      exact (hasFDerivAt_levelKappaRelDisp_x hρ hb haw hdw_range hhdw_c (y_t j t A) A).2.comp_hasDerivAt t hy_d
    have hcomp_μ := projμ.hasFDerivAt.comp_hasDerivAt t hcomp_v
    have hlin : HasDerivAt (fun s : ℝ => s * (e_v j).ofLp μ) ((e_v j).ofLp μ) t := by
      simpa using (hasDerivAt_id t).mul_const ((e_v j).ofLp μ)
    exact hlin.add hcomp_μ
  -- Uniform bound and uniform Lipschitz bound on `Xw'_t` on `[-1, 1]`
  set V_ρ : ℝ := volume.real (Metric.closedBall (0 : Vec3) ρ)
  set C_Mmat : ℝ := 1 + 4 * smoothTransitionDerivBound * V_ρ / (a_w * b ^ 3)
  have hCM_nn : 0 ≤ C_Mmat := by
    have : 0 ≤ V_ρ := ENNReal.toReal_nonneg; have := smoothTransitionDerivBound_pos.le
    dsimp only [C_Mmat]; positivity
  obtain ⟨L_M, hLM_nn, hM_lip⟩ := exists_lip_levelKappaCouplingMat hρ hb haw
  set B_Xw' : ℝ := 1 + C_Mmat * (B_Xc' + 1)
  set M₂ : ℝ := L_M * (B_Xc' + 1) ^ 2 + C_Mmat * L_Xc'
  have hM₂_nn : 0 ≤ M₂ := by dsimp only [M₂]; positivity
  have hXw'_bd : ∀ (j : Fin 3) (t : ℝ) (A : RealFieldL2), t ∈ Set.Icc (-1 : ℝ) 1 →
      |Xw'_t j t A| ≤ B_Xw' := fun j t A ht => by
    dsimp only [Xw'_t, B_Xw']
    have he_coord : |(e_v j).ofLp μ| ≤ 1 := by
      have h1 : |(e_v j).ofLp μ| ≤ ‖e_v j‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (e_v j) μ
      rwa [hev_norm j] at h1
    have hy'_bd : ‖y'_t j t A‖ ≤ B_Xc' + 1 := by
      dsimp only [y'_t]
      calc ‖Xc'_t j t A - e_v j‖ ≤ ‖Xc'_t j t A‖ + ‖e_v j‖ := norm_sub_le _ _
        _ ≤ B_Xc' + 1 := by rw [hev_norm j]; exact add_le_add (hXc_shift_bd j t A ht) (le_refl _)
    have hmat_bd : |((levelKappaCouplingMat ρ d_w b a_w (y_t j t A) A) (y'_t j t A)).ofLp μ| ≤
        C_Mmat * (B_Xc' + 1) := by
      have h1 : |((levelKappaCouplingMat ρ d_w b a_w (y_t j t A) A) (y'_t j t A)).ofLp μ| ≤
          ‖(levelKappaCouplingMat ρ d_w b a_w (y_t j t A) A) (y'_t j t A)‖ := by
        simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le ((levelKappaCouplingMat ρ d_w b a_w (y_t j t A) A) (y'_t j t A)) μ
      have h2 := ContinuousLinearMap.le_opNorm (levelKappaCouplingMat ρ d_w b a_w (y_t j t A) A) (y'_t j t A)
      have h3 := norm_levelKappaCouplingMat_le hρ hb haw hdw_range hhdw_c (y_t j t A) A
      exact h1.trans (h2.trans (mul_le_mul h3 hy'_bd (norm_nonneg _) hCM_nn))
    exact (abs_add_le _ _).trans (add_le_add he_coord hmat_bd)
  have hXw'_lip : ∀ (j : Fin 3) (A : RealFieldL2) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
      |Xw'_t j t A - Xw'_t j 0 A| ≤ M₂ * |t| := fun j A t ht => by
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hsub_uIcc : Set.uIcc 0 t ⊆ Set.Icc (-1 : ℝ) 1 := Set.uIcc_subset_Icc h0_mem ht
    have hy_diff : ‖y_t j t A - y_t j 0 A‖ ≤ (B_Xc' + 1) * |t| := by
      have hmvt := (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le (C := B_Xc' + 1)
        (f := fun s => y_t j s A) (f' := fun s => y'_t j s A)
        (fun s hs => by
          have h1 := (hXc_shift_deriv j A s (hsub_uIcc hs)).sub (by simpa using (hasDerivAt_id s).smul_const (e_v j))
          exact h1.hasDerivWithinAt)
        (fun s hs => by
          dsimp only [y'_t]
          calc ‖Xc'_t j s A - e_v j‖ ≤ ‖Xc'_t j s A‖ + ‖e_v j‖ := norm_sub_le _ _
            _ ≤ B_Xc' + 1 := by rw [hev_norm j]; exact add_le_add (hXc_shift_bd j s A (hsub_uIcc hs)) (le_refl _))
        Set.left_mem_uIcc Set.right_mem_uIcc
      simpa only [sub_zero, Real.norm_eq_abs] using hmvt
    have hy'_diff : ‖y'_t j t A - y'_t j 0 A‖ ≤ L_Xc' * |t| := by
      dsimp only [y'_t]; rw [sub_sub_sub_cancel_right]; exact hXc_shift_lip j A t ht
    have hy'_t_bd : ‖y'_t j t A‖ ≤ B_Xc' + 1 := by
      dsimp only [y'_t]
      calc ‖Xc'_t j t A - e_v j‖ ≤ ‖Xc'_t j t A‖ + ‖e_v j‖ := norm_sub_le _ _
        _ ≤ B_Xc' + 1 := by rw [hev_norm j]; exact add_le_add (hXc_shift_bd j t A ht) (le_refl _)
    dsimp only [Xw'_t]
    rw [add_sub_add_left_eq_sub]
    have hcoord : |((levelKappaCouplingMat ρ d_w b a_w (y_t j t A) A) (y'_t j t A)).ofLp μ -
        ((levelKappaCouplingMat ρ d_w b a_w (y_t j 0 A) A) (y'_t j 0 A)).ofLp μ| ≤
        ‖(levelKappaCouplingMat ρ d_w b a_w (y_t j t A) A) (y'_t j t A) -
          (levelKappaCouplingMat ρ d_w b a_w (y_t j 0 A) A) (y'_t j 0 A)‖ := by
      simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le
        ((levelKappaCouplingMat ρ d_w b a_w (y_t j t A) A) (y'_t j t A) -
          (levelKappaCouplingMat ρ d_w b a_w (y_t j 0 A) A) (y'_t j 0 A)) μ
    have hsp : (levelKappaCouplingMat ρ d_w b a_w (y_t j t A) A) (y'_t j t A) -
        (levelKappaCouplingMat ρ d_w b a_w (y_t j 0 A) A) (y'_t j 0 A) =
        (levelKappaCouplingMat ρ d_w b a_w (y_t j t A) A - levelKappaCouplingMat ρ d_w b a_w (y_t j 0 A) A) (y'_t j t A) +
        (levelKappaCouplingMat ρ d_w b a_w (y_t j 0 A) A) (y'_t j t A - y'_t j 0 A) := by
      simp [sub_apply, map_sub]
    refine hcoord.trans ?_
    rw [hsp]
    have ht1 : ‖(levelKappaCouplingMat ρ d_w b a_w (y_t j t A) A -
        levelKappaCouplingMat ρ d_w b a_w (y_t j 0 A) A) (y'_t j t A)‖ ≤
        L_M * (B_Xc' + 1) ^ 2 * |t| := by
      have h1 := ContinuousLinearMap.le_opNorm
        (levelKappaCouplingMat ρ d_w b a_w (y_t j t A) A - levelKappaCouplingMat ρ d_w b a_w (y_t j 0 A) A)
        (y'_t j t A)
      have h2 := (hM_lip d_w hdw_range hhdw_c A (y_t j t A) (y_t j 0 A)).trans
        (mul_le_mul_of_nonneg_left hy_diff hLM_nn)
      exact (h1.trans (mul_le_mul h2 hy'_t_bd (norm_nonneg _) (by positivity))).trans_eq (by ring)
    have ht2 : ‖(levelKappaCouplingMat ρ d_w b a_w (y_t j 0 A) A) (y'_t j t A - y'_t j 0 A)‖ ≤
        C_Mmat * L_Xc' * |t| := by
      have h1 := ContinuousLinearMap.le_opNorm (levelKappaCouplingMat ρ d_w b a_w (y_t j 0 A) A) (y'_t j t A - y'_t j 0 A)
      have h2 := norm_levelKappaCouplingMat_le hρ hb haw hdw_range hhdw_c (y_t j 0 A) A
      exact (h1.trans (mul_le_mul h2 hy'_diff (norm_nonneg _) hCM_nn)).trans_eq (by ring)
    exact ((norm_add_le _ _).trans (add_le_add ht1 ht2)).trans_eq (by dsimp only [M₂]; ring)
  -- Measurability on `QSpace ι` and direct wire into `FieldChannel.inClassC_of_contDiff1_trans`
  have hA_meas : AEStronglyMeasurable ch.A (qMeasure ι) := ch.aestronglyMeasurable_A
  have hXwt_meas : ∀ j t, AEStronglyMeasurable (fun q => (Xw_t j t (ch.A q) : ℂ)) (qMeasure ι) := fun j t =>
    (Complex.continuous_ofReal.comp (hXw_c1.continuous.comp (fieldTranslate (t • e_v j)).continuous)).comp_aestronglyMeasurable hA_meas
  have hXw'0_meas : ∀ j, AEStronglyMeasurable (fun q => (Xw'_t j 0 (ch.A q) : ℂ)) (qMeasure ι) := fun j => by
    have hlim : ∀ q : QSpace ι,
        Tendsto (fun n : ℕ => (((((n : ℝ) + 1) * (Xw_t j (((n : ℝ) + 1)⁻¹) (ch.A q) - Xw_t j 0 (ch.A q))) : ℝ) : ℂ))
          atTop (𝓝 (Xw'_t j 0 (ch.A q) : ℂ)) := fun q => by
      have hd := (hXw_t_deriv j (ch.A q) 0 ⟨by norm_num, by norm_num⟩).tendsto_slope_zero_right
      have hseq : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
          (Eventually.of_forall fun n : ℕ => show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ from inv_pos.2 (by positivity))
      have hreal : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (Xw_t j (((n : ℝ) + 1)⁻¹) (ch.A q) - Xw_t j 0 (ch.A q)))
          atTop (𝓝 (Xw'_t j 0 (ch.A q))) := by
        refine (hd.comp hseq).congr fun n => ?_
        dsimp only [Function.comp_apply, Xw_t, Xw_μ, e_v]
        simp only [zero_add, smul_eq_mul, inv_inv]
      exact (Complex.continuous_ofReal.tendsto _).comp hreal
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => ?_) (Eventually.of_forall hlim)
    have h1 := ((hXwt_meas j (((n : ℝ) + 1)⁻¹)).sub (hXwt_meas j 0)).const_mul (((n : ℝ) + 1 : ℝ) : ℂ)
    refine h1.congr (Eventually.of_forall fun q => by push_cast; rfl)
  have hXw_loc : DependsOnBall R_loc Xw_μ := fun A B hAB => by
    have hXc_eq : X_c A = X_c B := PiLp.ext fun ν => hXc_loc ν A B hAB
    have hpt : ∀ Y : Vec3, windowProfile ρ ‖Y - X_c A‖ * d_w Y A =
        windowProfile ρ ‖Y - X_c B‖ * d_w Y B := fun Y => by
      rw [hXc_eq]
      by_cases hY : ‖Y - X_c B‖ ≤ ρ
      · have hY_le : ‖Y‖ ≤ r_W + ρ := by
          calc ‖Y‖ = ‖X_c B + (Y - X_c B)‖ := by abel_nf
            _ ≤ ‖X_c B‖ + ‖Y - X_c B‖ := norm_add_le _ _
            _ ≤ r_W + ρ := add_le_add (hXc_bd B) hY
        rw [hdw_loc Y (by simpa [Metric.mem_closedBall, dist_zero_right] using hY_le) A B hAB]
      · rw [windowProfile_eq_zero hρ (not_le.1 hY).le, zero_mul, zero_mul]
    have hM_eq : levelKappaMass (windowProfile ρ) d_w b (X_c A) A =
        levelKappaMass (windowProfile ρ) d_w b (X_c B) B := by
      unfold levelKappaMass; simp_rw [hpt]
    dsimp only [Xw_μ]; unfold levelKappaEstimator levelKappaRelDisp
    rw [hM_eq, hXc_eq]; simp_rw [← hXc_eq, hpt, hXc_eq]
  obtain ⟨hX_mem, G, hD_mem, hInC, hΓ_eq⟩ := ch.inClassC_of_contDiff1_trans_local hXw_c1 (by linarith) hMgrad_nn
    hXw_bd hXw_grad_bd Xw_t Xw'_t
    (fun j A => by dsimp only [Xw_t]; rw [zero_smul, fieldTranslate_zero])
    hXwt_meas (fun j t => ⟨r_W + ρ, fun A => hXw_bd _⟩)
    hXw'0_meas (fun j => ⟨B_Xw', fun A => hXw'_bd j 0 A ⟨by norm_num, by norm_num⟩⟩)
    zero_lt_one hM₂_nn hU_shift.trans_alg
    (fun j t htIcc h0 ht => by
      have h0_eq : fockMulOp J b_onb hb_onb (fun q => (Xw_t j 0 (ch.A q) : ℂ)) h0 =
          fockMulOp J b_onb hb_onb (fun q => (Xw_μ (ch.A q) : ℂ))
            (h0.ae_eq (Eventually.of_forall fun q => by dsimp only [Xw_t]; rw [zero_smul, fieldTranslate_zero])) :=
        fockMulOp_congr_ae J b_onb hb_onb _ _ (Eventually.of_forall fun q => by
          dsimp only [Xw_t]; rw [zero_smul, fieldTranslate_zero])
      rw [h0_eq]
      exact hU_shift.shift_eq j t htIcc Xw_μ hXw_loc hXw_c1.continuous ⟨r_W + ρ, hXw_bd⟩ _ ht)
    hXw_t_deriv hXw'_lip
  have hXw0_eq : ∀ j A, Xw'_t j 0 A = Xw'_0 j A := fun j A => by
    dsimp only [Xw'_t, Xw'_0, y_t, y'_t]
    rw [zero_smul, fieldTranslate_zero, sub_zero]
  have hD_mem' : ∀ j : Fin 3, MemLp (fun q => (Xw'_0 j (ch.A q) : ℂ)) ⊤ (qMeasure ι) := fun j =>
    (hD_mem j).ae_eq (Eventually.of_forall fun q => by dsimp only; rw [hXw0_eq])
  have hInC' : InClassC J b_onb hb_onb S U
      (fockMulOp J b_onb hb_onb (fun q => (Xw_μ (ch.A q) : ℂ)) hX_mem) G
      (fun j => fockMulOp J b_onb hb_onb (fun q => (Xw'_0 j (ch.A q) : ℂ)) (hD_mem' j)) := by
    have hDeq : (fun j => fockMulOp J b_onb hb_onb (fun q => (Xw'_t j 0 (ch.A q) : ℂ)) (hD_mem j)) =
        fun j => fockMulOp J b_onb hb_onb (fun q => (Xw'_0 j (ch.A q) : ℂ)) (hD_mem' j) :=
      funext fun j => fockMulOp_congr_ae J b_onb hb_onb _ _ (Eventually.of_forall fun q => by
        dsimp only; rw [hXw0_eq])
    rwa [hDeq] at hInC
  exact ⟨hX_mem, G, hD_mem', hInC', hΓ_eq⟩

/-- **Paper II, Definition 7.10 & Section 10.3 — Concrete `InClassC` membership for `levelKappaEstimator` (`X_w`)**:
wrapper around `levelKappaEstimator_coord_inClassC_explicit`. -/
theorem levelKappaEstimator_coord_inClassC {ι ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    {J : Conjugation ℌ} {b_onb : HilbertBasis ι ℂ ℌ} {hb_onb : ∀ i, J.toEquiv (b_onb i) = b_onb i}
    {S : SelfAdjointOperator ℌ}
    {U : Fin 3 → ℝ → (FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ)}
    (ch : FieldChannel J b_onb hb_onb S U RealFieldL2)
    {R_loc : ℝ}
    (hU_shift : LocalShiftCompat J b_onb hb_onb U ch.A R_loc)
    {ρ b a_w r_W M_vd M_Xc B_Xc' L_Xc' : ℝ}
    (hρ : 0 < ρ) (hb : 0 < b) (haw : 0 < a_w) (hrW : 0 ≤ r_W) (hMvd : 0 ≤ M_vd) (hMXc : 0 ≤ M_Xc)
    (hBXc' : 0 ≤ B_Xc') (hLXc' : 0 ≤ L_Xc')
    {d_w : Vec3 → RealFieldL2 → ℝ} {v_dw : Vec3 → RealFieldL2 → RealFieldL2}
    (hdw_loc : ∀ Y ∈ Metric.closedBall (0 : Vec3) (r_W + ρ), DependsOnBall R_loc (d_w Y))
    (hdw_cov : ∀ Y a A, d_w Y (fieldTranslate a A) = d_w (Y - a) A)
    (hdw_range : ∀ Y A, 0 ≤ d_w Y A ∧ d_w Y A ≤ 1)
    (hdw_cont : Continuous (fun p : Vec3 × RealFieldL2 => d_w p.1 p.2))
    (hdw_fd : ∀ Y A, HasFDerivAt (fun B => d_w Y B) (innerSL ℝ (v_dw Y A)) A)
    (hv_cont : Continuous (fun p : Vec3 × RealFieldL2 => v_dw p.1 p.2))
    (hv_bd : ∀ Y A, ‖v_dw Y A‖ ≤ M_vd)
    {X_c : RealFieldL2 → Vec3} {Xc'_t : Fin 3 → ℝ → RealFieldL2 → Vec3}
    (hXc_loc : ∀ ν : Fin 3, DependsOnBall R_loc (fun A => (X_c A).ofLp ν))
    (hXc_c1 : ∀ ν : Fin 3, ContDiff ℝ 1 (fun A => (X_c A).ofLp ν))
    (hXc_bd : ∀ A, ‖X_c A‖ ≤ r_W)
    (hXc_grad_bd : ∀ ν A, ‖rieszGrad (fun B => (X_c B).ofLp ν) A‖ ≤ M_Xc)
    (hXc_shift_deriv : ∀ (j : Fin 3) (A : RealFieldL2) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
      HasDerivAt (fun s => X_c (fieldTranslate (s • EuclideanSpace.single j (1 : ℝ)) A)) (Xc'_t j t A) t)
    (hXc_shift_bd : ∀ (j : Fin 3) (t : ℝ) (A : RealFieldL2), t ∈ Set.Icc (-1 : ℝ) 1 →
      ‖Xc'_t j t A‖ ≤ B_Xc')
    (hXc_shift_lip : ∀ (j : Fin 3) (A : RealFieldL2) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
      ‖Xc'_t j t A - Xc'_t j 0 A‖ ≤ L_Xc' * |t|)
    (μ : Fin 3) :
    let Xw_μ : RealFieldL2 → ℝ := fun A =>
      (levelKappaEstimator (windowProfile ρ) d_w b a_w X_c A).ofLp μ
    ∃ (hX_mem : MemLp (fun q => (Xw_μ (ch.A q) : ℂ)) ⊤ (qMeasure ι))
      (G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ))
      (D : Fin 3 → FockSpace ℌ →L[ℂ] FockSpace ℌ),
      InClassC J b_onb hb_onb S U
        (fockMulOp J b_onb hb_onb (fun q => (Xw_μ (ch.A q) : ℂ)) hX_mem) G D ∧
      (∀ ψ : FockSpace ℌ, (⟪ψ, carreDuChamp G ψ⟫_ℂ).re =
        ∫ q : QSpace ι, (2 * ‖ch.ι_S (rieszGrad Xw_μ (ch.A q))‖ ^ 2) ∂stateMeasure J b_onb hb_onb ψ) := by
  obtain ⟨hX_mem, G, hD_mem, hInC, hΓ_eq⟩ := levelKappaEstimator_coord_inClassC_explicit ch hU_shift
    hρ hb haw hrW hMvd hMXc hBXc' hLXc' hdw_loc hdw_cov hdw_range hdw_cont hdw_fd hv_cont hv_bd
    hXc_loc hXc_c1 hXc_bd hXc_grad_bd hXc_shift_deriv hXc_shift_bd hXc_shift_lip μ
  exact ⟨hX_mem, G, _, hInC, hΓ_eq⟩

end ConcreteLevelKappaEstimator

end PauliFierzUV.PaperII.PartII
