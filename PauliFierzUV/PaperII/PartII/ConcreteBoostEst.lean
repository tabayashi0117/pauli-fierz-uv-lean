import PauliFierzUV.Foundations.Analysis.Neumann.GaugeProjection
import PauliFierzUV.PaperII.Model.CitedFacts
import PauliFierzUV.PaperII.PartII.PhysicalChannel
import PauliFierzUV.PaperII.PartII.ShellAndEdgeAssembly

/-!
# Paper II, Part II: Concrete Divergence-Free Block Projection & End-to-End `X_w` Boost Estimate

This module bridges the concrete Pauli–Fierz physical channel (`PhysicalChannel.lean`), the
unconditional canonical computational-unit ground state (`Model/CitedFacts.lean`), the concrete
cube Helmholtz projection (`Foundations/Analysis/Neumann/GaugeProjection.lean`), and the
level-`κ` estimator (`LevelKappaEstimator.lean`) directly into `Statements.Model.h_ratio` and
`ConstantsOrder.PartIIBoostPackage` (`Theorem B` and `Corollary C` of Paper II, `arXiv:2610.34125`):

1. **Concrete Divergence-Free Block Projection (`blockDivFreeProj`)**:
   - Constructs `blockDivFreeProj (s : ℝ) (hs : 0 < s) : BlockProj s` with reference subspace
     `K₀ = {A ∈ L²(ℝ³; ℝ³) | A = 0 a.e. outside openCubeD 0 s ∧ gradProjCube 0 hs (A|_Q) = 0}`.
   - Proves exact norm-square coincidence
     `(blockDivFreeProj s hs).blockEnergy z A = ‖divFreeProjCube 0 hs (restrictOpenCubeC s (τ_{-z} A))‖²`,
     matching Paper I (`prop:configBO`) and Paper II (`sec4_estimators`) verbatim.
2. **Canonical Computational-Unit Fiber & Ground-State Bridge**:
   - Proves exact operator coincidence
     `Statements.pfFiberComp c π e hc π_pos P = partIIFiberHamiltonian c (-e) hc P`
     and exact effective-mass coincidence
     `Statements.h_ratio α lam = hLsOf (fun P => infSpectrum (partIIFiberHamiltonian (kinCoeff lam) (-√(4πα)) _ P)) (1 / kinCoeff lam)`.
   - Proves `pfFiberComp_zero_groundState_form_eq` (zero-residual quadratic-form ground-state
     identity for `CitedFacts.pfCompGroundState`) and unconditional `1 ≤ Statements.h_ratio α lam`.
3. **Concrete Finite-`λ` Boost Estimate (`concrete_Xw_boost_bound`)**:
   - Wires `physFieldChannel π R` (`R = R_loc + 2`), `physFieldChannel_localShiftCompat`,
     `FullSpaceIMS.coreLocator_coord_shift_calculus`, `LevelKappaEstimator.concrete_coreLocator_outside_Btheta`,
     `LevelKappaEstimator.concrete_lem_Mw`, `LevelKappaEstimator.levelKappaEstimator_coord_inClassC_explicit`,
     `PhysicalChannel.{partIIVelOp_shift_phaseMulOp, fiberHamiltonian_boost_variational_lower}`, and
     `MultiplierBridge.lem_consumer_inClassC_exact` to obtain the exact finite-`λ` curvature bound
     with explicit closed-form global bounds `Rem_sq_glob` and `Gamma_glob` and measurable bad sets
     `S_M`, `ℬ_θ`, `Γ'_ρ` on `(QSpace PhysQIdx, stateMeasure ψ₀)`.
4. **Asymptotic Theorem B & Corollary C from Rare-Event Bounds (`paperII_theorem_B_and_C_of_rare_events`)**:
   - Proves that for universal polynomial degree `D = 4` (independent of `κ`, `K`, `K_d`, and all
     design constants) and `K_G = 1`, both `Rem_sq_glob ≤ ℓ⁴` and `Gamma_glob ≤ ℓ⁴` hold
     eventually for any valid Paper II design parameter family.
   - Applies `ConstantsOrder.prop_expect_assembly` (`κ_p = 13 = D + 9`) and
     `ConstantsOrder.theorem_B_and_C_of_partIIBoostPackage` to reduce all conclusions of
     Theorem B (`thm:main`) and Corollary C (`cor:LL`) on `Statements.h_ratio` to the three
     rare-event bounds `μ.real ℬ_θ ≤ ℓ^{-13}`, `μ.real S_M ≤ ℓ^{-13}`, and `μ.real Γ'_ρ ≤ ℓ^{-13}`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset Filter Topology Real
open scoped InnerProductSpace BigOperators ComplexConjugate ENNReal

namespace PauliFierzUV.PaperII.PartII

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Analysis.Neumann
open PauliFierzUV.Foundations.Fock
open PauliFierzUV.Foundations.Gaussian
open PauliFierzUV.Foundations.MinimalCoupling
open PauliFierzUV.Foundations.Operators
open PauliFierzUV.PaperII
open PauliFierzUV.Statements

/-! ### 1. Concrete Divergence-Free Block Projection `blockDivFreeProj` -/

section ConcreteBlockProj

/-- Indicator projection `v ↦ 1_E v` on `RealFieldL2` for any measurable set `E ⊆ ℝ³`. -/
private def setIndicatorL2Fun (E : Set Vec3) (hE : MeasurableSet E) (v : RealFieldL2) :
    RealFieldL2 :=
  (MemLp.indicator hE.nullMeasurableSet (Lp.memLp v)).toLp (E.indicator (v : Vec3 → Vec3))

private lemma setIndicatorL2Fun_coeFn_ae (E : Set Vec3) (hE : MeasurableSet E) (v : RealFieldL2) :
    (setIndicatorL2Fun E hE v : Vec3 → Vec3) =ᵐ[volume] E.indicator (v : Vec3 → Vec3) :=
  (MemLp.indicator hE.nullMeasurableSet (Lp.memLp v)).coeFn_toLp

private lemma norm_setIndicatorL2Fun_le (E : Set Vec3) (hE : MeasurableSet E) (v : RealFieldL2) :
    ‖setIndicatorL2Fun E hE v‖ ≤ ‖v‖ := by
  have h1 : ‖setIndicatorL2Fun E hE v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    refine integral_mono_ae ?_ ?_ ?_
    · exact (L2.integrable_inner _ _).congr (Eventually.of_forall fun _ => rfl)
    · exact (L2.integrable_inner _ _).congr (Eventually.of_forall fun _ => rfl)
    · filter_upwards [setIndicatorL2Fun_coeFn_ae E hE v] with x hx
      rw [hx, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      by_cases hxE : x ∈ E
      · rw [Set.indicator_of_mem hxE]
      · rw [Set.indicator_of_notMem hxE, norm_zero, zero_pow two_ne_zero]; positivity
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

private def setIndicatorL2Lin (E : Set Vec3) (hE : MeasurableSet E) :
    RealFieldL2 →ₗ[ℝ] RealFieldL2 where
  toFun := setIndicatorL2Fun E hE
  map_add' u v := by
    apply Lp.ext
    filter_upwards [setIndicatorL2Fun_coeFn_ae E hE (u + v), Lp.coeFn_add u v,
      Lp.coeFn_add (setIndicatorL2Fun E hE u) (setIndicatorL2Fun E hE v),
      setIndicatorL2Fun_coeFn_ae E hE u, setIndicatorL2Fun_coeFn_ae E hE v] with x h1 h2 h3 h4 h5
    rw [h1, h3, Pi.add_apply, h4, h5]
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx, h2, Pi.add_apply]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, add_zero]
  map_smul' r v := by
    apply Lp.ext
    filter_upwards [setIndicatorL2Fun_coeFn_ae E hE (r • v), Lp.coeFn_smul r v,
      Lp.coeFn_smul r (setIndicatorL2Fun E hE v),
      setIndicatorL2Fun_coeFn_ae E hE v] with x h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h4]
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h2, Pi.smul_apply]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero]

/-- Continuous orthogonal projection `v ↦ 1_E v` on `RealFieldL2`. -/
def setIndicatorL2 (E : Set Vec3) (hE : MeasurableSet E) : RealFieldL2 →L[ℝ] RealFieldL2 :=
  (setIndicatorL2Lin E hE).mkContinuous 1 fun v => by
    rw [one_mul]; exact norm_setIndicatorL2Fun_le E hE v

lemma setIndicatorL2_coeFn_ae (E : Set Vec3) (hE : MeasurableSet E) (v : RealFieldL2) :
    (setIndicatorL2 E hE v : Vec3 → Vec3) =ᵐ[volume] E.indicator (v : Vec3 → Vec3) :=
  setIndicatorL2Fun_coeFn_ae E hE v

private lemma restrictOpenCubeC_memLp (s : ℝ) (A : RealFieldL2) :
    MemLp (fun x : Vec3 => vecToComplex 3 ((A : Vec3 → Vec3) x)) 2
      (volume.restrict (openCubeD (0 : Vec3) s)) :=
  MemLp.of_le_mul ((Lp.memLp A).restrict (openCubeD (0 : Vec3) s))
    ((vecToComplex 3).continuous.comp_aestronglyMeasurable
      ((Lp.memLp A).restrict (openCubeD (0 : Vec3) s)).aestronglyMeasurable)
    (c := 1) (Eventually.of_forall fun x => by simp [(vecToComplex 3).norm_map])

/-- Restriction of a real vector field `A ∈ L²(ℝ³; ℝ³)` to the complex `L²` space on the centered
open cube `openCubeD (0 : Vec3) s`, via `vecToComplex 3`. -/
private def restrictOpenCubeCFun (s : ℝ) (A : RealFieldL2) :
    VecFieldL2 (openCubeD (0 : Vec3) s) :=
  (restrictOpenCubeC_memLp s A).toLp _

private lemma restrictOpenCubeCFun_coeFn_ae (s : ℝ) (A : RealFieldL2) :
    (restrictOpenCubeCFun s A : Vec3 → Vec3C) =ᵐ[volume.restrict (openCubeD (0 : Vec3) s)]
      fun x => vecToComplex 3 ((A : Vec3 → Vec3) x) :=
  (restrictOpenCubeC_memLp s A).coeFn_toLp

private lemma norm_restrictOpenCubeCFun_le (s : ℝ) (A : RealFieldL2) :
    ‖restrictOpenCubeCFun s A‖ ≤ ‖A‖ := by
  have hsq : ‖restrictOpenCubeCFun s A‖ ^ 2 ≤ ‖A‖ ^ 2 := by
    have hL : ‖restrictOpenCubeCFun s A‖ ^ 2 =
        ∫ x in openCubeD (0 : Vec3) s, ‖(A : Vec3 → Vec3) x‖ ^ 2 := by
      have h1 : (‖restrictOpenCubeCFun s A‖ ^ 2 : ℝ) =
          (⟪restrictOpenCubeCFun s A, restrictOpenCubeCFun s A⟫_ℂ).re :=
        (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
      rw [h1, L2.inner_def]
      have hre : (∫ x in openCubeD (0 : Vec3) s,
          ⟪(restrictOpenCubeCFun s A : Vec3 → Vec3C) x,
            (restrictOpenCubeCFun s A : Vec3 → Vec3C) x⟫_ℂ).re =
          ∫ x in openCubeD (0 : Vec3) s,
            (⟪(restrictOpenCubeCFun s A : Vec3 → Vec3C) x,
              (restrictOpenCubeCFun s A : Vec3 → Vec3C) x⟫_ℂ).re := by
        simpa only [Complex.reCLM_apply] using
          (ContinuousLinearMap.integral_comp_comm Complex.reCLM (L2.integrable_inner _ _)).symm
      rw [hre]
      refine integral_congr_ae ?_
      filter_upwards [restrictOpenCubeCFun_coeFn_ae s A] with x hx
      rw [hx]
      have h2 := inner_self_eq_norm_sq (𝕜 := ℂ) (vecToComplex 3 ((A : Vec3 → Vec3) x))
      rw [RCLike.re_eq_complex_re, (vecToComplex 3).norm_map] at h2
      exact h2
    have hR : ‖A‖ ^ 2 = ∫ x : Vec3, ‖(A : Vec3 → Vec3) x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun x => real_inner_self_eq_norm_sq _)
    rw [hL, hR]
    exact setIntegral_le_integral (Lp.memLp A).norm.integrable_sq
      (Eventually.of_forall fun x => sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

private def restrictOpenCubeCLin (s : ℝ) :
    RealFieldL2 →ₗ[ℝ] VecFieldL2 (openCubeD (0 : Vec3) s) where
  toFun := restrictOpenCubeCFun s
  map_add' u v := by
    apply Lp.ext
    filter_upwards [restrictOpenCubeCFun_coeFn_ae s (u + v),
      ae_restrict_of_ae (Lp.coeFn_add u v),
      Lp.coeFn_add (restrictOpenCubeCFun s u) (restrictOpenCubeCFun s v),
      restrictOpenCubeCFun_coeFn_ae s u, restrictOpenCubeCFun_coeFn_ae s v] with x h1 h2 h3 h4 h5
    rw [h1, h3, Pi.add_apply, h4, h5, h2, Pi.add_apply, map_add]
  map_smul' r v := by
    apply Lp.ext
    filter_upwards [restrictOpenCubeCFun_coeFn_ae s (r • v),
      ae_restrict_of_ae (Lp.coeFn_smul r v),
      Lp.coeFn_smul r (restrictOpenCubeCFun s v),
      restrictOpenCubeCFun_coeFn_ae s v] with x h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, Pi.smul_apply, h4]
    ext i; simp [vecToComplex_apply, Complex.real_smul]

/-- Continuous `ℝ`-linear restriction `RealFieldL2 →L[ℝ] VecFieldL2 (openCubeD 0 s)`. -/
def restrictOpenCubeC (s : ℝ) : RealFieldL2 →L[ℝ] VecFieldL2 (openCubeD (0 : Vec3) s) :=
  (restrictOpenCubeCLin s).mkContinuous 1 fun A => by
    rw [one_mul]; exact norm_restrictOpenCubeCFun_le s A

lemma restrictOpenCubeC_coeFn_ae (s : ℝ) (A : RealFieldL2) :
    (restrictOpenCubeC s A : Vec3 → Vec3C) =ᵐ[volume.restrict (openCubeD (0 : Vec3) s)]
      fun x => vecToComplex 3 ((A : Vec3 → Vec3) x) :=
  restrictOpenCubeCFun_coeFn_ae s A

private lemma openCubeD_zero_subset_closedCube (s : ℝ) :
    openCubeD (0 : Vec3) s ⊆ closedCube 0 s := by
  intro x hx
  rw [mem_closedCube]
  intro i
  have hi := (mem_openBox.1 hx) i
  simp only [PiLp.zero_apply, zero_sub, zero_add] at hi ⊢
  rw [sub_zero, abs_le]
  exact ⟨hi.1.le, hi.2.le⟩

/-- **Concrete Divergence-Free Block Projection `BlockProj s`** matching
`Foundations.Analysis.Neumann.divFreeProjCube (0 : Vec3) hs` (`P'_Q = (∇ H¹(Q))⊥`):
`K₀` consists of real `L²(ℝ³; ℝ³)` fields vanishing a.e. outside `openCubeD 0 s` whose restriction
to `openCubeD 0 s` lies in `(∇ H¹(openCubeD 0 s))⊥`. -/
def blockDivFreeProj (s : ℝ) (hs : 0 < s) : BlockProj s where
  hs := hs
  K₀ :=
    LinearMap.ker (setIndicatorL2 (openCubeD (0 : Vec3) s)ᶜ
      (isOpen_openCubeD (0 : Vec3) s).measurableSet.compl).toLinearMap ⊓
    LinearMap.ker (((gradProjCube (0 : Vec3) hs).restrictScalars ℝ).comp
      (restrictOpenCubeC s)).toLinearMap
  isClosed_K₀ := by
    have h1 : IsClosed (LinearMap.ker (setIndicatorL2 (openCubeD (0 : Vec3) s)ᶜ
        (isOpen_openCubeD (0 : Vec3) s).measurableSet.compl).toLinearMap : Set RealFieldL2) :=
      isClosed_singleton.preimage (setIndicatorL2 _ _).continuous
    have h2 : IsClosed (LinearMap.ker (((gradProjCube (0 : Vec3) hs).restrictScalars ℝ).comp
        (restrictOpenCubeC s)).toLinearMap : Set RealFieldL2) :=
      isClosed_singleton.preimage (((gradProjCube (0 : Vec3) hs).restrictScalars ℝ).comp
        (restrictOpenCubeC s)).continuous
    exact h1.inter h2
  supp_K₀ := fun A hA => by
    have hker : setIndicatorL2 (openCubeD (0 : Vec3) s)ᶜ
        (isOpen_openCubeD (0 : Vec3) s).measurableSet.compl A = 0 := hA.1
    have hae := setIndicatorL2_coeFn_ae (openCubeD (0 : Vec3) s)ᶜ
      (isOpen_openCubeD (0 : Vec3) s).measurableSet.compl A
    rw [hker] at hae
    filter_upwards [hae, Lp.coeFn_zero Vec3 2 volume] with x hx1 hx0 hx_not
    have hx_not_open : x ∈ (openCubeD (0 : Vec3) s)ᶜ :=
      fun hopen => hx_not (openCubeD_zero_subset_closedCube s hopen)
    rw [hx0] at hx1
    simpa [Set.indicator_of_mem hx_not_open] using hx1.symm

/-- Polymorphic uniqueness of orthogonal projection onto `P.K₀` (avoids unfolding `P` inside `whnf`). -/
private lemma blockProj_proj₀_eq_of_mem_of_orth {s : ℝ} (P : BlockProj s) {A A_proj : RealFieldL2}
    (hmem : A_proj ∈ P.K₀) (horth : ∀ B ∈ P.K₀, ⟪A - A_proj, B⟫_ℝ = 0) :
    P.proj₀ A = A_proj := by
  have hdiff_mem : P.proj₀ A - A_proj ∈ P.K₀ := P.K₀.sub_mem (P.proj₀_mem A) hmem
  have h1 : ⟪A - P.proj₀ A, P.proj₀ A - A_proj⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.sub_starProjection_mem_orthogonal A) (P.proj₀ A - A_proj) hdiff_mem
  have h2 : ⟪A - A_proj, P.proj₀ A - A_proj⟫_ℝ = 0 := horth _ hdiff_mem
  have h3 : ⟪P.proj₀ A - A_proj, P.proj₀ A - A_proj⟫_ℝ = 0 := by
    calc ⟪P.proj₀ A - A_proj, P.proj₀ A - A_proj⟫_ℝ
        = ⟪(A - A_proj) - (A - P.proj₀ A), P.proj₀ A - A_proj⟫_ℝ := by congr 1; abel
      _ = ⟪A - A_proj, P.proj₀ A - A_proj⟫_ℝ - ⟪A - P.proj₀ A, P.proj₀ A - A_proj⟫_ℝ :=
          inner_sub_left _ _ _
      _ = 0 := by rw [h2, h1, sub_self]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h3)

/-- Exact norm-square coincidence on the reference cube:
`‖(blockDivFreeProj s hs).proj₀ A‖² = ‖divFreeProjCube 0 hs (restrictOpenCubeC s A)‖²`. -/
theorem blockDivFreeProj_proj₀_norm_sq (s : ℝ) (hs : 0 < s) (A : RealFieldL2) :
    ‖(blockDivFreeProj s hs).proj₀ A‖ ^ 2 =
      ‖divFreeProjCube (0 : Vec3) hs (restrictOpenCubeC s A)‖ ^ 2 := by
  let Q := openCubeD (0 : Vec3) s
  have hQ_meas : MeasurableSet Q := (isOpen_openCubeD (0 : Vec3) s).measurableSet
  let aL2 : VecFieldL2 Q := restrictOpenCubeC s A
  have haL2_conj : conjVecFieldL2 aL2 = aL2 := by
    apply Lp.ext
    filter_upwards [conjVecFieldL2_coeFn aL2, restrictOpenCubeC_coeFn_ae s A] with x h1 h2
    rw [h1, h2]; ext i; simp
  let a'L2 : VecFieldL2 Q := divFreeProjCube (0 : Vec3) hs aL2
  have ha'_real : conjVecFieldL2 a'L2 = a'L2 := isReal_divFreeProjCube_of_conj_eq (0 : Vec3) hs haL2_conj
  let a'_fun : Vec3 → Vec3 := Q.indicator (fun x => reVecC ((a'L2 : Vec3 → Vec3C) x))
  have ha'_memQ : MemLp (fun x => reVecC ((a'L2 : Vec3 → Vec3C) x)) 2 (volume.restrict Q) :=
    MemLp.of_le_mul (Lp.memLp a'L2)
      ((continuous_reVecC 3).comp_aestronglyMeasurable (Lp.memLp a'L2).aestronglyMeasurable)
      (c := 1) (Eventually.of_forall fun x => by simpa using norm_reVecC_le _)
  have ha'_mem : MemLp a'_fun 2 volume :=
    (memLp_indicator_iff_restrict hQ_meas.nullMeasurableSet).2 ha'_memQ
  let A_proj : RealFieldL2 := ha'_mem.toLp a'_fun
  have hAproj_ae : (A_proj : Vec3 → Vec3) =ᵐ[volume] a'_fun := ha'_mem.coeFn_toLp
  have hAproj_restr_ae : (restrictOpenCubeC s A_proj : Vec3 → Vec3C) =ᵐ[volume.restrict Q]
      (a'L2 : Vec3 → Vec3C) := by
    have hconj_ae : (fun x => conjVecC ((a'L2 : Vec3 → Vec3C) x)) =ᵐ[volume.restrict Q]
        (a'L2 : Vec3 → Vec3C) := by
      have h1 := conjVecFieldL2_coeFn a'L2
      rw [ha'_real] at h1
      exact h1.symm
    filter_upwards [restrictOpenCubeC_coeFn_ae s A_proj, ae_restrict_of_ae hAproj_ae,
      ae_restrict_mem hQ_meas, hconj_ae] with x h1 h2 hxQ h4
    rw [h1, h2]
    dsimp only [a'_fun]
    rw [Set.indicator_of_mem hxQ]
    exact vecToComplex_reVecC_of_conj_eq h4
  have hAproj_restr : restrictOpenCubeC s A_proj = a'L2 := Lp.ext hAproj_restr_ae
  -- Step 1: `A_proj ∈ (blockDivFreeProj s hs).K₀`
  have hAproj_mem : A_proj ∈ (blockDivFreeProj s hs).K₀ := by
    constructor
    · change setIndicatorL2 Qᶜ hQ_meas.compl A_proj = 0
      apply Lp.ext
      filter_upwards [setIndicatorL2_coeFn_ae Qᶜ hQ_meas.compl A_proj, hAproj_ae,
        Lp.coeFn_zero Vec3 2 volume] with x h1 h2 h0
      rw [h1, h0]
      by_cases hx : x ∈ Q
      · exact Set.indicator_of_notMem (by simp [hx]) _
      · rw [Set.indicator_of_mem hx, h2]
        exact Set.indicator_of_notMem hx _
    · change gradProjCube (0 : Vec3) hs (restrictOpenCubeC s A_proj) = 0
      rw [hAproj_restr]
      have h1 : gradProjCube (0 : Vec3) hs a'L2 = a'L2 - divFreeProjCube (0 : Vec3) hs a'L2 := by
        have := gradProjCube_add_divFreeProjCube (0 : Vec3) hs a'L2
        exact eq_sub_of_add_eq this
      have h2 : divFreeProjCube (0 : Vec3) hs a'L2 = a'L2 := by
        have := hasOrthogonalProjection_gradSubspaceOn_openCubeD (0 : Vec3) hs
        exact Submodule.starProjection_eq_self_iff.2 (divFreeProjCube_mem_orthogonal (0 : Vec3) hs aL2)
      rw [h1, h2, sub_self]
  -- Step 2: `A - A_proj ⊥ (blockDivFreeProj s hs).K₀`
  have hAproj_orth : ∀ B ∈ (blockDivFreeProj s hs).K₀, ⟪A - A_proj, B⟫_ℝ = 0 := by
    intro B hB
    have hB_out : ∀ᵐ x : Vec3, x ∉ Q → (B : Vec3 → Vec3) x = 0 := by
      have hker : setIndicatorL2 Qᶜ hQ_meas.compl B = 0 := hB.1
      have hae := setIndicatorL2_coeFn_ae Qᶜ hQ_meas.compl B
      rw [hker] at hae
      filter_upwards [hae, Lp.coeFn_zero Vec3 2 volume] with x h1 h0 hx
      rw [h0] at h1
      simpa [Set.indicator_of_mem (show x ∈ Qᶜ from hx)] using h1.symm
    have hB_orth : restrictOpenCubeC s B ∈ (gradSubspaceOn Q)ᗮ := by
      have hker : gradProjCube (0 : Vec3) hs (restrictOpenCubeC s B) = 0 := hB.2
      have hdiv : divFreeProjCube (0 : Vec3) hs (restrictOpenCubeC s B) = restrictOpenCubeC s B := by
        rw [divFreeProjCube_apply, hker, sub_zero]
      rw [← hdiv]
      exact divFreeProjCube_mem_orthogonal (0 : Vec3) hs _
    have hgrad_mem : aL2 - a'L2 ∈ gradSubspaceOn Q := by
      have heq : aL2 - a'L2 = gradProjCube (0 : Vec3) hs aL2 :=
        (eq_sub_of_add_eq (gradProjCube_add_divFreeProjCube (0 : Vec3) hs aL2)).symm
      rw [heq]
      exact gradProjCube_mem (0 : Vec3) hs aL2
    have hinnerC : ⟪aL2 - a'L2, restrictOpenCubeC s B⟫_ℂ = 0 :=
      hB_orth (aL2 - a'L2) hgrad_mem
    have hre0 : (⟪aL2 - a'L2, restrictOpenCubeC s B⟫_ℂ).re = 0 := by rw [hinnerC, Complex.zero_re]
    rw [L2.inner_def] at hre0 ⊢
    have hcomm : (∫ x in Q, ⟪((aL2 - a'L2 : VecFieldL2 Q) : Vec3 → Vec3C) x,
        (restrictOpenCubeC s B : Vec3 → Vec3C) x⟫_ℂ).re =
        ∫ x in Q, (⟪((aL2 - a'L2 : VecFieldL2 Q) : Vec3 → Vec3C) x,
          (restrictOpenCubeC s B : Vec3 → Vec3C) x⟫_ℂ).re := by
      simpa only [Complex.reCLM_apply] using
        (ContinuousLinearMap.integral_comp_comm Complex.reCLM (L2.integrable_inner _ _)).symm
    rw [hcomm] at hre0
    have hind : ∫ x : Vec3, ⟪((A - A_proj : RealFieldL2) : Vec3 → Vec3) x, (B : Vec3 → Vec3) x⟫_ℝ =
        ∫ x in Q, ⟪((A - A_proj : RealFieldL2) : Vec3 → Vec3) x, (B : Vec3 → Vec3) x⟫_ℝ := by
      rw [← integral_indicator hQ_meas]
      refine integral_congr_ae ?_
      filter_upwards [hB_out] with x hx
      by_cases hxQ : x ∈ Q
      · rw [Set.indicator_of_mem hxQ]
      · rw [Set.indicator_of_notMem hxQ, hx hxQ, inner_zero_right]
    rw [hind, ← hre0]
    refine integral_congr_ae ?_
    have hdiff_ae : ((aL2 - a'L2 : VecFieldL2 Q) : Vec3 → Vec3C) =ᵐ[volume.restrict Q]
        fun x => vecToComplex 3 (((A - A_proj : RealFieldL2) : Vec3 → Vec3) x) := by
      filter_upwards [Lp.coeFn_sub aL2 a'L2, restrictOpenCubeC_coeFn_ae s A,
        hAproj_restr_ae, restrictOpenCubeC_coeFn_ae s A_proj,
        ae_restrict_of_ae (Lp.coeFn_sub A A_proj)] with x h1 h2 h3 h4 h5
      rw [h1, Pi.sub_apply, h2, ← h3, h4, h5, Pi.sub_apply, map_sub]
    filter_upwards [hdiff_ae, restrictOpenCubeC_coeFn_ae s B] with x h1 h2
    rw [h1, h2, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Complex.re_sum, star_trivial]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ((B : Vec3 → Vec3) x).ofLp i * ((A - A_proj : RealFieldL2) x).ofLp i =
      ((vecToComplex 3 ((B : Vec3 → Vec3) x) i) *
        starRingEnd ℂ (vecToComplex 3 ((A - A_proj : RealFieldL2) x) i)).re
    rw [vecToComplex_apply, vecToComplex_apply, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  -- Step 3: Uniqueness of orthogonal projection gives `(blockDivFreeProj s hs).proj₀ A = A_proj`
  have hproj_eq : (blockDivFreeProj s hs).proj₀ A = A_proj :=
    blockProj_proj₀_eq_of_mem_of_orth (blockDivFreeProj s hs) hAproj_mem hAproj_orth
  -- Step 4: Evaluate `‖A_proj‖² = ‖a'L2‖²`
  rw [hproj_eq]
  have hL : ‖A_proj‖ ^ 2 = ∫ x in Q, ‖(A_proj : Vec3 → Vec3) x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_indicator hQ_meas]
    refine integral_congr_ae ?_
    filter_upwards [hAproj_ae] with x hx
    by_cases hxQ : x ∈ Q
    · rw [Set.indicator_of_mem hxQ, real_inner_self_eq_norm_sq]
    · rw [Set.indicator_of_notMem hxQ, hx]
      dsimp only [a'_fun]
      rw [Set.indicator_of_notMem hxQ, inner_zero_left]
  have hR : ‖a'L2‖ ^ 2 = ∫ x in Q, ‖(a'L2 : Vec3 → Vec3C) x‖ ^ 2 := by
    have h1 : (‖a'L2‖ ^ 2 : ℝ) = (⟪a'L2, a'L2⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) a'L2).symm
    rw [h1, L2.inner_def]
    have hre : (∫ x in Q, ⟪(a'L2 : Vec3 → Vec3C) x, (a'L2 : Vec3 → Vec3C) x⟫_ℂ).re =
        ∫ x in Q, (⟪(a'L2 : Vec3 → Vec3C) x, (a'L2 : Vec3 → Vec3C) x⟫_ℂ).re := by
      simpa only [Complex.reCLM_apply] using
        (ContinuousLinearMap.integral_comp_comm Complex.reCLM (L2.integrable_inner _ _)).symm
    rw [hre]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      simpa only [RCLike.re_eq_complex_re] using
        inner_self_eq_norm_sq (𝕜 := ℂ) ((a'L2 : Vec3 → Vec3C) x))
  rw [hL, hR]
  refine integral_congr_ae ?_
  filter_upwards [hAproj_restr_ae, restrictOpenCubeC_coeFn_ae s A_proj] with x h1 h2
  rw [← h1, h2, (vecToComplex 3).norm_map]

/-- Exact block-energy coincidence for every center `z ∈ ℝ³`:
`(blockDivFreeProj s hs).blockEnergy z A = ‖divFreeProjCube 0 hs (restrictOpenCubeC s (τ_{-z} A))‖²`. -/
theorem blockDivFreeProj_blockEnergy_eq (s : ℝ) (hs : 0 < s) (z : Vec3) (A : RealFieldL2) :
    (blockDivFreeProj s hs).blockEnergy z A =
      ‖divFreeProjCube (0 : Vec3) hs (restrictOpenCubeC s (fieldTranslate (-z) A))‖ ^ 2 := by
  unfold BlockProj.blockEnergy
  rw [BlockProj.projAt_apply, (fieldTranslate z).norm_map]
  exact blockDivFreeProj_proj₀_norm_sq s hs (fieldTranslate (-z) A)

end ConcreteBlockProj

/-! ### 2. Canonical Computational-Unit Fiber & Ground-State Bridge -/

section CanonicalFiberGroundState

/-- Exact operator coincidence between `Statements.pfFiberComp c π e` and
`PhysicalChannel.partIIFiberHamiltonian c (-e)`. -/
theorem pfFiberComp_eq_partIIFiberHamiltonian (c e : ℝ) (hc : 0 < c) (P : Vec3) :
    pfFiberComp c Real.pi e hc Real.pi_pos P =
      partIIFiberHamiltonian c (-e) hc P := by
  rw [pfFiberComp_eq_pfFiberHamiltonian c Real.pi e hc Real.pi_pos P,
    pfFiberHamiltonian_eq_partI (1 / c) Real.pi (-e) (by positivity) Real.pi_pos P,
    partIIFiberHamiltonian_eq_pfFiberHamiltonian c (-e) hc P]
  have haux : ∀ (m₁ m₂ : ℝ) (h₁ : 0 < m₁) (h₂ : 0 < m₂), m₁ = m₂ →
      PartI.pfFiberHamiltonian m₁ Real.pi (-e) h₁ Real.pi_pos P =
        PartI.pfFiberHamiltonian m₂ Real.pi (-e) h₂ Real.pi_pos P := by
    rintro _ _ _ _ rfl; rfl
  exact haux (1 / c) c⁻¹ (by positivity) (inv_pos.2 hc) (one_div c)

/-- Exact zero-momentum fiber energy coincidence between `Statements.pfFiberComp` and
`partIIFiberHamiltonian`. -/
theorem infSpectrum_pfFiberComp_eq_partII (c e : ℝ) (hc : 0 < c) (P : Vec3) :
    infSpectrum (pfFiberComp c Real.pi e hc Real.pi_pos P).toPMap =
      infSpectrum (partIIFiberHamiltonian c (-e) hc P).toPMap :=
  congrArg (fun S : SelfAdjointOperator PFFockSpace => infSpectrum S.toPMap)
    (pfFiberComp_eq_partIIFiberHamiltonian c e hc P)

/-- Exact effective-mass ratio identity linking `Statements.h_ratio α lam` directly to
`hLsOf` on `partIIFiberHamiltonian (kinCoeff lam) (-√(4πα))`. -/
theorem h_ratio_eq_hLsOf_partII (α lam : ℝ) (hα : 0 < α) (hlam : 0 < lam) :
    let c := kinCoeff lam
    let hc := kinCoeff_pos hlam
    let e := Real.sqrt (4 * Real.pi * α)
    Statements.h_ratio α lam =
      hLsOf (fun P => infSpectrum (partIIFiberHamiltonian c (-e) hc P).toPMap) (1 / c) := by
  intro c hc e
  rw [Statements.h_ratio_eq_comp hα hlam]
  have hm_eq : Real.pi / lam = 1 / c := by
    dsimp only [c, kinCoeff]
    field_simp [hlam.ne', Real.pi_pos.ne']
  rw [hm_eq]
  unfold Statements.h_ls
  refine hLsOf_congr fun p => ?_
  rw [Statements.fiberGroundEnergy, dite_eq_left ⟨by positivity, Real.pi_pos⟩,
    ← pfFiberComp_eq_pfFiberHamiltonian c Real.pi e hc Real.pi_pos (p • stdBasis 2)]
  exact infSpectrum_pfFiberComp_eq_partII c e hc (p • stdBasis 2)

/-- Polymorphic zero-residual eigenstate quadratic-form identity for `fiberHamiltonian data c e 1 0`
transferred along `heq : H₁ = fiberHamiltonian data c e 1 hc zero_lt_one 0`
(keeping `data` and `H₁` abstract avoids any kernel unfolding of `pfSharpCutoffData` or `pfFiberComp`). -/
private lemma fiberHamiltonian_zero_eig_form_eq_of_eq (data : CouplingData 3) (c e : ℝ) (hc : 0 < c)
    (H₁ : SelfAdjointOperator (FockSpace (TransversePhotonSpace 3)))
    (heq : H₁ = fiberHamiltonian data c e 1 hc zero_lt_one 0)
    (ψ : H₁.toPMap.domain)
    (hnorm : ‖(ψ : FockSpace (TransversePhotonSpace 3))‖ = 1)
    (heig : H₁.toPMap ψ =
      (infSpectrum H₁.toPMap : ℂ) • (ψ : FockSpace (TransversePhotonSpace 3))) :
    ∃ (hψ_S : (ψ : FockSpace (TransversePhotonSpace 3)) ∈ (weightedAnnihilate sqrtOmegaOp).domain)
      (hψ_V : ∀ j : Fin 3, (ψ : FockSpace (TransversePhotonSpace 3)) ∈ (partIIVelOp data e j).domain),
      (c / 2) * (∑ j : Fin 3, ‖partIIVelOp data e j ⟨ψ.1, hψ_V j⟩‖ ^ 2) +
        ‖weightedAnnihilate sqrtOmegaOp ⟨ψ.1, hψ_S⟩‖ ^ 2 =
      infSpectrum (fiberHamiltonian data c e 1 hc zero_lt_one 0).toPMap := by
  subst heq
  let E : ℝ := infSpectrum (fiberHamiltonian data c e 1 hc zero_lt_one 0).toPMap
  let hψ_f : ψ.1 ∈ fiberFormDomain 3 := ψ.2.1
  let hψ_S : ψ.1 ∈ (weightedAnnihilate sqrtOmegaOp).domain :=
    weightedAnnihilate_sqrtOmega_domain_eq_Hf_form.symm ▸ hψ_f.2
  let hψ_V : ∀ j : Fin 3, ψ.1 ∈ (partIIVelOp data e j).domain := fun _ => hψ_f
  refine ⟨hψ_S, hψ_V, ?_⟩
  have hres := fiberHamiltonian_zero_hH_res data c e hc ψ E ⟨ψ.1, hψ_f⟩
  dsimp only at hres
  have hres0 : (fiberHamiltonian data c e 1 hc zero_lt_one 0).toPMap ψ - (E : ℂ) • ψ.1 = 0 :=
    sub_eq_zero.2 heig
  have hinner_self : ⟪ψ.1, ψ.1⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hnorm]; simp
  rw [hres0, add_zero, inner_smul_right, hinner_self, mul_one, Complex.ofReal_re] at hres
  change _ = E
  rw [← hres]
  refine congrArg₂ (· + ·) (congrArg _ (Finset.sum_congr rfl fun j _ => ?_)) ?_
  · simpa only [RCLike.re_eq_complex_re] using
      (inner_self_eq_norm_sq (𝕜 := ℂ) (partIIVelOp data e j ⟨ψ.1, hψ_f⟩)).symm
  · simpa only [RCLike.re_eq_complex_re] using
      (inner_self_eq_norm_sq (𝕜 := ℂ) (weightedAnnihilate sqrtOmegaOp ⟨ψ.1, hψ_S⟩)).symm

/-- Exact domain membership and zero-residual ground-state quadratic-form identity for the
canonical ground state `ψ₀ := CitedFacts.pfCompGroundState c π e hc π_pos` viewed on
`partIIFiberHamiltonian c (-e) hc 0`. -/
theorem pfCompGroundState_partII_form_eq (c e : ℝ) (hc : 0 < c) :
    let ψ₀ : PFFockSpace := (pfCompGroundState c Real.pi e hc Real.pi_pos : PFFockSpace)
    let data := PartI.pfSharpCutoffData Real.pi Real.pi_pos
    ∃ (hψ_S : ψ₀ ∈ (weightedAnnihilate sqrtOmegaOp).domain)
      (hψ_V : ∀ j : Fin 3, ψ₀ ∈ (partIIVelOp data (-e) j).domain),
      ‖ψ₀‖ = 1 ∧
      (c / 2) * (∑ j : Fin 3, ‖partIIVelOp data (-e) j ⟨ψ₀, hψ_V j⟩‖ ^ 2) +
        ‖weightedAnnihilate sqrtOmegaOp ⟨ψ₀, hψ_S⟩‖ ^ 2 =
      infSpectrum (partIIFiberHamiltonian c (-e) hc 0).toPMap := by
  intro ψ₀ data
  obtain ⟨hψ_S, hψ_V, hform⟩ := fiberHamiltonian_zero_eig_form_eq_of_eq
    data c (-e) hc (pfFiberComp c Real.pi e hc Real.pi_pos 0)
    (pfFiberComp_eq_partIIFiberHamiltonian c e hc 0)
    (pfCompGroundState c Real.pi e hc Real.pi_pos)
    (pfCompGroundState_norm c Real.pi e hc Real.pi_pos)
    (pfCompGroundState_eig c Real.pi e hc Real.pi_pos)
  exact ⟨hψ_S, hψ_V, pfCompGroundState_norm c Real.pi e hc Real.pi_pos, hform⟩

/-- **Unconditional mass-ratio lower bound `1 ≤ Statements.h_ratio α lam`** for all
`α > 0` and `lam > 0`: proved directly from the `X = 0` variational boost bound on
`pfCompGroundState` and `lem_consumer_approx_seq`. -/
theorem h_ratio_ge_one (α lam : ℝ) (hα : 0 < α) (hlam : 0 < lam) :
    (1 : ENNReal) ≤ Statements.h_ratio α lam := by
  set c := kinCoeff lam
  have hc : 0 < c := kinCoeff_pos hlam
  set e := Real.sqrt (4 * Real.pi * α)
  set data := PartI.pfSharpCutoffData Real.pi Real.pi_pos
  set E : Vec3 → ℝ := fun P => infSpectrum (partIIFiberHamiltonian c (-e) hc P).toPMap
  rw [h_ratio_eq_hLsOf_partII α lam hα hlam]
  obtain ⟨hψ_S, hψ_V, hψ_norm, hgs_form⟩ := pfCompGroundState_partII_form_eq c e hc
  set ψ₀ : PFFockSpace := (pfCompGroundState c Real.pi e hc Real.pi_pos : PFFockSpace)
  have hcons := lem_consumer_approx_seq (E := E) (c := c) (B_star := c) hc hc.le
    (fun p => partIIFiberHamiltonian_diamagnetic c (-e) hc (p • stdBasis 2))
    (fun δ hδ => by
      refine ⟨0, -c * (⟪partIIVelOp data (-e) 2 ⟨ψ₀, hψ_V 2⟩, ψ₀⟫_ℂ).re, c,
        le_refl 0, hδ.le, hc.le, by linarith, fun p => ?_⟩
      have hvar := fiberHamiltonian_boost_variational_lower data c (-e) hc (p • stdBasis 2)
        ψ₀ hψ_S hψ_V hψ_norm
      have hexp : ∑ j : Fin 3,
          ‖partIIVelOp data (-e) j ⟨ψ₀, hψ_V j⟩ - (((p • stdBasis 2) j : ℝ) : ℂ) • ψ₀‖ ^ 2 =
          (∑ j : Fin 3, ‖partIIVelOp data (-e) j ⟨ψ₀, hψ_V j⟩‖ ^ 2) -
            2 * p * (⟪partIIVelOp data (-e) 2 ⟨ψ₀, hψ_V 2⟩, ψ₀⟫_ℂ).re + p ^ 2 := by
        have hterm : ∀ j : Fin 3,
            ‖partIIVelOp data (-e) j ⟨ψ₀, hψ_V j⟩ - (((p • stdBasis 2) j : ℝ) : ℂ) • ψ₀‖ ^ 2 =
              ‖partIIVelOp data (-e) j ⟨ψ₀, hψ_V j⟩‖ ^ 2 -
              2 * ((p • stdBasis 2) j) * (⟪partIIVelOp data (-e) j ⟨ψ₀, hψ_V j⟩, ψ₀⟫_ℂ).re +
              ((p • stdBasis 2) j) ^ 2 := fun j => by
          rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_eq_complex_re, norm_smul, Complex.norm_real,
            hψ_norm, mul_one, Real.norm_eq_abs, sq_abs, inner_smul_right, Complex.re_ofReal_mul]
          ring
        simp_rw [hterm]
        have h0 : (p • stdBasis (2 : Fin 3)).ofLp 0 = 0 := by
          simp [stdBasis, EuclideanSpace.single]
        have h1 : (p • stdBasis (2 : Fin 3)).ofLp 1 = 0 := by
          simp [stdBasis, EuclideanSpace.single]
        have h2 : (p • stdBasis (2 : Fin 3)).ofLp 2 = p := by
          simp [stdBasis, EuclideanSpace.single]
        rw [Fin.sum_univ_three, Fin.sum_univ_three, h0, h1, h2]
        ring
      change E (p • stdBasis 2) ≤ _ at hvar
      rw [hexp] at hvar
      have hE0 : (c / 2) * ∑ j : Fin 3, ‖partIIVelOp data (-e) j ⟨ψ₀, hψ_V j⟩‖ ^ 2 +
          ‖weightedAnnihilate sqrtOmegaOp ⟨ψ₀, hψ_S⟩‖ ^ 2 = E 0 := hgs_form
      linarith)
  have hge := hcons.2.2
  rwa [ENNReal.div_self (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top] at hge

end CanonicalFiberGroundState

/-! ### 3. Concrete Finite-`λ` Boost Estimate (`concrete_Xw_boost_bound`) -/

section ConcreteFiniteBoost

/-- Helper: `‖coreLocator χ_W φM a_c A‖ ≤ r_W` whenever `0 ≤ χ_W`, `χ_W = 0` outside
`closedBall 0 r_W`, `0 ≤ φM`, and `0 < a_c`. -/
lemma norm_coreLocator_le {χ_W : Vec3 → ℝ} {φM : Vec3 → RealFieldL2 → ℝ}
    {r_W a_c : ℝ} (hrW : 0 < r_W) (hac : 0 < a_c)
    (hχ_cont : Continuous χ_W) (hχ_nn : ∀ Y, 0 ≤ χ_W Y)
    (hχ_supp : ∀ Y, r_W < ‖Y‖ → χ_W Y = 0)
    (hφ_nn : ∀ Y A, 0 ≤ φM Y A) (hφ_cont : ∀ A, Continuous (fun Y => φM Y A))
    (A : RealFieldL2) :
    ‖coreLocator χ_W φM a_c A‖ ≤ r_W := by
  set B := Metric.closedBall (0 : Vec3) r_W
  have hint_W : Integrable (fun Y : Vec3 => χ_W Y * φM Y A) volume := by
    have hio : IntegrableOn (fun Y : Vec3 => χ_W Y * φM Y A) B volume :=
      (hχ_cont.mul (hφ_cont A)).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    have heq : (fun Y : Vec3 => χ_W Y * φM Y A) = B.indicator (fun Y => χ_W Y * φM Y A) := by
      funext Y; by_cases hY : Y ∈ B
      · rw [Set.indicator_of_mem hY]
      · rw [Set.indicator_of_notMem hY]
        rw [hχ_supp Y (by simpa [B, Metric.mem_closedBall, dist_zero_right] using hY), zero_mul]
    rw [heq]; exact hio.integrable_indicator measurableSet_closedBall
  have hint_N : Integrable (fun Y : Vec3 => (χ_W Y * φM Y A) • Y) volume := by
    have hio : IntegrableOn (fun Y : Vec3 => (χ_W Y * φM Y A) • Y) B volume :=
      ((hχ_cont.mul (hφ_cont A)).smul continuous_id).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)
    have heq : (fun Y : Vec3 => (χ_W Y * φM Y A) • Y) = B.indicator (fun Y => (χ_W Y * φM Y A) • Y) := by
      funext Y; by_cases hY : Y ∈ B
      · rw [Set.indicator_of_mem hY]
      · rw [Set.indicator_of_notMem hY]
        rw [hχ_supp Y (by simpa [B, Metric.mem_closedBall, dist_zero_right] using hY), zero_mul, zero_smul]
    rw [heq]; exact hio.integrable_indicator measurableSet_closedBall
  have hW_nn : 0 ≤ coreLocatorMass χ_W φM A :=
    integral_nonneg fun Y => mul_nonneg (hχ_nn Y) (hφ_nn Y A)
  have hden_pos : 0 < liftedDenom a_c (coreLocatorMass χ_W φM A) :=
    liftedDenom_pos hac hW_nn
  have hW_le_den : coreLocatorMass χ_W φM A ≤ liftedDenom a_c (coreLocatorMass χ_W φM A) :=
    self_le_liftedDenom hac
  unfold coreLocator
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hden_pos.le)]
  have h1 := norm_integral_le_integral_norm (μ := volume) (fun Y : Vec3 => (χ_W Y * φM Y A) • Y)
  have h2 : ∫ Y : Vec3, ‖(χ_W Y * φM Y A) • Y‖ ≤ ∫ Y : Vec3, (χ_W Y * φM Y A) * r_W := by
    refine integral_mono hint_N.norm (hint_W.mul_const r_W) fun Y => ?_
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hχ_nn Y) (hφ_nn Y A))]
    by_cases hY : ‖Y‖ ≤ r_W
    · exact mul_le_mul_of_nonneg_left hY (mul_nonneg (hχ_nn Y) (hφ_nn Y A))
    · rw [hχ_supp Y (not_le.1 hY), zero_mul, zero_mul, zero_mul]
  rw [integral_mul_const] at h2
  have hnum : ‖∫ Y : Vec3, (χ_W Y * φM Y A) • Y‖ ≤ coreLocatorMass χ_W φM A * r_W := h1.trans h2
  calc (liftedDenom a_c (coreLocatorMass χ_W φM A))⁻¹ * ‖∫ Y : Vec3, (χ_W Y * φM Y A) • Y‖
      ≤ (liftedDenom a_c (coreLocatorMass χ_W φM A))⁻¹ * (coreLocatorMass χ_W φM A * r_W) :=
        mul_le_mul_of_nonneg_left hnum (inv_nonneg.2 hden_pos.le)
    _ ≤ (liftedDenom a_c (coreLocatorMass χ_W φM A))⁻¹ *
        (liftedDenom a_c (coreLocatorMass χ_W φM A) * r_W) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW_le_den hrW.le) (inv_nonneg.2 hden_pos.le)
    _ = r_W := by field_simp [hden_pos.ne']

/-- Pullback of any closed subset of `RealFieldL2` along `physFieldA Λ R` is measurable on
`QSpace PhysQIdx`. -/
lemma measurableSet_preimage_physFieldA_of_isClosed (Λ R : ℝ) (hΛ : 0 < Λ) (hR : 0 < R)
    {F : Set RealFieldL2} (hF : IsClosed F) :
    MeasurableSet ((physFieldA Λ R hΛ hR) ⁻¹' F) := by
  by_cases hne : F.Nonempty
  · have heq : (physFieldA Λ R hΛ hR) ⁻¹' F =
        {q : QSpace PhysQIdx | Metric.infDist (physFieldA Λ R hΛ hR q) F = 0} := by
      ext q
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      rw [hF.mem_iff_infDist_zero hne]
    rw [heq]
    exact (measurable_comp_physFieldA Λ R hΛ hR (Metric.continuous_infDist_pt F))
      (measurableSet_singleton 0)
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, Set.preimage_empty]
    exact MeasurableSet.empty

/-- Pullback of any open subset of `RealFieldL2` along `physFieldA Λ R` is measurable on
`QSpace PhysQIdx`. -/
lemma measurableSet_preimage_physFieldA_of_isOpen (Λ R : ℝ) (hΛ : 0 < Λ) (hR : 0 < R)
    {U : Set RealFieldL2} (hU : IsOpen U) :
    MeasurableSet ((physFieldA Λ R hΛ hR) ⁻¹' U) := by
  have heq : (physFieldA Λ R hΛ hR) ⁻¹' U = ((physFieldA Λ R hΛ hR) ⁻¹' Uᶜ)ᶜ := by
    ext q; simp
  rw [heq]
  exact (measurableSet_preimage_physFieldA_of_isClosed Λ R hΛ hR hU.isClosed_compl).compl

/-- Compactness-projection closedness of the core window-edge event `ℬ_θ` in `RealFieldL2`. -/
lemma isClosed_Btheta {s : ℝ} (P : BlockProj s) {τ b_θ g_s r_near r_W R_c : ℝ}
    (hτ : 0 < τ) (hb : 0 < b_θ) :
    IsClosed {A : RealFieldL2 | ∃ y : Vec3,
      r_near ≤ ‖y‖ ∧ ‖y‖ ≤ r_W + R_c ∧ P.localFieldLevel τ b_θ y A ≤ g_s} := by
  let K : Set Vec3 := {y : Vec3 | r_near ≤ ‖y‖ ∧ ‖y‖ ≤ r_W + R_c}
  have hK_comp : IsCompact K := by
    have hsub : K = Metric.closedBall (0 : Vec3) (r_W + R_c) ∩ {y : Vec3 | r_near ≤ ‖y‖} := by
      ext y; simp [K, Metric.mem_closedBall, dist_zero_right, and_comm]
    rw [hsub]
    exact (isCompact_closedBall (0 : Vec3) (r_W + R_c)).inter_right
      (isClosed_le continuous_const continuous_norm)
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK_comp
  let F : Set (K × RealFieldL2) := {p | P.localFieldLevel τ b_θ p.1.1 p.2 ≤ g_s}
  have hF_closed : IsClosed F :=
    isClosed_le ((continuous_localFieldLevel_prod P hτ hb).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)) continuous_const
  have himg : Prod.snd '' F = {A : RealFieldL2 | ∃ y : Vec3,
      r_near ≤ ‖y‖ ∧ ‖y‖ ≤ r_W + R_c ∧ P.localFieldLevel τ b_θ y A ≤ g_s} := by
    ext A
    simp only [Set.mem_image, Set.mem_ofPred_eq, F]
    constructor
    · rintro ⟨⟨⟨y, hyK⟩, B⟩, hle, hBA⟩
      dsimp only at hle hBA
      subst hBA
      exact ⟨y, hyK.1, hyK.2, hle⟩
    · rintro ⟨y, h1, h2, hle⟩
      exact ⟨(⟨y, h1, h2⟩, A), hle, rfl⟩
  rw [← himg]
  exact isClosedMap_snd_of_compactSpace F hF_closed

/-- Polymorphic composition with an uncurried continuous map (prevents `whnf` from unfolding
`RealFieldL2 = Lp Vec3 2 volume` during higher-order unification). -/
private lemma continuous_uncurry_comp {α β γ δ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] [TopologicalSpace δ] {f : α → β → γ}
    (hf : Continuous (fun p : α × β => f p.1 p.2))
    {g : δ → α} {h : δ → β} (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun d => f (g d) (h d)) :=
  hf.comp (hg.prodMk hh)

/-- Polymorphic left section of a jointly continuous map. -/
private lemma continuous_uncurry_left {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {f : α → β → γ}
    (hf : Continuous (fun p : α × β => f p.1 p.2)) (b : β) :
    Continuous (fun a => f a b) :=
  continuous_uncurry_comp hf continuous_id continuous_const

/-- Polymorphic right section of a jointly continuous map. -/
private lemma continuous_uncurry_right {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {f : α → β → γ}
    (hf : Continuous (fun p : α × β => f p.1 p.2)) (a : α) :
    Continuous (fun b => f a b) :=
  continuous_uncurry_comp hf continuous_const continuous_id

/-- Openness of the shell event `Γ'_ρ` in `RealFieldL2` (via the shift `Z = Y - X_c A`). -/
lemma isOpen_shellEvent {s : ℝ} (P : BlockProj s) {τ_w b g_w ρ : ℝ}
    (hτ : 0 < τ_w) (hb : 0 < b) {X_c : RealFieldL2 → Vec3} (hXc_cont : Continuous X_c) :
    IsOpen {A : RealFieldL2 | ∃ Y : Vec3,
      ρ / 2 ≤ ‖Y - X_c A‖ ∧ ‖Y - X_c A‖ ≤ ρ ∧ P.localFieldLevel τ_w b Y A < g_w} := by
  let Ann : Set Vec3 := {Z : Vec3 | ρ / 2 ≤ ‖Z‖ ∧ ‖Z‖ ≤ ρ}
  have heq : {A : RealFieldL2 | ∃ Y : Vec3,
      ρ / 2 ≤ ‖Y - X_c A‖ ∧ ‖Y - X_c A‖ ≤ ρ ∧ P.localFieldLevel τ_w b Y A < g_w} =
      ⋃ Z : Ann, {A : RealFieldL2 | P.localFieldLevel τ_w b (Z.1 + X_c A) A < g_w} := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
    constructor
    · rintro ⟨Y, h1, h2, hlt⟩
      refine ⟨Y - X_c A, ⟨h1, h2⟩, ?_⟩
      simpa only [sub_add_cancel] using hlt
    · rintro ⟨Z, ⟨h1, h2⟩, hlt⟩
      refine ⟨Z + X_c A, ?_, ?_, hlt⟩ <;> simpa only [add_sub_cancel_right]
  rw [heq]
  refine isOpen_iUnion fun Z => ?_
  exact isOpen_lt
    (continuous_uncurry_comp (continuous_localFieldLevel_prod P hτ hb)
      (continuous_const.add hXc_cont) continuous_id)
    continuous_const

/-- Polymorphic dominated-convergence continuity for a parametric set integral over a
finite-measure subset of `Vec3` (prevents `whnf` from unfolding `RealFieldL2`). -/
private lemma continuous_setIntegral_of_bounded_cont {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {B : Set Vec3} (hB_fin : volume B ≠ ⊤)
    {F : X → Vec3 → ℝ} {C : ℝ}
    (hF_meas : ∀ a, AEStronglyMeasurable (F a) (volume.restrict B))
    (hF_bd : ∀ a, ∀ᵐ y ∂volume.restrict B, ‖F a y‖ ≤ C)
    (hF_cont : ∀ᵐ y ∂volume.restrict B, Continuous (fun a => F a y)) :
    Continuous (fun a => ∫ y in B, F a y) :=
  continuous_of_dominated hF_meas hF_bd (integrableOn_const hB_fin) hF_cont

/-- Continuity of `coreLocatorMass (coreWindow r_W w) (coreWeight P τ b_θ g_s R_c M₀)` on
`RealFieldL2`. -/
lemma continuous_concrete_coreLocatorMass {s : ℝ} (P : BlockProj s)
    {τ b_θ g_s R_c M₀ r_W w : ℝ}
    (hτ : 0 < τ) (hb : 0 < b_θ) (hRc : 0 < R_c) (hw : 0 < w) (hw_lt : w < r_W) :
    Continuous (coreLocatorMass (coreWindow r_W w) (coreWeight P τ b_θ g_s R_c M₀)) := by
  let χ_W := coreWindow r_W w
  let φM := coreWeight P τ b_θ g_s R_c M₀
  have hχ_c : Continuous χ_W := (coreWindow_contDiff hw hw_lt (n := 0)).continuous
  have hφ_c : Continuous (fun p : Vec3 × RealFieldL2 => φM p.1 p.2) :=
    (phiWeight_contDiff M₀ (n := 0)).continuous.comp (continuous_coreBallMass_prod P hτ hb g_s R_c)
  set B := Metric.closedBall (0 : Vec3) r_W
  have heq : coreLocatorMass χ_W φM = fun A => ∫ Y in B, χ_W Y * φM Y A := by
    funext A; unfold coreLocatorMass
    rw [← integral_indicator measurableSet_closedBall]
    congr 1; funext Y
    by_cases hY : Y ∈ B
    · rw [Set.indicator_of_mem hY]
    · rw [Set.indicator_of_notMem hY]
      have hgt : r_W < ‖Y‖ := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hY
      dsimp only [χ_W]; rw [coreWindow_eq_zero hw hgt.le, zero_mul]
  rw [heq]
  exact continuous_setIntegral_of_bounded_cont
    (F := fun A Y => χ_W Y * φM Y A)
    (measure_closedBall_lt_top (x := (0 : Vec3)) (r := r_W)).ne
    (C := Real.exp 1)
    (fun A => (hχ_c.mul (continuous_uncurry_left hφ_c A)).aestronglyMeasurable)
    (fun A => Eventually.of_forall fun Y => by
      have h1 := coreWindow_mem_Icc r_W w Y
      have h2 := coreWeight_range P (g_s := g_s) (M₀ := M₀) hτ hb hRc Y A
      rw [Real.norm_of_nonneg (mul_nonneg h1.1 h2.1)]
      exact (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (one_mul _))
    (Eventually.of_forall fun Y =>
      continuous_const.mul (continuous_uncurry_right hφ_c Y))

/-- Continuity of `A ↦ levelKappaMass (windowProfile ρ) (depInd P τ_w b g_w) b (X_c A) A` on
`RealFieldL2`. -/
lemma continuous_concrete_levelKappaMass {s : ℝ} (P : BlockProj s)
    {τ_w b g_w ρ : ℝ} (hτ : 0 < τ_w) (hb : 0 < b) (hρ : 0 < ρ)
    {X_c : RealFieldL2 → Vec3} (hXc_cont : Continuous X_c) :
    Continuous (fun A => levelKappaMass (windowProfile ρ) (depInd P τ_w b g_w) b (X_c A) A) := by
  let d_w := depInd P τ_w b g_w
  have hW_c : Continuous (windowCutoffVec ρ) := (windowCutoffVec_contDiff hρ (n := 0)).continuous
  have hd_c : Continuous (fun p : Vec3 × RealFieldL2 => d_w p.1 p.2) :=
    continuous_depInd_prod P hτ hb g_w
  set B := Metric.closedBall (0 : Vec3) ρ
  have heq : (fun A => levelKappaMass (windowProfile ρ) d_w b (X_c A) A) =
      fun A => (b ^ 3)⁻¹ * ∫ Z in B, windowCutoffVec ρ Z * d_w (Z + X_c A) A := by
    funext A; unfold levelKappaMass
    congr 1
    have hshift : ∫ Y : Vec3, windowProfile ρ ‖Y - X_c A‖ * d_w Y A =
        ∫ Z : Vec3, windowCutoffVec ρ Z * d_w (Z + X_c A) A := by
      have h := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure Vec3))
        (fun Y : Vec3 => windowProfile ρ ‖Y - X_c A‖ * d_w Y A) (X_c A)
      rw [← h]
      refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
      simp [windowCutoffVec]
    rw [hshift, ← integral_indicator measurableSet_closedBall]
    congr 1; funext Z
    by_cases hZ : Z ∈ B
    · rw [Set.indicator_of_mem hZ]
    · rw [Set.indicator_of_notMem hZ]
      have hgt : ρ < ‖Z‖ := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hZ
      simp [windowCutoffVec, windowProfile_eq_zero hρ hgt.le]
  rw [heq]
  refine continuous_const.mul ?_
  exact continuous_setIntegral_of_bounded_cont
    (F := fun A Z => windowCutoffVec ρ Z * d_w (Z + X_c A) A)
    (measure_closedBall_lt_top (x := (0 : Vec3)) (r := ρ)).ne
    (C := 1)
    (fun A => (hW_c.mul (continuous_uncurry_comp hd_c
      (continuous_id.add continuous_const) continuous_const)).aestronglyMeasurable)
    (fun A => Eventually.of_forall fun Z => by
      have h1 := windowProfile_mem_Icc ρ ‖Z‖
      have h2 := depInd_mem_Icc P τ_w b g_w (Z + X_c A) A
      dsimp only [windowCutoffVec]
      rw [Real.norm_of_nonneg (mul_nonneg h1.1 h2.1)]
      exact (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (one_mul _))
    (Eventually.of_forall fun Z =>
      continuous_const.mul (continuous_uncurry_comp hd_c
        (continuous_const.add hXc_cont) continuous_id))

/-- Closed-form explicit upper bounds for the level-`κ` estimator `X_w` at finite parameters. -/
structure ConcreteBoostBounds where
  /-- Good-set fluctuation bound on `(S_M ∪ ℬ_θ ∪ Γ'_ρ)ᶜ`. -/
  Gamma_good : ℝ
  /-- Global covariance-defect squared bound `∑_j |Rem_j|² ≤ Rem_sq_glob`. -/
  Rem_sq_glob : ℝ
  /-- Global carré du champ bound `2 ‖ι_S ∇X_{w,2}‖² ≤ Gamma_glob`. -/
  Gamma_glob : ℝ

/-- Explicit closed-form computation of `ConcreteBoostBounds` from the finite design parameters. -/
def mkConcreteBoostBounds (s τ b_θ g_s _R_c M₀ r_W w a_c τ_w b g_w c_τ ρ a_w : ℝ) :
    ConcreteBoostBounds :=
  let V_ρ : ℝ := volume.real (Metric.closedBall (0 : Vec3) ρ)
  let V_rW : ℝ := volume.real (Metric.closedBall (0 : Vec3) r_W)
  let V_rW1 : ℝ := volume.real (Metric.closedBall (0 : Vec3) (r_W + 1))
  let C_Mmat : ℝ := 1 + 4 * smoothTransitionDerivBound * V_ρ / (a_w * b ^ 3)
  let M_χ1 : ℝ := smoothTransitionDerivBound / w
  let B_Xc_coord : ℝ := a_c⁻¹ * ((r_W * M_χ1 + 1) * Real.exp 1 * V_rW1 +
    M_χ1 * Real.exp 1 * V_rW1 * r_W)
  let B_Xc' : ℝ := Real.sqrt 3 * B_Xc_coord
  let M_vd : ℝ := Real.sqrt (chiDerivConst / g_w ^ 2) *
    Real.sqrt (2 * τ_w / (Real.exp 1 * b ^ 3))
  let M_v : ℝ := Real.sqrt (2 * Real.exp 1 ^ 2 + 2 * Real.exp (4 * M₀) *
      (smoothTransitionDerivBound / M₀) ^ 2) *
    (Real.sqrt (chiDerivConst / g_s ^ 2) * Real.sqrt (2 * τ / (Real.exp 1 * b_θ ^ 3)))
  let M_Xc : ℝ := (2 * r_W * 1 * M_v * V_rW) / a_c
  let M_ga : ℝ := a_w⁻¹ * (b ^ 3)⁻¹ * (2 * ρ * M_vd * V_ρ)
  { Gamma_good := 2 * ((2 * chiDerivConst * c_τ / Real.exp 1) *
      ((4 * (b + s)) ^ 3 / b ^ 3) * (2 * ρ) ^ 2 / (b ^ 3 * g_w * (2 * a_w)))
    Rem_sq_glob := 3 * (C_Mmat * (B_Xc' + 1)) ^ 2
    Gamma_glob := 2 * (M_ga + 3 * C_Mmat * M_Xc) ^ 2 }

/-- **Concrete Finite-`λ` `X_w` Boost Estimate on `partIIFiberHamiltonian` / `pfCompGroundState`**:
wires the concrete level-`κ` estimator `X_w` (`μ = 2`) into `MultiplierBridge.lem_consumer_inClassC_exact`
on the canonical ground state `ψ₀ := CitedFacts.pfCompGroundState c π e hc π_pos` and its Q-space
Born measure `μ = stateMeasure (reflectionConj 3) physRealBasis physRealBasis_isReal ψ₀`,
producing integrable nonnegative functions `Gamma_Xw, Rem_sq : QSpace PhysQIdx → ℝ` and measurable
bad events `S_M_q, B_θ_q, Γ'_ρ_q` with:
1. `ENNReal.ofReal c / hLsOf E (1 / c) ≤ ENNReal.ofReal (c * ∫ Rem_sq ∂μ + ∫ Gamma_Xw ∂μ)`,
2. `Gamma_Xw ≤ Gamma_good` off `S_M_q ∪ B_θ_q ∪ Γ'_ρ_q`,
3. `Rem_sq = 0` off `S_M_q ∪ B_θ_q`,
4. global bounds `Gamma_Xw ≤ Gamma_glob` and `Rem_sq ≤ Rem_sq_glob` everywhere. -/
theorem concrete_Xw_boost_bound {s : ℝ} (P : BlockProj s)
    (c e : ℝ) (hc : 0 < c)
    {τ b_θ g_s R_c M₀ r_W w a_c r_near τ_w b g_w c_τ ρ a_w : ℝ}
    (hτ : 0 < τ) (hbθ : 0 < b_θ) (hgs : 0 < g_s) (hRc : 0 < R_c) (hM₀ : 0 < M₀)
    (hw : 0 < w) (hw_lt : w < r_W) (hac : 0 < a_c) (hrnear : 0 ≤ r_near)
    (hdesign : r_near ≤ r_W - w - R_c)
    (hτw : 0 < τ_w) (hb : 0 < b) (hgw : 0 < g_w) (hρ : 0 < ρ) (haw : 0 < a_w)
    (hτw_eq : τ_w = c_τ * g_w) :
    let R_loc : ℝ := max (r_W + R_c + Real.sqrt 3 * (b_θ + s))
      (r_W + ρ + Real.sqrt 3 * (b + s))
    let R : ℝ := R_loc + 2
    have hR : 0 < R := by
      have hrW' : 0 < r_W := hw.trans hw_lt
      have hs' : 0 < s := P.hs
      have h1 : 0 < r_W + R_c + Real.sqrt 3 * (b_θ + s) := by positivity
      dsimp only [R, R_loc]
      linarith [le_max_left (r_W + R_c + Real.sqrt 3 * (b_θ + s)) (r_W + ρ + Real.sqrt 3 * (b + s))]
    let ψ₀ : PFFockSpace := (pfCompGroundState c Real.pi e hc Real.pi_pos : PFFockSpace)
    let μ := stateMeasure (reflectionConj 3) physRealBasis physRealBasis_isReal ψ₀
    let Aq : QSpace PhysQIdx → RealFieldL2 := physFieldA Real.pi R Real.pi_pos hR
    let χ_W := coreWindow r_W w
    let φM := coreWeight P τ b_θ g_s R_c M₀
    let X_c : RealFieldL2 → Vec3 := coreLocator χ_W φM a_c
    let S_M_q : Set (QSpace PhysQIdx) := {q |
      coreLocatorMass χ_W φM (Aq q) < 2 * a_c ∨
      levelKappaMass (windowProfile ρ) (depInd P τ_w b g_w) b (X_c (Aq q)) (Aq q) < 2 * a_w}
    let B_θ_q : Set (QSpace PhysQIdx) := {q | ∃ y : Vec3,
      r_near ≤ ‖y‖ ∧ ‖y‖ ≤ r_W + R_c ∧ P.localFieldLevel τ b_θ y (Aq q) ≤ g_s}
    let Γ'_ρ_q : Set (QSpace PhysQIdx) := {q | ∃ Y : Vec3,
      ρ / 2 ≤ ‖Y - X_c (Aq q)‖ ∧ ‖Y - X_c (Aq q)‖ ≤ ρ ∧
        P.localFieldLevel τ_w b Y (Aq q) < g_w}
    let bds := mkConcreteBoostBounds s τ b_θ g_s R_c M₀ r_W w a_c τ_w b g_w c_τ ρ a_w
    MeasurableSet S_M_q ∧ MeasurableSet B_θ_q ∧ MeasurableSet Γ'_ρ_q ∧
    ∃ (Gamma_Xw Rem_sq : QSpace PhysQIdx → ℝ),
      Integrable Gamma_Xw μ ∧ Integrable Rem_sq μ ∧
      (∀ q, 0 ≤ Gamma_Xw q) ∧ (∀ q, 0 ≤ Rem_sq q) ∧
      (∀ q, q ∉ S_M_q → q ∉ B_θ_q → q ∉ Γ'_ρ_q → Gamma_Xw q ≤ bds.Gamma_good) ∧
      (∀ q, Gamma_Xw q ≤ bds.Gamma_glob) ∧
      (∀ q, Rem_sq q ≤ bds.Rem_sq_glob) ∧
      (∀ q, q ∉ S_M_q → q ∉ B_θ_q → Rem_sq q = 0) ∧
      ENNReal.ofReal c /
        hLsOf (fun P => infSpectrum (partIIFiberHamiltonian c (-e) hc P).toPMap) (1 / c) ≤
          ENNReal.ofReal (c * (∫ q, Rem_sq q ∂μ) + ∫ q, Gamma_Xw q ∂μ) := by
  intro R_loc R hR ψ₀ μ Aq χ_W φM X_c S_M_q B_θ_q Γ'_ρ_q bds
  have hrW : 0 < r_W := hw.trans hw_lt
  have hR_compat : R_loc + 1 ≤ R := by dsimp only [R]; linarith
  let ch := physFieldChannel Real.pi R Real.pi_pos hR
  have hU_shift : LocalShiftCompat (reflectionConj 3) physRealBasis physRealBasis_isReal
      physShiftGroup ch.A R_loc :=
    physFieldChannel_localShiftCompat Real.pi_pos hR hR_compat
  -- Core-locator `C¹` properties & shift calculus
  set M_χ1 : ℝ := smoothTransitionDerivBound / w
  set M_v : ℝ := Real.sqrt (2 * Real.exp 1 ^ 2 + 2 * Real.exp (4 * M₀) *
      (smoothTransitionDerivBound / M₀) ^ 2) *
    (Real.sqrt (chiDerivConst / g_s ^ 2) * Real.sqrt (2 * τ / (Real.exp 1 * b_θ ^ 3)))
  set V_rW : ℝ := volume.real (Metric.closedBall (0 : Vec3) r_W)
  set V_rW1 : ℝ := volume.real (Metric.closedBall (0 : Vec3) (r_W + 1))
  set M_Xc : ℝ := (2 * r_W * 1 * M_v * V_rW) / a_c
  set B_Xc_coord : ℝ := a_c⁻¹ * ((r_W * M_χ1 + 1) * Real.exp 1 * V_rW1 +
    M_χ1 * Real.exp 1 * V_rW1 * r_W)
  have hMχ1_nn : 0 ≤ M_χ1 := div_nonneg smoothTransitionDerivBound_pos.le hw.le
  have hMv_nn : 0 ≤ M_v := by dsimp only [M_v]; positivity
  have hMXc_nn : 0 ≤ M_Xc := by
    have : 0 ≤ V_rW := ENNReal.toReal_nonneg
    dsimp only [M_Xc]; positivity
  have hφ_cont : ∀ A, Continuous (fun Y => φM Y A) := fun A =>
    (phiWeight_contDiff M₀ (n := 0)).continuous.comp
      (continuous_uncurry_left (continuous_coreBallMass_prod P hτ hbθ g_s R_c) A)
  have hXc_coord_info : ∀ ν : Fin 3,
      ContDiff ℝ 1 (fun A => (X_c A).ofLp ν) ∧
      (∀ A : RealFieldL2, |(X_c A).ofLp ν| ≤ r_W) ∧
      (∀ A : RealFieldL2, ‖rieszGrad (fun B => (X_c B).ofLp ν) A‖ ≤ M_Xc) := fun ν => by
    obtain ⟨h1, h2, _, h4⟩ := contDiff1_coreLocator_coord
      (χ_W := χ_W) (φM := φM) (v_φ := coreWeightGrad P τ b_θ g_s R_c M₀)
      (r_W := r_W) (a_c := a_c) (M_χ := 1) (M_v := M_v)
      hrW hac zero_le_one hMv_nn
      (coreWindow_contDiff hw hw_lt (n := 0)).continuous
      (fun Y => (coreWindow_mem_Icc r_W w Y).1)
      (fun Y => (coreWindow_mem_Icc r_W w Y).2)
      (fun Y hY => coreWindow_eq_zero hw hY.le)
      (fun Y A => (coreWeight_range P hτ hbθ hRc Y A).1)
      hφ_cont
      (fun Y A => hasFDerivAt_coreWeight P hτ hbθ hgs R_c M₀ Y A)
      (fun A => continuous_uncurry_left (continuous_coreWeightGrad_prod P hτ hbθ hgs R_c M₀) A)
      (fun Y => continuous_uncurry_right (continuous_coreWeightGrad_prod P hτ hbθ hgs R_c M₀) Y)
      (fun Y A => norm_coreWeightGrad_le P hτ hbθ hgs hRc hM₀ Y A)
      ν
    refine ⟨h1, h2, fun A => ?_⟩
    rw [norm_rieszGrad]
    exact h4 A
  have hXc_c1 : ∀ ν : Fin 3, ContDiff ℝ 1 (fun A => (X_c A).ofLp ν) := fun ν => (hXc_coord_info ν).1
  have hXc_cont : Continuous X_c :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp
      (continuous_pi fun ν => (hXc_c1 ν).continuous)
  have hXc_bd : ∀ A : RealFieldL2, ‖X_c A‖ ≤ r_W := fun A =>
    norm_coreLocator_le hrW hac (coreWindow_contDiff hw hw_lt (n := 0)).continuous
      (fun Y => (coreWindow_mem_Icc r_W w Y).1) (fun Y hY => coreWindow_eq_zero hw hY.le)
      (fun Y B => (coreWeight_range P hτ hbθ hRc Y B).1) hφ_cont A
  -- Measurability of `S_M_q`, `B_θ_q`, `Γ'_ρ_q`
  have hSM_open : IsOpen {A : RealFieldL2 |
      coreLocatorMass χ_W φM A < 2 * a_c ∨
      levelKappaMass (windowProfile ρ) (depInd P τ_w b g_w) b (X_c A) A < 2 * a_w} :=
    (isOpen_lt (continuous_concrete_coreLocatorMass P hτ hbθ hRc hw hw_lt) continuous_const).union
      (isOpen_lt (continuous_concrete_levelKappaMass P hτw hb hρ hXc_cont) continuous_const)
  have hSM_m : MeasurableSet S_M_q :=
    measurableSet_preimage_physFieldA_of_isOpen Real.pi R Real.pi_pos hR hSM_open
  have hBθ_m : MeasurableSet B_θ_q :=
    measurableSet_preimage_physFieldA_of_isClosed Real.pi R Real.pi_pos hR (isClosed_Btheta P hτ hbθ)
  have hΓρ_m : MeasurableSet Γ'_ρ_q :=
    measurableSet_preimage_physFieldA_of_isOpen Real.pi R Real.pi_pos hR
      (isOpen_shellEvent P hτw hb hXc_cont)
  -- Coordinate shift calculus for `X_c`
  obtain ⟨_, L_χ1, _, hLχ1, _, hχ_lip⟩ := exists_fderiv_bound_and_lip_of_contDiff2_compactSupport hrW
    (coreWindow_contDiff hw hw_lt (n := 2)) (fun Y hY => coreWindow_eq_zero hw hY.le)
  have hshift_all : ∀ ν : Fin 3, ∃ (Xc'_ν : Fin 3 → ℝ → RealFieldL2 → ℝ) (M₂_ν : ℝ),
      0 ≤ B_Xc_coord ∧ 0 ≤ M₂_ν ∧
      (∀ (j : Fin 3) (A : RealFieldL2) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
        HasDerivAt (fun u => (X_c (fieldTranslate (u • EuclideanSpace.single j (1 : ℝ)) A)).ofLp ν)
          (Xc'_ν j t A) t) ∧
      (∀ (j : Fin 3) (t : ℝ) (A : RealFieldL2), t ∈ Set.Icc (-1 : ℝ) 1 →
        |Xc'_ν j t A| ≤ B_Xc_coord) ∧
      (∀ (j : Fin 3) (A : RealFieldL2) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
        |Xc'_ν j t A - Xc'_ν j 0 A| ≤ M₂_ν * |t|) := fun ν =>
    coreLocator_coord_shift_calculus hrW hac zero_le_one hMχ1_nn hLχ1 (Real.exp_pos 1).le
      (coreWindow_contDiff hw hw_lt (n := 1))
      (fun Y => (coreWindow_mem_Icc r_W w Y).1)
      (fun Y => (coreWindow_mem_Icc r_W w Y).2)
      (fun Y hY => coreWindow_eq_zero hw hY.le)
      (fun Y => coreWindow_fderiv_bound hw hw_lt Y)
      hχ_lip
      (fun Y a A => coreWeight_translate P τ b_θ g_s R_c M₀ Y a A)
      (fun Y A => coreWeight_range P hτ hbθ hRc Y A)
      hφ_cont ν (hXc_coord_info ν).2.1
  choose Xc'_ν M₂_ν hBXc_nn hM₂ν_nn hXc'_deriv hXc'_bd hXc'_lip using hshift_all
  let Xc'_t : Fin 3 → ℝ → RealFieldL2 → Vec3 := fun j t A =>
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun ν => Xc'_ν ν j t A)
  set B_Xc' : ℝ := Real.sqrt 3 * B_Xc_coord
  set L_Xc' : ℝ := Real.sqrt 3 * (M₂_ν 0 + M₂_ν 1 + M₂_ν 2)
  have hBXc'_nn : 0 ≤ B_Xc' := mul_nonneg (Real.sqrt_nonneg 3) (hBXc_nn 0)
  have hLXc'_nn : 0 ≤ L_Xc' :=
    mul_nonneg (Real.sqrt_nonneg 3) (add_nonneg (add_nonneg (hM₂ν_nn 0) (hM₂ν_nn 1)) (hM₂ν_nn 2))
  have hXc_vec_deriv : ∀ (j : Fin 3) (A : RealFieldL2) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
      HasDerivAt (fun u => X_c (fieldTranslate (u • EuclideanSpace.single j (1 : ℝ)) A))
        (Xc'_t j t A) t := fun j A t ht => by
    have hpi : HasDerivAt (fun u => fun ν : Fin 3 =>
        (X_c (fieldTranslate (u • EuclideanSpace.single j (1 : ℝ)) A)).ofLp ν)
        (fun ν => Xc'_ν ν j t A) t :=
      hasDerivAt_pi.2 fun ν => hXc'_deriv ν j A t ht
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt t hpi
  have hXc_vec_bd : ∀ (j : Fin 3) (t : ℝ) (A : RealFieldL2), t ∈ Set.Icc (-1 : ℝ) 1 →
      ‖Xc'_t j t A‖ ≤ B_Xc' := fun j t A ht => by
    have hsq : ‖Xc'_t j t A‖ ^ 2 ≤ B_Xc' ^ 2 := by
      rw [norm_sq_vec]
      have h3 : B_Xc' ^ 2 = 3 * B_Xc_coord ^ 2 := by
        dsimp only [B_Xc']; rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      rw [h3]
      calc ∑ ν : Fin 3, (Xc'_ν ν j t A) ^ 2
          ≤ ∑ _ν : Fin 3, B_Xc_coord ^ 2 := Finset.sum_le_sum fun ν _ => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hXc'_bd ν j t A ht) 2
        _ = 3 * B_Xc_coord ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    exact (sq_le_sq₀ (norm_nonneg _) hBXc'_nn).1 hsq
  have hXc_vec_lip : ∀ (j : Fin 3) (A : RealFieldL2) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
      ‖Xc'_t j t A - Xc'_t j 0 A‖ ≤ L_Xc' * |t| := fun j A t ht => by
    set L_sum : ℝ := M₂_ν 0 + M₂_ν 1 + M₂_ν 2
    have h0n : 0 ≤ M₂_ν 0 := hM₂ν_nn 0
    have h1n : 0 ≤ M₂_ν 1 := hM₂ν_nn 1
    have h2n : 0 ≤ M₂_ν 2 := hM₂ν_nn 2
    have hLsum_ge : ∀ ν : Fin 3, M₂_ν ν ≤ L_sum := fun ν => by
      fin_cases ν
      · change M₂_ν 0 ≤ M₂_ν 0 + M₂_ν 1 + M₂_ν 2; linarith
      · change M₂_ν 1 ≤ M₂_ν 0 + M₂_ν 1 + M₂_ν 2; linarith
      · change M₂_ν 2 ≤ M₂_ν 0 + M₂_ν 1 + M₂_ν 2; linarith
    have hsq : ‖Xc'_t j t A - Xc'_t j 0 A‖ ^ 2 ≤ (L_Xc' * |t|) ^ 2 := by
      rw [norm_sq_vec]
      have h3 : (L_Xc' * |t|) ^ 2 = 3 * (L_sum * |t|) ^ 2 := by
        dsimp only [L_Xc', L_sum]
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
      rw [h3]
      calc ∑ ν : Fin 3, (Xc'_ν ν j t A - Xc'_ν ν j 0 A) ^ 2
          ≤ ∑ _ν : Fin 3, (L_sum * |t|) ^ 2 := Finset.sum_le_sum fun ν _ => by
            rw [← sq_abs]
            have h1 := (hXc'_lip ν j A t ht).trans
              (mul_le_mul_of_nonneg_right (hLsum_ge ν) (abs_nonneg t))
            exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = 3 * (L_sum * |t|) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hLXc'_nn (abs_nonneg t))).1 hsq
  -- Locality hypotheses for `X_c` and `d_w` on `closedBall 0 R_loc`
  have hXc_loc : ∀ ν : Fin 3, DependsOnBall R_loc (fun A => (X_c A).ofLp ν) := fun ν A B hAB => by
    have hφ_loc : ∀ Y ∈ Metric.closedBall (0 : Vec3) r_W, φM Y A = φM Y B := fun Y hY => by
      have hY_le : ‖Y‖ ≤ r_W := by simpa [Metric.mem_closedBall, dist_zero_right] using hY
      unfold φM coreWeight coreBallMass
      congr 2
      refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
      have hy_le : ‖y‖ ≤ r_W + R_c := by
        have hdist : ‖y - Y‖ < R_c := by simpa [Metric.mem_ball, dist_eq_norm] using hy
        calc ‖y‖ = ‖Y + (y - Y)‖ := by abel_nf
          _ ≤ ‖Y‖ + ‖y - Y‖ := norm_add_le _ _
          _ ≤ r_W + R_c := by linarith
      have hR1 : ‖y‖ + Real.sqrt 3 * (b_θ + s) ≤ R_loc := by
        have hle := le_max_left (r_W + R_c + Real.sqrt 3 * (b_θ + s))
          (r_W + ρ + Real.sqrt 3 * (b + s))
        dsimp only [R_loc]; linarith
      unfold depInd; congr 1
      exact (dependsOnBall_mono hR1 (P.dependsOnBall_localFieldLevel τ hbθ.le y)) A B hAB
    have hpt : ∀ Y : Vec3, χ_W Y * φM Y A = χ_W Y * φM Y B := fun Y => by
      by_cases hY : ‖Y‖ ≤ r_W
      · rw [hφ_loc Y (by simpa [Metric.mem_closedBall, dist_zero_right] using hY)]
      · dsimp only [χ_W]; rw [coreWindow_eq_zero hw (not_le.1 hY).le, zero_mul, zero_mul]
    have hW_eq : coreLocatorMass χ_W φM A = coreLocatorMass χ_W φM B := by
      unfold coreLocatorMass; simp_rw [hpt]
    dsimp only [X_c]; unfold coreLocator
    rw [hW_eq]; simp_rw [hpt]
  have hdw_loc : ∀ Y ∈ Metric.closedBall (0 : Vec3) (r_W + ρ),
      DependsOnBall R_loc (depInd P τ_w b g_w Y) := fun Y hY A B hAB => by
    have hY_le : ‖Y‖ ≤ r_W + ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hY
    have hR2 : ‖Y‖ + Real.sqrt 3 * (b + s) ≤ R_loc := by
      have hle := le_max_right (r_W + R_c + Real.sqrt 3 * (b_θ + s))
        (r_W + ρ + Real.sqrt 3 * (b + s))
      dsimp only [R_loc]; linarith
    unfold depInd; congr 1
    exact (dependsOnBall_mono hR2 (P.dependsOnBall_localFieldLevel τ_w hb.le Y)) A B hAB
  -- Apply `levelKappaEstimator_coord_inClassC_explicit` at coordinate `μ_dir = 2`
  set M_vd : ℝ := Real.sqrt (chiDerivConst / g_w ^ 2) *
    Real.sqrt (2 * τ_w / (Real.exp 1 * b ^ 3))
  have hMvd_nn : 0 ≤ M_vd := by dsimp only [M_vd]; positivity
  obtain ⟨hX_mem, G, hD_mem, hInC, hΓ_eq⟩ := levelKappaEstimator_coord_inClassC_explicit ch hU_shift
    hρ hb haw hrW.le hMvd_nn hMXc_nn hBXc'_nn hLXc'_nn
    hdw_loc (fun Y a A => depInd_translate P τ_w b g_w Y a A)
    (fun Y A => depInd_mem_Icc P τ_w b g_w Y A)
    (continuous_depInd_prod P hτw hb g_w)
    (fun Y A => hasFDerivAt_depInd P hτw hb g_w Y A)
    (continuous_depIndGrad_prod P hτw hb g_w)
    (fun Y A => norm_depIndGrad_le P hτw hb hgw Y A)
    hXc_loc hXc_c1 hXc_bd (fun ν A => (hXc_coord_info ν).2.2 A)
    hXc_vec_deriv hXc_vec_bd hXc_vec_lip (2 : Fin 3)
  let Xw_2 : RealFieldL2 → ℝ := fun A =>
    (levelKappaEstimator (windowProfile ρ) (depInd P τ_w b g_w) b a_w X_c A).ofLp 2
  let e_v : Fin 3 → Vec3 := fun j => EuclideanSpace.single j (1 : ℝ)
  let Xw'_0 : Fin 3 → RealFieldL2 → ℝ := fun j A =>
    (e_v j).ofLp 2 + ((levelKappaCouplingMat ρ (depInd P τ_w b g_w) b a_w (X_c A) A)
      (Xc'_t j 0 A - e_v j)).ofLp 2
  let D : Fin 3 → PFFockSpace →L[ℂ] PFFockSpace := fun j =>
    fockMulOp (reflectionConj 3) physRealBasis physRealBasis_isReal
      (fun q => (Xw'_0 j (ch.A q) : ℂ)) (hD_mem j)
  -- Wire into `MultiplierBridge.lem_consumer_inClassC_exact`
  set data := PartI.pfSharpCutoffData Real.pi Real.pi_pos
  obtain ⟨hψ_S, hψ_V, hψ_norm, hgs_form⟩ := pfCompGroundState_partII_form_eq c e hc
  have hcons := lem_consumer_inClassC_exact (reflectionConj 3) physRealBasis physRealBasis_isReal
    (S := sqrtOmegaOp) (U := physShiftGroup) (V := partIIVelOp data (-e))
    (f := fun q => Xw_2 (ch.A q)) hX_mem (G := G) (D := D) hInC
    (fun p j φ => partIIVelOp_shift_phaseMulOp data (-e) hX_mem hInC p j φ)
    (E := fun P => infSpectrum (partIIFiberHamiltonian c (-e) hc P).toPMap)
    hc (fun p => partIIFiberHamiltonian_diamagnetic c (-e) hc (p • stdBasis 2))
    (fun p φ hφ_S hφ_V hφ_n =>
      fiberHamiltonian_boost_variational_lower data c (-e) hc (p • stdBasis 2) φ hφ_S hφ_V hφ_n)
    hψ_S hψ_V hψ_norm hgs_form
  -- Rewrite curvature `B` as `c * ∫ Rem_sq ∂μ + ∫ Gamma_Xw ∂μ`
  let Rem_j : Fin 3 → RealFieldL2 → ℝ := fun j A =>
    ((levelKappaCouplingMat ρ (depInd P τ_w b g_w) b a_w (X_c A) A)
      (Xc'_t j 0 A - e_v j)).ofLp 2
  let Rem_sq : QSpace PhysQIdx → ℝ := fun q => ∑ j : Fin 3, (Rem_j j (ch.A q)) ^ 2
  let Gamma_Xw : QSpace PhysQIdx → ℝ := fun q => 2 * ‖ch.ι_S (rieszGrad Xw_2 (ch.A q))‖ ^ 2
  have hev_std : ∀ j : Fin 3, (e_v j).ofLp 2 = stdBasis 2 j := fun j => by
    fin_cases j <;> simp [e_v, stdBasis, EuclideanSpace.single]
  have hRem_diff : ∀ j q, Xw'_0 j (ch.A q) - stdBasis 2 j = Rem_j j (ch.A q) := fun j q => by
    dsimp only [Xw'_0, Rem_j]; rw [hev_std j]; ring
  have hsub_mem : ∀ j : Fin 3,
      MemLp (fun q => ((Rem_j j (ch.A q) : ℝ) : ℂ)) ⊤ (qMeasure PhysQIdx) := fun j => by
    refine ((hD_mem j).sub (memLp_const ((stdBasis 2 j : ℝ) : ℂ))).ae_eq
      (Eventually.of_forall fun q => ?_)
    change (Xw'_0 j (ch.A q) : ℂ) - (stdBasis 2 j : ℂ) = (Rem_j j (ch.A q) : ℂ)
    rw [← Complex.ofReal_sub, hRem_diff j q]
  have hD_norm_eq : ∀ j : Fin 3,
      ‖D j ψ₀ - ((stdBasis 2 j : ℝ) : ℂ) • ψ₀‖ ^ 2 =
        ∫ q, (Rem_j j (ch.A q)) ^ 2 ∂μ := fun j => by
    have heq : D j ψ₀ - ((stdBasis 2 j : ℝ) : ℂ) • ψ₀ =
        fockMulOp (reflectionConj 3) physRealBasis physRealBasis_isReal
          (fun q => ((Rem_j j (ch.A q) : ℝ) : ℂ)) (hsub_mem j) ψ₀ := by
      have h1 : fockMulOp (reflectionConj 3) physRealBasis physRealBasis_isReal
            (fun q => ((Rem_j j (ch.A q) : ℝ) : ℂ)) (hsub_mem j) =
          D j - ((stdBasis 2 j : ℝ) : ℂ) • ContinuousLinearMap.id ℂ PFFockSpace := by
        dsimp only [D]
        rw [← fockMulOp_one (reflectionConj 3) physRealBasis physRealBasis_isReal,
          ← fockMulOp_smul, ← fockMulOp_sub]
        exact fockMulOp_congr_ae (reflectionConj 3) physRealBasis physRealBasis_isReal _ _
          (Eventually.of_forall fun q => by
            change (Rem_j j (ch.A q) : ℂ) = (Xw'_0 j (ch.A q) : ℂ) - (stdBasis 2 j : ℂ) * 1
            rw [mul_one, ← Complex.ofReal_sub, hRem_diff j q])
      rw [h1]; rfl
    rw [heq, norm_fockMulOp_sq_eq_integral_stateMeasure (reflectionConj 3) physRealBasis
      physRealBasis_isReal ψ₀ (hsub_mem j)]
  have hRemj_int : ∀ j : Fin 3, Integrable (fun q => (Rem_j j (ch.A q)) ^ 2) μ := fun j => by
    have hsq_mem : MemLp (fun q => (((Rem_j j (ch.A q)) ^ 2 : ℝ) : ℂ)) ⊤ (qMeasure PhysQIdx) :=
      (memLp_top_mul (hsub_mem j) (hsub_mem j)).ae_eq (Eventually.of_forall fun q => by
        dsimp only; push_cast; ring)
    exact integrable_stateMeasure_of_memLp_top (reflectionConj 3) physRealBasis physRealBasis_isReal ψ₀ hsq_mem
  have hRem_int : Integrable Rem_sq μ :=
    integrable_finsetSum Finset.univ fun j _ => hRemj_int j
  have hB_eq : c * (∑ j : Fin 3, ‖D j ψ₀ - ((stdBasis 2 j : ℝ) : ℂ) • ψ₀‖ ^ 2) +
      (⟪ψ₀, carreDuChamp G ψ₀⟫_ℂ).re =
      c * (∫ q, Rem_sq q ∂μ) + ∫ q, Gamma_Xw q ∂μ := by
    simp_rw [hD_norm_eq]
    rw [← integral_finsetSum Finset.univ (fun j _ => hRemj_int j), hΓ_eq ψ₀]
  -- Explicit gradient bounds and good-set / global bounds for `Gamma_Xw` and `Rem_sq`
  obtain ⟨hXw_c1, _, hXw_grad_split, _, _, _⟩ := concrete_levelKappaEstimator_contDiff1
    hρ hb haw hrW.le hMvd_nn hMXc_nn
    (fun Y A => depInd_mem_Icc P τ_w b g_w Y A) (continuous_depInd_prod P hτw hb g_w)
    (fun Y A => hasFDerivAt_depInd P hτw hb g_w Y A)
    (continuous_depIndGrad_prod P hτw hb g_w) (fun Y A => norm_depIndGrad_le P hτw hb hgw Y A)
    hXc_c1 hXc_bd (fun ν A => (hXc_coord_info ν).2.2 A) (2 : Fin 3)
  set V_ρ : ℝ := volume.real (Metric.closedBall (0 : Vec3) ρ)
  set C_Mmat : ℝ := 1 + 4 * smoothTransitionDerivBound * V_ρ / (a_w * b ^ 3)
  set M_ga : ℝ := a_w⁻¹ * (b ^ 3)⁻¹ * (2 * ρ * M_vd * V_ρ)
  have hCM_nn : 0 ≤ C_Mmat := by
    have : 0 ≤ V_ρ := ENNReal.toReal_nonneg; have := smoothTransitionDerivBound_pos.le
    dsimp only [C_Mmat]; positivity
  have hMga_nn : 0 ≤ M_ga := by
    have : 0 ≤ V_ρ := ENNReal.toReal_nonneg; dsimp only [M_ga]; positivity
  have hGamma_glob : ∀ q, Gamma_Xw q ≤ bds.Gamma_glob := fun q => by
    dsimp only [Gamma_Xw, bds, mkConcreteBoostBounds]
    have hcontr : 2 * ‖ch.ι_S (rieszGrad Xw_2 (ch.A q))‖ ^ 2 ≤ ‖rieszGrad Xw_2 (ch.A q)‖ ^ 2 :=
      physFieldChannel_hι_contr Real.pi R Real.pi_pos hR _
    have hgrad_le : ‖rieszGrad Xw_2 (ch.A q)‖ ≤ M_ga + 3 * C_Mmat * M_Xc := by
      rw [hXw_grad_split (ch.A q)]
      dsimp only
      have hga : ‖levelKappaPartAGrad ρ (depInd P τ_w b g_w) (depIndGrad P τ_w b g_w)
          b a_w (X_c (ch.A q)) (ch.A q) 2‖ ≤ M_ga :=
        norm_levelKappaPartAGrad_le hρ hb haw hMvd_nn
          (fun Y A => depInd_mem_Icc P τ_w b g_w Y A)
          (fun A => continuous_uncurry_left (continuous_depInd_prod P hτw hb g_w) A)
          (fun A => continuous_uncurry_left (continuous_depIndGrad_prod P hτw hb g_w) A)
          (fun Y A => norm_depIndGrad_le P hτw hb hgw Y A) (X_c (ch.A q)) (ch.A q) 2
      have hgb : ‖∑ ν : Fin 3,
          ((levelKappaCouplingMat ρ (depInd P τ_w b g_w) b a_w (X_c (ch.A q)) (ch.A q))
            (EuclideanSpace.single ν (1 : ℝ))).ofLp 2 •
            rieszGrad (fun B => (X_c B).ofLp ν) (ch.A q)‖ ≤ 3 * C_Mmat * M_Xc := by
        have hCM := norm_levelKappaCouplingMat_le hρ hb haw
          (fun Y A => depInd_mem_Icc P τ_w b g_w Y A)
          (fun A => continuous_uncurry_left (continuous_depInd_prod P hτw hb g_w) A)
          (X_c (ch.A q)) (ch.A q)
        calc _ ≤ ∑ ν : Fin 3, ‖((levelKappaCouplingMat ρ (depInd P τ_w b g_w) b a_w (X_c (ch.A q)) (ch.A q))
              (EuclideanSpace.single ν (1 : ℝ))).ofLp 2 •
              rieszGrad (fun B => (X_c B).ofLp ν) (ch.A q)‖ := norm_sum_le _ _
          _ ≤ ∑ _ν : Fin 3, (C_Mmat * M_Xc) := Finset.sum_le_sum fun ν _ => by
              rw [norm_smul, Real.norm_eq_abs]
              have h1 : |((levelKappaCouplingMat ρ (depInd P τ_w b g_w) b a_w (X_c (ch.A q)) (ch.A q))
                  (EuclideanSpace.single ν (1 : ℝ))).ofLp 2| ≤ C_Mmat := by
                have ha : |((levelKappaCouplingMat ρ (depInd P τ_w b g_w) b a_w (X_c (ch.A q)) (ch.A q))
                    (EuclideanSpace.single ν (1 : ℝ))).ofLp 2| ≤
                    ‖(levelKappaCouplingMat ρ (depInd P τ_w b g_w) b a_w (X_c (ch.A q)) (ch.A q))
                      (EuclideanSpace.single ν (1 : ℝ))‖ := by
                  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le
                    ((levelKappaCouplingMat ρ (depInd P τ_w b g_w) b a_w (X_c (ch.A q)) (ch.A q))
                      (EuclideanSpace.single ν (1 : ℝ))) (2 : Fin 3)
                have hb' := ContinuousLinearMap.le_opNorm
                  (levelKappaCouplingMat ρ (depInd P τ_w b g_w) b a_w (X_c (ch.A q)) (ch.A q))
                  (EuclideanSpace.single ν (1 : ℝ))
                rw [PiLp.norm_single, norm_one, mul_one] at hb'
                exact ha.trans (hb'.trans hCM)
              exact mul_le_mul h1 ((hXc_coord_info ν).2.2 (ch.A q)) (norm_nonneg _) hCM_nn
          _ = 3 * C_Mmat * M_Xc := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      exact (norm_add_le _ _).trans (add_le_add hga hgb)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hgrad_le 2
    have h2 : (M_ga + 3 * C_Mmat * M_Xc) ^ 2 ≤ 2 * (M_ga + 3 * C_Mmat * M_Xc) ^ 2 := by
      linarith [sq_nonneg (M_ga + 3 * C_Mmat * M_Xc)]
    exact hcontr.trans (hsq.trans h2)
  have hGamma_int : Integrable Gamma_Xw μ := by
    have : IsProbabilityMeasure μ := stateMeasure_isProbabilityMeasure (reflectionConj 3)
      physRealBasis physRealBasis_isReal hψ_norm
    have hcont : Continuous (fun A : RealFieldL2 => 2 * ‖ch.ι_S (rieszGrad Xw_2 A)‖ ^ 2) := by
      have hfd_c : Continuous (fderiv ℝ Xw_2) := hXw_c1.continuous_fderiv (by decide)
      have hr_c : Continuous (rieszGrad Xw_2) :=
        (InnerProductSpace.toDual ℝ RealFieldL2).symm.continuous.comp hfd_c
      exact continuous_const.mul ((ch.ι_S.continuous.comp hr_c).norm.pow 2)
    refine Integrable.of_bound
      (measurable_comp_physFieldA Real.pi R Real.pi_pos hR hcont).aestronglyMeasurable
      bds.Gamma_glob (Eventually.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (by dsimp only [Gamma_Xw]; positivity)]
    exact hGamma_glob q
  have hRem_glob : ∀ q, Rem_sq q ≤ bds.Rem_sq_glob := fun q => by
    dsimp only [Rem_sq, Rem_j, bds, mkConcreteBoostBounds]
    have hCM := norm_levelKappaCouplingMat_le hρ hb haw
      (fun Y A => depInd_mem_Icc P τ_w b g_w Y A)
      (fun A => continuous_uncurry_left (continuous_depInd_prod P hτw hb g_w) A)
      (X_c (ch.A q)) (ch.A q)
    calc ∑ j : Fin 3, (((levelKappaCouplingMat ρ (depInd P τ_w b g_w) b a_w (X_c (ch.A q)) (ch.A q))
            (Xc'_t j 0 (ch.A q) - e_v j)).ofLp 2) ^ 2
        ≤ ∑ _j : Fin 3, (C_Mmat * (B_Xc' + 1)) ^ 2 := Finset.sum_le_sum fun j _ => by
          rw [← sq_abs]
          let w_j : Vec3 := (levelKappaCouplingMat ρ (depInd P τ_w b g_w) b a_w (X_c (ch.A q)) (ch.A q))
            (Xc'_t j 0 (ch.A q) - e_v j)
          have h1 : |w_j.ofLp 2| ≤ ‖w_j‖ := by
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w_j (2 : Fin 3)
          have h2 : ‖w_j‖ ≤ ‖levelKappaCouplingMat ρ (depInd P τ_w b g_w) b a_w (X_c (ch.A q)) (ch.A q)‖ *
              ‖Xc'_t j 0 (ch.A q) - e_v j‖ :=
            ContinuousLinearMap.le_opNorm _ _
          have h3 : ‖Xc'_t j 0 (ch.A q) - e_v j‖ ≤ B_Xc' + 1 := by
            calc ‖Xc'_t j 0 (ch.A q) - e_v j‖ ≤ ‖Xc'_t j 0 (ch.A q)‖ + ‖e_v j‖ := norm_sub_le _ _
              _ ≤ B_Xc' + 1 := by
                have he1 : ‖e_v j‖ = 1 := by dsimp only [e_v]; rw [PiLp.norm_single, norm_one]
                rw [he1]
                exact add_le_add (hXc_vec_bd j 0 (ch.A q) ⟨by norm_num, by norm_num⟩) (le_refl _)
          have htot := h1.trans (h2.trans (mul_le_mul hCM h3 (norm_nonneg _) hCM_nn))
          exact pow_le_pow_left₀ (abs_nonneg _) htot 2
      _ = 3 * (C_Mmat * (B_Xc' + 1)) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  -- Exact covariance on `(S_M_q ∪ B_θ_q)ᶜ`
  have hRem_good : ∀ q, q ∉ S_M_q → q ∉ B_θ_q → Rem_sq q = 0 := fun q hnotSM hnotB => by
    have hW_ge : 2 * a_c ≤ coreLocatorMass χ_W φM (ch.A q) := by
      by_contra hlt; push Not at hlt; exact hnotSM (Or.inl hlt)
    have hcore := concrete_coreLocator_outside_Btheta P hτ hbθ hgs hRc hM₀ hw hw_lt hac hrnear hdesign
    have hnotGR : ch.A q ∉ {A : RealFieldL2 | ∃ y : Vec3,
        r_W - w - R_c ≤ ‖y‖ ∧ ‖y‖ ≤ r_W + R_c ∧ 0 < depInd P τ b_θ g_s y A} :=
      fun hmem => hnotB (hcore.1 hmem)
    have hfd0 := hcore.2.2 (ch.A q) hnotGR hW_ge
    dsimp only [Rem_sq, Rem_j]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hlin : HasDerivAt (fun u : ℝ => u • e_v j) (e_v j) (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (e_v j)
    have hfd0' : HasFDerivAt (fun a : Vec3 => X_c (fieldTranslate a (ch.A q)))
        (ContinuousLinearMap.id ℝ Vec3) ((0 : ℝ) • e_v j) := by
      simpa only [zero_smul] using hfd0
    have hcomp : HasDerivAt (fun u : ℝ => X_c (fieldTranslate (u • e_v j) (ch.A q)))
        (e_v j) (0 : ℝ) := by
      simpa only [Function.comp_def, ContinuousLinearMap.id_apply] using
        hfd0'.comp_hasDerivAt (0 : ℝ) hlin
    have huniq : Xc'_t j 0 (ch.A q) = e_v j :=
      (hXc_vec_deriv j (ch.A q) 0 ⟨by norm_num, by norm_num⟩).unique hcomp
    rw [huniq, sub_self, map_zero, PiLp.zero_apply, zero_pow two_ne_zero]
  -- Good-set fluctuation bound on `(S_M_q ∪ B_θ_q ∪ Γ'_ρ_q)ᶜ`
  have hGamma_good : ∀ q, q ∉ S_M_q → q ∉ B_θ_q → q ∉ Γ'_ρ_q →
      Gamma_Xw q ≤ bds.Gamma_good := fun q hnotSM _ hnotGr => by
    have hM_ge : 2 * a_w ≤ levelKappaMass (windowProfile ρ) (depInd P τ_w b g_w) b (X_c (ch.A q)) (ch.A q) := by
      by_contra hlt; push Not at hlt; exact hnotSM (Or.inr hlt)
    have hoff : ∀ Y : Vec3, ρ / 2 ≤ ‖Y - X_c (ch.A q)‖ → ‖Y - X_c (ch.A q)‖ ≤ ρ →
        g_w ≤ P.localFieldLevel τ_w b Y (ch.A q) := fun Y h1 h2 => by
      by_contra hlt; push Not at hlt; exact hnotGr ⟨Y, h1, h2, hlt⟩
    obtain ⟨hMmat0, hlemMw⟩ := concrete_lem_Mw P hτw hb hgw hρ haw (by positivity : 0 < 2 * a_w)
      hτw_eq (ContinuousLinearMap.id ℝ RealFieldL2) ContinuousLinearMap.norm_id_le X_c (ch.A q)
      hM_ge hM_ge hoff
    have hgrad_eq : rieszGrad Xw_2 (ch.A q) =
        levelKappaPartAGrad ρ (depInd P τ_w b g_w) (depIndGrad P τ_w b g_w) b a_w (X_c (ch.A q)) (ch.A q) 2 := by
      rw [hXw_grad_split (ch.A q)]
      dsimp only
      rw [hMmat0]
      simp only [zero_apply, PiLp.zero_apply, zero_smul, Finset.sum_const_zero,
        add_zero]
    dsimp only [Gamma_Xw, bds, mkConcreteBoostBounds]
    rw [hgrad_eq]
    have hcontr : 2 * ‖ch.ι_S (levelKappaPartAGrad ρ (depInd P τ_w b g_w) (depIndGrad P τ_w b g_w)
        b a_w (X_c (ch.A q)) (ch.A q) 2)‖ ^ 2 ≤
        ‖levelKappaPartAGrad ρ (depInd P τ_w b g_w) (depIndGrad P τ_w b g_w)
          b a_w (X_c (ch.A q)) (ch.A q) 2‖ ^ 2 :=
      physFieldChannel_hι_contr Real.pi R Real.pi_pos hR _
    have hsingle : ‖levelKappaPartAGrad ρ (depInd P τ_w b g_w) (depIndGrad P τ_w b g_w)
        b a_w (X_c (ch.A q)) (ch.A q) 2‖ ^ 2 ≤
        ∑ μ : Fin 3, ‖(ContinuousLinearMap.id ℝ RealFieldL2)
          (levelKappaPartAGrad ρ (depInd P τ_w b g_w) (depIndGrad P τ_w b g_w)
            b a_w (X_c (ch.A q)) (ch.A q) μ)‖ ^ 2 := by
      simpa only [ContinuousLinearMap.id_apply] using
        Finset.single_le_sum (f := fun μ : Fin 3 =>
          ‖levelKappaPartAGrad ρ (depInd P τ_w b g_w) (depIndGrad P τ_w b g_w)
            b a_w (X_c (ch.A q)) (ch.A q) μ‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ (2 : Fin 3))
    have hle1 : 2 * ‖ch.ι_S (levelKappaPartAGrad ρ (depInd P τ_w b g_w) (depIndGrad P τ_w b g_w)
        b a_w (X_c (ch.A q)) (ch.A q) 2)‖ ^ 2 ≤
        (2 * chiDerivConst * c_τ / Real.exp 1) * ((4 * (b + s)) ^ 3 / b ^ 3) *
          (2 * ρ) ^ 2 / (b ^ 3 * g_w * (2 * a_w)) :=
      hcontr.trans (hsingle.trans hlemMw)
    have hnn : 0 ≤ (2 * chiDerivConst * c_τ / Real.exp 1) * ((4 * (b + s)) ^ 3 / b ^ 3) *
        (2 * ρ) ^ 2 / (b ^ 3 * g_w * (2 * a_w)) :=
      le_trans (by positivity) hle1
    linarith
  refine ⟨hSM_m, hBθ_m, hΓρ_m, Gamma_Xw, Rem_sq, hGamma_int, hRem_int,
    fun q => by dsimp only [Gamma_Xw]; positivity,
    fun q => Finset.sum_nonneg fun _ _ => sq_nonneg _,
    hGamma_good, hGamma_glob, hRem_glob, hRem_good, ?_⟩
  rw [← hB_eq]
  exact hcons.2.1

end ConcreteFiniteBoost

/-! ### 4. Asymptotic Theorem B & Corollary C from Rare-Event Bounds (`D = 4`, `κ_p = 13`) -/

section AsymptoticTheoremB

/-- Logarithmic domination: for any `α > 0`, `C ≥ 0`, and exponent `k : ℕ`,
eventually `C * (Real.log lam) ^ k ≤ locLen α lam` as `lam → ∞`. -/
lemma eventually_mul_log_pow_le_locLen {α C : ℝ} (hα : 0 < α) (k : ℕ) :
    ∀ᶠ lam in atTop, C * (Real.log lam) ^ k ≤ locLen α lam := by
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have h1 : Tendsto (fun ℓ : ℝ => Real.log ℓ / ℓ ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ))).tendsto_div_nhds_zero
  have h2 : Tendsto (fun ℓ : ℝ => (1 : ℝ) / ℓ ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ)))).congr
      fun ℓ => by simp [one_div]
  have h3 : Tendsto (fun ℓ : ℝ =>
      (7 * Real.log ℓ + Real.log (Real.pi * aBar α)) / ℓ ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)))
      atTop (𝓝 0) := by
    have heq : (fun ℓ : ℝ => (7 * Real.log ℓ + Real.log (Real.pi * aBar α)) /
        ℓ ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))) =
        fun ℓ => 7 * (Real.log ℓ / ℓ ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))) +
          Real.log (Real.pi * aBar α) * (1 / ℓ ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))) := by
      ext ℓ; ring
    rw [heq]
    simpa using (h1.const_mul 7).add (h2.const_mul (Real.log (Real.pi * aBar α)))
  have h4 : Tendsto (fun ℓ : ℝ =>
      ((7 * Real.log ℓ + Real.log (Real.pi * aBar α)) /
        ℓ ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))) ^ k) atTop (𝓝 (0 ^ k)) := h3.pow k
  have h5 : Tendsto (fun ℓ : ℝ =>
      (7 * Real.log ℓ + Real.log (Real.pi * aBar α)) ^ k / ℓ) atTop (𝓝 0) := by
    have hpow_le : ∀ᶠ ℓ : ℝ in atTop,
        |(7 * Real.log ℓ + Real.log (Real.pi * aBar α)) ^ k / ℓ| ≤
          |((7 * Real.log ℓ + Real.log (Real.pi * aBar α)) /
            ℓ ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))) ^ k| * (ℓ ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)))⁻¹ := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with ℓ hℓ
      have hℓ0 : 0 < ℓ := lt_of_lt_of_le zero_lt_one hℓ
      rw [div_pow, abs_div, abs_div, abs_of_pos hℓ0,
        abs_of_pos (pow_pos (Real.rpow_pos_of_pos hℓ0 _) k)]
      have hpow : (ℓ ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))) ^ k *
          ℓ ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) = ℓ := by
        rw [← pow_succ, ← Real.rpow_natCast, ← Real.rpow_mul hℓ0.le,
          one_div_mul_cancel hk_pos.ne', Real.rpow_one]
      have heq : |(7 * Real.log ℓ + Real.log (Real.pi * aBar α)) ^ k| / ℓ =
          |(7 * Real.log ℓ + Real.log (Real.pi * aBar α)) ^ k| /
            (ℓ ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))) ^ k *
            (ℓ ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)))⁻¹ := by
        conv_lhs => rhs; rw [← hpow]
        field_simp [(Real.rpow_pos_of_pos hℓ0 _).ne']
      exact heq.le
    have hrhs_lim : Tendsto (fun ℓ : ℝ =>
        |((7 * Real.log ℓ + Real.log (Real.pi * aBar α)) /
          ℓ ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))) ^ k| * (ℓ ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)))⁻¹)
        atTop (𝓝 0) := by
      have hinv : Tendsto (fun ℓ : ℝ => (ℓ ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (by positivity))
      simpa using (h4.abs).mul hinv
    refine squeeze_zero_norm' hpow_le hrhs_lim
  have h6 : Tendsto (fun ℓ : ℝ =>
      C * ((7 * Real.log ℓ + Real.log (Real.pi * aBar α)) ^ k / ℓ)) atTop (𝓝 0) := by
    simpa using h5.const_mul C
  have hev_ℓ : ∀ᶠ ℓ : ℝ in atTop,
      C * ((7 * Real.log ℓ + Real.log (Real.pi * aBar α)) ^ k / ℓ) ≤ 1 :=
    h6.eventually (Iic_mem_nhds zero_lt_one)
  filter_upwards [(tendsto_locLen_atTop hα).eventually hev_ℓ,
    eventually_gt_atTop (0 : ℝ)] with lam hle hlam
  set ℓ := locLen α lam
  have hℓ0 : 0 < ℓ := locLen_pos hα hlam
  rw [log_lam_eq_seven_log_locLen hα hlam]
  have h1' : C * (7 * Real.log ℓ + Real.log (Real.pi * aBar α)) ^ k / ℓ ≤ 1 := by
    simpa only [mul_div_assoc] using hle
  have h2' := (div_le_iff₀ hℓ0).1 h1'
  simpa only [one_mul] using h2'

/-- Non-circular asymptotic scaling package for the concrete Part II design parameters at fixed
`(α, κ)` (`0 < α`, `0 < κ < 1`). Any choice of scaling constants (independent of `λ`) gives
universal polynomial degree `D = 4` and `K_G = 1` for both `Rem_sq_glob` and `Gamma_glob`, so
rare-event bounds at the fixed universal power `κ_p = 13` suffice for `Theorem B` & `Corollary C`. -/
structure AsymptoticDesignFamily (α κ : ℝ) where
  s : ℝ → ℝ
  P : (lam : ℝ) → (hs : 0 < s lam) → BlockProj (s lam)
  τ : ℝ → ℝ
  b_θ : ℝ → ℝ
  g_s : ℝ → ℝ
  R_c : ℝ → ℝ
  M₀ : ℝ
  r_W : ℝ → ℝ
  w : ℝ → ℝ
  a_c : ℝ → ℝ
  r_near : ℝ → ℝ
  τ_w : ℝ → ℝ
  b : ℝ → ℝ
  g_w : ℝ → ℝ
  c_τ : ℝ
  ρ : ℝ → ℝ
  a_w : ℝ → ℝ
  hM₀_pos : 0 < M₀
  hcτ_pos : 0 < c_τ
  -- Scaling constants (independent of `λ`, may depend on `α, κ`)
  C_sb : ℝ
  C_bθ_lo : ℝ
  C_w_lo : ℝ
  C_rW : ℝ
  C_ρ : ℝ
  C_gs_lo : ℝ
  C_τ : ℝ
  C_gw_lo : ℝ
  C_ac_lo : ℝ
  C_aw_lo : ℝ
  hCsb_pos : 0 < C_sb
  hCbθ_pos : 0 < C_bθ_lo
  hCw_pos : 0 < C_w_lo
  hCrW_pos : 0 < C_rW
  hCρ_pos : 0 < C_ρ
  hCgs_pos : 0 < C_gs_lo
  hCτ_pos : 0 < C_τ
  hCgw_pos : 0 < C_gw_lo
  hCac_pos : 0 < C_ac_lo
  hCaw_pos : 0 < C_aw_lo
  -- Eventual positivity & design scaling as `λ → ∞`
  ev_params : ∀ᶠ lam in atTop,
    let ℓ := locLen α lam
    0 < s lam ∧ 1 ≤ b lam ∧ s lam ≤ C_sb * b lam ∧
    C_bθ_lo * ℓ ≤ b_θ lam ∧ 0 < R_c lam ∧
    C_w_lo * ℓ ≤ w lam ∧ w lam < r_W lam ∧
    0 ≤ r_near lam ∧ r_near lam ≤ r_W lam - w lam - R_c lam ∧
    r_W lam ≤ C_rW * ℓ * Real.log lam ∧
    0 < ρ lam ∧ ρ lam ≤ C_ρ * ℓ * Real.log lam ∧
    C_gs_lo * ℓ ^ (-2 : ℝ) ≤ g_s lam ∧
    0 < τ lam ∧ τ lam ≤ C_τ * g_s lam ∧
    C_gw_lo * ℓ ^ (-κ) ≤ g_w lam ∧
    τ_w lam = c_τ * g_w lam ∧
    C_ac_lo * ℓ ^ (3 : ℝ) ≤ a_c lam ∧
    0 < a_w lam ∧ C_aw_lo * ℓ ^ (3 : ℝ) ≤ a_w lam * (b lam) ^ 3

private lemma asymptotic_Gamma_good_le {α κ : ℝ} (hα : 0 < α)
    (F : AsymptoticDesignFamily α κ) :
    let C_good : ℝ :=
      2 * ((2 * chiDerivConst * F.c_τ / Real.exp 1) * (4 * (1 + F.C_sb)) ^ 3 * (2 * F.C_ρ) ^ 2) /
        (2 * F.C_aw_lo * F.C_gw_lo)
    0 < C_good ∧ ∀ᶠ lam in atTop,
      (mkConcreteBoostBounds (F.s lam) (F.τ lam) (F.b_θ lam) (F.g_s lam) (F.R_c lam)
        F.M₀ (F.r_W lam) (F.w lam) (F.a_c lam) (F.τ_w lam) (F.b lam) (F.g_w lam) F.c_τ
        (F.ρ lam) (F.a_w lam)).Gamma_good ≤ C_good * locLen α lam ^ (κ - 1) * Real.log lam ^ 2 := by
  intro C_good
  have hCgood_pos : 0 < C_good := by
    have := F.hcτ_pos; have := F.hCsb_pos; have := F.hCρ_pos; have := F.hCaw_pos; have := F.hCgw_pos
    have := chiDerivConst_pos; have := Real.exp_pos 1
    dsimp only [C_good]; positivity
  have hℓ1_ev : ∀ᶠ lam in atTop, 1 ≤ locLen α lam :=
    (tendsto_locLen_atTop hα).eventually (eventually_ge_atTop (1 : ℝ))
  have hlog1_ev : ∀ᶠ lam in atTop, 1 ≤ Real.log lam := by
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with lam hlam
    have h1 := Real.log_le_log (Real.exp_pos 1) hlam
    rwa [Real.log_exp] at h1
  refine ⟨hCgood_pos, ?_⟩
  filter_upwards [F.ev_params, hℓ1_ev, hlog1_ev] with lam hp hℓ1 hlog1
  rcases hp with ⟨hs0, hb1, hsb, _, _, _, _, _, _, _, hρ0, hρ_hi,
    _, _, _, hgw_lo, _, _, haw0, hawb_lo⟩
  set ℓ := locLen α lam
  set L := Real.log lam
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le zero_lt_one hℓ1
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hlog1
  have hb0 : 0 < F.b lam := lt_of_lt_of_le zero_lt_one hb1
  have he1 : 0 < Real.exp 1 := Real.exp_pos 1
  have hchi : 0 < chiDerivConst := chiDerivConst_pos
  dsimp only [mkConcreteBoostBounds]
  have hfrac_bs : (4 * (F.b lam + F.s lam)) ^ 3 / (F.b lam) ^ 3 ≤ (4 * (1 + F.C_sb)) ^ 3 := by
    have h1 : 4 * (F.b lam + F.s lam) ≤ (4 * (1 + F.C_sb)) * F.b lam := by linarith
    have h2 : (4 * (F.b lam + F.s lam)) ^ 3 ≤ ((4 * (1 + F.C_sb)) * F.b lam) ^ 3 :=
      pow_le_pow_left₀ (by positivity) h1 3
    rw [mul_pow (4 * (1 + F.C_sb)) (F.b lam) 3] at h2
    exact (div_le_iff₀ (pow_pos hb0 3)).2 h2
  have hnum_le : (2 * chiDerivConst * F.c_τ / Real.exp 1) *
      ((4 * (F.b lam + F.s lam)) ^ 3 / (F.b lam) ^ 3) * (2 * F.ρ lam) ^ 2 ≤
      (2 * chiDerivConst * F.c_τ / Real.exp 1) * (4 * (1 + F.C_sb)) ^ 3 *
        (2 * F.C_ρ) ^ 2 * (ℓ ^ 2 * L ^ 2) := by
    have hρ2 : (2 * F.ρ lam) ^ 2 ≤ (2 * F.C_ρ) ^ 2 * (ℓ ^ 2 * L ^ 2) := by
      have h1 : 2 * F.ρ lam ≤ (2 * F.C_ρ) * (ℓ * L) := by linarith
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      simpa [mul_pow] using h2
    have hpre_nn : 0 ≤ 2 * chiDerivConst * F.c_τ / Real.exp 1 := by
      have := F.hcτ_pos; positivity
    have h1 := mul_le_mul_of_nonneg_left hfrac_bs hpre_nn
    have h2 := mul_le_mul h1 hρ2 (sq_nonneg _) (by have := F.hCsb_pos; positivity)
    exact h2.trans_eq (by ring)
  have hden_ge : 2 * F.C_aw_lo * F.C_gw_lo * ℓ ^ (3 - κ) ≤
      (F.b lam) ^ 3 * F.g_w lam * (2 * F.a_w lam) := by
    have h1 : 2 * (F.C_aw_lo * ℓ ^ (3 : ℝ)) * (F.C_gw_lo * ℓ ^ (-κ)) ≤
        2 * (F.a_w lam * (F.b lam) ^ 3) * F.g_w lam := by
      have ha := mul_le_mul_of_nonneg_left hawb_lo zero_le_two
      exact mul_le_mul ha hgw_lo (by have := F.hCgw_pos; positivity) (by positivity)
    have hpow : ℓ ^ (3 : ℝ) * ℓ ^ (-κ) = ℓ ^ (3 - κ) := by
      rw [← Real.rpow_add hℓ0]; ring_nf
    calc 2 * F.C_aw_lo * F.C_gw_lo * ℓ ^ (3 - κ)
        = 2 * (F.C_aw_lo * ℓ ^ (3 : ℝ)) * (F.C_gw_lo * ℓ ^ (-κ)) := by rw [← hpow]; ring
      _ ≤ 2 * (F.a_w lam * (F.b lam) ^ 3) * F.g_w lam := h1
      _ = (F.b lam) ^ 3 * F.g_w lam * (2 * F.a_w lam) := by ring
  have hden_pos : 0 < 2 * F.C_aw_lo * F.C_gw_lo * ℓ ^ (3 - κ) := by
    have := F.hCaw_pos; have := F.hCgw_pos; positivity
  have hdiv := div_le_div₀ (by have := F.hcτ_pos; have := F.hCsb_pos; have := F.hCρ_pos; positivity)
    hnum_le hden_pos hden_ge
  have hmul := mul_le_mul_of_nonneg_left hdiv zero_le_two
  refine hmul.trans_eq ?_
  have hpow2 : ℓ ^ 2 / ℓ ^ (3 - κ) = ℓ ^ (κ - 1) := by
    rw [← Real.rpow_natCast ℓ 2, ← Real.rpow_sub hℓ0]
    congr 1; norm_num; ring
  dsimp only [C_good]
  have h1 : 2 * ((2 * chiDerivConst * F.c_τ / Real.exp 1) * (4 * (1 + F.C_sb)) ^ 3 *
      (2 * F.C_ρ) ^ 2 * (ℓ ^ 2 * L ^ 2) / (2 * F.C_aw_lo * F.C_gw_lo * ℓ ^ (3 - κ))) =
      (2 * ((2 * chiDerivConst * F.c_τ / Real.exp 1) * (4 * (1 + F.C_sb)) ^ 3 *
        (2 * F.C_ρ) ^ 2) / (2 * F.C_aw_lo * F.C_gw_lo)) * (ℓ ^ 2 / ℓ ^ (3 - κ)) * L ^ 2 := by
    ring
  rw [h1, hpow2]

private lemma asymptotic_Rem_sq_glob_le {α κ : ℝ} (hα : 0 < α)
    (F : AsymptoticDesignFamily α κ) :
    ∀ᶠ lam in atTop,
      (mkConcreteBoostBounds (F.s lam) (F.τ lam) (F.b_θ lam) (F.g_s lam) (F.R_c lam)
        F.M₀ (F.r_W lam) (F.w lam) (F.a_c lam) (F.τ_w lam) (F.b lam) (F.g_w lam) F.c_τ
        (F.ρ lam) (F.a_w lam)).Rem_sq_glob ≤ 1 * locLen α lam ^ (4 : ℝ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have he1 : 0 < Real.exp 1 := Real.exp_pos 1
  have hst : 0 < smoothTransitionDerivBound := smoothTransitionDerivBound_pos
  set K_M : ℝ := 1 + 4 * smoothTransitionDerivBound * (4 * Real.pi / 3) * F.C_ρ ^ 3 / F.C_aw_lo
  set K_r1 : ℝ := F.C_rW + 1
  set K_BXc : ℝ := Real.sqrt 3 * (F.C_ac_lo⁻¹ *
    ((F.C_rW * smoothTransitionDerivBound / F.C_w_lo + 1) * Real.exp 1 *
        ((4 * Real.pi / 3) * K_r1 ^ 3) +
      (smoothTransitionDerivBound / F.C_w_lo) * Real.exp 1 *
        ((4 * Real.pi / 3) * K_r1 ^ 3) * F.C_rW)) + 1
  set K_rem : ℝ := 3 * (K_M * K_BXc) ^ 2
  have hKrem_ev := eventually_mul_log_pow_le_locLen (C := K_rem) hα 14
  have hℓ1_ev : ∀ᶠ lam in atTop, 1 ≤ locLen α lam :=
    (tendsto_locLen_atTop hα).eventually (eventually_ge_atTop (1 : ℝ))
  have hlog1_ev : ∀ᶠ lam in atTop, 1 ≤ Real.log lam := by
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with lam hlam
    have h1 := Real.log_le_log (Real.exp_pos 1) hlam
    rwa [Real.log_exp] at h1
  filter_upwards [F.ev_params, hKrem_ev, hℓ1_ev, hlog1_ev] with lam hp hrem_le hℓ1 hlog1
  rcases hp with ⟨_, hb1, _, _, _, hw_lo, hw_lt, _, _, hrW_hi, hρ0, hρ_hi,
    _, _, _, _, _, hac_lo, haw0, hawb_lo⟩
  set ℓ := locLen α lam
  set L := Real.log lam
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le zero_lt_one hℓ1
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hlog1
  have hb0 : 0 < F.b lam := lt_of_lt_of_le zero_lt_one hb1
  have hw0 : 0 < F.w lam := (mul_pos F.hCw_pos hℓ0).trans_le hw_lo
  have hrW0 : 0 < F.r_W lam := hw0.trans hw_lt
  have hac0 : 0 < F.a_c lam := (mul_pos F.hCac_pos (Real.rpow_pos_of_pos hℓ0 _)).trans_le hac_lo
  have hℓL1 : 1 ≤ ℓ * L := one_le_mul_of_one_le_of_one_le hℓ1 hlog1
  have hℓ3_eq : ℓ ^ (3 : ℝ) = ℓ ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  dsimp only [mkConcreteBoostBounds]
  have hVρ_le : volume.real (Metric.closedBall (0 : Vec3) (F.ρ lam)) ≤
      ((4 * Real.pi / 3) * F.C_ρ ^ 3) * (ℓ ^ 3 * L ^ 3) := by
    rw [volume_real_closedBall_vec3 0 hρ0.le]
    have h3 : (F.ρ lam) ^ 3 ≤ (F.C_ρ * (ℓ * L)) ^ 3 := pow_le_pow_left₀ hρ0.le (by linarith) 3
    rw [mul_pow, mul_pow] at h3
    calc (4 * Real.pi / 3) * (F.ρ lam) ^ 3
        ≤ (4 * Real.pi / 3) * (F.C_ρ ^ 3 * (ℓ ^ 3 * L ^ 3)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = ((4 * Real.pi / 3) * F.C_ρ ^ 3) * (ℓ ^ 3 * L ^ 3) := by ring
  have hVrW1_le : volume.real (Metric.closedBall (0 : Vec3) (F.r_W lam + 1)) ≤
      ((4 * Real.pi / 3) * K_r1 ^ 3) * (ℓ ^ 3 * L ^ 3) := by
    rw [volume_real_closedBall_vec3 0 (by positivity)]
    have h1 : F.r_W lam + 1 ≤ K_r1 * (ℓ * L) := by dsimp only [K_r1]; linarith [hrW_hi, hℓL1]
    have h3 := pow_le_pow_left₀ (by positivity) h1 3
    rw [mul_pow, mul_pow] at h3
    calc (4 * Real.pi / 3) * (F.r_W lam + 1) ^ 3
        ≤ (4 * Real.pi / 3) * (K_r1 ^ 3 * (ℓ ^ 3 * L ^ 3)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = ((4 * Real.pi / 3) * K_r1 ^ 3) * (ℓ ^ 3 * L ^ 3) := by ring
  have hCM_le : 1 + 4 * smoothTransitionDerivBound *
      volume.real (Metric.closedBall (0 : Vec3) (F.ρ lam)) / (F.a_w lam * (F.b lam) ^ 3) ≤
      K_M * L ^ 3 := by
    have h1 : 4 * smoothTransitionDerivBound *
        volume.real (Metric.closedBall (0 : Vec3) (F.ρ lam)) / (F.a_w lam * (F.b lam) ^ 3) ≤
        4 * smoothTransitionDerivBound * (((4 * Real.pi / 3) * F.C_ρ ^ 3) * (ℓ ^ 3 * L ^ 3)) /
          (F.C_aw_lo * ℓ ^ 3) :=
      div_le_div₀ (by have := F.hCρ_pos; positivity)
        (mul_le_mul_of_nonneg_left hVρ_le (by positivity))
        (by have := F.hCaw_pos; positivity) (by rwa [← hℓ3_eq])
    have hsimp : 4 * smoothTransitionDerivBound * (((4 * Real.pi / 3) * F.C_ρ ^ 3) * (ℓ ^ 3 * L ^ 3)) /
        (F.C_aw_lo * ℓ ^ 3) =
        (4 * smoothTransitionDerivBound * (4 * Real.pi / 3) * F.C_ρ ^ 3 / F.C_aw_lo) * L ^ 3 := by
      field_simp [hℓ0.ne', F.hCaw_pos.ne']
    have hL3 : (1 : ℝ) ≤ L ^ 3 := one_le_pow₀ hlog1
    dsimp only [K_M]; rw [hsimp] at h1; linarith
  have hMχ1_le : smoothTransitionDerivBound / F.w lam ≤ smoothTransitionDerivBound / (F.C_w_lo * ℓ) :=
    div_le_div_of_nonneg_left hst.le (mul_pos F.hCw_pos hℓ0) hw_lo
  have hrWMχ1 : F.r_W lam * (smoothTransitionDerivBound / F.w lam) ≤
      (F.C_rW * smoothTransitionDerivBound / F.C_w_lo) * L := by
    calc F.r_W lam * (smoothTransitionDerivBound / F.w lam)
        ≤ (F.C_rW * ℓ * L) * (smoothTransitionDerivBound / (F.C_w_lo * ℓ)) :=
          mul_le_mul hrW_hi hMχ1_le (by positivity) (by have := F.hCrW_pos; positivity)
      _ = (F.C_rW * smoothTransitionDerivBound / F.C_w_lo) * L := by
          field_simp [hℓ0.ne', F.hCw_pos.ne']
  have hterm1 : (F.r_W lam * (smoothTransitionDerivBound / F.w lam) + 1) * Real.exp 1 *
      volume.real (Metric.closedBall (0 : Vec3) (F.r_W lam + 1)) ≤
      ((F.C_rW * smoothTransitionDerivBound / F.C_w_lo + 1) * Real.exp 1 *
        ((4 * Real.pi / 3) * K_r1 ^ 3)) * (ℓ ^ 3 * L ^ 4) := by
    have ha : F.r_W lam * (smoothTransitionDerivBound / F.w lam) + 1 ≤
        (F.C_rW * smoothTransitionDerivBound / F.C_w_lo + 1) * L := by linarith [hrWMχ1, hlog1]
    have hb' := mul_le_mul_of_nonneg_right ha he1.le
    have hc' := mul_le_mul hb' hVrW1_le ENNReal.toReal_nonneg
      (by have := F.hCrW_pos; have := F.hCw_pos; positivity)
    exact hc'.trans_eq (by ring)
  have hterm2 : (smoothTransitionDerivBound / F.w lam) * Real.exp 1 *
      volume.real (Metric.closedBall (0 : Vec3) (F.r_W lam + 1)) * F.r_W lam ≤
      ((smoothTransitionDerivBound / F.C_w_lo) * Real.exp 1 *
        ((4 * Real.pi / 3) * K_r1 ^ 3) * F.C_rW) * (ℓ ^ 3 * L ^ 4) := by
    have hre : (smoothTransitionDerivBound / F.w lam) * Real.exp 1 *
        volume.real (Metric.closedBall (0 : Vec3) (F.r_W lam + 1)) * F.r_W lam =
        (F.r_W lam * (smoothTransitionDerivBound / F.w lam)) * Real.exp 1 *
          volume.real (Metric.closedBall (0 : Vec3) (F.r_W lam + 1)) := by ring
    rw [hre]
    have ha := mul_le_mul_of_nonneg_right hrWMχ1 he1.le
    have hb' := mul_le_mul ha hVrW1_le ENNReal.toReal_nonneg
      (by have := F.hCrW_pos; have := F.hCw_pos; positivity)
    exact hb'.trans_eq (by ring)
  have hBXc_le : Real.sqrt 3 * ((F.a_c lam)⁻¹ *
      ((F.r_W lam * (smoothTransitionDerivBound / F.w lam) + 1) * Real.exp 1 *
          volume.real (Metric.closedBall (0 : Vec3) (F.r_W lam + 1)) +
        (smoothTransitionDerivBound / F.w lam) * Real.exp 1 *
          volume.real (Metric.closedBall (0 : Vec3) (F.r_W lam + 1)) * F.r_W lam)) + 1 ≤
      K_BXc * L ^ 4 := by
    have hinv : (F.a_c lam)⁻¹ ≤ (F.C_ac_lo * ℓ ^ 3)⁻¹ :=
      inv_anti₀ (by have := F.hCac_pos; positivity) (by rwa [← hℓ3_eq])
    have hsum := add_le_add hterm1 hterm2
    have hprod := mul_le_mul hinv hsum (by positivity) (by have := F.hCac_pos; positivity)
    have hcancel : (F.C_ac_lo * ℓ ^ 3)⁻¹ *
        (((F.C_rW * smoothTransitionDerivBound / F.C_w_lo + 1) * Real.exp 1 *
            ((4 * Real.pi / 3) * K_r1 ^ 3)) * (ℓ ^ 3 * L ^ 4) +
          ((smoothTransitionDerivBound / F.C_w_lo) * Real.exp 1 *
            ((4 * Real.pi / 3) * K_r1 ^ 3) * F.C_rW) * (ℓ ^ 3 * L ^ 4)) =
        (F.C_ac_lo⁻¹ * ((F.C_rW * smoothTransitionDerivBound / F.C_w_lo + 1) * Real.exp 1 *
            ((4 * Real.pi / 3) * K_r1 ^ 3) +
          (smoothTransitionDerivBound / F.C_w_lo) * Real.exp 1 *
            ((4 * Real.pi / 3) * K_r1 ^ 3) * F.C_rW)) * L ^ 4 := by
      field_simp [hℓ0.ne', F.hCac_pos.ne']
    rw [hcancel] at hprod
    have h1 := mul_le_mul_of_nonneg_left hprod (Real.sqrt_nonneg 3)
    have hL4 : (1 : ℝ) ≤ L ^ 4 := one_le_pow₀ hlog1
    dsimp only [K_BXc]; linarith
  have hprod_tot := mul_le_mul hCM_le hBXc_le (by positivity)
    (by have := F.hCρ_pos; have := F.hCaw_pos; dsimp only [K_M]; positivity)
  have hsq := pow_le_pow_left₀ (by positivity) hprod_tot 2
  have h3sq := mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 3)
  have hpow14 : 3 * (K_M * L ^ 3 * (K_BXc * L ^ 4)) ^ 2 = K_rem * L ^ 14 := by
    dsimp only [K_rem]; ring
  rw [hpow14] at h3sq
  have hℓ_le4 : ℓ ≤ ℓ ^ (4 : ℝ) := by
    calc ℓ = ℓ ^ (1 : ℝ) := (Real.rpow_one ℓ).symm
      _ ≤ ℓ ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hℓ1 (by norm_num)
  linarith

private lemma asymptotic_Gamma_glob_le {α κ : ℝ} (hα : 0 < α) (hκ1 : κ < 1)
    (F : AsymptoticDesignFamily α κ) :
    ∀ᶠ lam in atTop,
      (mkConcreteBoostBounds (F.s lam) (F.τ lam) (F.b_θ lam) (F.g_s lam) (F.R_c lam)
        F.M₀ (F.r_W lam) (F.w lam) (F.a_c lam) (F.τ_w lam) (F.b lam) (F.g_w lam) F.c_τ
        (F.ρ lam) (F.a_w lam)).Gamma_glob ≤ 1 * locLen α lam ^ (4 : ℝ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have he1 : 0 < Real.exp 1 := Real.exp_pos 1
  have hst : 0 < smoothTransitionDerivBound := smoothTransitionDerivBound_pos
  have hchi : 0 < chiDerivConst := chiDerivConst_pos
  set K_M : ℝ := 1 + 4 * smoothTransitionDerivBound * (4 * Real.pi / 3) * F.C_ρ ^ 3 / F.C_aw_lo
  set K_vd : ℝ := Real.sqrt (chiDerivConst / F.C_gw_lo) * Real.sqrt (2 * F.c_τ / Real.exp 1)
  set K_ga : ℝ := F.C_aw_lo⁻¹ * (2 * F.C_ρ * K_vd * ((4 * Real.pi / 3) * F.C_ρ ^ 3))
  set K_v : ℝ := Real.sqrt (2 * Real.exp 1 ^ 2 + 2 * Real.exp (4 * F.M₀) *
      (smoothTransitionDerivBound / F.M₀) ^ 2) *
    (Real.sqrt (chiDerivConst / F.C_gs_lo) * Real.sqrt (2 * F.C_τ / (Real.exp 1 * F.C_bθ_lo ^ 3)))
  set K_Xc : ℝ := (2 * F.C_rW * K_v * ((4 * Real.pi / 3) * F.C_rW ^ 3)) / F.C_ac_lo
  set K_gam : ℝ := 2 * (K_ga + 3 * K_M * K_Xc) ^ 2
  have hKgam_ev := eventually_mul_log_pow_le_locLen (C := K_gam) hα 14
  have hℓ1_ev : ∀ᶠ lam in atTop, 1 ≤ locLen α lam :=
    (tendsto_locLen_atTop hα).eventually (eventually_ge_atTop (1 : ℝ))
  have hlog1_ev : ∀ᶠ lam in atTop, 1 ≤ Real.log lam := by
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with lam hlam
    have h1 := Real.log_le_log (Real.exp_pos 1) hlam
    rwa [Real.log_exp] at h1
  filter_upwards [F.ev_params, hKgam_ev, hℓ1_ev, hlog1_ev] with lam hp hgam_le hℓ1 hlog1
  rcases hp with ⟨_, hb1, _, hbθ_lo, _, hw_lo, hw_lt, _, _, hrW_hi, hρ0, hρ_hi,
    hgs_lo, hτ0, hτ_hi, hgw_lo, hτw_eq, hac_lo, haw0, hawb_lo⟩
  set ℓ := locLen α lam
  set L := Real.log lam
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le zero_lt_one hℓ1
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hlog1
  have hb0 : 0 < F.b lam := lt_of_lt_of_le zero_lt_one hb1
  have hw0 : 0 < F.w lam := (mul_pos F.hCw_pos hℓ0).trans_le hw_lo
  have hrW0 : 0 < F.r_W lam := hw0.trans hw_lt
  have hgs0 : 0 < F.g_s lam := (mul_pos F.hCgs_pos (Real.rpow_pos_of_pos hℓ0 _)).trans_le hgs_lo
  have hgw0 : 0 < F.g_w lam := (mul_pos F.hCgw_pos (Real.rpow_pos_of_pos hℓ0 _)).trans_le hgw_lo
  have hbθ0 : 0 < F.b_θ lam := (mul_pos F.hCbθ_pos hℓ0).trans_le hbθ_lo
  have hℓ3_eq : ℓ ^ (3 : ℝ) = ℓ ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  dsimp only [mkConcreteBoostBounds]
  have hVρ_le : volume.real (Metric.closedBall (0 : Vec3) (F.ρ lam)) ≤
      ((4 * Real.pi / 3) * F.C_ρ ^ 3) * (ℓ ^ 3 * L ^ 3) := by
    rw [volume_real_closedBall_vec3 0 hρ0.le]
    have h3 : (F.ρ lam) ^ 3 ≤ (F.C_ρ * (ℓ * L)) ^ 3 := pow_le_pow_left₀ hρ0.le (by linarith) 3
    rw [mul_pow, mul_pow] at h3
    calc (4 * Real.pi / 3) * (F.ρ lam) ^ 3
        ≤ (4 * Real.pi / 3) * (F.C_ρ ^ 3 * (ℓ ^ 3 * L ^ 3)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = ((4 * Real.pi / 3) * F.C_ρ ^ 3) * (ℓ ^ 3 * L ^ 3) := by ring
  have hVrW_le : volume.real (Metric.closedBall (0 : Vec3) (F.r_W lam)) ≤
      ((4 * Real.pi / 3) * F.C_rW ^ 3) * (ℓ ^ 3 * L ^ 3) := by
    rw [volume_real_closedBall_vec3 0 hrW0.le]
    have h3 : (F.r_W lam) ^ 3 ≤ (F.C_rW * (ℓ * L)) ^ 3 := pow_le_pow_left₀ hrW0.le (by linarith) 3
    rw [mul_pow, mul_pow] at h3
    calc (4 * Real.pi / 3) * (F.r_W lam) ^ 3
        ≤ (4 * Real.pi / 3) * (F.C_rW ^ 3 * (ℓ ^ 3 * L ^ 3)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = ((4 * Real.pi / 3) * F.C_rW ^ 3) * (ℓ ^ 3 * L ^ 3) := by ring
  have hCM_le : 1 + 4 * smoothTransitionDerivBound *
      volume.real (Metric.closedBall (0 : Vec3) (F.ρ lam)) / (F.a_w lam * (F.b lam) ^ 3) ≤
      K_M * L ^ 3 := by
    have h1 : 4 * smoothTransitionDerivBound *
        volume.real (Metric.closedBall (0 : Vec3) (F.ρ lam)) / (F.a_w lam * (F.b lam) ^ 3) ≤
        4 * smoothTransitionDerivBound * (((4 * Real.pi / 3) * F.C_ρ ^ 3) * (ℓ ^ 3 * L ^ 3)) /
          (F.C_aw_lo * ℓ ^ 3) :=
      div_le_div₀ (by have := F.hCρ_pos; positivity)
        (mul_le_mul_of_nonneg_left hVρ_le (by positivity))
        (by have := F.hCaw_pos; positivity) (by rwa [← hℓ3_eq])
    have hsimp : 4 * smoothTransitionDerivBound * (((4 * Real.pi / 3) * F.C_ρ ^ 3) * (ℓ ^ 3 * L ^ 3)) /
        (F.C_aw_lo * ℓ ^ 3) =
        (4 * smoothTransitionDerivBound * (4 * Real.pi / 3) * F.C_ρ ^ 3 / F.C_aw_lo) * L ^ 3 := by
      field_simp [hℓ0.ne', F.hCaw_pos.ne']
    have hL3 : (1 : ℝ) ≤ L ^ 3 := one_le_pow₀ hlog1
    dsimp only [K_M]; rw [hsimp] at h1; linarith
  have hMvd_le : Real.sqrt (chiDerivConst / (F.g_w lam) ^ 2) *
      Real.sqrt (2 * F.τ_w lam / (Real.exp 1 * (F.b lam) ^ 3)) ≤ K_vd * ℓ ^ (κ / 2) := by
    rw [hτw_eq]
    have hrew : (chiDerivConst / (F.g_w lam) ^ 2) *
        (2 * (F.c_τ * F.g_w lam) / (Real.exp 1 * (F.b lam) ^ 3)) =
        (chiDerivConst / F.g_w lam) * (2 * F.c_τ / (Real.exp 1 * (F.b lam) ^ 3)) := by
      field_simp [hgw0.ne', he1.ne', hb0.ne']
    rw [← Real.sqrt_mul (by positivity), hrew, Real.sqrt_mul (by positivity)]
    have h1 : chiDerivConst / F.g_w lam ≤ (chiDerivConst / F.C_gw_lo) * ℓ ^ κ := by
      have hdiv := div_le_div_of_nonneg_left hchi.le
        (mul_pos F.hCgw_pos (Real.rpow_pos_of_pos hℓ0 _)) hgw_lo
      refine hdiv.trans_eq ?_
      rw [Real.rpow_neg hℓ0.le]; field_simp [F.hCgw_pos.ne', (Real.rpow_pos_of_pos hℓ0 κ).ne']
    have h2 : 2 * F.c_τ / (Real.exp 1 * (F.b lam) ^ 3) ≤ 2 * F.c_τ / Real.exp 1 := by
      have hb3 : (1 : ℝ) ≤ (F.b lam) ^ 3 := one_le_pow₀ hb1
      have hden : Real.exp 1 ≤ Real.exp 1 * (F.b lam) ^ 3 := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hb3 he1.le
      exact div_le_div_of_nonneg_left (by have := F.hcτ_pos; positivity) he1 hden
    have hs1 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_mul (by have := F.hCgw_pos; positivity)] at hs1
    have hsqk : Real.sqrt (ℓ ^ κ) = ℓ ^ (κ / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hℓ0.le]; congr 1; ring
    rw [hsqk] at hs1
    have hs2 := Real.sqrt_le_sqrt h2
    have hm := mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (by positivity)
    exact hm.trans_eq (by dsimp only [K_vd]; ring)
  have hMga_le : (F.a_w lam)⁻¹ * ((F.b lam) ^ 3)⁻¹ *
      (2 * F.ρ lam * (Real.sqrt (chiDerivConst / (F.g_w lam) ^ 2) *
        Real.sqrt (2 * F.τ_w lam / (Real.exp 1 * (F.b lam) ^ 3))) *
        volume.real (Metric.closedBall (0 : Vec3) (F.ρ lam))) ≤
      K_ga * ℓ ^ ((3 : ℝ) / 2) * L ^ 7 := by
    have hinv : (F.a_w lam)⁻¹ * ((F.b lam) ^ 3)⁻¹ ≤ F.C_aw_lo⁻¹ * ℓ ^ (-3 : ℝ) := by
      rw [← mul_inv, Real.rpow_neg hℓ0.le, ← mul_inv]
      exact inv_anti₀ (mul_pos F.hCaw_pos (Real.rpow_pos_of_pos hℓ0 3)) hawb_lo
    have h2ρ : 2 * F.ρ lam ≤ 2 * F.C_ρ * (ℓ * L) := by linarith
    have h1 := mul_le_mul h2ρ hMvd_le (by positivity) (by have := F.hCρ_pos; positivity)
    have h2 := mul_le_mul h1 hVρ_le ENNReal.toReal_nonneg (by have := F.hCρ_pos; positivity)
    have h3 := mul_le_mul hinv h2 (by positivity) (by have := F.hCaw_pos; positivity)
    refine h3.trans ?_
    have hpow : ℓ ^ (-3 : ℝ) * ℓ * ℓ ^ (κ / 2) * ℓ ^ 3 = ℓ ^ (1 + κ / 2) := by
      calc ℓ ^ (-3 : ℝ) * ℓ * ℓ ^ (κ / 2) * ℓ ^ 3
          = ℓ ^ (-3 : ℝ) * ℓ ^ (1 : ℝ) * ℓ ^ (κ / 2) * ℓ ^ (3 : ℝ) := by
            rw [Real.rpow_one, hℓ3_eq]
        _ = ℓ ^ (-3 + 1 + κ / 2 + 3 : ℝ) := by
            rw [← Real.rpow_add hℓ0, ← Real.rpow_add hℓ0, ← Real.rpow_add hℓ0]
        _ = ℓ ^ (1 + κ / 2) := by congr 1; ring
    have hsimp : F.C_aw_lo⁻¹ * ℓ ^ (-3 : ℝ) *
        (2 * F.C_ρ * (ℓ * L) * (K_vd * ℓ ^ (κ / 2)) *
          ((4 * Real.pi / 3) * F.C_ρ ^ 3 * (ℓ ^ 3 * L ^ 3))) =
        K_ga * (ℓ ^ (1 + κ / 2)) * L ^ 4 := by
      calc _ = K_ga * (ℓ ^ (-3 : ℝ) * ℓ * ℓ ^ (κ / 2) * ℓ ^ 3) * L ^ 4 := by
            dsimp only [K_ga]; ring
        _ = K_ga * ℓ ^ (1 + κ / 2) * L ^ 4 := by rw [hpow]
    rw [hsimp]
    have hKga_nn : 0 ≤ K_ga := by
      have := F.hCaw_pos; have := F.hCρ_pos; dsimp only [K_ga, K_vd]; positivity
    have hexp : ℓ ^ (1 + κ / 2) ≤ ℓ ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith)
    have hL47 : L ^ 4 ≤ L ^ 7 := pow_le_pow_right₀ hlog1 (by norm_num)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hexp hKga_nn) hL47 (by positivity) (by positivity)
  have hMv_le : Real.sqrt (2 * Real.exp 1 ^ 2 + 2 * Real.exp (4 * F.M₀) *
        (smoothTransitionDerivBound / F.M₀) ^ 2) *
      (Real.sqrt (chiDerivConst / (F.g_s lam) ^ 2) *
        Real.sqrt (2 * F.τ lam / (Real.exp 1 * (F.b_θ lam) ^ 3))) ≤ K_v * ℓ ^ (-(1 : ℝ) / 2) := by
    have hinner : Real.sqrt (chiDerivConst / (F.g_s lam) ^ 2) *
        Real.sqrt (2 * F.τ lam / (Real.exp 1 * (F.b_θ lam) ^ 3)) ≤
        Real.sqrt (chiDerivConst / F.C_gs_lo) *
          Real.sqrt (2 * F.C_τ / (Real.exp 1 * F.C_bθ_lo ^ 3)) * ℓ ^ (-(1 : ℝ) / 2) := by
      have hrew : (chiDerivConst / (F.g_s lam) ^ 2) *
          (2 * F.τ lam / (Real.exp 1 * (F.b_θ lam) ^ 3)) ≤
          (chiDerivConst / F.g_s lam) * (2 * F.C_τ / (Real.exp 1 * (F.b_θ lam) ^ 3)) := by
        have h1 : 2 * F.τ lam ≤ 2 * (F.C_τ * F.g_s lam) := by linarith
        have h2 : 2 * F.τ lam / (Real.exp 1 * (F.b_θ lam) ^ 3) ≤
            2 * (F.C_τ * F.g_s lam) / (Real.exp 1 * (F.b_θ lam) ^ 3) :=
          div_le_div_of_nonneg_right h1 (by positivity)
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ chiDerivConst / (F.g_s lam) ^ 2)
        refine h3.trans_eq ?_; field_simp [hgs0.ne', he1.ne', hbθ0.ne']
      have h1 : chiDerivConst / F.g_s lam ≤ (chiDerivConst / F.C_gs_lo) * ℓ ^ (2 : ℝ) := by
        have hd := div_le_div_of_nonneg_left hchi.le
          (mul_pos F.hCgs_pos (Real.rpow_pos_of_pos hℓ0 _)) hgs_lo
        refine hd.trans_eq ?_
        rw [Real.rpow_neg hℓ0.le]; field_simp [F.hCgs_pos.ne', (Real.rpow_pos_of_pos hℓ0 2).ne']
      have h2 : 2 * F.C_τ / (Real.exp 1 * (F.b_θ lam) ^ 3) ≤
          (2 * F.C_τ / (Real.exp 1 * F.C_bθ_lo ^ 3)) * ℓ ^ (-3 : ℝ) := by
        have hCτ0 := F.hCτ_pos
        have hCbθ0 := F.hCbθ_pos
        have hb3 : (F.C_bθ_lo * ℓ) ^ 3 ≤ (F.b_θ lam) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hbθ_lo 3
        have hd := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * F.C_τ)
          (by positivity) (mul_le_mul_of_nonneg_left hb3 he1.le)
        refine hd.trans_eq ?_
        rw [mul_pow, Real.rpow_neg hℓ0.le, hℓ3_eq]
        field_simp [he1.ne', hCbθ0.ne', hℓ0.ne']
      have hprod := hrew.trans (mul_le_mul h1 h2
        (by have := F.hCτ_pos; positivity) (by have := F.hCgs_pos; positivity))
      rw [← Real.sqrt_mul (by positivity)]
      refine (Real.sqrt_le_sqrt hprod).trans_eq ?_
      have hp : ℓ ^ (2 : ℝ) * ℓ ^ (-3 : ℝ) = ℓ ^ (-1 : ℝ) := by
        rw [← Real.rpow_add hℓ0]; norm_num
      have hcomb : (chiDerivConst / F.C_gs_lo) * ℓ ^ (2 : ℝ) *
          ((2 * F.C_τ / (Real.exp 1 * F.C_bθ_lo ^ 3)) * ℓ ^ (-3 : ℝ)) =
          (chiDerivConst / F.C_gs_lo) * (2 * F.C_τ / (Real.exp 1 * F.C_bθ_lo ^ 3)) * ℓ ^ (-1 : ℝ) := by
        calc _ = (chiDerivConst / F.C_gs_lo) * (2 * F.C_τ / (Real.exp 1 * F.C_bθ_lo ^ 3)) *
              (ℓ ^ (2 : ℝ) * ℓ ^ (-3 : ℝ)) := by ring
          _ = _ := by rw [hp]
      rw [hcomb, Real.sqrt_mul (by have := F.hCgs_pos; have := F.hCτ_pos; have := F.hCbθ_pos; positivity),
        Real.sqrt_mul (by have := F.hCgs_pos; positivity)]
      have hsqℓ : Real.sqrt (ℓ ^ (-1 : ℝ)) = ℓ ^ (-(1 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hℓ0.le]; congr 1; ring
      rw [hsqℓ]
    have hmul := mul_le_mul_of_nonneg_left hinner
      (Real.sqrt_nonneg (2 * Real.exp 1 ^ 2 + 2 * Real.exp (4 * F.M₀) *
        (smoothTransitionDerivBound / F.M₀) ^ 2))
    exact hmul.trans_eq (by dsimp only [K_v]; ring)
  have hMXc_le : (2 * F.r_W lam * 1 *
      (Real.sqrt (2 * Real.exp 1 ^ 2 + 2 * Real.exp (4 * F.M₀) *
          (smoothTransitionDerivBound / F.M₀) ^ 2) *
        (Real.sqrt (chiDerivConst / (F.g_s lam) ^ 2) *
          Real.sqrt (2 * F.τ lam / (Real.exp 1 * (F.b_θ lam) ^ 3)))) *
      volume.real (Metric.closedBall (0 : Vec3) (F.r_W lam))) / F.a_c lam ≤
      K_Xc * ℓ ^ ((1 : ℝ) / 2) * L ^ 4 := by
    have hnum : 2 * F.r_W lam * 1 *
        (Real.sqrt (2 * Real.exp 1 ^ 2 + 2 * Real.exp (4 * F.M₀) *
            (smoothTransitionDerivBound / F.M₀) ^ 2) *
          (Real.sqrt (chiDerivConst / (F.g_s lam) ^ 2) *
            Real.sqrt (2 * F.τ lam / (Real.exp 1 * (F.b_θ lam) ^ 3)))) *
        volume.real (Metric.closedBall (0 : Vec3) (F.r_W lam)) ≤
        (2 * F.C_rW * (ℓ * L)) * (K_v * ℓ ^ (-(1 : ℝ) / 2)) *
          (((4 * Real.pi / 3) * F.C_rW ^ 3) * (ℓ ^ 3 * L ^ 3)) := by
      have ha : 2 * F.r_W lam * 1 ≤ 2 * F.C_rW * (ℓ * L) := by linarith
      have hb' := mul_le_mul ha hMv_le (by positivity) (by have := F.hCrW_pos; positivity)
      exact mul_le_mul hb' hVrW_le ENNReal.toReal_nonneg (by have := F.hCrW_pos; dsimp only [K_v]; positivity)
    have hdiv := div_le_div₀ (by have := F.hCrW_pos; dsimp only [K_v]; positivity) hnum
      (mul_pos F.hCac_pos (Real.rpow_pos_of_pos hℓ0 3)) hac_lo
    refine hdiv.trans_eq ?_
    have hpow : ℓ * ℓ ^ (-(1 : ℝ) / 2) * ℓ ^ 3 / ℓ ^ (3 : ℝ) = ℓ ^ ((1 : ℝ) / 2) := by
      rw [hℓ3_eq, mul_div_cancel_right₀ _ (pow_pos hℓ0 3).ne']
      calc ℓ * ℓ ^ (-(1 : ℝ) / 2) = ℓ ^ (1 : ℝ) * ℓ ^ (-(1 : ℝ) / 2) := by rw [Real.rpow_one]
        _ = ℓ ^ (1 + -(1 : ℝ) / 2) := (Real.rpow_add hℓ0 _ _).symm
        _ = ℓ ^ ((1 : ℝ) / 2) := by congr 1; norm_num
    dsimp only [K_Xc]
    calc (2 * F.C_rW * (ℓ * L) * (K_v * ℓ ^ (-(1 : ℝ) / 2)) *
            (4 * Real.pi / 3 * F.C_rW ^ 3 * (ℓ ^ 3 * L ^ 3))) / (F.C_ac_lo * ℓ ^ (3 : ℝ))
        = (2 * F.C_rW * K_v * (4 * Real.pi / 3 * F.C_rW ^ 3) / F.C_ac_lo) *
            (ℓ * ℓ ^ (-(1 : ℝ) / 2) * ℓ ^ 3 / ℓ ^ (3 : ℝ)) * L ^ 4 := by ring
      _ = _ := by rw [hpow]
  have h3CM_Xc : 3 * (1 + 4 * smoothTransitionDerivBound *
      volume.real (Metric.closedBall (0 : Vec3) (F.ρ lam)) / (F.a_w lam * (F.b lam) ^ 3)) *
      ((2 * F.r_W lam * 1 *
        (Real.sqrt (2 * Real.exp 1 ^ 2 + 2 * Real.exp (4 * F.M₀) *
            (smoothTransitionDerivBound / F.M₀) ^ 2) *
          (Real.sqrt (chiDerivConst / (F.g_s lam) ^ 2) *
            Real.sqrt (2 * F.τ lam / (Real.exp 1 * (F.b_θ lam) ^ 3)))) *
        volume.real (Metric.closedBall (0 : Vec3) (F.r_W lam))) / F.a_c lam) ≤
      3 * K_M * K_Xc * ℓ ^ ((3 : ℝ) / 2) * L ^ 7 := by
    have hKM_nn : 0 ≤ K_M := by have := F.hCρ_pos; have := F.hCaw_pos; dsimp only [K_M]; positivity
    have hKXc_nn : 0 ≤ K_Xc := by have := F.hCrW_pos; have := F.hCac_pos; dsimp only [K_Xc, K_v]; positivity
    have hac0 : 0 < F.a_c lam := lt_of_lt_of_le (mul_pos F.hCac_pos (Real.rpow_pos_of_pos hℓ0 3)) hac_lo
    have hVrW_nn : 0 ≤ volume.real (Metric.closedBall (0 : Vec3) (F.r_W lam)) := ENNReal.toReal_nonneg
    have h1 := mul_le_mul hCM_le hMXc_le (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 3)
    have hpow_le : ℓ ^ ((1 : ℝ) / 2) ≤ ℓ ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hℓ1 (by norm_num)
    calc _ ≤ 3 * (K_M * L ^ 3 * (K_Xc * ℓ ^ ((1 : ℝ) / 2) * L ^ 4)) := by
          simpa only [mul_assoc] using h2
      _ = 3 * K_M * K_Xc * ℓ ^ ((1 : ℝ) / 2) * L ^ 7 := by ring
      _ ≤ 3 * K_M * K_Xc * ℓ ^ ((3 : ℝ) / 2) * L ^ 7 := by
          have h3 := mul_le_mul_of_nonneg_left hpow_le (by positivity : 0 ≤ 3 * K_M * K_Xc)
          exact mul_le_mul_of_nonneg_right h3 (by positivity)
  have hsum_le := add_le_add hMga_le h3CM_Xc
  have hfac : K_ga * ℓ ^ ((3 : ℝ) / 2) * L ^ 7 + 3 * K_M * K_Xc * ℓ ^ ((3 : ℝ) / 2) * L ^ 7 =
      (K_ga + 3 * K_M * K_Xc) * (ℓ ^ ((3 : ℝ) / 2) * L ^ 7) := by ring
  rw [hfac] at hsum_le
  have hsum_nn : 0 ≤ (F.a_w lam)⁻¹ * ((F.b lam) ^ 3)⁻¹ *
      (2 * F.ρ lam * (Real.sqrt (chiDerivConst / (F.g_w lam) ^ 2) *
        Real.sqrt (2 * F.τ_w lam / (Real.exp 1 * (F.b lam) ^ 3))) *
        volume.real (Metric.closedBall (0 : Vec3) (F.ρ lam))) +
      3 * (1 + 4 * smoothTransitionDerivBound *
        volume.real (Metric.closedBall (0 : Vec3) (F.ρ lam)) / (F.a_w lam * (F.b lam) ^ 3)) *
        ((2 * F.r_W lam * 1 *
          (Real.sqrt (2 * Real.exp 1 ^ 2 + 2 * Real.exp (4 * F.M₀) *
              (smoothTransitionDerivBound / F.M₀) ^ 2) *
            (Real.sqrt (chiDerivConst / (F.g_s lam) ^ 2) *
              Real.sqrt (2 * F.τ lam / (Real.exp 1 * (F.b_θ lam) ^ 3)))) *
          volume.real (Metric.closedBall (0 : Vec3) (F.r_W lam))) / F.a_c lam) := by
    have hac0 : 0 < F.a_c lam := lt_of_lt_of_le (mul_pos F.hCac_pos (Real.rpow_pos_of_pos hℓ0 3)) hac_lo
    have hVρ_nn : 0 ≤ volume.real (Metric.closedBall (0 : Vec3) (F.ρ lam)) := ENNReal.toReal_nonneg
    have hVrW_nn : 0 ≤ volume.real (Metric.closedBall (0 : Vec3) (F.r_W lam)) := ENNReal.toReal_nonneg
    positivity
  have hsq := pow_le_pow_left₀ hsum_nn hsum_le 2
  have h2sq := mul_le_mul_of_nonneg_left hsq zero_le_two
  have hpow_sq : 2 * ((K_ga + 3 * K_M * K_Xc) * (ℓ ^ ((3 : ℝ) / 2) * L ^ 7)) ^ 2 =
      (K_gam * L ^ 14) * ℓ ^ (3 : ℝ) := by
    have h32 : (ℓ ^ ((3 : ℝ) / 2)) ^ 2 = ℓ ^ (3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ0.le]; norm_num
    dsimp only [K_gam]
    calc _ = (2 * (K_ga + 3 * K_M * K_Xc) ^ 2 * L ^ 14) * (ℓ ^ ((3 : ℝ) / 2)) ^ 2 := by ring
      _ = _ := by rw [h32]
  rw [hpow_sq] at h2sq
  have h4 : ℓ * ℓ ^ (3 : ℝ) = ℓ ^ (4 : ℝ) := by
    calc ℓ * ℓ ^ (3 : ℝ) = ℓ ^ (1 : ℝ) * ℓ ^ (3 : ℝ) := by rw [Real.rpow_one]
      _ = ℓ ^ (1 + 3 : ℝ) := (Real.rpow_add hℓ0 _ _).symm
      _ = ℓ ^ (4 : ℝ) := by norm_num
  calc _ ≤ (K_gam * L ^ 14) * ℓ ^ (3 : ℝ) := h2sq
    _ ≤ ℓ * ℓ ^ (3 : ℝ) := mul_le_mul_of_nonneg_right hgam_le (Real.rpow_nonneg hℓ0.le _)
    _ = 1 * ℓ ^ (4 : ℝ) := by rw [h4, one_mul]

/-- For any `AsymptoticDesignFamily α κ` (`0 < α`, `0 < κ < 1`), the concrete finite-`λ` bounds
`mkConcreteBoostBounds` satisfy:
1. `Gamma_good ≤ C_good * ℓ ^ (κ - 1) * (Real.log lam) ^ 2` for an explicit `C_good > 0`,
2. `Rem_sq_glob ≤ 1 * ℓ ^ (4 : ℝ)` eventually,
3. `Gamma_glob ≤ 1 * ℓ ^ (4 : ℝ)` eventually! -/
theorem asymptotic_mkConcreteBoostBounds_le {α κ : ℝ} (hα : 0 < α) (_hκ0 : 0 < κ) (hκ1 : κ < 1)
    (F : AsymptoticDesignFamily α κ) :
    ∃ C_good > 0, ∀ᶠ lam in atTop,
      let bds := mkConcreteBoostBounds (F.s lam) (F.τ lam) (F.b_θ lam) (F.g_s lam) (F.R_c lam)
        F.M₀ (F.r_W lam) (F.w lam) (F.a_c lam) (F.τ_w lam) (F.b lam) (F.g_w lam) F.c_τ
        (F.ρ lam) (F.a_w lam)
      bds.Gamma_good ≤ C_good * locLen α lam ^ (κ - 1) * Real.log lam ^ 2 ∧
      bds.Rem_sq_glob ≤ 1 * locLen α lam ^ (4 : ℝ) ∧
      bds.Gamma_glob ≤ 1 * locLen α lam ^ (4 : ℝ) := by
  obtain ⟨hCpos, hGood⟩ := asymptotic_Gamma_good_le hα F
  refine ⟨_, hCpos, ?_⟩
  filter_upwards [hGood, asymptotic_Rem_sq_glob_le hα F, asymptotic_Gamma_glob_le hα hκ1 F] with
    lam h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- **Paper II, Theorem B (`thm:main`) and Corollary C (`cor:LL`) on `Statements.Model.h_ratio`
from the 3 concrete rare-event bounds at universal power `κ_p = 13`**:
if for every `κ ∈ (0, 1)` there exists an `AsymptoticDesignFamily α κ` whose three concrete bad
events `S_M`, `ℬ_θ`, `Γ'_ρ` under the canonical ground-state measure
`stateMeasure (reflectionConj 3) physRealBasis physRealBasis_isReal (pfCompGroundState ...)`
each have probability `≤ locLen α lam ^ (-13 : ℝ)` for all sufficiently large `λ`, then
`PartIIBoostPackage α (Statements.h_ratio α)` and EVERY conclusion of Theorem B (`thm:main`) and
Corollary C (`cor:LL`) hold unconditionally! -/
theorem paperII_theorem_B_and_C_of_rare_events {α : ℝ} (hα : 0 < α)
    (hrare : ∀ κ : ℝ, 0 < κ → κ < 1 →
      ∃ F : AsymptoticDesignFamily α κ,
        ∀ᶠ lam in atTop,
          ∀ (hlam : 0 < lam) (hs : 0 < F.s lam)
            (hR : 0 < max (F.r_W lam + F.R_c lam + Real.sqrt 3 * (F.b_θ lam + F.s lam))
              (F.r_W lam + F.ρ lam + Real.sqrt 3 * (F.b lam + F.s lam)) + 2),
            let R := max (F.r_W lam + F.R_c lam + Real.sqrt 3 * (F.b_θ lam + F.s lam))
              (F.r_W lam + F.ρ lam + Real.sqrt 3 * (F.b lam + F.s lam)) + 2
            let P := F.P lam hs
            let ψ₀ : PFFockSpace := (pfCompGroundState (kinCoeff lam) Real.pi
              (Real.sqrt (4 * Real.pi * α)) (kinCoeff_pos hlam) Real.pi_pos : PFFockSpace)
            let μ := stateMeasure (reflectionConj 3) physRealBasis physRealBasis_isReal ψ₀
            let Aq := physFieldA Real.pi R Real.pi_pos hR
            let χ_W := coreWindow (F.r_W lam) (F.w lam)
            let φM := coreWeight P (F.τ lam) (F.b_θ lam) (F.g_s lam) (F.R_c lam) F.M₀
            let X_c := coreLocator χ_W φM (F.a_c lam)
            μ.real {q | coreLocatorMass χ_W φM (Aq q) < 2 * F.a_c lam ∨
              levelKappaMass (windowProfile (F.ρ lam)) (depInd P (F.τ_w lam) (F.b lam) (F.g_w lam))
                (F.b lam) (X_c (Aq q)) (Aq q) < 2 * F.a_w lam} ≤ locLen α lam ^ (-13 : ℝ) ∧
            μ.real {q | ∃ y : Vec3, F.r_near lam ≤ ‖y‖ ∧ ‖y‖ ≤ F.r_W lam + F.R_c lam ∧
              P.localFieldLevel (F.τ lam) (F.b_θ lam) y (Aq q) ≤ F.g_s lam} ≤
                locLen α lam ^ (-13 : ℝ) ∧
            μ.real {q | ∃ Y : Vec3, F.ρ lam / 2 ≤ ‖Y - X_c (Aq q)‖ ∧ ‖Y - X_c (Aq q)‖ ≤ F.ρ lam ∧
              P.localFieldLevel (F.τ_w lam) (F.b lam) Y (Aq q) < F.g_w lam} ≤
                locLen α lam ^ (-13 : ℝ)) :
    PartIIBoostPackage α (Statements.h_ratio α) ∧
    ((Tendsto (fun lam : ℝ => Statements.h_ratio α lam / ENNReal.ofReal lam) atTop (𝓝 ⊤) ∧
      (∀ ε : ℝ, 0 < ε → ∃ lam_ε : ℝ, 1 ≤ lam_ε ∧ ∀ lam : ℝ, lam_ε ≤ lam →
        ENNReal.ofReal (lam ^ ((8 : ℝ) / 7 - ε)) ≤ Statements.h_ratio α lam) ∧
      0 < Statements.iotaPF α ∧
      (∃ lam_star : ℝ, 1 ≤ lam_star ∧
        (∀ lam : ℝ, lam_star ≤ lam → ENNReal.ofReal lam ≤ Statements.h_ratio α lam) ∧
        (∀ lam : ℝ, 0 < lam → ENNReal.ofReal (lam_star⁻¹ * lam) ≤ Statements.h_ratio α lam))) ∧
    ((∀ Λ m_phys : ℝ, 0 < Λ → ENNReal.ofReal (m_phys / Λ) < Statements.iotaPF α →
        ∀ m : ℝ, 0 < m → massMapENN (Statements.h_ratio α) Λ m ≠ ENNReal.ofReal m_phys) ∧
      (∀ Λ m_phys m : ℝ, 0 < Λ → 0 < m_phys → 0 < m →
        massMapENN (Statements.h_ratio α) Λ m = ENNReal.ofReal m_phys →
        ENNReal.ofReal Λ ≤ ENNReal.ofReal m_phys / Statements.iotaPF α))) := by
  have hpkg : PartIIBoostPackage α (Statements.h_ratio α) := by
    refine ⟨fun lam hlam => h_ratio_ge_one α lam hα hlam, fun κ hκ0 hκ1 => ?_⟩
    obtain ⟨F, hF_rare⟩ := hrare κ hκ0 hκ1
    obtain ⟨C_good, hCgood_pos, hF_bds⟩ := asymptotic_mkConcreteBoostBounds_le hα hκ0 hκ1 F
    have hℓ_ev : ∀ᶠ lam in atTop, max 1 (max (3 * (1 : ℝ)) (2 * aBar α * 1)) ≤ locLen α lam :=
      (tendsto_locLen_atTop hα).eventually (eventually_ge_atTop _)
    have hlog1_ev : ∀ᶠ lam in atTop, 1 ≤ Real.log lam := by
      filter_upwards [eventually_ge_atTop (Real.exp 1)] with lam hlam
      have h1 := Real.log_le_log (Real.exp_pos 1) hlam
      rwa [Real.log_exp] at h1
    have hev_all : ∀ᶠ lam in atTop,
        ENNReal.ofReal (kinCoeff lam) / Statements.h_ratio α lam ≤
          ENNReal.ofReal ((C_good + 2) * locLen α lam ^ (κ - 1) * Real.log lam ^ 2) := by
      filter_upwards [F.ev_params, hF_bds, hF_rare, hℓ_ev, hlog1_ev,
        eventually_ge_atTop (1 : ℝ)] with lam hp hbds hrare_lam hℓ_ge hlog1 hlam1
      have hlam0 : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
      rcases hp with ⟨hs0, hb1, _, hbθ_lo, hRc0, hw_lo, hw_lt, hrnear0, hdesign, _,
        hρ0, _, hgs_lo, hτ0, _, hgw_lo, hτw_eq, hac_lo, haw0, _⟩
      have hℓ0 : 0 < locLen α lam := locLen_pos hα hlam0
      have hb0 : 0 < F.b lam := lt_of_lt_of_le zero_lt_one hb1
      have hbθ0 : 0 < F.b_θ lam := (mul_pos F.hCbθ_pos hℓ0).trans_le hbθ_lo
      have hgs0 : 0 < F.g_s lam := (mul_pos F.hCgs_pos (Real.rpow_pos_of_pos hℓ0 _)).trans_le hgs_lo
      have hw0 : 0 < F.w lam := (mul_pos F.hCw_pos hℓ0).trans_le hw_lo
      have hac0 : 0 < F.a_c lam := (mul_pos F.hCac_pos (Real.rpow_pos_of_pos hℓ0 _)).trans_le hac_lo
      have hgw0 : 0 < F.g_w lam := (mul_pos F.hCgw_pos (Real.rpow_pos_of_pos hℓ0 _)).trans_le hgw_lo
      have hτw0 : 0 < F.τ_w lam := by rw [hτw_eq]; exact mul_pos F.hcτ_pos hgw0
      have hrW0 : 0 < F.r_W lam := hw0.trans hw_lt
      have hR0 : 0 < max (F.r_W lam + F.R_c lam + Real.sqrt 3 * (F.b_θ lam + F.s lam))
          (F.r_W lam + F.ρ lam + Real.sqrt 3 * (F.b lam + F.s lam)) + 2 := by
        have h1 : 0 < F.r_W lam + F.R_c lam + Real.sqrt 3 * (F.b_θ lam + F.s lam) := by positivity
        linarith [le_max_left (F.r_W lam + F.R_c lam + Real.sqrt 3 * (F.b_θ lam + F.s lam))
          (F.r_W lam + F.ρ lam + Real.sqrt 3 * (F.b lam + F.s lam))]
      obtain ⟨hP_SM, hP_B, hP_Gr⟩ := hrare_lam hlam0 hs0 hR0
      obtain ⟨hSM_m, hB_m, hGr_m, Gamma_Xw, Rem_sq, hG_int, hR_int, hG_nn, hR_nn,
        hG_good, hG_glob, hR_glob, hR_good, hboost⟩ :=
        concrete_Xw_boost_bound (F.P lam hs0) (kinCoeff lam) (Real.sqrt (4 * Real.pi * α))
          (kinCoeff_pos hlam0) hτ0 hbθ0 hgs0 hRc0 F.hM₀_pos hw0 hw_lt hac0 hrnear0 hdesign
          hτw0 hb0 hgw0 hρ0 haw0 hτw_eq
      set ψ₀ : PFFockSpace := (pfCompGroundState (kinCoeff lam) Real.pi
        (Real.sqrt (4 * Real.pi * α)) (kinCoeff_pos hlam0) Real.pi_pos : PFFockSpace)
      have : IsProbabilityMeasure (stateMeasure (reflectionConj 3) physRealBasis physRealBasis_isReal ψ₀) :=
        stateMeasure_isProbabilityMeasure (reflectionConj 3) physRealBasis physRealBasis_isReal
          (pfCompGroundState_norm (kinCoeff lam) Real.pi (Real.sqrt (4 * Real.pi * α))
            (kinCoeff_pos hlam0) Real.pi_pos)
      have hexp := prop_expect_assembly hSM_m hB_m hGr_m hG_int hR_int hG_nn hR_nn
        hα hlam0 hκ0.le hCgood_pos.le zero_lt_one (D := 4) (κ_p := 13) (by norm_num)
        hlog1 hℓ_ge
        (fun q h1 h2 h3 => (hG_good q h1 h2 h3).trans hbds.1)
        (fun q => (hG_glob q).trans hbds.2.2)
        (fun q => (hR_glob q).trans hbds.2.1)
        hR_good hP_SM hP_B hP_Gr
      rw [h_ratio_eq_hLsOf_partII α lam hα hlam0]
      exact hboost.trans (ENNReal.ofReal_le_ofReal hexp.2.2)
    obtain ⟨lam₁, hlam₁⟩ := eventually_atTop.1 hev_all
    exact ⟨C_good + 2, by positivity, max 1 lam₁, le_max_left _ _,
      fun lam hlam => hlam₁ lam ((le_max_right _ _).trans hlam)⟩
  exact ⟨hpkg, theorem_B_and_C_of_partIIBoostPackage hα hpkg⟩

end AsymptoticTheoremB

end PauliFierzUV.PaperII.PartII
