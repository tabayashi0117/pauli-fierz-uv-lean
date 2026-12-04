import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import PauliFierzUV.Foundations.Analysis.Sobolev.PoincareSobolev
import PauliFierzUV.PaperI.UpperBound
import PauliFierzUV.PaperII.PartII.BlockDeficit
import PauliFierzUV.PaperII.PartII.ConcreteBoostEst
import PauliFierzUV.PaperII.PartII.PhysicalMFBridge

/-!
# Paper II, Part II: Concrete Design `(D')`/`(D1)–(D5)`, Radius Invariance, and Mass-Event Reduction

This module builds the concrete Paper II Part II design family (`sec4_estimators.tex`,
`sec8_constructive.tex`, `appC_core.tex`) on top of `ConcreteBoostEst`, `PhysicalMFBridge`,
`BlockDeficit`, and `PaperI.UpperBound`, reducing unconditional Theorem B (`thm:main`) and
Corollary C (`cor:LL`) on `Statements.Model.h_ratio` cleanly to:
1. the concrete box lower bound `hBox` of Proposition 7.7(b) (`eq:630P`) / Proposition 11.7,
2. the concrete core window-edge bound `μ.real ℬ_θ_q ≤ ℓ⁻¹⁵` (`prop:events`), and
3. the concrete shell bound `μ.real Γ'_ρ_q ≤ ℓ⁻¹³` (`prop:shell`).

Main contents:
1. **Radius invariance of `physFieldA` on local events (`PhysFieldARadiusInvariance`)**:
   - `law_ballIndicatorL2_physFieldA_eq_of_radius`: via `PhysicalMFBridge.law_physFieldA_eq_law_bandContField`,
     the pushforward law of `ballIndicatorL2 R_loc (physFieldA π R q)` under `stateMeasure ψ` is
     independent of `R ≥ R_loc`.
   - `stateMeasure_preimage_physFieldA_eq_of_ball` and exact corollaries for `S_M_q`, `ℬ_θ_q`,
     and `Γ'_ρ_q`, decoupling the truncation radius `R = R_loc + 2` of `ConcreteBoostEst` from
     the larger radius `R ≥ √3 (n_e / 2) + R_loc` of `PhysicalMFBridge.paperII_prop_SM_asymptotic`.
2. **Concrete Paper II Design `(D')` + `(D1)–(D5)` (`ConcretePaperIIDesign`)**:
   - Explicit `(L0)` threshold `designCgLower α`, `BlockDeficit.lem_design_L0` and
     `BlockDeficit.lem_design_perturb` instantiation, `ConcreteDesign α κ` parameterized by
     arbitrary `ρ_* ≥ 8`, `K_win ≥ 1`, `K_shell ≥ 1`, `C_g_min > 0`.
   - `ConcreteDesign.toAsymptoticDesignFamily : AsymptoticDesignFamily α κ` (with `blockDivFreeProj`).
   - Asymptotic verification of all `PhysicalMFBridge.paperII_prop_SM_asymptotic` hypotheses:
     - `ev_geom` (all positivity and geometric inclusions),
     - `ev_hγ_small` (`(1/2) (concreteMassCutoffGradBound ... (7 log ℓ))² ≤ (t_star / 8) F_en`),
     - `ev_hLbad` (`concreteMassCutoffLBad ... (7 log ℓ) / (t_star F_en / 8) ≤ 1 · ℓ¹`, so
       `C_SM = 1`, `D_SM = 1`, `p_GR = 15`),
     - `ev_hE_upper` via `PaperI.UpperBound.pfFiberComp_zero_upper_rate`.
3. **End-to-End Reduction (`paperII_prop_SM_of_box_and_Btheta`,
   `paperII_theorem_B_and_C_of_box_and_surgery`)**:
   - Combines `ConcreteDesign` + `PhysicalMFBridge.paperII_prop_SM_asymptotic` +
     `ConcreteBoostEst.paperII_theorem_B_and_C_of_rare_events` on `Statements.Model.h_ratio`.
-/

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology ENNReal InnerProductSpace RealInnerProductSpace

namespace PauliFierzUV.PaperII.PartII

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Fock
open PauliFierzUV.Foundations.Gaussian
open PauliFierzUV.Foundations.MinimalCoupling
open PauliFierzUV.Foundations.Operators
open PauliFierzUV.PaperI
open PauliFierzUV.PaperII
open PauliFierzUV.Statements

/-! ### 1. Radius Invariance of `physFieldA` on Ball-Local Events -/

section PhysFieldARadiusInvariance

/-- Any real-valued functional satisfying `DependsOnBall R_loc Θ` agrees at `A` and
`ballIndicatorL2 R_loc A`. -/
lemma dependsOnBall_apply_ballIndicatorL2 {R_loc : ℝ} {Θ : RealFieldL2 → ℝ}
    (hΘ : DependsOnBall R_loc Θ) (A : RealFieldL2) :
    Θ (ballIndicatorL2 R_loc A) = Θ A := by
  refine hΘ (ballIndicatorL2 R_loc A) A ?_
  filter_upwards [ballIndicatorL2_coeFn_ae R_loc A] with x hx hxB
  rw [hx, Set.indicator_of_mem hxB]

private lemma isOpen_measurableSet_borel {X : Type*} [TopologicalSpace X] {E : Set X}
    (hE : IsOpen E) : @MeasurableSet X (borel X) E := by
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  exact hE.measurableSet

private lemma isClosed_measurableSet_borel {X : Type*} [TopologicalSpace X] {E : Set X}
    (hE : IsClosed E) : @MeasurableSet X (borel X) E := by
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  exact hE.measurableSet

private lemma measureReal_preimage_eq_of_map_eq_borel {Ω X Y : Type*}
    [MeasurableSpace Ω] [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace.PseudoMetrizableSpace Y]
    {μ : Measure Ω} {f₁ f₂ : Ω → X} {g : X → Y}
    (hf₁ : AEStronglyMeasurable f₁ μ) (hf₂ : AEStronglyMeasurable f₂ μ) (hg : Continuous g)
    (hlaw : letI : MeasurableSpace Y := borel Y
      μ.map (fun ω => g (f₁ ω)) = μ.map (fun ω => g (f₂ ω)))
    {E : Set Y} (hE : @MeasurableSet Y (borel Y) E) :
    μ.real ((fun ω => g (f₁ ω)) ⁻¹' E) = μ.real ((fun ω => g (f₂ ω)) ⁻¹' E) := by
  let _ : MeasurableSpace Y := borel Y
  have _ : BorelSpace Y := ⟨rfl⟩
  have h1 : AEMeasurable (fun ω => g (f₁ ω)) μ := (hg.comp_aestronglyMeasurable hf₁).aemeasurable
  have h2 : AEMeasurable (fun ω => g (f₂ ω)) μ := (hg.comp_aestronglyMeasurable hf₂).aemeasurable
  rw [Measure.real, Measure.real]
  congr 1
  rw [← Measure.map_apply_of_aemeasurable h1 hE, hlaw, Measure.map_apply_of_aemeasurable h2 hE]

/-- Under `stateMeasure ψ`, the pushforward law of `q ↦ ballIndicatorL2 R_loc (physFieldA π R q)`
does not depend on the truncation radius `R ≥ R_loc`. -/
theorem law_ballIndicatorL2_physFieldA_eq_of_radius {R_loc R₁ R₂ : ℝ}
    (hRloc : 0 ≤ R_loc) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (h1 : R_loc ≤ R₁) (h2 : R_loc ≤ R₂)
    (ψ : FockSpace (TransversePhotonSpace 3)) :
    letI : MeasurableSpace RealFieldL2 := borel RealFieldL2
    let μ := stateMeasure (reflectionConj 3) physRealBasis physRealBasis_isReal ψ
    μ.map (fun q => ballIndicatorL2 R_loc (physFieldA Real.pi R₁ Real.pi_pos hR₁ q)) =
      μ.map (fun q => ballIndicatorL2 R_loc (physFieldA Real.pi R₂ Real.pi_pos hR₂ q)) := by
  let _ : MeasurableSpace RealFieldL2 := borel RealFieldL2
  have _ : BorelSpace RealFieldL2 := ⟨rfl⟩
  obtain ⟨ι, b, hb⟩ := exists_real_hilbertBasis ballFieldConj
  let n_e : ℝ := 1
  let n'_e : ℝ := 1 + 2 * R_loc
  have hn' : 0 < n'_e := by dsimp only [n'_e]; linarith
  have h0_mem : (0 : Vec3) ∈ closedCenteredCube n_e := fun i => by
    simp [n_e]
  have h1' : ‖(0 : Vec3)‖ + R_loc ≤ R₁ := by simpa using h1
  have h2' : ‖(0 : Vec3)‖ + R_loc ≤ R₂ := by simpa using h2
  have hlaw1 := law_physFieldA_eq_law_bandContField b hb hn' hR₁ (le_refl n'_e) h0_mem h1' ψ
  have hlaw2 := law_physFieldA_eq_law_bandContField b hb hn' hR₂ (le_refl n'_e) h0_mem h2' ψ
  have hpt1 : (fun q => ballIndicatorL2 R_loc (fieldTranslate (-(0 : Vec3))
      (physFieldA Real.pi R₁ Real.pi_pos hR₁ q))) =
      fun q => ballIndicatorL2 R_loc (physFieldA Real.pi R₁ Real.pi_pos hR₁ q) := by
    funext q; rw [neg_zero, fieldTranslate_zero]
  have hpt2 : (fun q => ballIndicatorL2 R_loc (fieldTranslate (-(0 : Vec3))
      (physFieldA Real.pi R₂ Real.pi_pos hR₂ q))) =
      fun q => ballIndicatorL2 R_loc (physFieldA Real.pi R₂ Real.pi_pos hR₂ q) := by
    funext q; rw [neg_zero, fieldTranslate_zero]
  dsimp only at hlaw1 hlaw2
  rw [hpt1] at hlaw1
  rw [hpt2] at hlaw2
  exact hlaw1.trans hlaw2.symm

/-- Any Borel set `E ⊆ RealFieldL2` depending only on `closedBall 0 R_loc` has identical
`stateMeasure.real` under `physFieldA π R₁` and `physFieldA π R₂` whenever `R_loc ≤ min R₁ R₂`. -/
theorem stateMeasure_preimage_physFieldA_eq_of_ball {R_loc R₁ R₂ : ℝ}
    (hRloc : 0 ≤ R_loc) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (h1 : R_loc ≤ R₁) (h2 : R_loc ≤ R₂)
    (ψ : FockSpace (TransversePhotonSpace 3))
    {E : Set RealFieldL2}
    (hE_meas : @MeasurableSet RealFieldL2 (borel RealFieldL2) E)
    (hE_loc : ∀ A : RealFieldL2, A ∈ E ↔ ballIndicatorL2 R_loc A ∈ E) :
    let μ := stateMeasure (reflectionConj 3) physRealBasis physRealBasis_isReal ψ
    μ.real {q | physFieldA Real.pi R₁ Real.pi_pos hR₁ q ∈ E} =
      μ.real {q | physFieldA Real.pi R₂ Real.pi_pos hR₂ q ∈ E} := by
  intro μ
  have hpre1 : {q | physFieldA Real.pi R₁ Real.pi_pos hR₁ q ∈ E} =
      (fun q => ballIndicatorL2 R_loc (physFieldA Real.pi R₁ Real.pi_pos hR₁ q)) ⁻¹' E := by
    ext q; exact hE_loc _
  have hpre2 : {q | physFieldA Real.pi R₂ Real.pi_pos hR₂ q ∈ E} =
      (fun q => ballIndicatorL2 R_loc (physFieldA Real.pi R₂ Real.pi_pos hR₂ q)) ⁻¹' E := by
    ext q; exact hE_loc _
  rw [hpre1, hpre2]
  exact measureReal_preimage_eq_of_map_eq_borel
    ((physFieldChannel Real.pi R₁ Real.pi_pos hR₁).aestronglyMeasurable_A.mono_ac
      (withDensity_absolutelyContinuous _ _))
    ((physFieldChannel Real.pi R₂ Real.pi_pos hR₂).aestronglyMeasurable_A.mono_ac
      (withDensity_absolutelyContinuous _ _))
    (ballIndicatorL2 R_loc).continuous
    (law_ballIndicatorL2_physFieldA_eq_of_radius hRloc hR₁ hR₂ h1 h2 ψ) hE_meas

private lemma coreLocatorMass_ballIndicatorL2 {s : ℝ} (P : BlockProj s)
    {τ b_θ g_s R_c M₀ r_W w R_loc : ℝ}
    (hbθ : 0 < b_θ) (hw : 0 < w)
    (hRloc1 : r_W + R_c + Real.sqrt 3 * (b_θ + s) ≤ R_loc) (A : RealFieldL2) :
    coreLocatorMass (coreWindow r_W w) (coreWeight P τ b_θ g_s R_c M₀) (ballIndicatorL2 R_loc A) =
      coreLocatorMass (coreWindow r_W w) (coreWeight P τ b_θ g_s R_c M₀) A := by
  have hloc : DependsOnBall R_loc
      (coreLocatorMass (coreWindow r_W w) (coreWeight P τ b_θ g_s R_c M₀)) := by
    intro A₁ A₂ hAB
    unfold coreLocatorMass
    refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
    dsimp only
    by_cases hY : ‖Y‖ ≤ r_W
    · congr 1
      unfold coreWeight coreBallMass
      congr 2
      refine setIntegral_congr_fun (measurableSet_ball (x := Y) (ε := R_c)) fun y hy => ?_
      have hdist : ‖y - Y‖ < R_c := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have hy_le : ‖y‖ ≤ r_W + R_c := by
        calc ‖y‖ = ‖Y + (y - Y)‖ := by abel_nf
          _ ≤ ‖Y‖ + ‖y - Y‖ := norm_add_le _ _
          _ ≤ r_W + R_c := by linarith
      unfold depInd; congr 1
      exact (dependsOnBall_mono (by linarith) (P.dependsOnBall_localFieldLevel τ hbθ.le y)) A₁ A₂ hAB
    · rw [coreWindow_eq_zero hw (not_le.1 hY).le, zero_mul, zero_mul]
  exact dependsOnBall_apply_ballIndicatorL2 hloc A

private lemma coreLocator_ballIndicatorL2 {s : ℝ} (P : BlockProj s)
    {τ b_θ g_s R_c M₀ r_W w a_c R_loc : ℝ}
    (hbθ : 0 < b_θ) (hw : 0 < w)
    (hRloc1 : r_W + R_c + Real.sqrt 3 * (b_θ + s) ≤ R_loc) (A : RealFieldL2) :
    coreLocator (coreWindow r_W w) (coreWeight P τ b_θ g_s R_c M₀) a_c (ballIndicatorL2 R_loc A) =
      coreLocator (coreWindow r_W w) (coreWeight P τ b_θ g_s R_c M₀) a_c A := by
  have hAB : ∀ᵐ x : Vec3, x ∈ Metric.closedBall (0 : Vec3) R_loc →
      ((ballIndicatorL2 R_loc A : RealFieldL2) : Vec3 → Vec3) x = (A : Vec3 → Vec3) x := by
    filter_upwards [ballIndicatorL2_coeFn_ae R_loc A] with x hx hxB
    rw [hx, Set.indicator_of_mem hxB]
  have hpt : ∀ Y : Vec3, coreWindow r_W w Y * coreWeight P τ b_θ g_s R_c M₀ Y (ballIndicatorL2 R_loc A) =
      coreWindow r_W w Y * coreWeight P τ b_θ g_s R_c M₀ Y A := fun Y => by
    by_cases hY : ‖Y‖ ≤ r_W
    · congr 1; unfold coreWeight coreBallMass; congr 2
      refine setIntegral_congr_fun (measurableSet_ball (x := Y) (ε := R_c)) fun y hy => ?_
      have hdist : ‖y - Y‖ < R_c := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have hy_le : ‖y‖ ≤ r_W + R_c := by
        calc ‖y‖ = ‖Y + (y - Y)‖ := by abel_nf
          _ ≤ ‖Y‖ + ‖y - Y‖ := norm_add_le _ _
          _ ≤ r_W + R_c := by linarith
      unfold depInd; congr 1
      exact (dependsOnBall_mono (by linarith) (P.dependsOnBall_localFieldLevel τ hbθ.le y)) _ _ hAB
    · rw [coreWindow_eq_zero hw (not_le.1 hY).le, zero_mul, zero_mul]
  have hW : coreLocatorMass (coreWindow r_W w) (coreWeight P τ b_θ g_s R_c M₀) (ballIndicatorL2 R_loc A) =
      coreLocatorMass (coreWindow r_W w) (coreWeight P τ b_θ g_s R_c M₀) A :=
    coreLocatorMass_ballIndicatorL2 P hbθ hw hRloc1 A
  unfold coreLocator; rw [hW]; simp_rw [hpt]

private lemma continuous_uncurry_left_m {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {f : α → β → γ}
    (hf : Continuous (fun p : α × β => f p.1 p.2)) (b : β) :
    Continuous (fun a => f a b) :=
  hf.comp (continuous_id.prodMk continuous_const)

private lemma continuous_uncurry_right_m {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {f : α → β → γ}
    (hf : Continuous (fun p : α × β => f p.1 p.2)) (a : α) :
    Continuous (fun b => f a b) :=
  hf.comp (continuous_const.prodMk continuous_id)

private lemma levelKappaMass_ballIndicatorL2 {s : ℝ} (P : BlockProj s)
    {τ b_θ g_s R_c M₀ r_W w a_c τ_w b g_w ρ R_loc : ℝ}
    (hτ : 0 < τ) (hbθ : 0 < b_θ) (hRc : 0 < R_c) (hw : 0 < w) (hw_lt : w < r_W) (hac : 0 < a_c)
    (hb : 0 < b) (hρ : 0 < ρ)
    (hRloc1 : r_W + R_c + Real.sqrt 3 * (b_θ + s) ≤ R_loc)
    (hRloc2 : r_W + ρ + Real.sqrt 3 * (b + s) ≤ R_loc) (A : RealFieldL2) :
    let X_c := coreLocator (coreWindow r_W w) (coreWeight P τ b_θ g_s R_c M₀) a_c
    levelKappaMass (windowProfile ρ) (depInd P τ_w b g_w) b
      (X_c (ballIndicatorL2 R_loc A)) (ballIndicatorL2 R_loc A) =
      levelKappaMass (windowProfile ρ) (depInd P τ_w b g_w) b (X_c A) A := by
  intro X_c
  have hXc_eq : X_c (ballIndicatorL2 R_loc A) = X_c A :=
    coreLocator_ballIndicatorL2 P hbθ hw hRloc1 A
  have hrW : 0 < r_W := hw.trans hw_lt
  have hφ_c : ∀ B, Continuous (fun Y => coreWeight P τ b_θ g_s R_c M₀ Y B) := fun B =>
    (phiWeight_contDiff M₀ (n := 0)).continuous.comp
      (continuous_uncurry_left_m (continuous_coreBallMass_prod P hτ hbθ g_s R_c) B)
  have hXc_bd : ‖X_c A‖ ≤ r_W :=
    norm_coreLocator_le hrW hac (coreWindow_contDiff hw hw_lt (n := 0)).continuous
      (fun Y => (coreWindow_mem_Icc r_W w Y).1) (fun Y hY => coreWindow_eq_zero hw hY.le)
      (fun Y B => (coreWeight_range P hτ hbθ hRc Y B).1) hφ_c A
  rw [hXc_eq]
  unfold levelKappaMass
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
  dsimp only
  by_cases hY : ‖Y - X_c A‖ ≤ ρ
  · congr 1
    have hY_le : ‖Y‖ ≤ r_W + ρ := by
      calc ‖Y‖ = ‖X_c A + (Y - X_c A)‖ := by abel_nf
        _ ≤ ‖X_c A‖ + ‖Y - X_c A‖ := norm_add_le _ _
        _ ≤ r_W + ρ := by linarith
    have hloc : DependsOnBall R_loc (depInd P τ_w b g_w Y) := fun A₁ A₂ hAB => by
      unfold depInd; congr 1
      exact (dependsOnBall_mono (by linarith) (P.dependsOnBall_localFieldLevel τ_w hb.le Y)) A₁ A₂ hAB
    exact dependsOnBall_apply_ballIndicatorL2 hloc A
  · rw [windowProfile_eq_zero hρ (not_le.1 hY).le, zero_mul, zero_mul]

/-- Exact radius invariance of the mass-deficit event `S_M_q` under `stateMeasure ψ`. -/
theorem stateMeasure_SM_eq_of_radius {s : ℝ} (P : BlockProj s)
    {τ b_θ g_s R_c M₀ r_W w a_c τ_w b g_w ρ W_star Mw_star R_loc R₁ R₂ : ℝ}
    (hτ : 0 < τ) (hbθ : 0 < b_θ) (hRc : 0 < R_c) (hw : 0 < w) (hw_lt : w < r_W) (hac : 0 < a_c)
    (hτw : 0 < τ_w) (hb : 0 < b) (hρ : 0 < ρ)
    (hRloc : 0 ≤ R_loc)
    (hRloc1 : r_W + R_c + Real.sqrt 3 * (b_θ + s) ≤ R_loc)
    (hRloc2 : r_W + ρ + Real.sqrt 3 * (b + s) ≤ R_loc)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (h1 : R_loc ≤ R₁) (h2 : R_loc ≤ R₂)
    (hXc_cont : Continuous (coreLocator (coreWindow r_W w) (coreWeight P τ b_θ g_s R_c M₀) a_c))
    (ψ : FockSpace (TransversePhotonSpace 3)) :
    let μ := stateMeasure (reflectionConj 3) physRealBasis physRealBasis_isReal ψ
    let χ_W := coreWindow r_W w
    let φM := coreWeight P τ b_θ g_s R_c M₀
    let X_c := coreLocator χ_W φM a_c
    μ.real {q | coreLocatorMass χ_W φM (physFieldA Real.pi R₁ Real.pi_pos hR₁ q) < 2 * W_star ∨
      levelKappaMass (windowProfile ρ) (depInd P τ_w b g_w) b
        (X_c (physFieldA Real.pi R₁ Real.pi_pos hR₁ q))
        (physFieldA Real.pi R₁ Real.pi_pos hR₁ q) < 2 * Mw_star} =
    μ.real {q | coreLocatorMass χ_W φM (physFieldA Real.pi R₂ Real.pi_pos hR₂ q) < 2 * W_star ∨
      levelKappaMass (windowProfile ρ) (depInd P τ_w b g_w) b
        (X_c (physFieldA Real.pi R₂ Real.pi_pos hR₂ q))
        (physFieldA Real.pi R₂ Real.pi_pos hR₂ q) < 2 * Mw_star} := by
  intro μ χ_W φM X_c
  let E : Set RealFieldL2 := {A | coreLocatorMass χ_W φM A < 2 * W_star ∨
    levelKappaMass (windowProfile ρ) (depInd P τ_w b g_w) b (X_c A) A < 2 * Mw_star}
  have hE_open : IsOpen E :=
    (isOpen_lt (continuous_concrete_coreLocatorMass P hτ hbθ hRc hw hw_lt) continuous_const).union
      (isOpen_lt (continuous_concrete_levelKappaMass P hτw hb hρ hXc_cont) continuous_const)
  have hEq := stateMeasure_preimage_physFieldA_eq_of_ball hRloc hR₁ hR₂ h1 h2 ψ
    (isOpen_measurableSet_borel hE_open) (fun A => by
      simp only [E, Set.mem_ofPred_eq]
      rw [coreLocatorMass_ballIndicatorL2 P hbθ hw hRloc1 A,
        levelKappaMass_ballIndicatorL2 P hτ hbθ hRc hw hw_lt hac hb hρ hRloc1 hRloc2 A])
  exact hEq

/-- Exact radius invariance of the core window-edge event `ℬ_θ_q` under `stateMeasure ψ`. -/
theorem stateMeasure_Btheta_eq_of_radius {s : ℝ} (P : BlockProj s)
    {τ b_θ g_s r_near r_W R_c R_loc R₁ R₂ : ℝ}
    (hτ : 0 < τ) (hbθ : 0 < b_θ)
    (hRloc : 0 ≤ R_loc) (hRloc1 : r_W + R_c + Real.sqrt 3 * (b_θ + s) ≤ R_loc)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (h1 : R_loc ≤ R₁) (h2 : R_loc ≤ R₂)
    (ψ : FockSpace (TransversePhotonSpace 3)) :
    let μ := stateMeasure (reflectionConj 3) physRealBasis physRealBasis_isReal ψ
    μ.real {q | ∃ y : Vec3, r_near ≤ ‖y‖ ∧ ‖y‖ ≤ r_W + R_c ∧
      P.localFieldLevel τ b_θ y (physFieldA Real.pi R₁ Real.pi_pos hR₁ q) ≤ g_s} =
    μ.real {q | ∃ y : Vec3, r_near ≤ ‖y‖ ∧ ‖y‖ ≤ r_W + R_c ∧
      P.localFieldLevel τ b_θ y (physFieldA Real.pi R₂ Real.pi_pos hR₂ q) ≤ g_s} := by
  intro μ
  let E : Set RealFieldL2 := {A | ∃ y : Vec3, r_near ≤ ‖y‖ ∧ ‖y‖ ≤ r_W + R_c ∧
    P.localFieldLevel τ b_θ y A ≤ g_s}
  have hE_closed : IsClosed E := isClosed_Btheta P hτ hbθ
  have hEq := stateMeasure_preimage_physFieldA_eq_of_ball hRloc hR₁ hR₂ h1 h2 ψ
    (isClosed_measurableSet_borel hE_closed) (fun A => by
      simp only [E, Set.mem_ofPred_eq]
      refine exists_congr fun y => and_congr_right fun _ => and_congr_right fun hy => ?_
      have hloc : DependsOnBall R_loc (P.localFieldLevel τ b_θ y) :=
        dependsOnBall_mono (by linarith) (P.dependsOnBall_localFieldLevel τ hbθ.le y)
      rw [dependsOnBall_apply_ballIndicatorL2 hloc A])
  exact hEq

/-- Exact radius invariance of the shell event `Γ'_ρ_q` under `stateMeasure ψ`. -/
theorem stateMeasure_shellEvent_eq_of_radius {s : ℝ} (P : BlockProj s)
    {τ b_θ g_s R_c M₀ r_W w a_c τ_w b g_w ρ R_loc R₁ R₂ : ℝ}
    (hτ : 0 < τ) (hbθ : 0 < b_θ) (hRc : 0 < R_c) (hw : 0 < w) (hw_lt : w < r_W) (hac : 0 < a_c)
    (hτw : 0 < τ_w) (hb : 0 < b)
    (hRloc : 0 ≤ R_loc)
    (hRloc1 : r_W + R_c + Real.sqrt 3 * (b_θ + s) ≤ R_loc)
    (hRloc2 : r_W + ρ + Real.sqrt 3 * (b + s) ≤ R_loc)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (h1 : R_loc ≤ R₁) (h2 : R_loc ≤ R₂)
    (hXc_cont : Continuous (coreLocator (coreWindow r_W w) (coreWeight P τ b_θ g_s R_c M₀) a_c))
    (ψ : FockSpace (TransversePhotonSpace 3)) :
    let μ := stateMeasure (reflectionConj 3) physRealBasis physRealBasis_isReal ψ
    let X_c := coreLocator (coreWindow r_W w) (coreWeight P τ b_θ g_s R_c M₀) a_c
    μ.real {q | ∃ Y : Vec3, ρ / 2 ≤ ‖Y - X_c (physFieldA Real.pi R₁ Real.pi_pos hR₁ q)‖ ∧
      ‖Y - X_c (physFieldA Real.pi R₁ Real.pi_pos hR₁ q)‖ ≤ ρ ∧
      P.localFieldLevel τ_w b Y (physFieldA Real.pi R₁ Real.pi_pos hR₁ q) < g_w} =
    μ.real {q | ∃ Y : Vec3, ρ / 2 ≤ ‖Y - X_c (physFieldA Real.pi R₂ Real.pi_pos hR₂ q)‖ ∧
      ‖Y - X_c (physFieldA Real.pi R₂ Real.pi_pos hR₂ q)‖ ≤ ρ ∧
      P.localFieldLevel τ_w b Y (physFieldA Real.pi R₂ Real.pi_pos hR₂ q) < g_w} := by
  intro μ X_c
  let E : Set RealFieldL2 := {A | ∃ Y : Vec3, ρ / 2 ≤ ‖Y - X_c A‖ ∧ ‖Y - X_c A‖ ≤ ρ ∧
    P.localFieldLevel τ_w b Y A < g_w}
  have hE_open : IsOpen E := isOpen_shellEvent P hτw hb hXc_cont
  have hrW : 0 < r_W := hw.trans hw_lt
  have hφ_c : ∀ B, Continuous (fun Y => coreWeight P τ b_θ g_s R_c M₀ Y B) := fun B =>
    (phiWeight_contDiff M₀ (n := 0)).continuous.comp
      (continuous_uncurry_left_m (continuous_coreBallMass_prod P hτ hbθ g_s R_c) B)
  have hEq := stateMeasure_preimage_physFieldA_eq_of_ball hRloc hR₁ hR₂ h1 h2 ψ
    (isOpen_measurableSet_borel hE_open) (fun A => by
      simp only [E, Set.mem_ofPred_eq]
      have hXc_eq : X_c (ballIndicatorL2 R_loc A) = X_c A :=
        coreLocator_ballIndicatorL2 P hbθ hw hRloc1 A
      have hXc_bd : ‖X_c A‖ ≤ r_W :=
        norm_coreLocator_le hrW hac (coreWindow_contDiff hw hw_lt (n := 0)).continuous
          (fun Y => (coreWindow_mem_Icc r_W w Y).1) (fun Y hY => coreWindow_eq_zero hw hY.le)
          (fun Y B => (coreWeight_range P hτ hbθ hRc Y B).1) hφ_c A
      rw [hXc_eq]
      refine exists_congr fun Y => and_congr_right fun _ => and_congr_right fun hY => ?_
      have hY_le : ‖Y‖ ≤ r_W + ρ := by
        calc ‖Y‖ = ‖X_c A + (Y - X_c A)‖ := by abel_nf
          _ ≤ ‖X_c A‖ + ‖Y - X_c A‖ := norm_add_le _ _
          _ ≤ r_W + ρ := by linarith
      have hloc : DependsOnBall R_loc (P.localFieldLevel τ_w b Y) :=
        dependsOnBall_mono (by linarith) (P.dependsOnBall_localFieldLevel τ_w hb.le Y)
      rw [dependsOnBall_apply_ballIndicatorL2 hloc A])
  exact hEq

end PhysFieldARadiusInvariance

/-! ### 2. Concrete Paper II Design `(D')` + `(D1)–(D5)` and Mass-Event Scaling Bounds -/

section ConcretePaperIIDesign

/-- Sobolev constant `S_3 := (gnsConst 3)⁻² > 0` matching `Foundations.Analysis.setIntegral_norm_sq_le_H1_volume`. -/
def designS3 : ℝ := ((gnsConst 3) ^ 2)⁻¹

lemma designS3_pos : 0 < designS3 := by
  unfold designS3; have := gnsConst_pos 3; positivity

/-- Mean-field bubble-radius ratio `κ_* := (6 / π)^{2/7} > 0` (`R_* = κ_* ℓ`). -/
def designKappaStar : ℝ := (6 / Real.pi) ^ ((2 : ℝ) / 7)

lemma designKappaStar_pos : 0 < designKappaStar :=
  Real.rpow_pos_of_pos (div_pos (by norm_num) Real.pi_pos) _

/-- Exact scaling identity `c * F1 / (κ_* ℓ)² = c_F * ā * ℓ⁵` for `c = kinCoeff lam`, `ℓ = locLen α lam`. -/
lemma design_F_en_eq_c_F1_div_Rstar_sq {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    kinCoeff lam * F1 / (designKappaStar * locLen α lam) ^ 2 =
      c_F * aBar α * locLen α lam ^ (5 : ℝ) := by
  set ℓ := locLen α lam
  have hℓ0 : 0 < ℓ := locLen_pos hα hlam
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc_eq : kinCoeff lam = aBar α * ℓ ^ (7 : ℝ) := (aBar_mul_locLen_pow_seven hα hlam).symm
  have hks_sq : designKappaStar ^ 2 = (6 / Real.pi) ^ ((4 : ℝ) / 7) := by
    unfold designKappaStar
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hpi6 : ((6 / Real.pi) ^ ((4 : ℝ) / 7))⁻¹ = (Real.pi / 6) ^ ((4 : ℝ) / 7) := by
    rw [← Real.inv_rpow (by positivity), inv_div]
  have hℓpow : ℓ ^ (7 : ℝ) / ℓ ^ (2 : ℕ) = ℓ ^ (5 : ℝ) := by
    rw [← Real.rpow_natCast ℓ 2, ← Real.rpow_sub hℓ0]; norm_num
  rw [hc_eq, mul_pow, hks_sq]
  unfold c_F
  calc aBar α * ℓ ^ (7 : ℝ) * F1 / ((6 / Real.pi) ^ ((4 : ℝ) / 7) * ℓ ^ 2)
      = ((6 / Real.pi) ^ ((4 : ℝ) / 7))⁻¹ * F1 * aBar α * (ℓ ^ (7 : ℝ) / ℓ ^ 2) := by ring
    _ = (Real.pi / 6) ^ ((4 : ℝ) / 7) * F1 * aBar α * ℓ ^ (5 : ℝ) := by rw [hpi6, hℓpow]

/-- Exact identification `(kinCoeff lam / (√(4 π α))²)^(1/7) = locLen α lam`. -/
lemma paperI_ell_eq_locLen {α lam : ℝ} (hα : 0 < α) :
    (kinCoeff lam / (Real.sqrt (4 * Real.pi * α)) ^ 2) ^ ((1 : ℝ) / 7) = locLen α lam := by
  have hsq : (Real.sqrt (4 * Real.pi * α)) ^ 2 = aBar α := by
    unfold aBar; exact Real.sq_sqrt (by positivity)
  rw [hsq]
  unfold kinCoeff locLen
  rw [div_div]

/-- Explicit lower bound on `C_g` guaranteeing Paper II condition `(L0)` (`ā F[1] < 1/3`). -/
def designCgLower (α : ℝ) : ℝ :=
  (16 / 9 : ℝ) * (6 * designKappaStar ^ ((3 : ℝ) / 2) * Real.pi * F1 / aBar α) + 1

lemma designCgLower_pos {α : ℝ} (hα : 0 < α) : 0 < designCgLower α := by
  have := aBar_pos hα; have := F1_pos; have := designKappaStar_pos; have := Real.pi_pos
  unfold designCgLower; positivity

/-- Upper bound `σ'_s_bar(α, C_g)` on the rescaled density threshold `σ'_s` (units of `R_*⁻³`). -/
def designSigmaPrimeBar (α C_g : ℝ) : ℝ :=
  designKappaStar ^ 3 * Real.pi ^ 2 / (2 * (aBar α) ^ 2 * ((9 / 16 : ℝ) * C_g) ^ 2)

lemma designSigmaPrimeBar_pos {α C_g : ℝ} (hα : 0 < α) (hCg : 0 < C_g) :
    0 < designSigmaPrimeBar α C_g := by
  have := aBar_pos hα; have := designKappaStar_pos; have := Real.pi_pos
  unfold designSigmaPrimeBar; positivity

/-- Verification of Paper II condition `(L0)`: whenever `C_g ≥ designCgLower α`,
`2 * √(2 * designSigmaPrimeBar α C_g) * F1 < 1 / 3`. -/
theorem design_L0_holds {α C_g : ℝ} (hα : 0 < α) (hCg : designCgLower α ≤ C_g) :
    2 * Real.sqrt (2 * designSigmaPrimeBar α C_g) * F1 < 1 / 3 := by
  have haBar : 0 < aBar α := aBar_pos hα
  have hF1 : 0 < F1 := F1_pos
  have hks : 0 < designKappaStar := designKappaStar_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  have hCg0 : 0 < C_g := lt_of_lt_of_le (designCgLower_pos hα) hCg
  have hC_gt : (16 / 9 : ℝ) * (6 * designKappaStar ^ ((3 : ℝ) / 2) * Real.pi * F1 / aBar α) < C_g := by
    unfold designCgLower at hCg; linarith
  have h916 : 6 * designKappaStar ^ ((3 : ℝ) / 2) * Real.pi * F1 / aBar α < (9 / 16 : ℝ) * C_g := by
    linarith
  have hsq_lt : (6 * designKappaStar ^ ((3 : ℝ) / 2) * Real.pi * F1 / aBar α) ^ 2 <
      ((9 / 16 : ℝ) * C_g) ^ 2 :=
    pow_lt_pow_left₀ h916 (by positivity) two_ne_zero
  have hks3 : (designKappaStar ^ ((3 : ℝ) / 2)) ^ 2 = designKappaStar ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hks.le, ← Real.rpow_natCast]
    norm_num
  have hnum_eq : (6 * designKappaStar ^ ((3 : ℝ) / 2) * Real.pi * F1 / aBar α) ^ 2 =
      36 * designKappaStar ^ 3 * Real.pi ^ 2 * F1 ^ 2 / (aBar α) ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, mul_pow, hks3]; ring
  rw [hnum_eq] at hsq_lt
  have hσ_lt : designSigmaPrimeBar α C_g < 1 / (72 * F1 ^ 2) := by
    unfold designSigmaPrimeBar
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_lt_mul_of_pos_right hsq_lt (by positivity : 0 < 2 * (aBar α) ^ 2)
    have hlhs : 36 * designKappaStar ^ 3 * Real.pi ^ 2 * F1 ^ 2 / (aBar α) ^ 2 *
        (2 * (aBar α) ^ 2) = designKappaStar ^ 3 * Real.pi ^ 2 * (72 * F1 ^ 2) := by
      field_simp [haBar.ne']; ring
    linarith
  have h8 : 8 * designSigmaPrimeBar α C_g * F1 ^ 2 < 1 / 9 := by
    have hm := mul_lt_mul_of_pos_right hσ_lt (by positivity : 0 < 8 * F1 ^ 2)
    have hr : 1 / (72 * F1 ^ 2) * (8 * F1 ^ 2) = 1 / 9 := by field_simp [hF1.ne']; ring
    linarith
  have hsq_lhs : (2 * Real.sqrt (2 * designSigmaPrimeBar α C_g) * F1) ^ 2 =
      8 * designSigmaPrimeBar α C_g * F1 ^ 2 := by
    have hσ_nn : 0 ≤ 2 * designSigmaPrimeBar α C_g :=
      mul_nonneg zero_le_two (designSigmaPrimeBar_pos hα hCg0).le
    calc (2 * Real.sqrt (2 * designSigmaPrimeBar α C_g) * F1) ^ 2
        = 4 * (Real.sqrt (2 * designSigmaPrimeBar α C_g)) ^ 2 * F1 ^ 2 := by ring
      _ = 4 * (2 * designSigmaPrimeBar α C_g) * F1 ^ 2 := by rw [Real.sq_sqrt hσ_nn]
      _ = 8 * designSigmaPrimeBar α C_g * F1 ^ 2 := by ring
  have hlt_sq : (2 * Real.sqrt (2 * designSigmaPrimeBar α C_g) * F1) ^ 2 < (1 / 3 : ℝ) ^ 2 := by
    rw [hsq_lhs]; norm_num; exact h8
  nlinarith [Real.sqrt_nonneg (2 * designSigmaPrimeBar α C_g)]

/-- Complete non-circular concrete Part II design bundle (`sec8_constructive.tex` Design `(D')` +
`sec4_estimators.tex` `(D1)–(D5)`) at fixed `α > 0`, `κ ∈ (0, 1)`, saturation ratio `ρ_* ≥ 8`,
window log-coefficient `K_win ≥ 1`, shell log-coefficient `K_shell ≥ 1`, and threshold `C_g_min > 0`. -/
structure ConcreteDesign (α κ : ℝ) where
  ρ_star : ℝ
  K_win : ℝ
  K_shell : ℝ
  C_g : ℝ
  hρs : 8 ≤ ρ_star
  hKwin : 1 ≤ K_win
  hKshell : 1 ≤ K_shell
  hCg_ge : designCgLower α ≤ C_g
  L_aux : ℝ
  hL_aux_pos : 0 < L_aux
  V_flat : ℝ
  Vw_flat : ℝ
  hVf_pos : 0 < V_flat
  hVwf_pos : 0 < Vw_flat
  t_star : ℝ
  ht_pos : 0 < t_star
  ht_le : t_star ≤ 1 / 4
  δ_sr : ℝ
  hδsr_pos : 0 < δ_sr
  hdesign_pert : ∀ sr rw_ : ℝ, 0 ≤ sr → sr ≤ δ_sr → 0 ≤ rw_ → rw_ ≤ δ_sr →
    let s1 := 2 * designSigmaPrimeBar α C_g
    let a_bar := 2 * Real.sqrt s1
    let C_a := 64 * c_F * aBar α * ((8 / 3 : ℝ) * C_g) /
      ((Real.pi / 6) ^ 2 * designKappaStar ^ 3)
    let C_b := 16 * c_F * aBar α * ((8 / 3 : ℝ) * C_g) /
      ((Real.pi / 6) ^ 2 * (Real.sqrt 2 - 1) ^ 2 * designKappaStar ^ 3)
    let rb := (1 / 5 : ℝ) * L_aux / 2 + Real.sqrt 3 * sr
    0 < designMuHi F1 a_bar L_aux t_star ∧
    V_flat ≤ designVd F1 designS3 s1 a_bar C_b ((3 / 16 : ℝ) / ρ_star) L_aux t_star rb ∧
    Vw_flat ≤ designVdw F1 designS3 s1 a_bar C_b (3 / 16 : ℝ) L_aux t_star rw_ ∧
    designVfar C_a (1 / 4 : ℝ) t_star ≤ V_flat / 8 ∧
    rb ≤ (1 / 5 : ℝ) * L_aux

/-- Construct a concrete `ConcreteDesign α κ` for any `α > 0`, `κ ∈ (0, 1)`, `ρ_* ≥ 8`,
`K_win ≥ 1`, `K_shell ≥ 1`, `C_g_min > 0` via `BlockDeficit.lem_design_L0` and `lem_design_perturb`. -/
def mkConcreteDesign {α κ : ℝ} (hα : 0 < α) (ρ_star K_win K_shell C_g_min : ℝ)
    (hρs : 8 ≤ ρ_star) (hKwin : 1 ≤ K_win) (hKshell : 1 ≤ K_shell) : ConcreteDesign α κ := by
  let C_g : ℝ := max C_g_min (designCgLower α)
  have hCg_ge : designCgLower α ≤ C_g := le_max_right _ _
  have hCg_pos : 0 < C_g := lt_of_lt_of_le (designCgLower_pos hα) hCg_ge
  let s1 : ℝ := 2 * designSigmaPrimeBar α C_g
  let a_bar : ℝ := 2 * Real.sqrt s1
  have hs1_pos : 0 < s1 := mul_pos two_pos (designSigmaPrimeBar_pos hα hCg_pos)
  have hcb_ge : (1 / 2 : ℝ) ≤ (1 - (1 / 5 : ℝ)) ^ 3 := by norm_num
  have hρs_pos : 0 < ρ_star := by linarith
  have hpd_pos : 0 < (3 / 16 : ℝ) / ρ_star := by positivity
  have hfw_pos : 0 < (3 / 16 : ℝ) := by norm_num
  have hL0 : a_bar * F1 < 1 / 3 := design_L0_holds hα hCg_ge
  have hexL := lem_design_L0 F1_pos designS3_pos hs1_pos hcb_ge hpd_pos hfw_pos hL0
  let L_aux : ℝ := Classical.choose hexL
  have hL_spec := Classical.choose_spec hexL
  have hL_pos : 0 < L_aux := hL_spec.1
  have hL_vals := hL_spec.2 L_aux hL_pos le_rfl
  let C_a : ℝ := 64 * c_F * aBar α * ((8 / 3 : ℝ) * C_g) /
    ((Real.pi / 6) ^ 2 * designKappaStar ^ 3)
  let C_b : ℝ := 16 * c_F * aBar α * ((8 / 3 : ℝ) * C_g) /
    ((Real.pi / 6) ^ 2 * (Real.sqrt 2 - 1) ^ 2 * designKappaStar ^ 3)
  have hCa_nn : 0 ≤ C_a := by
    have : 0 < c_F := by unfold c_F; have := F1_pos; have := Real.pi_pos; positivity
    have := aBar_pos hα; have := designKappaStar_pos; have := Real.pi_pos
    dsimp only [C_a]; positivity
  have hexP := lem_design_perturb F1_pos designS3_pos hs1_pos (by norm_num : (0 : ℝ) < 1 / 5)
    hpd_pos hfw_pos (by norm_num : (0 : ℝ) < 1 / 4) hCa_nn hL_pos
    hL_vals.1 hL_vals.2.1 hL_vals.2.2 (C_b := C_b)
  let t_bar : ℝ := Classical.choose hexP
  have htbar_spec := Classical.choose_spec hexP
  let δ_sr : ℝ := Classical.choose htbar_spec.2
  have hδ_spec := Classical.choose_spec htbar_spec.2
  let t_star : ℝ := min t_bar (1 / 4)
  exact
    { ρ_star := ρ_star
      K_win := K_win
      K_shell := K_shell
      C_g := C_g
      hρs := hρs
      hKwin := hKwin
      hKshell := hKshell
      hCg_ge := hCg_ge
      L_aux := L_aux
      hL_aux_pos := hL_pos
      V_flat := designVd0 F1 designS3 s1 a_bar (1 / 5) ((3 / 16 : ℝ) / ρ_star) L_aux / 2
      Vw_flat := designVdw0 F1 designS3 s1 a_bar (3 / 16) L_aux / 2
      hVf_pos := hL_vals.1
      hVwf_pos := hL_vals.2.1
      t_star := t_star
      ht_pos := lt_min htbar_spec.1 (by norm_num)
      ht_le := min_le_right _ _
      δ_sr := δ_sr
      hδsr_pos := hδ_spec.1
      hdesign_pert := fun sr rw_ hsr0 hsr1 hrw0 hrw1 =>
        hδ_spec.2 t_star sr rw_ (lt_min htbar_spec.1 (by norm_num)) (min_le_left _ _)
          hsr0 hsr1 hrw0 hrw1 }

namespace ConcreteDesign

variable {α κ : ℝ} (D : ConcreteDesign α κ)

/-- Electron-box side multiplier `K_e` giving `3 π² c / n_e² ≤ (t_* / 16) F_en`. -/
def K_e : ℝ := max 1 (4 * designKappaStar * Real.sqrt (3 * Real.pi ^ 2 / (D.t_star * F1)) + 1)

lemma K_e_pos : 0 < D.K_e := lt_of_lt_of_le zero_lt_one (le_max_left _ _)

/-- Rescaled electron-box half-side upper bound `K̄_e = 2 K_e / κ_*`. -/
def K_e_bar : ℝ := 2 * D.K_e / designKappaStar

lemma K_e_bar_pos : 0 < D.K_e_bar := div_pos (mul_pos two_pos D.K_e_pos) designKappaStar_pos

/-- Dimensionless concentration-cube diameter `D_C = √3 (2 K̄_e + 2 (1 + 1/5) L_aux)`. -/
def D_C_unit : ℝ := Real.sqrt 3 * (2 * D.K_e_bar + 2 * (1 + (1 / 5 : ℝ)) * D.L_aux)

lemma D_C_unit_pos : 0 < D.D_C_unit := by
  have := D.K_e_bar_pos; have := D.hL_aux_pos; unfold D_C_unit; positivity

/-- Dimensionless core-weight transition scale `M₀ = V_♭ / (4 |B_{D_C}|)` (independent of `λ`). -/
def M₀ : ℝ := D.V_flat / (4 * volume.real (Metric.ball (0 : Vec3) D.D_C_unit))

lemma M₀_pos : 0 < D.M₀ := by
  have hvol : 0 < volume.real (Metric.ball (0 : Vec3) D.D_C_unit) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Vec3) D.D_C_unit_pos).ne'
      (measure_ball_lt_top (x := (0 : Vec3)) (r := D.D_C_unit)).ne
  have := D.hVf_pos; unfold M₀; positivity

/-- Bubble scale `R_*(λ) = κ_* ℓ(λ)`. -/
def R_star (_D : ConcreteDesign α κ) (lam : ℝ) : ℝ := designKappaStar * locLen α lam

/-- Mean-field energy scale `F_en(λ) = c_F ā ℓ(λ)⁵`. -/
def F_en (_D : ConcreteDesign α κ) (lam : ℝ) : ℝ := c_F * aBar α * locLen α lam ^ (5 : ℝ)

/-- Integer block side `s_nat(λ) = max 2 ⌊log ℓ(λ)⌋₊`. -/
def s_nat (_D : ConcreteDesign α κ) (lam : ℝ) : ℕ := max 2 ⌊Real.log (locLen α lam)⌋₊

/-- Real block side `s(λ) = (s_nat(λ) : ℝ) ≥ 2`. -/
def s (D : ConcreteDesign α κ) (lam : ℝ) : ℝ := (D.s_nat lam : ℝ)

/-- Level-`κ` cube side `b(λ) = s(λ)`. -/
def b (D : ConcreteDesign α κ) (lam : ℝ) : ℝ := D.s lam

/-- Core kernel cube side `b_θ(λ) = (1/5) L_aux R_*(λ) / (2 √3)`. -/
def b_θ (lam : ℝ) : ℝ := ((1 / 5 : ℝ) * D.L_aux / (2 * Real.sqrt 3)) * D.R_star lam

/-- Core ball radius `R_c(λ) = D_C · R_*(λ)`. -/
def R_c (lam : ℝ) : ℝ := D.D_C_unit * D.R_star lam

/-- Core window edge width `w(λ) = R_c(λ)`. -/
def w (lam : ℝ) : ℝ := D.R_c lam

/-- Core threshold `g_s(λ) = C_g ℓ(λ)⁻²`. -/
def g_s (lam : ℝ) : ℝ := D.C_g * locLen α lam ^ (-2 : ℝ)

/-- Core saturation level `τ(λ) = ρ_* g_s(λ)`. -/
def τ (lam : ℝ) : ℝ := D.ρ_star * D.g_s lam

/-- Level-`κ` threshold `g_w(λ) = C_g ℓ(λ)^{-κ}`. -/
def g_w (lam : ℝ) : ℝ := D.C_g * locLen α lam ^ (-κ)

/-- Level-`κ` saturation level `τ_w(λ) = 2 g_w(λ)` (`c_τ = 2`). -/
def τ_w (lam : ℝ) : ℝ := 2 * D.g_w lam

/-- Core mass threshold `W_*(λ) = (1/8) exp(4 M₀) |B_{R_c(λ)/2}|`. -/
def W_star (lam : ℝ) : ℝ :=
  (1 / 8 : ℝ) * Real.exp (4 * D.M₀) * volume.real (Metric.ball (0 : Vec3) (D.R_c lam / 2))

/-- Level-`κ` mass threshold `M^w_*(λ) = (1 / b(λ))³ · (R_*(λ)³ V^w_♭) / 8`. -/
def Mw_star (lam : ℝ) : ℝ :=
  (1 / D.b lam) ^ 3 * (D.R_star lam ^ 3 * D.Vw_flat) / 8

/-- Near-shell inner radius `r_near(λ) = K_win ℓ(λ) log λ`. -/
def r_near (lam : ℝ) : ℝ := D.K_win * locLen α lam * Real.log lam

/-- Core window outer radius `r_W(λ) = (K_win + 2) ℓ(λ) log λ`. -/
def r_W (lam : ℝ) : ℝ := (D.K_win + 2) * locLen α lam * Real.log lam

/-- Level-`κ` window radius `ρ(λ) = K_shell ℓ(λ) log λ`. -/
def ρ (lam : ℝ) : ℝ := D.K_shell * locLen α lam * Real.log lam

/-- Half-box block count `k_e(λ) = max 1 ⌈K_e ℓ(λ) / (2 s(λ))⌉₊`. -/
def k_e (lam : ℝ) : ℕ := max 1 ⌈D.K_e * locLen α lam / (2 * D.s lam)⌉₊

/-- Electron box side `n_e(λ) = 2 k_e(λ) s(λ) ∈ 2 s ℕ`. -/
def n_e (lam : ℝ) : ℝ := ((2 * D.k_e lam * D.s_nat lam : ℕ) : ℝ)

/-- Locality radius `R_loc(λ)` matching `ConcreteBoostEst` and `PhysicalMFBridge`. -/
def R_loc (lam : ℝ) : ℝ :=
  max (D.r_W lam + D.R_c lam + Real.sqrt 3 * (D.b_θ lam + D.s lam))
    (D.r_W lam + D.ρ lam + Real.sqrt 3 * (D.b lam + D.s lam))

/-- Enlarged field-coupling cube side `n'_e(λ) = n_e(λ) + 2 R_loc(λ)`. -/
def n'_e (lam : ℝ) : ℝ := D.n_e lam + 2 * D.R_loc lam

/-- Large ball-cutoff radius `R_field(λ) = max (R_loc + 2) (√3 (n_e / 2) + R_loc + 2)`. -/
def R_field (lam : ℝ) : ℝ :=
  max (D.R_loc lam + 2) (Real.sqrt 3 * (D.n_e lam / 2) + D.R_loc lam + 2)

lemma W_star_eq_const_mul_pow_three {lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    D.W_star lam =
      ((1 / 8 : ℝ) * Real.exp (4 * D.M₀) *
        ((4 * Real.pi / 3) * (D.D_C_unit * designKappaStar / 2) ^ 3)) *
        locLen α lam ^ (3 : ℝ) := by
  have hℓ0 : 0 < locLen α lam := locLen_pos hα hlam
  have hR_pos : 0 < D.R_c lam / 2 := by
    unfold R_c R_star; have := D.D_C_unit_pos; have := designKappaStar_pos; positivity
  unfold W_star
  rw [Measure.real, volume_ball_vec3 hR_pos.le, ENNReal.toReal_ofReal (by positivity)]
  unfold R_c R_star
  have h3 : locLen α lam ^ (3 : ℕ) = locLen α lam ^ (3 : ℝ) := (Real.rpow_natCast _ 3).symm
  rw [← h3]
  ring

lemma Mw_star_mul_b_pow_three {lam : ℝ} :
    D.Mw_star lam * (D.b lam) ^ 3 =
      (designKappaStar ^ 3 * D.Vw_flat / 8) * locLen α lam ^ (3 : ℝ) := by
  have hs2 : (2 : ℝ) ≤ D.s lam := by
    unfold s s_nat; exact_mod_cast le_max_left 2 _
  have hb0 : 0 < D.b lam := by unfold b; linarith
  have h3 : locLen α lam ^ (3 : ℕ) = locLen α lam ^ (3 : ℝ) := (Real.rpow_natCast _ 3).symm
  unfold Mw_star R_star
  rw [one_div, inv_pow, ← h3]
  field_simp [hb0.ne']

lemma s_le_log_add_two {lam : ℝ} (hℓ1 : 1 ≤ locLen α lam) :
    D.s lam ≤ Real.log (locLen α lam) + 2 := by
  unfold s s_nat
  have hlog_nn : 0 ≤ Real.log (locLen α lam) := Real.log_nonneg hℓ1
  by_cases h : 2 ≤ ⌊Real.log (locLen α lam)⌋₊
  · rw [max_eq_right h]
    linarith [Nat.floor_le hlog_nn]
  · rw [max_eq_left (le_of_not_ge h)]
    push_cast; linarith

/-- Explicit `ConcreteBoostEst.AsymptoticDesignFamily α κ` induced by `D` using `blockDivFreeProj`. -/
def toAsymptoticDesignFamily (hα : 0 < α) : AsymptoticDesignFamily α κ where
  s := D.s
  P := fun lam hs => blockDivFreeProj (D.s lam) hs
  τ := D.τ
  b_θ := D.b_θ
  g_s := D.g_s
  R_c := D.R_c
  M₀ := D.M₀
  r_W := D.r_W
  w := D.w
  a_c := D.W_star
  r_near := D.r_near
  τ_w := D.τ_w
  b := D.b
  g_w := D.g_w
  c_τ := 2
  ρ := D.ρ
  a_w := D.Mw_star
  hM₀_pos := D.M₀_pos
  hcτ_pos := two_pos
  C_sb := 1
  C_bθ_lo := (1 / 5 : ℝ) * D.L_aux / (2 * Real.sqrt 3) * designKappaStar
  C_w_lo := D.D_C_unit * designKappaStar
  C_rW := D.K_win + 2
  C_ρ := D.K_shell
  C_gs_lo := D.C_g
  C_τ := D.ρ_star
  C_gw_lo := D.C_g
  C_ac_lo := (1 / 8 : ℝ) * Real.exp (4 * D.M₀) *
    ((4 * Real.pi / 3) * (D.D_C_unit * designKappaStar / 2) ^ 3)
  C_aw_lo := designKappaStar ^ 3 * D.Vw_flat / 8
  hCsb_pos := one_pos
  hCbθ_pos := by have := D.hL_aux_pos; have := designKappaStar_pos; positivity
  hCw_pos := mul_pos D.D_C_unit_pos designKappaStar_pos
  hCrW_pos := by linarith [D.hKwin]
  hCρ_pos := by linarith [D.hKshell]
  hCgs_pos := lt_of_lt_of_le (designCgLower_pos hα) D.hCg_ge
  hCτ_pos := by linarith [D.hρs]
  hCgw_pos := lt_of_lt_of_le (designCgLower_pos hα) D.hCg_ge
  hCac_pos := by
    have := D.D_C_unit_pos; have := designKappaStar_pos; have := Real.pi_pos; positivity
  hCaw_pos := by have := designKappaStar_pos; have := D.hVwf_pos; positivity
  ev_params := by
    have hlog_ev : ∀ᶠ lam : ℝ in atTop,
        max (D.D_C_unit * designKappaStar + 1) 1 ≤ Real.log lam :=
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
    filter_upwards [eventually_gt_atTop (1 : ℝ), hlog_ev] with lam hlam1 hlog
    have hlam0 : 0 < lam := zero_lt_one.trans hlam1
    set ℓ := locLen α lam
    have hℓ0 : 0 < ℓ := locLen_pos hα hlam0
    have hlog1 : 1 ≤ Real.log lam := (le_max_right _ _).trans hlog
    have hlogD : D.D_C_unit * designKappaStar + 1 ≤ Real.log lam := (le_max_left _ _).trans hlog
    have hs2 : (2 : ℝ) ≤ D.s lam := by
      unfold s s_nat; exact_mod_cast le_max_left 2 _
    have hCg0 : 0 < D.C_g := lt_of_lt_of_le (designCgLower_pos hα) D.hCg_ge
    have hρs0 : 0 < D.ρ_star := by linarith [D.hρs]
    have hKwin0 : 0 < D.K_win := by linarith [D.hKwin]
    have hKsh0 : 0 < D.K_shell := by linarith [D.hKshell]
    refine ⟨by linarith, by unfold b; linarith, by unfold b; linarith, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold b_θ R_star; exact le_of_eq (by ring)
    · unfold R_c R_star; exact mul_pos D.D_C_unit_pos (mul_pos designKappaStar_pos hℓ0)
    · unfold w R_c R_star; exact le_of_eq (by ring)
    · unfold w R_c R_star r_W
      have h1 : D.D_C_unit * designKappaStar < (D.K_win + 2) * Real.log lam := by nlinarith
      nlinarith
    · unfold r_near; positivity
    · unfold r_near r_W w R_c R_star
      have h1 : 2 * (D.D_C_unit * designKappaStar) ≤ 2 * Real.log lam := by linarith
      nlinarith
    · unfold r_W; exact le_rfl
    · unfold ρ; positivity
    · unfold ρ; exact le_rfl
    · unfold g_s; exact le_rfl
    · unfold τ g_s; positivity
    · unfold τ; exact le_rfl
    · unfold g_w; exact le_rfl
    · rfl
    · exact (D.W_star_eq_const_mul_pow_three hα hlam0).ge
    · unfold Mw_star R_star b
      have := D.hVwf_pos; have := designKappaStar_pos; positivity
    · exact D.Mw_star_mul_b_pow_three.ge

/-- Eventual positivity and geometric inclusions of `D` required by
`PhysicalMFBridge.paperII_prop_SM_asymptotic`. -/
theorem ev_geom (hα : 0 < α) :
    ∀ᶠ lam : ℝ in atTop,
      0 < D.s lam ∧ 0 < kinCoeff lam ∧ 0 < D.n_e lam ∧ 0 < D.n'_e lam ∧ 0 < D.R_field lam ∧
      0 < D.τ lam ∧ 0 < D.b_θ lam ∧ 0 < D.g_s lam ∧ 0 < D.R_c lam ∧ 0 < D.M₀ ∧
      0 < D.w lam ∧ D.w lam < D.r_W lam ∧ 0 < D.W_star lam ∧ 0 ≤ D.r_near lam ∧
      D.r_near lam ≤ D.r_W lam - D.w lam - D.R_c lam ∧
      0 < D.τ_w lam ∧ 0 < D.b lam ∧ 0 < D.g_w lam ∧ 0 < D.ρ lam ∧
      0 < D.Mw_star lam ∧ 0 ≤ D.R_loc lam ∧
      D.r_W lam + D.R_c lam + Real.sqrt 3 * (D.b_θ lam + D.s lam) ≤ D.R_loc lam ∧
      D.r_W lam + D.ρ lam + Real.sqrt 3 * (D.b lam + D.s lam) ≤ D.R_loc lam ∧
      D.n_e lam + 2 * D.R_loc lam ≤ D.n'_e lam ∧
      D.R_loc lam + 1 ≤ D.R_field lam ∧
      Real.sqrt 3 * (D.n_e lam / 2) + D.R_loc lam ≤ D.R_field lam ∧
      0 < D.F_en lam ∧ D.R_loc lam + 2 ≤ D.R_field lam := by
  let F := D.toAsymptoticDesignFamily hα
  filter_upwards [F.ev_params, eventually_gt_atTop (1 : ℝ)] with lam hp hlam1
  dsimp only [F, toAsymptoticDesignFamily] at hp
  rcases hp with ⟨hs, hb1, _, hbθ_lo, hRc, hw_lo, hw_lt, hrnear, hdes, _, hρ, _, hgs_lo,
    hτ, _, hgw_lo, hτw_eq, hWs_lo, hMws, _⟩
  have hlam0 : 0 < lam := zero_lt_one.trans hlam1
  have hℓ0 : 0 < locLen α lam := locLen_pos hα hlam0
  have hc0 : 0 < kinCoeff lam := kinCoeff_pos hlam0
  have hne0 : 0 < D.n_e lam := by
    unfold n_e
    have hke : 0 < D.k_e lam := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hsn : 0 < D.s_nat lam := lt_of_lt_of_le (by omega : 0 < 2) (le_max_left _ _)
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (by norm_num) hke) hsn
  have hbθ0 : 0 < D.b_θ lam := lt_of_lt_of_le (mul_pos F.hCbθ_pos hℓ0) hbθ_lo
  have hw0 : 0 < D.w lam := lt_of_lt_of_le (mul_pos F.hCw_pos hℓ0) hw_lo
  have hgs0 : 0 < D.g_s lam := lt_of_lt_of_le (mul_pos F.hCgs_pos (Real.rpow_pos_of_pos hℓ0 _)) hgs_lo
  have hgw0 : 0 < D.g_w lam := lt_of_lt_of_le (mul_pos F.hCgw_pos (Real.rpow_pos_of_pos hℓ0 _)) hgw_lo
  have hWs0 : 0 < D.W_star lam := lt_of_lt_of_le (mul_pos F.hCac_pos (Real.rpow_pos_of_pos hℓ0 _)) hWs_lo
  have hτw0 : 0 < D.τ_w lam := by rw [hτw_eq]; exact mul_pos two_pos hgw0
  have hb0 : 0 < D.b lam := lt_of_lt_of_le zero_lt_one hb1
  have hrW0 : 0 < D.r_W lam := hw0.trans hw_lt
  have hRloc_nn : 0 ≤ D.R_loc lam := by
    unfold R_loc
    exact le_trans (by positivity) (le_max_left _ _)
  have hn'0 : 0 < D.n'_e lam := by unfold n'_e; linarith
  have hRf_ge1 : D.R_loc lam + 2 ≤ D.R_field lam := le_max_left _ _
  have hRf_ge2 : Real.sqrt 3 * (D.n_e lam / 2) + D.R_loc lam + 2 ≤ D.R_field lam := le_max_right _ _
  have hRf0 : 0 < D.R_field lam := by linarith
  have hFen0 : 0 < D.F_en lam := by
    unfold F_en c_F; have := F1_pos; have := aBar_pos hα; have := Real.pi_pos; positivity
  exact ⟨hs, hc0, hne0, hn'0, hRf0, hτ, hbθ0, hgs0, hRc, D.M₀_pos, hw0, hw_lt, hWs0, hrnear,
    hdes, hτw0, hb0, hgw0, hρ, hMws, hRloc_nn, le_max_left _ _, le_max_right _ _, le_rfl,
    by linarith, by linarith, hFen0, hRf_ge1⟩

private lemma volume_real_closedBall_vec3 {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall (0 : Vec3) r) = 4 * Real.pi / 3 * r ^ 3 := by
  rw [Measure.real, Measure.addHaar_closedBall_eq_addHaar_ball, volume_ball_vec3 hr,
    ENNReal.toReal_ofReal (by positivity)]

/-- Eventual Agmon gradient dominance `(1/2) (concreteMassCutoffGradBound ... (κ'_p log ℓ))² ≤ (t_*/8) F_en`
for any `κ'_p > 0` (`O(ℓ^κ (log λ)⁸) ≪ ℓ⁵` since `κ < 1 < 5`). -/
theorem ev_hγ_small {κ'_p : ℝ} (hα : 0 < α) (hκ1 : κ < 1) (hκ'p : 0 < κ'_p) :
    ∀ᶠ lam : ℝ in atTop,
      (1 / 2 : ℝ) * (concreteMassCutoffGradBound (D.τ lam) (D.b_θ lam) (D.g_s lam) D.M₀
        (D.r_W lam) (D.W_star lam) (D.τ_w lam) (D.b lam) (D.g_w lam) (D.ρ lam)
        (D.W_star lam) (D.Mw_star lam) (κ'_p * Real.log (locLen α lam))) ^ 2 ≤
      (D.t_star / 8) * D.F_en lam := by
  let F := D.toAsymptoticDesignFamily hα
  have hpi : 0 < Real.pi := Real.pi_pos
  have he1 : 0 < Real.exp 1 := Real.exp_pos 1
  have hst : 0 < smoothTransitionDerivBound := smoothTransitionDerivBound_pos
  have hchi : 0 < chiDerivConst := chiDerivConst_pos
  have hCgs0 : 0 < F.C_gs_lo := F.hCgs_pos
  have hCgw0 : 0 < F.C_gw_lo := F.hCgw_pos
  have hCbθ0 : 0 < F.C_bθ_lo := F.hCbθ_pos
  have hCτ0 : 0 < F.C_τ := F.hCτ_pos
  have hCrW0 : 0 < F.C_rW := F.hCrW_pos
  have hCρ0 : 0 < F.C_ρ := F.hCρ_pos
  have hCac0 : 0 < F.C_ac_lo := F.hCac_pos
  have hCaw0 : 0 < F.C_aw_lo := F.hCaw_pos
  have hFen_c : 0 < c_F * aBar α := by
    unfold c_F; have := F1_pos; have := aBar_pos hα; positivity
  let K_v : ℝ := Real.sqrt (2 * Real.exp 1 ^ 2 + 2 * Real.exp (4 * D.M₀) *
      (smoothTransitionDerivBound / D.M₀) ^ 2) *
    (Real.sqrt (chiDerivConst / F.C_gs_lo) * Real.sqrt (2 * F.C_τ / (Real.exp 1 * F.C_bθ_lo ^ 3)))
  let K_vd : ℝ := Real.sqrt (chiDerivConst / F.C_gw_lo) * Real.sqrt (4 / Real.exp 1)
  let K_W : ℝ := (smoothTransitionDerivBound / (2 * F.C_ac_lo)) * K_v *
    ((4 * Real.pi / 3) * F.C_rW ^ 3)
  let K_Xc : ℝ := 2 * F.C_rW * K_v * ((4 * Real.pi / 3) * F.C_rW ^ 3) / F.C_ac_lo
  let K_M1 : ℝ := (smoothTransitionDerivBound / (2 * F.C_aw_lo)) * K_vd *
    ((4 * Real.pi / 3) * F.C_ρ ^ 3)
  let K_M2 : ℝ := (smoothTransitionDerivBound / (2 * F.C_aw_lo)) *
    (3 * (2 * smoothTransitionDerivBound * ((4 * Real.pi / 3) * F.C_ρ ^ 2)) * K_Xc)
  let K_tot : ℝ := κ'_p * (K_W + K_M1 + K_M2)
  have hKv_nn : 0 ≤ K_v := by dsimp only [K_v]; positivity
  have hKvd_nn : 0 ≤ K_vd := by dsimp only [K_vd]; positivity
  have hKtot_nn : 0 ≤ K_tot := by
    dsimp only [K_tot, K_W, K_M1, K_M2, K_Xc]; positivity
  let K_sq : ℝ := ((1 / 2 : ℝ) * K_tot ^ 2) / ((D.t_star / 8) * (c_F * aBar α))
  have hlog_ev := eventually_mul_log_pow_le_locLen (C := K_sq) hα 14
  have hℓ1_ev : ∀ᶠ lam : ℝ in atTop, 1 ≤ locLen α lam :=
    (tendsto_locLen_atTop hα).eventually (eventually_ge_atTop (1 : ℝ))
  have hlog1_ev : ∀ᶠ lam : ℝ in atTop, 1 ≤ Real.log lam :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))
  have hlogℓ_ev : ∀ᶠ lam : ℝ in atTop, Real.log (locLen α lam) ≤ Real.log lam := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), hℓ1_ev,
      (tendsto_locLen_atTop hα).eventually (eventually_ge_atTop (Real.exp (|Real.log (Real.pi * aBar α)|)))]
      with lam hlam1 hℓ1 hℓ_big
    have hlam0 : 0 < lam := zero_lt_one.trans hlam1
    rw [log_lam_eq_seven_log_locLen hα hlam0]
    have hlog_ge : |Real.log (Real.pi * aBar α)| ≤ Real.log (locLen α lam) := by
      have h1 := Real.log_le_log (Real.exp_pos _) hℓ_big
      rwa [Real.log_exp] at h1
    have hab := neg_abs_le (Real.log (Real.pi * aBar α))
    linarith [Real.log_nonneg hℓ1]
  filter_upwards [F.ev_params, hlog_ev, hℓ1_ev, hlog1_ev, hlogℓ_ev, eventually_gt_atTop (1 : ℝ)]
    with lam hp hKsq_le hℓ1 hlog1 hlogℓ_le hlam1
  rcases hp with ⟨_, hb1, _, hbθ_lo, _, _, hw_lt, _, _, hrW_hi, hρ0, hρ_hi, hgs_lo, hτ0, hτ_hi,
    hgw_lo, hτw_eq, hWs_lo, hMws0, hMwsb_lo⟩
  set ℓ := locLen α lam
  set L := Real.log lam
  have hrW_hi' : D.r_W lam ≤ F.C_rW * ℓ * L := hrW_hi
  have hρ0' : 0 < D.ρ lam := hρ0
  have hρ_hi' : D.ρ lam ≤ F.C_ρ * ℓ * L := hρ_hi
  have hMws0' : 0 < D.Mw_star lam := hMws0
  have hτ_hi' : D.τ lam ≤ F.C_τ * D.g_s lam := hτ_hi
  have hτw_eq' : D.τ_w lam = 2 * D.g_w lam := hτw_eq
  have hlam0 : 0 < lam := zero_lt_one.trans hlam1
  have hℓ0 : 0 < ℓ := locLen_pos hα hlam0
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hlog1
  have hb0 : 0 < D.b lam := lt_of_lt_of_le zero_lt_one hb1
  have hgs0 : 0 < D.g_s lam := lt_of_lt_of_le (mul_pos hCgs0 (Real.rpow_pos_of_pos hℓ0 _)) hgs_lo
  have hgw0 : 0 < D.g_w lam := lt_of_lt_of_le (mul_pos hCgw0 (Real.rpow_pos_of_pos hℓ0 _)) hgw_lo
  have hbθ0 : 0 < D.b_θ lam := lt_of_lt_of_le (mul_pos hCbθ0 hℓ0) hbθ_lo
  have hWs0 : 0 < D.W_star lam := lt_of_lt_of_le (mul_pos hCac0 (Real.rpow_pos_of_pos hℓ0 _)) hWs_lo
  have hrW0 : 0 < D.r_W lam := by unfold r_W; have := D.hKwin; positivity
  have hℓ3_eq : ℓ ^ (3 : ℕ) = ℓ ^ (3 : ℝ) := (Real.rpow_natCast ℓ 3).symm
  have hVrW_le : volume.real (Metric.closedBall (0 : Vec3) (D.r_W lam)) ≤
      ((4 * Real.pi / 3) * F.C_rW ^ 3) * (ℓ ^ 3 * L ^ 3) := by
    rw [volume_real_closedBall_vec3 hrW0.le]
    have h1 : (D.r_W lam) ^ 3 ≤ (F.C_rW * ℓ * L) ^ 3 := pow_le_pow_left₀ hrW0.le hrW_hi' 3
    calc (4 * Real.pi / 3) * (D.r_W lam) ^ 3 ≤ (4 * Real.pi / 3) * (F.C_rW * ℓ * L) ^ 3 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((4 * Real.pi / 3) * F.C_rW ^ 3) * (ℓ ^ 3 * L ^ 3) := by ring
  have hVρ_le : volume.real (Metric.closedBall (0 : Vec3) (D.ρ lam)) ≤
      ((4 * Real.pi / 3) * F.C_ρ ^ 3) * (ℓ ^ 3 * L ^ 3) := by
    rw [volume_real_closedBall_vec3 hρ0'.le]
    have h1 : (D.ρ lam) ^ 3 ≤ (F.C_ρ * ℓ * L) ^ 3 := pow_le_pow_left₀ hρ0'.le hρ_hi' 3
    calc (4 * Real.pi / 3) * (D.ρ lam) ^ 3 ≤ (4 * Real.pi / 3) * (F.C_ρ * ℓ * L) ^ 3 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((4 * Real.pi / 3) * F.C_ρ ^ 3) * (ℓ ^ 3 * L ^ 3) := by ring
  -- Bound `M_v ≤ K_v * ℓ ^ (-1/2)`
  have hMv_le : Real.sqrt (2 * Real.exp 1 ^ 2 + 2 * Real.exp (4 * D.M₀) *
        (smoothTransitionDerivBound / D.M₀) ^ 2) *
      (Real.sqrt (chiDerivConst / (D.g_s lam) ^ 2) *
        Real.sqrt (2 * D.τ lam / (Real.exp 1 * (D.b_θ lam) ^ 3))) ≤ K_v * ℓ ^ (-(1 : ℝ) / 2) := by
    have hinner : Real.sqrt (chiDerivConst / (D.g_s lam) ^ 2) *
        Real.sqrt (2 * D.τ lam / (Real.exp 1 * (D.b_θ lam) ^ 3)) ≤
        Real.sqrt (chiDerivConst / F.C_gs_lo) *
          Real.sqrt (2 * F.C_τ / (Real.exp 1 * F.C_bθ_lo ^ 3)) * ℓ ^ (-(1 : ℝ) / 2) := by
      have hrew : (chiDerivConst / (D.g_s lam) ^ 2) *
          (2 * D.τ lam / (Real.exp 1 * (D.b_θ lam) ^ 3)) ≤
          (chiDerivConst / D.g_s lam) * (2 * F.C_τ / (Real.exp 1 * (D.b_θ lam) ^ 3)) := by
        have h1 : 2 * D.τ lam ≤ 2 * (F.C_τ * D.g_s lam) := by linarith
        have h2 := div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ Real.exp 1 * (D.b_θ lam) ^ 3)
        refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
        field_simp [hgs0.ne', he1.ne', hbθ0.ne']
      have h1 : chiDerivConst / D.g_s lam ≤ (chiDerivConst / F.C_gs_lo) * ℓ ^ (2 : ℝ) := by
        refine (div_le_div_of_nonneg_left hchi.le
          (mul_pos hCgs0 (Real.rpow_pos_of_pos hℓ0 _)) hgs_lo).trans_eq ?_
        rw [Real.rpow_neg hℓ0.le]; field_simp [hCgs0.ne', (Real.rpow_pos_of_pos hℓ0 2).ne']
      have h2 : 2 * F.C_τ / (Real.exp 1 * (D.b_θ lam) ^ 3) ≤
          (2 * F.C_τ / (Real.exp 1 * F.C_bθ_lo ^ 3)) * ℓ ^ (-3 : ℝ) := by
        have hb3 : (F.C_bθ_lo * ℓ) ^ 3 ≤ (D.b_θ lam) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hbθ_lo 3
        refine (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * F.C_τ)
          (by positivity) (mul_le_mul_of_nonneg_left hb3 he1.le)).trans_eq ?_
        rw [mul_pow, Real.rpow_neg hℓ0.le, hℓ3_eq]
        field_simp [he1.ne', hCbθ0.ne', hℓ0.ne']
      have hprod := hrew.trans (mul_le_mul h1 h2 (by positivity) (by positivity))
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
      rw [hcomb, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      have hsq : Real.sqrt (ℓ ^ (-1 : ℝ)) = ℓ ^ (-(1 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hℓ0.le]; congr 1; ring
      rw [hsq]
    exact (mul_le_mul_of_nonneg_left hinner (Real.sqrt_nonneg _)).trans_eq (by dsimp only [K_v]; ring)
  -- Bound `M_vd ≤ K_vd * ℓ ^ (κ / 2)`
  have hMvd_le : Real.sqrt (chiDerivConst / (D.g_w lam) ^ 2) *
      Real.sqrt (2 * D.τ_w lam / (Real.exp 1 * (D.b lam) ^ 3)) ≤ K_vd * ℓ ^ (κ / 2) := by
    rw [hτw_eq']
    have hrew : (chiDerivConst / (D.g_w lam) ^ 2) *
        (2 * (2 * D.g_w lam) / (Real.exp 1 * (D.b lam) ^ 3)) =
        (chiDerivConst / D.g_w lam) * (4 / (Real.exp 1 * (D.b lam) ^ 3)) := by
      field_simp [hgw0.ne', he1.ne', hb0.ne']; ring
    rw [← Real.sqrt_mul (by positivity), hrew, Real.sqrt_mul (by positivity)]
    have h1 : chiDerivConst / D.g_w lam ≤ (chiDerivConst / F.C_gw_lo) * ℓ ^ κ := by
      refine (div_le_div_of_nonneg_left hchi.le
        (mul_pos hCgw0 (Real.rpow_pos_of_pos hℓ0 _)) hgw_lo).trans_eq ?_
      rw [Real.rpow_neg hℓ0.le]; field_simp [hCgw0.ne', (Real.rpow_pos_of_pos hℓ0 κ).ne']
    have h2 : 4 / (Real.exp 1 * (D.b lam) ^ 3) ≤ 4 / Real.exp 1 := by
      have hb3 : (1 : ℝ) ≤ (D.b lam) ^ 3 := one_le_pow₀ hb1
      exact div_le_div_of_nonneg_left (by norm_num) he1
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hb3 he1.le)
    have hs1 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_mul (by positivity)] at hs1
    have hsqk : Real.sqrt (ℓ ^ κ) = ℓ ^ (κ / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hℓ0.le]; congr 1; ring
    rw [hsqk] at hs1
    exact (mul_le_mul hs1 (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _) (by positivity)).trans_eq
      (by dsimp only [K_vd]; ring)
  -- Assemble `concreteMassCutoffGradBound ≤ K_tot * ℓ ^ (1/2) * L ^ 7`
  set M_v_val : ℝ := Real.sqrt (2 * Real.exp 1 ^ 2 + 2 * Real.exp (4 * D.M₀) *
        (smoothTransitionDerivBound / D.M₀) ^ 2) *
      (Real.sqrt (chiDerivConst / (D.g_s lam) ^ 2) *
        Real.sqrt (2 * D.τ lam / (Real.exp 1 * (D.b_θ lam) ^ 3)))
  set M_vd_val : ℝ := Real.sqrt (chiDerivConst / (D.g_w lam) ^ 2) *
      Real.sqrt (2 * D.τ_w lam / (Real.exp 1 * (D.b lam) ^ 3))
  have hMv_nn : 0 ≤ M_v_val := by dsimp only [M_v_val]; positivity
  have hMvd_nn : 0 ≤ M_vd_val := by dsimp only [M_vd_val]; positivity
  have hVrW_nn : 0 ≤ volume.real (Metric.closedBall (0 : Vec3) (D.r_W lam)) := ENNReal.toReal_nonneg
  have hVρ_nn : 0 ≤ volume.real (Metric.closedBall (0 : Vec3) (D.ρ lam)) := ENNReal.toReal_nonneg
  have hW_term : (smoothTransitionDerivBound / (2 * D.W_star lam)) *
      (M_v_val * volume.real (Metric.closedBall (0 : Vec3) (D.r_W lam))) ≤
      K_W * ℓ ^ ((1 : ℝ) / 2) * L ^ 6 := by
    have hdiv_W : smoothTransitionDerivBound / (2 * D.W_star lam) ≤
        smoothTransitionDerivBound / (2 * F.C_ac_lo) * ℓ ^ (-3 : ℝ) := by
      refine (div_le_div_of_nonneg_left hst.le (by positivity)
        (mul_le_mul_of_nonneg_left hWs_lo zero_le_two)).trans_eq ?_
      rw [Real.rpow_neg hℓ0.le]; field_simp [hCac0.ne', (Real.rpow_pos_of_pos hℓ0 3).ne']
    have hprod := mul_le_mul hdiv_W (mul_le_mul hMv_le hVrW_le hVrW_nn (by positivity))
      (mul_nonneg hMv_nn hVrW_nn) (by positivity)
    have hpow : ℓ ^ (-3 : ℝ) * ℓ ^ (-(1 : ℝ) / 2) * ℓ ^ 3 = ℓ ^ (-(1 : ℝ) / 2) := by
      rw [hℓ3_eq]
      calc ℓ ^ (-3 : ℝ) * ℓ ^ (-(1 : ℝ) / 2) * ℓ ^ (3 : ℝ)
          = (ℓ ^ (-3 : ℝ) * ℓ ^ (3 : ℝ)) * ℓ ^ (-(1 : ℝ) / 2) := by ring
        _ = ℓ ^ (-3 + 3 : ℝ) * ℓ ^ (-(1 : ℝ) / 2) := by rw [← Real.rpow_add hℓ0]
        _ = ℓ ^ (-(1 : ℝ) / 2) := by norm_num
    have hsimp : smoothTransitionDerivBound / (2 * F.C_ac_lo) * ℓ ^ (-3 : ℝ) *
        (K_v * ℓ ^ (-(1 : ℝ) / 2) * (4 * Real.pi / 3 * F.C_rW ^ 3 * (ℓ ^ 3 * L ^ 3))) =
        K_W * ℓ ^ (-(1 : ℝ) / 2) * L ^ 3 := by
      calc _ = K_W * (ℓ ^ (-3 : ℝ) * ℓ ^ (-(1 : ℝ) / 2) * ℓ ^ 3) * L ^ 3 := by
            dsimp only [K_W]; ring
        _ = K_W * ℓ ^ (-(1 : ℝ) / 2) * L ^ 3 := by rw [hpow]
    rw [hsimp] at hprod
    have hKW_nn : 0 ≤ K_W := by dsimp only [K_W]; positivity
    have hℓ_mono : ℓ ^ (-(1 : ℝ) / 2) ≤ ℓ ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hℓ1 (by norm_num)
    have hL_mono : L ^ 3 ≤ L ^ 6 := pow_le_pow_right₀ hlog1 (by norm_num)
    exact hprod.trans (mul_le_mul (mul_le_mul_of_nonneg_left hℓ_mono hKW_nn) hL_mono
      (by positivity) (by positivity))
  have hM1_term : (smoothTransitionDerivBound / (2 * D.Mw_star lam)) *
      ((D.b lam ^ 3)⁻¹ * M_vd_val * volume.real (Metric.closedBall (0 : Vec3) (D.ρ lam))) ≤
      K_M1 * ℓ ^ ((1 : ℝ) / 2) * L ^ 6 := by
    have hrew : (smoothTransitionDerivBound / (2 * D.Mw_star lam)) *
        ((D.b lam ^ 3)⁻¹ * M_vd_val * volume.real (Metric.closedBall (0 : Vec3) (D.ρ lam))) =
        (smoothTransitionDerivBound / (2 * (D.Mw_star lam * (D.b lam) ^ 3))) *
          (M_vd_val * volume.real (Metric.closedBall (0 : Vec3) (D.ρ lam))) := by
      field_simp [hMws0.ne', hb0.ne']
    rw [hrew]
    have hdiv_M : smoothTransitionDerivBound / (2 * (D.Mw_star lam * (D.b lam) ^ 3)) ≤
        smoothTransitionDerivBound / (2 * F.C_aw_lo) * ℓ ^ (-3 : ℝ) := by
      refine (div_le_div_of_nonneg_left hst.le (by positivity)
        (mul_le_mul_of_nonneg_left hMwsb_lo zero_le_two)).trans_eq ?_
      rw [Real.rpow_neg hℓ0.le]; field_simp [hCaw0.ne', (Real.rpow_pos_of_pos hℓ0 3).ne']
    have hprod := mul_le_mul hdiv_M (mul_le_mul hMvd_le hVρ_le hVρ_nn (by positivity))
      (mul_nonneg hMvd_nn hVρ_nn) (by positivity)
    have hpow : ℓ ^ (-3 : ℝ) * ℓ ^ (κ / 2) * ℓ ^ 3 = ℓ ^ (κ / 2) := by
      rw [hℓ3_eq]
      calc ℓ ^ (-3 : ℝ) * ℓ ^ (κ / 2) * ℓ ^ (3 : ℝ)
          = (ℓ ^ (-3 : ℝ) * ℓ ^ (3 : ℝ)) * ℓ ^ (κ / 2) := by ring
        _ = ℓ ^ (-3 + 3 : ℝ) * ℓ ^ (κ / 2) := by rw [← Real.rpow_add hℓ0]
        _ = ℓ ^ (κ / 2) := by norm_num
    have hsimp : smoothTransitionDerivBound / (2 * F.C_aw_lo) * ℓ ^ (-3 : ℝ) *
        (K_vd * ℓ ^ (κ / 2) * (4 * Real.pi / 3 * F.C_ρ ^ 3 * (ℓ ^ 3 * L ^ 3))) =
        K_M1 * ℓ ^ (κ / 2) * L ^ 3 := by
      calc _ = K_M1 * (ℓ ^ (-3 : ℝ) * ℓ ^ (κ / 2) * ℓ ^ 3) * L ^ 3 := by
            dsimp only [K_M1]; ring
        _ = K_M1 * ℓ ^ (κ / 2) * L ^ 3 := by rw [hpow]
    rw [hsimp] at hprod
    have hKM1_nn : 0 ≤ K_M1 := by dsimp only [K_M1]; positivity
    have hℓ_mono : ℓ ^ (κ / 2) ≤ ℓ ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith)
    have hL_mono : L ^ 3 ≤ L ^ 6 := pow_le_pow_right₀ hlog1 (by norm_num)
    exact hprod.trans (mul_le_mul (mul_le_mul_of_nonneg_left hℓ_mono hKM1_nn) hL_mono
      (by positivity) (by positivity))
  have hM2_term : (smoothTransitionDerivBound / (2 * D.Mw_star lam)) *
      (3 * ((D.b lam ^ 3)⁻¹ * (2 * smoothTransitionDerivBound / D.ρ lam) *
        volume.real (Metric.closedBall (0 : Vec3) (D.ρ lam))) *
        ((2 * D.r_W lam * 1 * M_v_val *
          volume.real (Metric.closedBall (0 : Vec3) (D.r_W lam))) / D.W_star lam)) ≤
      K_M2 * ℓ ^ ((1 : ℝ) / 2) * L ^ 6 := by
    have hMXc : (2 * D.r_W lam * 1 * M_v_val *
        volume.real (Metric.closedBall (0 : Vec3) (D.r_W lam))) / D.W_star lam ≤
        K_Xc * ℓ ^ ((1 : ℝ) / 2) * L ^ 4 := by
      have hnum : 2 * D.r_W lam * 1 * M_v_val *
          volume.real (Metric.closedBall (0 : Vec3) (D.r_W lam)) ≤
          (2 * F.C_rW * (ℓ * L)) * (K_v * ℓ ^ (-(1 : ℝ) / 2)) *
            ((4 * Real.pi / 3 * F.C_rW ^ 3) * (ℓ ^ 3 * L ^ 3)) := by
        have h1 : 2 * D.r_W lam * 1 ≤ 2 * F.C_rW * (ℓ * L) := by linarith [hrW_hi']
        exact mul_le_mul (mul_le_mul h1 hMv_le hMv_nn (by positivity)) hVrW_le hVrW_nn (by positivity)
      refine (div_le_div₀ (by positivity) hnum (mul_pos hCac0 (Real.rpow_pos_of_pos hℓ0 3)) hWs_lo).trans_eq ?_
      have hpow : ℓ * ℓ ^ (-(1 : ℝ) / 2) * ℓ ^ 3 / ℓ ^ (3 : ℝ) = ℓ ^ ((1 : ℝ) / 2) := by
        rw [hℓ3_eq, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hℓ0 3).ne']
        calc ℓ * ℓ ^ (-(1 : ℝ) / 2) = ℓ ^ (1 : ℝ) * ℓ ^ (-(1 : ℝ) / 2) := by rw [Real.rpow_one]
          _ = ℓ ^ (1 + -(1 : ℝ) / 2) := (Real.rpow_add hℓ0 _ _).symm
          _ = ℓ ^ ((1 : ℝ) / 2) := by norm_num
      dsimp only [K_Xc]
      calc _ = (2 * F.C_rW * K_v * (4 * Real.pi / 3 * F.C_rW ^ 3) / F.C_ac_lo) *
            (ℓ * ℓ ^ (-(1 : ℝ) / 2) * ℓ ^ 3 / ℓ ^ (3 : ℝ)) * L ^ 4 := by ring
        _ = _ := by rw [hpow]
    have hVρ_div : (2 * smoothTransitionDerivBound / D.ρ lam) *
        volume.real (Metric.closedBall (0 : Vec3) (D.ρ lam)) ≤
        (2 * smoothTransitionDerivBound * ((4 * Real.pi / 3) * F.C_ρ ^ 2)) * (ℓ ^ 2 * L ^ 2) := by
      rw [volume_real_closedBall_vec3 hρ0'.le]
      have hsimp : (2 * smoothTransitionDerivBound / D.ρ lam) * (4 * Real.pi / 3 * D.ρ lam ^ 3) =
          (2 * smoothTransitionDerivBound * (4 * Real.pi / 3)) * D.ρ lam ^ 2 := by
        field_simp [hρ0'.ne']
      rw [hsimp]
      have hsq : D.ρ lam ^ 2 ≤ (F.C_ρ * ℓ * L) ^ 2 := pow_le_pow_left₀ hρ0'.le hρ_hi' 2
      calc _ ≤ (2 * smoothTransitionDerivBound * (4 * Real.pi / 3)) * (F.C_ρ * ℓ * L) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (2 * smoothTransitionDerivBound * (4 * Real.pi / 3 * F.C_ρ ^ 2)) * (ℓ ^ 2 * L ^ 2) := by ring
    have hrew : (smoothTransitionDerivBound / (2 * D.Mw_star lam)) *
        (3 * ((D.b lam ^ 3)⁻¹ * (2 * smoothTransitionDerivBound / D.ρ lam) *
          volume.real (Metric.closedBall (0 : Vec3) (D.ρ lam))) *
          ((2 * D.r_W lam * 1 * M_v_val *
            volume.real (Metric.closedBall (0 : Vec3) (D.r_W lam))) / D.W_star lam)) =
        (smoothTransitionDerivBound / (2 * (D.Mw_star lam * (D.b lam) ^ 3))) *
          (3 * ((2 * smoothTransitionDerivBound / D.ρ lam) *
            volume.real (Metric.closedBall (0 : Vec3) (D.ρ lam))) *
            ((2 * D.r_W lam * 1 * M_v_val *
              volume.real (Metric.closedBall (0 : Vec3) (D.r_W lam))) / D.W_star lam)) := by
      field_simp [hMws0.ne', hb0.ne', hρ0.ne', hWs0.ne']
    rw [hrew]
    have hdiv_M : smoothTransitionDerivBound / (2 * (D.Mw_star lam * (D.b lam) ^ 3)) ≤
        smoothTransitionDerivBound / (2 * F.C_aw_lo) * ℓ ^ (-3 : ℝ) := by
      refine (div_le_div_of_nonneg_left hst.le (by positivity)
        (mul_le_mul_of_nonneg_left hMwsb_lo zero_le_two)).trans_eq ?_
      rw [Real.rpow_neg hℓ0.le]; field_simp [hCaw0.ne', (Real.rpow_pos_of_pos hℓ0 3).ne']
    have hKXc_nn : 0 ≤ K_Xc := by dsimp only [K_Xc]; positivity
    have hinner := mul_le_mul (mul_le_mul_of_nonneg_left hVρ_div (by norm_num : (0 : ℝ) ≤ 3))
      hMXc (by positivity) (by positivity)
    have hinner_nn : 0 ≤ 3 * ((2 * smoothTransitionDerivBound / D.ρ lam) *
        volume.real (Metric.closedBall (0 : Vec3) (D.ρ lam))) *
        ((2 * D.r_W lam * 1 * M_v_val *
          volume.real (Metric.closedBall (0 : Vec3) (D.r_W lam))) / D.W_star lam) := by
      positivity
    have hprod := mul_le_mul hdiv_M hinner hinner_nn (by positivity)
    have hpow : ℓ ^ (-3 : ℝ) * ℓ ^ 2 * ℓ ^ ((1 : ℝ) / 2) = ℓ ^ (-(1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast ℓ 2, ← Real.rpow_add hℓ0, ← Real.rpow_add hℓ0]; norm_num
    have hsimp : smoothTransitionDerivBound / (2 * F.C_aw_lo) * ℓ ^ (-3 : ℝ) *
        (3 * (2 * smoothTransitionDerivBound * (4 * Real.pi / 3 * F.C_ρ ^ 2) * (ℓ ^ 2 * L ^ 2)) *
          (K_Xc * ℓ ^ ((1 : ℝ) / 2) * L ^ 4)) = K_M2 * ℓ ^ (-(1 : ℝ) / 2) * L ^ 6 := by
      calc _ = K_M2 * (ℓ ^ (-3 : ℝ) * ℓ ^ 2 * ℓ ^ ((1 : ℝ) / 2)) * L ^ 6 := by
            dsimp only [K_M2]; ring
        _ = K_M2 * ℓ ^ (-(1 : ℝ) / 2) * L ^ 6 := by rw [hpow]
    rw [hsimp] at hprod
    have hKM2_nn : 0 ≤ K_M2 := by dsimp only [K_M2, K_Xc]; positivity
    have hℓ_mono : ℓ ^ (-(1 : ℝ) / 2) ≤ ℓ ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hℓ1 (by norm_num)
    exact hprod.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hℓ_mono hKM2_nn) (by positivity))
  have hgrad_le : concreteMassCutoffGradBound (D.τ lam) (D.b_θ lam) (D.g_s lam) D.M₀
      (D.r_W lam) (D.W_star lam) (D.τ_w lam) (D.b lam) (D.g_w lam) (D.ρ lam)
      (D.W_star lam) (D.Mw_star lam) (κ'_p * Real.log ℓ) ≤ K_tot * ℓ ^ ((1 : ℝ) / 2) * L ^ 7 := by
    unfold concreteMassCutoffGradBound
    change κ'_p * Real.log ℓ * ((smoothTransitionDerivBound / (2 * D.W_star lam)) *
        (M_v_val * volume.real (Metric.closedBall (0 : Vec3) (D.r_W lam))) +
      (smoothTransitionDerivBound / (2 * D.Mw_star lam)) *
        ((D.b lam ^ 3)⁻¹ * M_vd_val * volume.real (Metric.closedBall (0 : Vec3) (D.ρ lam)) +
          3 * ((D.b lam ^ 3)⁻¹ * (2 * smoothTransitionDerivBound / D.ρ lam) *
            volume.real (Metric.closedBall (0 : Vec3) (D.ρ lam))) *
            ((2 * D.r_W lam * 1 * M_v_val *
              volume.real (Metric.closedBall (0 : Vec3) (D.r_W lam))) / D.W_star lam))) ≤ _
    rw [mul_add (smoothTransitionDerivBound / (2 * D.Mw_star lam))]
    have hsum : (smoothTransitionDerivBound / (2 * D.W_star lam)) *
          (M_v_val * volume.real (Metric.closedBall (0 : Vec3) (D.r_W lam))) +
        ((smoothTransitionDerivBound / (2 * D.Mw_star lam)) *
          ((D.b lam ^ 3)⁻¹ * M_vd_val * volume.real (Metric.closedBall (0 : Vec3) (D.ρ lam))) +
        (smoothTransitionDerivBound / (2 * D.Mw_star lam)) *
          (3 * ((D.b lam ^ 3)⁻¹ * (2 * smoothTransitionDerivBound / D.ρ lam) *
            volume.real (Metric.closedBall (0 : Vec3) (D.ρ lam))) *
            ((2 * D.r_W lam * 1 * M_v_val *
              volume.real (Metric.closedBall (0 : Vec3) (D.r_W lam))) / D.W_star lam))) ≤
        (K_W + K_M1 + K_M2) * ℓ ^ ((1 : ℝ) / 2) * L ^ 6 := by
      linarith
    have hsum_nn : 0 ≤ (smoothTransitionDerivBound / (2 * D.W_star lam)) *
          (M_v_val * volume.real (Metric.closedBall (0 : Vec3) (D.r_W lam))) +
        ((smoothTransitionDerivBound / (2 * D.Mw_star lam)) *
          ((D.b lam ^ 3)⁻¹ * M_vd_val * volume.real (Metric.closedBall (0 : Vec3) (D.ρ lam))) +
        (smoothTransitionDerivBound / (2 * D.Mw_star lam)) *
          (3 * ((D.b lam ^ 3)⁻¹ * (2 * smoothTransitionDerivBound / D.ρ lam) *
            volume.real (Metric.closedBall (0 : Vec3) (D.ρ lam))) *
            ((2 * D.r_W lam * 1 * M_v_val *
              volume.real (Metric.closedBall (0 : Vec3) (D.r_W lam))) / D.W_star lam))) := by
      positivity
    have hF_le : κ'_p * Real.log ℓ ≤ κ'_p * L := mul_le_mul_of_nonneg_left hlogℓ_le hκ'p.le
    have hmul := mul_le_mul hF_le hsum hsum_nn (by positivity)
    exact hmul.trans_eq (by dsimp only [K_tot]; ring)
  have hgrad_nn : 0 ≤ concreteMassCutoffGradBound (D.τ lam) (D.b_θ lam) (D.g_s lam) D.M₀
      (D.r_W lam) (D.W_star lam) (D.τ_w lam) (D.b lam) (D.g_w lam) (D.ρ lam)
      (D.W_star lam) (D.Mw_star lam) (κ'_p * Real.log ℓ) := by
    unfold concreteMassCutoffGradBound
    have hlogℓ_nn : 0 ≤ Real.log ℓ := Real.log_nonneg hℓ1
    positivity
  have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hgrad_nn hgrad_le 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hrhs_eq : (1 / 2 : ℝ) * (K_tot * ℓ ^ ((1 : ℝ) / 2) * L ^ 7) ^ 2 =
      ((D.t_star / 8) * (c_F * aBar α)) * (K_sq * L ^ 14) * ℓ := by
    have hsqℓ : (ℓ ^ ((1 : ℝ) / 2)) ^ 2 = ℓ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ0.le]; norm_num
    have hden_ne : (D.t_star / 8) * (c_F * aBar α) ≠ 0 :=
      (mul_pos (div_pos D.ht_pos (by norm_num)) hFen_c).ne'
    have hcancel_alg : ∀ (a b c d : ℝ), a ≠ 0 → b * c * d = a * (b / a * c) * d := by
      intro a b c d ha; field_simp [ha]
    dsimp only [K_sq]
    calc (1 / 2 : ℝ) * (K_tot * ℓ ^ ((1 : ℝ) / 2) * L ^ 7) ^ 2
        = ((1 / 2 : ℝ) * K_tot ^ 2) * L ^ 14 * (ℓ ^ ((1 : ℝ) / 2)) ^ 2 := by ring
      _ = ((1 / 2 : ℝ) * K_tot ^ 2) * L ^ 14 * ℓ := by rw [hsqℓ]
      _ = ((D.t_star / 8) * (c_F * aBar α)) *
            (((1 / 2 : ℝ) * K_tot ^ 2) / ((D.t_star / 8) * (c_F * aBar α)) * L ^ 14) * ℓ :=
          hcancel_alg _ _ _ _ hden_ne
  rw [hrhs_eq] at hsq
  have hℓ2_le5 : ℓ * ℓ ≤ ℓ ^ (5 : ℝ) := by
    have h1 : ℓ * ℓ = ℓ ^ (2 : ℝ) := by
      calc ℓ * ℓ = ℓ ^ (2 : ℕ) := (sq ℓ).symm
        _ = ℓ ^ (2 : ℝ) := (Real.rpow_natCast ℓ 2).symm
    rw [h1]; exact Real.rpow_le_rpow_of_exponent_le hℓ1 (by norm_num)
  have hc_pos : 0 < (D.t_star / 8) * (c_F * aBar α) :=
    mul_pos (div_pos D.ht_pos (by norm_num)) hFen_c
  unfold F_en
  calc _ ≤ ((D.t_star / 8) * (c_F * aBar α)) * (K_sq * L ^ 14) * ℓ := hsq
    _ ≤ ((D.t_star / 8) * (c_F * aBar α)) * ℓ * ℓ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKsq_le hc_pos.le) hℓ0.le
    _ = ((D.t_star / 8) * (c_F * aBar α)) * (ℓ * ℓ) := by ring
    _ ≤ ((D.t_star / 8) * (c_F * aBar α)) * ℓ ^ (5 : ℝ) :=
        mul_le_mul_of_nonneg_left hℓ2_le5 hc_pos.le
    _ = (D.t_star / 8) * (c_F * aBar α * ℓ ^ (5 : ℝ)) := by ring

private lemma concreteMassCutoffLBad_pointwise_bound
    {C_w C_rW C_ρ C_ac C_aw κ'_p c r_W w W_star b ρ Mw_star ℓ L : ℝ}
    (hCw0 : 0 < C_w) (hCrW0 : 0 < C_rW) (hCρ0 : 0 < C_ρ) (hCac0 : 0 < C_ac) (hCaw0 : 0 < C_aw)
    (hκ'p : 0 < κ'_p) (hc0 : 0 < c) (hℓ1 : 1 ≤ ℓ) (hlog1 : 1 ≤ L) (hlogℓ_le : Real.log ℓ ≤ L)
    (hb1 : 1 ≤ b) (hw_lo : C_w * ℓ ≤ w) (hw_lt : w < r_W) (hrW_hi : r_W ≤ C_rW * ℓ * L)
    (hρ0 : 0 < ρ) (hρ_hi : ρ ≤ C_ρ * ℓ * L) (hWs_lo : C_ac * ℓ ^ (3 : ℝ) ≤ W_star)
    (hMws0 : 0 < Mw_star) (hMwsb_lo : C_aw * ℓ ^ (3 : ℝ) ≤ Mw_star * b ^ 3) :
    let K_rW1 : ℝ := C_rW + 1
    let K_BW : ℝ := (smoothTransitionDerivBound / C_w) * Real.exp 1 *
      ((4 * Real.pi / 3) * K_rW1 ^ 3)
    let K_Xc : ℝ := Real.sqrt 3 * C_ac⁻¹ *
      ((C_rW * (smoothTransitionDerivBound / C_w) + 1) * Real.exp 1 *
        ((4 * Real.pi / 3) * K_rW1 ^ 3) +
        (smoothTransitionDerivBound / C_w) * Real.exp 1 *
        ((4 * Real.pi / 3) * K_rW1 ^ 3) * C_rW)
    let K_M : ℝ := 2 * smoothTransitionDerivBound * ((4 * Real.pi / 3) * C_ρ ^ 2) * (K_Xc + 1)
    let K_f : ℝ := κ'_p * ((smoothTransitionDerivBound / (2 * C_ac)) * K_BW +
      (smoothTransitionDerivBound / (2 * C_aw)) * K_M)
    concreteMassCutoffLBad c r_W w W_star b ρ W_star Mw_star (κ'_p * Real.log ℓ) ≤
      (3 / 2 : ℝ) * c * (K_f * ℓ⁻¹ * L ^ 7) ^ 2 := by
  intro K_rW1 K_BW K_Xc K_M K_f
  have hpi : 0 < Real.pi := Real.pi_pos
  have he1 : 0 < Real.exp 1 := Real.exp_pos 1
  have hst : 0 < smoothTransitionDerivBound := smoothTransitionDerivBound_pos
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le zero_lt_one hℓ1
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hlog1
  have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one hb1
  have hw0 : 0 < w := lt_of_lt_of_le (mul_pos hCw0 hℓ0) hw_lo
  have hrW0 : 0 < r_W := hw0.trans hw_lt
  have hWs0 : 0 < W_star := lt_of_lt_of_le (mul_pos hCac0 (Real.rpow_pos_of_pos hℓ0 _)) hWs_lo
  have hℓ3_eq : ℓ ^ (3 : ℕ) = ℓ ^ (3 : ℝ) := (Real.rpow_natCast ℓ 3).symm
  set VrW1 : ℝ := volume.real (Metric.closedBall (0 : Vec3) (r_W + 1))
  set Vρ : ℝ := volume.real (Metric.closedBall (0 : Vec3) ρ)
  have hVrW1_nn : 0 ≤ VrW1 := ENNReal.toReal_nonneg
  have hVρ_nn : 0 ≤ Vρ := ENNReal.toReal_nonneg
  have hKBW_nn : 0 ≤ K_BW := by dsimp only [K_BW, K_rW1]; positivity
  have hKXc_nn : 0 ≤ K_Xc := by dsimp only [K_Xc, K_rW1]; positivity
  have hKM_nn : 0 ≤ K_M := by dsimp only [K_M]; positivity
  have hVrW1_le : VrW1 ≤ ((4 * Real.pi / 3) * K_rW1 ^ 3) * (ℓ ^ 3 * L ^ 3) := by
    dsimp only [VrW1]
    rw [volume_real_closedBall_vec3 (by linarith)]
    have hr1 : r_W + 1 ≤ K_rW1 * (ℓ * L) := by
      have h1 : (1 : ℝ) ≤ ℓ * L := by nlinarith
      dsimp only [K_rW1]; linarith
    have h3 := pow_le_pow_left₀ (by linarith) hr1 3
    calc (4 * Real.pi / 3) * (r_W + 1) ^ 3 ≤ (4 * Real.pi / 3) * (K_rW1 * (ℓ * L)) ^ 3 :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = ((4 * Real.pi / 3) * K_rW1 ^ 3) * (ℓ ^ 3 * L ^ 3) := by ring
  have hMχ1_le : smoothTransitionDerivBound / w ≤ (smoothTransitionDerivBound / C_w) * ℓ⁻¹ := by
    refine (div_le_div_of_nonneg_left hst.le (mul_pos hCw0 hℓ0) hw_lo).trans_eq ?_
    field_simp [hCw0.ne', hℓ0.ne']
  set BW_val : ℝ := (smoothTransitionDerivBound / w) * Real.exp 1 * VrW1
  have hBW_nn : 0 ≤ BW_val := by dsimp only [BW_val]; positivity
  have hBW_le : BW_val ≤ K_BW * (ℓ ^ 2 * L ^ 3) := by
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_right hMχ1_le he1.le) hVrW1_le hVrW1_nn (by positivity)
    exact h1.trans_eq (by dsimp only [K_BW]; field_simp [hℓ0.ne'])
  set BXc_val : ℝ := Real.sqrt 3 * (W_star⁻¹ *
      ((r_W * (smoothTransitionDerivBound / w) + 1) * Real.exp 1 * VrW1 + BW_val * r_W))
  have hBXc_nn : 0 ≤ BXc_val := by dsimp only [BXc_val]; positivity
  have hBXc_le : BXc_val ≤ K_Xc * L ^ 4 := by
    have hinvW : W_star⁻¹ ≤ C_ac⁻¹ * ℓ ^ (-3 : ℝ) := by
      rw [Real.rpow_neg hℓ0.le, ← mul_inv]
      exact inv_anti₀ (mul_pos hCac0 (Real.rpow_pos_of_pos hℓ0 3)) hWs_lo
    have hrM : r_W * (smoothTransitionDerivBound / w) ≤
        C_rW * (smoothTransitionDerivBound / C_w) * L := by
      have h1 := mul_le_mul hrW_hi hMχ1_le (by positivity) (by positivity)
      exact h1.trans_eq (by field_simp [hℓ0.ne'])
    have ht1 : (r_W * (smoothTransitionDerivBound / w) + 1) * Real.exp 1 * VrW1 ≤
        ((C_rW * (smoothTransitionDerivBound / C_w) + 1) * Real.exp 1 *
          ((4 * Real.pi / 3) * K_rW1 ^ 3)) * (ℓ ^ 3 * L ^ 4) := by
      have h1 : r_W * (smoothTransitionDerivBound / w) + 1 ≤
          (C_rW * (smoothTransitionDerivBound / C_w) + 1) * L :=
        (add_le_add hrM hlog1).trans_eq (by ring)
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_right h1 he1.le) hVrW1_le hVrW1_nn (by positivity)
      exact h2.trans_eq (by ring)
    have ht2 : BW_val * r_W ≤
        ((smoothTransitionDerivBound / C_w) * Real.exp 1 *
          ((4 * Real.pi / 3) * K_rW1 ^ 3) * C_rW) * (ℓ ^ 3 * L ^ 4) := by
      have h1 := mul_le_mul hBW_le hrW_hi hrW0.le (by positivity)
      exact h1.trans_eq (by dsimp only [K_BW]; ring)
    have hsum := (add_le_add ht1 ht2).trans_eq (add_mul _ _ _).symm
    have h1 := mul_le_mul hinvW hsum (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg 3)
    refine h2.trans_eq ?_
    have hcancel : ℓ ^ (-3 : ℝ) * ℓ ^ 3 = 1 := by
      rw [hℓ3_eq, ← Real.rpow_add hℓ0]; norm_num
    dsimp only [K_Xc]
    calc _ = (Real.sqrt 3 * C_ac⁻¹ *
          ((C_rW * (smoothTransitionDerivBound / C_w) + 1) * Real.exp 1 *
              (4 * Real.pi / 3 * K_rW1 ^ 3) +
            smoothTransitionDerivBound / C_w * Real.exp 1 *
              (4 * Real.pi / 3 * K_rW1 ^ 3) * C_rW)) * (ℓ ^ (-3 : ℝ) * ℓ ^ 3) * L ^ 4 := by ring
      _ = _ := by rw [hcancel, mul_one]
  set Bf_val : ℝ := (κ'_p * Real.log ℓ) *
      ((smoothTransitionDerivBound / (2 * W_star)) * BW_val +
        (smoothTransitionDerivBound / (2 * Mw_star)) *
          ((b ^ 3)⁻¹ * (2 * smoothTransitionDerivBound / ρ) * Vρ * (BXc_val + 1)))
  have hBf_nn : 0 ≤ Bf_val := by
    have hlogℓ_nn : 0 ≤ Real.log ℓ := Real.log_nonneg hℓ1
    dsimp only [Bf_val]; positivity
  have hBf_le : Bf_val ≤ K_f * ℓ⁻¹ * L ^ 7 := by
    have hpow_m1 : ℓ ^ (-3 : ℝ) * ℓ ^ 2 = ℓ⁻¹ := by
      rw [← Real.rpow_natCast ℓ 2, ← Real.rpow_add hℓ0]
      have h2 : (-3 : ℝ) + ((2 : ℕ) : ℝ) = -1 := by norm_num
      rw [h2, Real.rpow_neg_one]
    have hterm1 : (smoothTransitionDerivBound / (2 * W_star)) * BW_val ≤
        (smoothTransitionDerivBound / (2 * C_ac)) * K_BW * ℓ⁻¹ * L ^ 6 := by
      have hdiv_W : smoothTransitionDerivBound / (2 * W_star) ≤
          smoothTransitionDerivBound / (2 * C_ac) * ℓ ^ (-3 : ℝ) := by
        refine (div_le_div_of_nonneg_left hst.le (by positivity)
          (mul_le_mul_of_nonneg_left hWs_lo zero_le_two)).trans_eq ?_
        rw [Real.rpow_neg hℓ0.le]; field_simp [hCac0.ne', (Real.rpow_pos_of_pos hℓ0 3).ne']
      have h1 := mul_le_mul hdiv_W hBW_le hBW_nn (by positivity)
      have hsimp : smoothTransitionDerivBound / (2 * C_ac) * ℓ ^ (-3 : ℝ) * (K_BW * (ℓ ^ 2 * L ^ 3)) =
          smoothTransitionDerivBound / (2 * C_ac) * K_BW * ℓ⁻¹ * L ^ 3 := by
        calc _ = smoothTransitionDerivBound / (2 * C_ac) * K_BW * (ℓ ^ (-3 : ℝ) * ℓ ^ 2) * L ^ 3 := by ring
          _ = _ := by rw [hpow_m1]
      rw [hsimp] at h1
      have hL36 : L ^ 3 ≤ L ^ 6 := pow_le_pow_right₀ hlog1 (by norm_num)
      exact h1.trans (mul_le_mul_of_nonneg_left hL36 (by positivity))
    have hterm2 : (smoothTransitionDerivBound / (2 * Mw_star)) *
        ((b ^ 3)⁻¹ * (2 * smoothTransitionDerivBound / ρ) * Vρ * (BXc_val + 1)) ≤
        (smoothTransitionDerivBound / (2 * C_aw)) * K_M * ℓ⁻¹ * L ^ 6 := by
      have hVρ_div : (2 * smoothTransitionDerivBound / ρ) * Vρ ≤
          (2 * smoothTransitionDerivBound * ((4 * Real.pi / 3) * C_ρ ^ 2)) * (ℓ ^ 2 * L ^ 2) := by
        dsimp only [Vρ]
        rw [volume_real_closedBall_vec3 hρ0.le]
        have hsimp : (2 * smoothTransitionDerivBound / ρ) * (4 * Real.pi / 3 * ρ ^ 3) =
            (2 * smoothTransitionDerivBound * (4 * Real.pi / 3)) * ρ ^ 2 := by
          field_simp [hρ0.ne']
        rw [hsimp]
        calc _ ≤ (2 * smoothTransitionDerivBound * (4 * Real.pi / 3)) * (C_ρ * ℓ * L) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0.le hρ_hi 2) (by positivity)
          _ = (2 * smoothTransitionDerivBound * (4 * Real.pi / 3 * C_ρ ^ 2)) * (ℓ ^ 2 * L ^ 2) := by ring
      have hBXc1 : BXc_val + 1 ≤ (K_Xc + 1) * L ^ 4 :=
        (add_le_add hBXc_le (one_le_pow₀ hlog1 (n := 4))).trans_eq (by ring)
      have hrew : (smoothTransitionDerivBound / (2 * Mw_star)) *
          ((b ^ 3)⁻¹ * (2 * smoothTransitionDerivBound / ρ) * Vρ * (BXc_val + 1)) =
          (smoothTransitionDerivBound / (2 * (Mw_star * b ^ 3))) *
            (((2 * smoothTransitionDerivBound / ρ) * Vρ) * (BXc_val + 1)) := by
        field_simp [hMws0.ne', hb0.ne', hρ0.ne']
      rw [hrew]
      have hdiv_M : smoothTransitionDerivBound / (2 * (Mw_star * b ^ 3)) ≤
          smoothTransitionDerivBound / (2 * C_aw) * ℓ ^ (-3 : ℝ) := by
        refine (div_le_div_of_nonneg_left hst.le (by positivity)
          (mul_le_mul_of_nonneg_left hMwsb_lo zero_le_two)).trans_eq ?_
        rw [Real.rpow_neg hℓ0.le]; field_simp [hCaw0.ne', (Real.rpow_pos_of_pos hℓ0 3).ne']
      have hinner := mul_le_mul hVρ_div hBXc1 (by positivity) (by positivity)
      have h1 := mul_le_mul hdiv_M hinner (by positivity) (by positivity)
      refine h1.trans_eq ?_
      dsimp only [K_M]
      calc _ = (smoothTransitionDerivBound / (2 * C_aw)) *
            (2 * smoothTransitionDerivBound * (4 * Real.pi / 3 * C_ρ ^ 2) * (K_Xc + 1)) *
            (ℓ ^ (-3 : ℝ) * ℓ ^ 2) * L ^ 6 := by ring
        _ = _ := by rw [hpow_m1]
    have hsum := add_le_add hterm1 hterm2
    have hF_le : κ'_p * Real.log ℓ ≤ κ'_p * L := mul_le_mul_of_nonneg_left hlogℓ_le hκ'p.le
    have hmul := mul_le_mul hF_le hsum (by positivity) (by positivity)
    exact hmul.trans_eq (by dsimp only [K_f]; ring)
  unfold concreteMassCutoffLBad
  change (3 / 2 : ℝ) * c * Bf_val ^ 2 ≤ _
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hBf_nn hBf_le 2) (mul_nonneg (by norm_num) hc0.le)

/-- Eventual polynomial bound on the Agmon translation-derivative bad-set prefactor:
`concreteMassCutoffLBad ... (κ'_p log ℓ) / (t_* F_en / 8) ≤ 1 · ℓ¹` (`C_SM = 1`, `D_SM = 1`).
Hence for `κ_p = 13`, `p_GR = 13 + 1 + 1 = 15`! -/
theorem ev_hLbad {κ'_p : ℝ} (hα : 0 < α) (hκ'p : 0 < κ'_p) :
    ∀ᶠ lam : ℝ in atTop,
      concreteMassCutoffLBad (kinCoeff lam) (D.r_W lam) (D.w lam) (D.W_star lam) (D.b lam)
        (D.ρ lam) (D.W_star lam) (D.Mw_star lam) (κ'_p * Real.log (locLen α lam)) /
        (D.t_star * D.F_en lam / 8) ≤ 1 * locLen α lam ^ (1 : ℝ) := by
  let F := D.toAsymptoticDesignFamily hα
  have hcf0 : 0 < c_F := by unfold c_F; have := F1_pos; positivity
  let K_rW1 : ℝ := F.C_rW + 1
  let K_BW : ℝ := (smoothTransitionDerivBound / F.C_w_lo) * Real.exp 1 *
    ((4 * Real.pi / 3) * K_rW1 ^ 3)
  let K_Xc : ℝ := Real.sqrt 3 * F.C_ac_lo⁻¹ *
    ((F.C_rW * (smoothTransitionDerivBound / F.C_w_lo) + 1) * Real.exp 1 *
      ((4 * Real.pi / 3) * K_rW1 ^ 3) +
      (smoothTransitionDerivBound / F.C_w_lo) * Real.exp 1 *
      ((4 * Real.pi / 3) * K_rW1 ^ 3) * F.C_rW)
  let K_M : ℝ := 2 * smoothTransitionDerivBound * ((4 * Real.pi / 3) * F.C_ρ ^ 2) * (K_Xc + 1)
  let K_f : ℝ := κ'_p * ((smoothTransitionDerivBound / (2 * F.C_ac_lo)) * K_BW +
    (smoothTransitionDerivBound / (2 * F.C_aw_lo)) * K_M)
  let K_bad : ℝ := ((3 / 2 : ℝ) * K_f ^ 2) / (D.t_star * c_F / 8)
  have hlog_ev := eventually_mul_log_pow_le_locLen (C := K_bad) hα 14
  have hℓ1_ev : ∀ᶠ lam : ℝ in atTop, 1 ≤ locLen α lam :=
    (tendsto_locLen_atTop hα).eventually (eventually_ge_atTop (1 : ℝ))
  have hlog1_ev : ∀ᶠ lam : ℝ in atTop, 1 ≤ Real.log lam :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))
  have hlogℓ_ev : ∀ᶠ lam : ℝ in atTop, Real.log (locLen α lam) ≤ Real.log lam := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), hℓ1_ev,
      (tendsto_locLen_atTop hα).eventually (eventually_ge_atTop (Real.exp (|Real.log (Real.pi * aBar α)|)))]
      with lam hlam1 hℓ1 hℓ_big
    have hlam0 : 0 < lam := zero_lt_one.trans hlam1
    rw [log_lam_eq_seven_log_locLen hα hlam0]
    have hlog_ge : |Real.log (Real.pi * aBar α)| ≤ Real.log (locLen α lam) := by
      have h1 := Real.log_le_log (Real.exp_pos _) hℓ_big
      rwa [Real.log_exp] at h1
    linarith [neg_abs_le (Real.log (Real.pi * aBar α)), Real.log_nonneg hℓ1]
  filter_upwards [F.ev_params, hlog_ev, hℓ1_ev, hlog1_ev, hlogℓ_ev, eventually_gt_atTop (1 : ℝ)]
    with lam hp hKbad_le hℓ1 hlog1 hlogℓ_le hlam1
  rcases hp with ⟨_, hb1, _, _, _, hw_lo, hw_lt, _, _, hrW_hi, hρ0, hρ_hi, _, _, _, _, _,
    hWs_lo, hMws0, hMwsb_lo⟩
  set ℓ := locLen α lam
  set L := Real.log lam
  have hlam0 : 0 < lam := zero_lt_one.trans hlam1
  have hℓ0 : 0 < ℓ := locLen_pos hα hlam0
  have hLbad_le : concreteMassCutoffLBad (kinCoeff lam) (D.r_W lam) (D.w lam) (D.W_star lam) (D.b lam)
      (D.ρ lam) (D.W_star lam) (D.Mw_star lam) (κ'_p * Real.log ℓ) ≤
      (3 / 2 : ℝ) * kinCoeff lam * (K_f * ℓ⁻¹ * L ^ 7) ^ 2 :=
    concreteMassCutoffLBad_pointwise_bound F.hCw_pos F.hCrW_pos F.hCρ_pos F.hCac_pos F.hCaw_pos
      hκ'p (kinCoeff_pos hlam0) hℓ1 hlog1 hlogℓ_le hb1 hw_lo hw_lt hrW_hi hρ0 hρ_hi hWs_lo hMws0
      hMwsb_lo
  have hc_eq : kinCoeff lam = aBar α * ℓ ^ (7 : ℝ) := (aBar_mul_locLen_pow_seven hα hlam0).symm
  have hden_pos : 0 < D.t_star * D.F_en lam / 8 := by
    unfold F_en; have := D.ht_pos; have := aBar_pos hα; positivity
  have hdiv := div_le_div_of_nonneg_right hLbad_le hden_pos.le
  have hsimp : (3 / 2 : ℝ) * kinCoeff lam * (K_f * ℓ⁻¹ * L ^ 7) ^ 2 / (D.t_star * D.F_en lam / 8) =
      K_bad * L ^ 14 := by
    rw [hc_eq]
    unfold F_en
    have hpow : ℓ ^ (7 : ℝ) * (ℓ⁻¹) ^ 2 = ℓ ^ (5 : ℝ) := by
      rw [inv_pow, ← Real.rpow_natCast ℓ 2, ← div_eq_mul_inv, ← Real.rpow_sub hℓ0]; norm_num
    have haBar0 : 0 < aBar α := aBar_pos hα
    have hℓ5_ne : ℓ ^ (5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hℓ0 5).ne'
    dsimp only [K_bad]
    calc (3 / 2 : ℝ) * (aBar α * ℓ ^ (7 : ℝ)) * (K_f * ℓ⁻¹ * L ^ 7) ^ 2 /
            (D.t_star * (c_F * aBar α * ℓ ^ (5 : ℝ)) / 8)
        = ((3 / 2 : ℝ) * K_f ^ 2 * L ^ 14 * aBar α * (ℓ ^ (7 : ℝ) * (ℓ⁻¹) ^ 2)) /
            ((D.t_star * c_F / 8) * aBar α * ℓ ^ (5 : ℝ)) := by ring
      _ = ((3 / 2 : ℝ) * K_f ^ 2 * L ^ 14 * aBar α * ℓ ^ (5 : ℝ)) /
            ((D.t_star * c_F / 8) * aBar α * ℓ ^ (5 : ℝ)) := by rw [hpow]
      _ = (3 / 2 : ℝ) * K_f ^ 2 / (D.t_star * c_F / 8) * L ^ 14 := by
            field_simp [haBar0.ne', hℓ5_ne, D.ht_pos.ne', hcf0.ne']
  rw [hsimp] at hdiv
  simpa only [one_mul, Real.rpow_one] using hdiv.trans hKbad_le

/-- Eventual energy upper bound `hE_upper` of `PhysicalMFBridge.paperII_prop_SM_asymptotic`,
discharged unconditionally from `PaperI.UpperBound.pfFiberComp_zero_upper_rate` for any
vanishing relative errors `ε₁(λ) → 0` and `c_BO(λ) / F_en(λ) → 0`. -/
theorem ev_hE_upper (hα : 0 < α) {ε₁ c_BO : ℝ → ℝ}
    (hε₁ : Tendsto ε₁ atTop (𝓝 0))
    (hcBO : Tendsto (fun lam => c_BO lam / D.F_en lam) atTop (𝓝 0)) :
    ∀ᶠ lam : ℝ in atTop, ∀ (hc : 0 < kinCoeff lam),
      infSpectrum (Statements.pfFiberComp (kinCoeff lam) Real.pi
        (Real.sqrt (4 * Real.pi * α)) hc Real.pi_pos 0).toPMap ≤
      (1 - ε₁ lam + D.t_star / 4) * D.F_en lam - c_BO lam -
        3 * Real.pi ^ 2 * kinCoeff lam / (D.n_e lam) ^ 2 := by
  have hℓ1_ev : ∀ᶠ lam : ℝ in atTop, 1 ≤ locLen α lam :=
    (tendsto_locLen_atTop hα).eventually (eventually_ge_atTop (1 : ℝ))
  have hup_ev : ∀ᶠ lam : ℝ in atTop, upperEps (locLen α lam) ≤ D.t_star / 16 :=
    (tendsto_upperEps.comp (tendsto_locLen_atTop hα)).eventually
      (Iic_mem_nhds (div_pos D.ht_pos (by norm_num)))
  have hε₁_ev : ∀ᶠ lam : ℝ in atTop, ε₁ lam ≤ D.t_star / 16 :=
    hε₁.eventually (Iic_mem_nhds (div_pos D.ht_pos (by norm_num)))
  have hcBO_ev : ∀ᶠ lam : ℝ in atTop, c_BO lam / D.F_en lam ≤ D.t_star / 16 :=
    hcBO.eventually (Iic_mem_nhds (div_pos D.ht_pos (by norm_num)))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hℓ1_ev, hup_ev, hε₁_ev, hcBO_ev] with
    lam hlam hℓ1 hup hε hcb hc
  set e : ℝ := Real.sqrt (4 * Real.pi * α)
  have he_pos : 0 < e := Real.sqrt_pos.2 (by positivity)
  have he_sq : e ^ 2 = aBar α := by unfold e aBar; exact Real.sq_sqrt (by positivity)
  have hell_eq : (kinCoeff lam / e ^ 2) ^ ((1 : ℝ) / 7) = locLen α lam :=
    paperI_ell_eq_locLen hα
  have hrate := pfFiberComp_zero_upper_rate hc he_pos.ne' (hell_eq.symm ▸ hℓ1)
  dsimp only at hrate
  rw [hell_eq, he_sq] at hrate
  have hFen_eq : c_F * aBar α * locLen α lam ^ (5 : ℕ) = D.F_en lam := by
    unfold F_en
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hFen_eq] at hrate
  have hFen_pos : 0 < D.F_en lam := by
    unfold F_en c_F; have := F1_pos; have := aBar_pos hα; have := Real.pi_pos
    have := locLen_pos hα hlam; positivity
  have hrate' : infSpectrum (Statements.pfFiberComp (kinCoeff lam) Real.pi e hc Real.pi_pos 0).toPMap ≤
      (1 + D.t_star / 16) * D.F_en lam := by
    have h1 : upperRateConst * locLen α lam ^ (-(1 / 2 : ℝ)) ≤ D.t_star / 16 := hup
    exact hrate.trans (mul_le_mul_of_nonneg_right (by linarith) hFen_pos.le)
  -- IMS error `3 π² c / n_e² ≤ (t_* / 16) F_en` from `n_e ≥ K_e ℓ`
  have hne_ge : D.K_e * locLen α lam ≤ D.n_e lam := by
    have hs0 : 0 < D.s lam := by unfold s s_nat; exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 2) (le_max_left _ _))
    have hke_ge : D.K_e * locLen α lam / (2 * D.s lam) ≤ (D.k_e lam : ℝ) := by
      have h1 : D.K_e * locLen α lam / (2 * D.s lam) ≤ (⌈D.K_e * locLen α lam / (2 * D.s lam)⌉₊ : ℝ) :=
        Nat.le_ceil _
      have h2 : (⌈D.K_e * locLen α lam / (2 * D.s lam)⌉₊ : ℝ) ≤ (D.k_e lam : ℝ) := by
        unfold k_e; exact_mod_cast le_max_right 1 _
      exact h1.trans h2
    have hmul := mul_le_mul_of_nonneg_right hke_ge (by positivity : 0 ≤ 2 * D.s lam)
    rw [div_mul_cancel₀ _ (by positivity)] at hmul
    refine hmul.trans_eq ?_
    unfold n_e s; push_cast; ring
  have hims_le : 3 * Real.pi ^ 2 * kinCoeff lam / (D.n_e lam) ^ 2 ≤ (D.t_star / 16) * D.F_en lam := by
    have hℓ0 : 0 < locLen α lam := locLen_pos hα hlam
    have hKe_ge : 4 * designKappaStar * Real.sqrt (3 * Real.pi ^ 2 / (D.t_star * F1)) ≤ D.K_e := by
      unfold K_e; linarith [le_max_right (1 : ℝ) (4 * designKappaStar * Real.sqrt (3 * Real.pi ^ 2 / (D.t_star * F1)) + 1)]
    have hKe_sq : 16 * designKappaStar ^ 2 * (3 * Real.pi ^ 2 / (D.t_star * F1)) ≤ D.K_e ^ 2 := by
      have h1 := pow_le_pow_left₀ (by have := designKappaStar_pos; positivity) hKe_ge 2
      have h2 : (4 * designKappaStar * Real.sqrt (3 * Real.pi ^ 2 / (D.t_star * F1))) ^ 2 =
          16 * designKappaStar ^ 2 * (3 * Real.pi ^ 2 / (D.t_star * F1)) := by
        have hnn : 0 ≤ 3 * Real.pi ^ 2 / (D.t_star * F1) := by
          have := D.ht_pos; have := F1_pos; positivity
        rw [mul_pow, mul_pow, Real.sq_sqrt hnn]; norm_num
      linarith
    have hne_sq : (D.K_e * locLen α lam) ^ 2 ≤ (D.n_e lam) ^ 2 :=
      pow_le_pow_left₀ (mul_pos D.K_e_pos hℓ0).le hne_ge 2
    have hdiv1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 3 * Real.pi ^ 2 * kinCoeff lam)
      (pow_pos (mul_pos D.K_e_pos hℓ0) 2) hne_sq
    have hdiv2 : 3 * Real.pi ^ 2 * kinCoeff lam / (D.K_e * locLen α lam) ^ 2 ≤
        (D.t_star / 16) * (kinCoeff lam * F1 / (designKappaStar * locLen α lam) ^ 2) := by
      rw [mul_pow, mul_pow]
      have hden1 : 0 < D.K_e ^ 2 * locLen α lam ^ 2 := by have := D.K_e_pos; positivity
      have hden2 : 0 < designKappaStar ^ 2 * locLen α lam ^ 2 := by have := designKappaStar_pos; positivity
      have hks0 : 0 < designKappaStar := designKappaStar_pos
      have hF1 : 0 < F1 := F1_pos
      have hmul_ke := mul_le_mul_of_nonneg_right hKe_sq (mul_nonneg D.ht_pos.le hF1.le)
      have hsimp_ke : 16 * designKappaStar ^ 2 * (3 * Real.pi ^ 2 / (D.t_star * F1)) * (D.t_star * F1) =
          16 * designKappaStar ^ 2 * (3 * Real.pi ^ 2) := by
        field_simp [D.ht_pos.ne', hF1.ne']
      rw [hsimp_ke] at hmul_ke
      rw [div_le_iff₀ hden1]
      have hrew : D.t_star / 16 * (kinCoeff lam * F1 / (designKappaStar ^ 2 * locLen α lam ^ 2)) *
            (D.K_e ^ 2 * locLen α lam ^ 2) =
          kinCoeff lam * (D.K_e ^ 2 * (D.t_star * F1)) / (16 * designKappaStar ^ 2) := by
        field_simp [hks0.ne', hℓ0.ne']
      rw [hrew, le_div_iff₀ (by positivity)]
      nlinarith [hc]
    rw [design_F_en_eq_c_F1_div_Rstar_sq hα hlam] at hdiv2
    exact hdiv1.trans hdiv2
  have hcBO_le : c_BO lam ≤ (D.t_star / 16) * D.F_en lam := (div_le_iff₀ hFen_pos).1 hcb
  have hε_mul : ε₁ lam * D.F_en lam ≤ (D.t_star / 16) * D.F_en lam :=
    mul_le_mul_of_nonneg_right hε hFen_pos.le
  linarith

end ConcreteDesign

end ConcretePaperIIDesign

/-! ### 3. End-to-End Reduction of `prop:SM`, Theorem B, and Corollary C -/

section MainReduction

/-- **Concrete Mass-Event Closure (`prop:SM`) on `R = R_loc + 2`**:
given a `ConcreteDesign α κ`, any vanishing relative errors `ε₁ → 0`, `c_BO / F_en → 0`,
the concrete box lower bound `hBox` at `(n_e, n'_e, t_star, F_en, ε₁, c_BO)`, and the
core window-edge bound `μ.real ℬ_θ_q ≤ ℓ⁻¹⁵` (at `R = R_loc + 2`), proves
`μ.real S_M_q ≤ ℓ⁻¹³` (at `R = R_loc + 2`) directly on `pfCompGroundState`! -/
theorem paperII_prop_SM_of_box_and_Btheta {α κ : ℝ} (hα : 0 < α) (hκ1 : κ < 1)
    (D : ConcreteDesign α κ) {ε₁ c_BO : ℝ → ℝ}
    (hε₁ : Tendsto ε₁ atTop (𝓝 0))
    (hcBO : Tendsto (fun lam => c_BO lam / D.F_en lam) atTop (𝓝 0))
    (hBox_ev : ∀ᶠ lam : ℝ in atTop,
      ∀ (hs : 0 < D.s lam) (hn : 0 < D.n_e lam) (hn' : 0 < D.n'_e lam),
        ∀ {ι : Type} (b_fb : HilbertBasis ι ℂ BallFieldSpace)
          (hb_fb : ∀ m : ι, ballFieldConj.IsReal (b_fb m))
          {N' : ℕ} (ψ : Fin N' → (Vec3 → ℂ))
          (hψ_cd : ∀ k : Fin N', ContDiff ℝ 1 (ψ k))
          (hψ_supp : ∀ k : Fin N', Function.support (ψ k) ⊆ closedCenteredCube (D.n_e lam))
          (Fb : Fin N' → (dGamma bandFreqOp).toPMap.domain),
          ((1 - ε₁ lam + D.t_star / 2) * D.F_en lam - c_BO lam) *
              ‖bandScalarTensorState ψ hψ_cd hψ_supp Fb‖ ^ 2 ≤
            ∫ q : QSpace ι,
              ((kinCoeff lam / 2) * ∑ μ : Fin 3,
                  ∫ x : Vec3, ‖bandScalarKinFiber b_fb hb_fb (D.n_e lam) hn
                    (-Real.sqrt (4 * Real.pi * α)) μ ψ Fb q x‖ ^ 2 ∂volume +
                ∫ x : Vec3,
                  ((D.t_star / 2) * D.F_en lam * (1 - concreteMassIndicatorXi0
                    (blockDivFreeProj (D.s lam) hs) (D.τ lam) (D.b_θ lam) (D.g_s lam)
                    (D.R_c lam) D.M₀ (D.r_W lam) (D.w lam) (D.W_star lam)
                    (D.τ_w lam) (D.b lam) (D.g_w lam) (D.ρ lam) (D.W_star lam) (D.Mw_star lam)
                    (cubeTranslateCLM (D.n'_e lam) hn' (D.R_loc lam) x
                      ((bandContField b_fb (D.n'_e lam) hn' :
                        QSpace ι → C(closedCenteredCube (D.n'_e lam), Vec3)) q)))) *
                    ‖bandScalarFiber b_fb hb_fb ψ Fb q x‖ ^ 2 ∂volume) ∂qMeasure ι +
            (⟪bandScalarTensorState ψ hψ_cd hψ_supp Fb,
              (liftConstOp 3 (dGamma bandFreqOp)).toPMap
                ⟨bandScalarTensorState ψ hψ_cd hψ_supp Fb,
                  (bandScalarTensorState_mem_bandBoxDomain ψ hψ_cd hψ_supp Fb).2.1⟩⟫_ℂ).re)
    (hBθ_15 : ∀ᶠ lam : ℝ in atTop, ∀ (hs : 0 < D.s lam) (hc : 0 < kinCoeff lam)
        (hR : 0 < D.R_loc lam + 2),
      let ψ₀ : PFFockSpace :=
        (pfCompGroundState (kinCoeff lam) Real.pi (Real.sqrt (4 * Real.pi * α)) hc Real.pi_pos :
          PFFockSpace)
      let μ := stateMeasure (reflectionConj 3) physRealBasis physRealBasis_isReal ψ₀
      let Aq := physFieldA Real.pi (D.R_loc lam + 2) Real.pi_pos hR
      μ.real {q | ∃ y : Vec3, D.r_near lam ≤ ‖y‖ ∧ ‖y‖ ≤ D.r_W lam + D.R_c lam ∧
        (blockDivFreeProj (D.s lam) hs).localFieldLevel (D.τ lam) (D.b_θ lam) y (Aq q) ≤ D.g_s lam} ≤
        locLen α lam ^ (-15 : ℝ)) :
    ∀ᶠ lam : ℝ in atTop, ∀ (hs : 0 < D.s lam) (hc : 0 < kinCoeff lam)
        (hR : 0 < D.R_loc lam + 2),
      let ψ₀ : PFFockSpace :=
        (pfCompGroundState (kinCoeff lam) Real.pi (Real.sqrt (4 * Real.pi * α)) hc Real.pi_pos :
          PFFockSpace)
      let μ := stateMeasure (reflectionConj 3) physRealBasis physRealBasis_isReal ψ₀
      let Aq := physFieldA Real.pi (D.R_loc lam + 2) Real.pi_pos hR
      let χ_W := coreWindow (D.r_W lam) (D.w lam)
      let φM := coreWeight (blockDivFreeProj (D.s lam) hs) (D.τ lam) (D.b_θ lam) (D.g_s lam)
        (D.R_c lam) D.M₀
      let X_c := coreLocator χ_W φM (D.W_star lam)
      μ.real {q | coreLocatorMass χ_W φM (Aq q) < 2 * D.W_star lam ∨
        levelKappaMass (windowProfile (D.ρ lam))
          (depInd (blockDivFreeProj (D.s lam) hs) (D.τ_w lam) (D.b lam) (D.g_w lam))
          (D.b lam) (X_c (Aq q)) (Aq q) < 2 * D.Mw_star lam} ≤
        locLen α lam ^ (-13 : ℝ) := by
  have hκp13 : (0 : ℝ) < 13 := by norm_num
  have hκ'p7 : ((13 + 1 : ℝ) / 2) = 7 := by norm_num
  have hSM_large := paperII_prop_SM_asymptotic (α := α) (C_SM := 1) (D_SM := 1) (κ_p := 13)
    hα zero_le_one hκp13
    (s := D.s) (c := kinCoeff) (e := fun _ => Real.sqrt (4 * Real.pi * α))
    (τ := D.τ) (b_θ := D.b_θ) (g_s := D.g_s) (R_c := D.R_c) (M₀ := fun _ => D.M₀)
    (r_W := D.r_W) (w := D.w) (a_c := D.W_star) (r_near := D.r_near)
    (τ_w := D.τ_w) (b := D.b) (g_w := D.g_w) (ρ := D.ρ)
    (W_star := D.W_star) (Mw_star := D.Mw_star)
    (R_loc := D.R_loc) (n_e := D.n_e) (n'_e := D.n'_e) (R := D.R_field)
    (F_en := D.F_en) (t_star := fun _ => D.t_star) (ε₁ := ε₁) (c_BO := c_BO)
    (fun lam hs => blockDivFreeProj (D.s lam) hs)
    (by
      filter_upwards [D.ev_geom hα, hBox_ev, D.ev_hE_upper hα hε₁ hcBO,
        D.ev_hγ_small hα hκ1 (show (0 : ℝ) < 7 by norm_num),
        D.ev_hLbad hα (show (0 : ℝ) < 7 by norm_num), hBθ_15]
        with lam hgeom hBox hEup hγ hLbad hB15
      rcases hgeom with ⟨hs, hc, hn, hn', hRf, hτ, hbθ, hgs, hRc, hM₀, hw, hw_lt, hWs, hrnear,
        hdes, hτw, hb, hgw, hρ, hMws, hRloc_nn, hRloc1, hRloc2, hle, hRc1, hRad, hFen, hRf2⟩
      have hRsmall : 0 < D.R_loc lam + 2 := by linarith
      refine ⟨hs, hc, hn, hn', hRf, hτ, hbθ, hgs, hRc, hM₀, hw, hw_lt, hWs, hrnear, hdes,
        hτw, hb, hgw, hρ, hWs, hMws, le_rfl, hRloc_nn, hRloc1, hRloc2, hle, hRc1, hRad,
        hFen, D.ht_pos, hBox hs hn hn', hEup hc, ?_, ?_, ?_⟩
      · simpa only [hκ'p7] using hγ
      · simpa only [hκ'p7] using hLbad
      · have h15_eq : -(13 + max (0 : ℝ) 1 + 1) = (-15 : ℝ) := by norm_num
        rw [h15_eq]
        have hrad := stateMeasure_Btheta_eq_of_radius (blockDivFreeProj (D.s lam) hs)
          (g_s := D.g_s lam) (r_near := D.r_near lam)
          hτ hbθ hRloc_nn hRloc1 hRf hRsmall (by linarith) (by linarith)
          (pfCompGroundState (kinCoeff lam) Real.pi (Real.sqrt (4 * Real.pi * α)) hc Real.pi_pos :
            FockSpace (TransversePhotonSpace 3))
        dsimp only at hrad
        rw [hrad]
        exact hB15 hs hc hRsmall)
  filter_upwards [hSM_large, D.ev_geom hα] with lam hSM hgeom hs hc hRsmall
  rcases hgeom with ⟨_, _, _, _, hRf, hτ, hbθ, hgs, hRc, hM₀, hw, hw_lt, hWs, _, _, hτw, hb, _, hρ, _,
    hRloc_nn, hRloc1, hRloc2, _, _, _, _, hRf2⟩
  have hrW : 0 < D.r_W lam := hw.trans hw_lt
  have hφ_c : ∀ A, Continuous (fun Y =>
      coreWeight (blockDivFreeProj (D.s lam) hs) (D.τ lam) (D.b_θ lam) (D.g_s lam) (D.R_c lam) D.M₀ Y A) :=
    fun A => (phiWeight_contDiff D.M₀ (n := 0)).continuous.comp
      (continuous_uncurry_left_m
        (continuous_coreBallMass_prod (blockDivFreeProj (D.s lam) hs) hτ hbθ (D.g_s lam) (D.R_c lam)) A)
  have hM_v_nn : 0 ≤ Real.sqrt (2 * Real.exp 1 ^ 2 + 2 * Real.exp (4 * D.M₀) *
      (smoothTransitionDerivBound / D.M₀) ^ 2) *
    (Real.sqrt (chiDerivConst / (D.g_s lam) ^ 2) *
      Real.sqrt (2 * D.τ lam / (Real.exp 1 * (D.b_θ lam) ^ 3))) := by positivity
  have hXc_cont : Continuous (coreLocator (coreWindow (D.r_W lam) (D.w lam))
      (coreWeight (blockDivFreeProj (D.s lam) hs) (D.τ lam) (D.b_θ lam) (D.g_s lam) (D.R_c lam) D.M₀)
      (D.W_star lam)) := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp
      (continuous_pi fun ν => ?_)
    exact (contDiff1_coreLocator_coord hrW hWs zero_le_one hM_v_nn
      (coreWindow_contDiff hw hw_lt (n := 0)).continuous
      (fun Y => (coreWindow_mem_Icc (D.r_W lam) (D.w lam) Y).1)
      (fun Y => (coreWindow_mem_Icc (D.r_W lam) (D.w lam) Y).2)
      (fun Y hY => coreWindow_eq_zero hw hY.le)
      (fun Y A => (coreWeight_range (blockDivFreeProj (D.s lam) hs) hτ hbθ hRc Y A).1)
      hφ_c
      (fun Y A => hasFDerivAt_coreWeight (blockDivFreeProj (D.s lam) hs) hτ hbθ hgs (D.R_c lam) D.M₀ Y A)
      (fun A => continuous_uncurry_left_m
        (continuous_coreWeightGrad_prod (blockDivFreeProj (D.s lam) hs) hτ hbθ hgs (D.R_c lam) D.M₀) A)
      (fun Y => continuous_uncurry_right_m
        (continuous_coreWeightGrad_prod (blockDivFreeProj (D.s lam) hs) hτ hbθ hgs (D.R_c lam) D.M₀) Y)
      (fun Y A => norm_coreWeightGrad_le (blockDivFreeProj (D.s lam) hs) hτ hbθ hgs hRc hM₀ Y A)
      ν).1.continuous
  have hrad := stateMeasure_SM_eq_of_radius (blockDivFreeProj (D.s lam) hs)
    (g_w := D.g_w lam) (W_star := D.W_star lam) (Mw_star := D.Mw_star lam)
    hτ hbθ hRc hw hw_lt hWs hτw hb hρ hRloc_nn hRloc1 hRloc2 hRsmall hRf
    (by linarith) (by linarith) hXc_cont
    (pfCompGroundState (kinCoeff lam) Real.pi (Real.sqrt (4 * Real.pi * α)) hc Real.pi_pos :
      FockSpace (TransversePhotonSpace 3))
  dsimp only at hrad ⊢
  rw [hrad]
  exact hSM hc hs hRf

/-- **Master Reduction of Paper II Theorem B (`thm:main`) and Corollary C (`cor:LL`)** on
`Statements.Model.h_ratio` & `Statements.Model.iotaPF`:
given for every `κ ∈ (0, 1)` a choice of `ConcreteDesign α κ` satisfying:
1. the concrete box lower bound `hBox` for some `ε₁ → 0`, `c_BO / F_en → 0`,
2. the concrete core window-edge bound `μ.real ℬ_θ_q ≤ ℓ⁻¹⁵` (`prop:events`), and
3. the concrete shell bound `μ.real Γ'_ρ_q ≤ ℓ⁻¹³` (`prop:shell`),
produces ALL conclusions of Theorem B and Corollary C unconditionally! -/
theorem paperII_theorem_B_and_C_of_box_and_surgery {α : ℝ} (hα : 0 < α)
    (hinputs : ∀ κ : ℝ, 0 < κ → κ < 1 →
      ∃ (D : ConcreteDesign α κ) (ε₁ c_BO : ℝ → ℝ),
        Tendsto ε₁ atTop (𝓝 0) ∧
        Tendsto (fun lam => c_BO lam / D.F_en lam) atTop (𝓝 0) ∧
        (∀ᶠ lam : ℝ in atTop,
          ∀ (hs : 0 < D.s lam) (hn : 0 < D.n_e lam) (hn' : 0 < D.n'_e lam),
            ∀ {ι : Type} (b_fb : HilbertBasis ι ℂ BallFieldSpace)
              (hb_fb : ∀ m : ι, ballFieldConj.IsReal (b_fb m))
              {N' : ℕ} (ψ : Fin N' → (Vec3 → ℂ))
              (hψ_cd : ∀ k : Fin N', ContDiff ℝ 1 (ψ k))
              (hψ_supp : ∀ k : Fin N', Function.support (ψ k) ⊆ closedCenteredCube (D.n_e lam))
              (Fb : Fin N' → (dGamma bandFreqOp).toPMap.domain),
              ((1 - ε₁ lam + D.t_star / 2) * D.F_en lam - c_BO lam) *
                  ‖bandScalarTensorState ψ hψ_cd hψ_supp Fb‖ ^ 2 ≤
                ∫ q : QSpace ι,
                  ((kinCoeff lam / 2) * ∑ μ : Fin 3,
                      ∫ x : Vec3, ‖bandScalarKinFiber b_fb hb_fb (D.n_e lam) hn
                        (-Real.sqrt (4 * Real.pi * α)) μ ψ Fb q x‖ ^ 2 ∂volume +
                    ∫ x : Vec3,
                      ((D.t_star / 2) * D.F_en lam * (1 - concreteMassIndicatorXi0
                        (blockDivFreeProj (D.s lam) hs) (D.τ lam) (D.b_θ lam) (D.g_s lam)
                        (D.R_c lam) D.M₀ (D.r_W lam) (D.w lam) (D.W_star lam)
                        (D.τ_w lam) (D.b lam) (D.g_w lam) (D.ρ lam) (D.W_star lam) (D.Mw_star lam)
                        (cubeTranslateCLM (D.n'_e lam) hn' (D.R_loc lam) x
                          ((bandContField b_fb (D.n'_e lam) hn' :
                            QSpace ι → C(closedCenteredCube (D.n'_e lam), Vec3)) q)))) *
                        ‖bandScalarFiber b_fb hb_fb ψ Fb q x‖ ^ 2 ∂volume) ∂qMeasure ι +
                (⟪bandScalarTensorState ψ hψ_cd hψ_supp Fb,
                  (liftConstOp 3 (dGamma bandFreqOp)).toPMap
                    ⟨bandScalarTensorState ψ hψ_cd hψ_supp Fb,
                      (bandScalarTensorState_mem_bandBoxDomain ψ hψ_cd hψ_supp Fb).2.1⟩⟫_ℂ).re) ∧
        (∀ᶠ lam : ℝ in atTop, ∀ (hs : 0 < D.s lam) (hc : 0 < kinCoeff lam)
            (hR : 0 < D.R_loc lam + 2),
          let ψ₀ : PFFockSpace :=
            (pfCompGroundState (kinCoeff lam) Real.pi (Real.sqrt (4 * Real.pi * α)) hc Real.pi_pos :
              PFFockSpace)
          let μ := stateMeasure (reflectionConj 3) physRealBasis physRealBasis_isReal ψ₀
          let Aq := physFieldA Real.pi (D.R_loc lam + 2) Real.pi_pos hR
          μ.real {q | ∃ y : Vec3, D.r_near lam ≤ ‖y‖ ∧ ‖y‖ ≤ D.r_W lam + D.R_c lam ∧
            (blockDivFreeProj (D.s lam) hs).localFieldLevel (D.τ lam) (D.b_θ lam) y (Aq q) ≤
              D.g_s lam} ≤ locLen α lam ^ (-15 : ℝ)) ∧
        (∀ᶠ lam : ℝ in atTop, ∀ (hs : 0 < D.s lam) (hc : 0 < kinCoeff lam)
            (hR : 0 < D.R_loc lam + 2),
          let ψ₀ : PFFockSpace :=
            (pfCompGroundState (kinCoeff lam) Real.pi (Real.sqrt (4 * Real.pi * α)) hc Real.pi_pos :
              PFFockSpace)
          let μ := stateMeasure (reflectionConj 3) physRealBasis physRealBasis_isReal ψ₀
          let Aq := physFieldA Real.pi (D.R_loc lam + 2) Real.pi_pos hR
          let X_c := coreLocator (coreWindow (D.r_W lam) (D.w lam))
            (coreWeight (blockDivFreeProj (D.s lam) hs) (D.τ lam) (D.b_θ lam) (D.g_s lam)
              (D.R_c lam) D.M₀) (D.W_star lam)
          μ.real {q | ∃ Y : Vec3, D.ρ lam / 2 ≤ ‖Y - X_c (Aq q)‖ ∧ ‖Y - X_c (Aq q)‖ ≤ D.ρ lam ∧
            (blockDivFreeProj (D.s lam) hs).localFieldLevel (D.τ_w lam) (D.b lam) Y (Aq q) <
              D.g_w lam} ≤ locLen α lam ^ (-13 : ℝ))) :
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
  exact paperII_theorem_B_and_C_of_rare_events hα (fun κ hκ0 hκ1 => by
    obtain ⟨D, ε₁, c_BO, hε₁, hcBO, hBox, hB15, hΓ13⟩ := hinputs κ hκ0 hκ1
    refine ⟨D.toAsymptoticDesignFamily hα, ?_⟩
    have hSM := paperII_prop_SM_of_box_and_Btheta hα hκ1 D hε₁ hcBO hBox hB15
    filter_upwards [hSM, hB15, hΓ13,
      (tendsto_locLen_atTop hα).eventually (eventually_ge_atTop (1 : ℝ))] with
      lam hS hB hG hℓ1 hlam hs hR
    have hc : 0 < kinCoeff lam := kinCoeff_pos hlam
    exact ⟨hS hs hc hR,
      (hB hs hc hR).trans (Real.rpow_le_rpow_of_exponent_le hℓ1 (by norm_num)),
      hG hs hc hR⟩)

end MainReduction

end PauliFierzUV.PaperII.PartII
