import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import PauliFierzUV.PaperI.QSpaceForm
import PauliFierzUV.PaperI.ConfigBO
import PauliFierzUV.PaperI.ModelAndScaling
import PauliFierzUV.PaperI.Localization
import PauliFierzUV.PaperII.Model.CitedFacts
import PauliFierzUV.PaperII.PartII.PhysicalChannel
import PauliFierzUV.PaperII.PartII.MassLocalization
import PauliFierzUV.PaperII.PartII.LevelKappaEstimator
import PauliFierzUV.PaperII.PartII.ShellAndEdgeAssembly
import PauliFierzUV.PaperII.PartII.ConcreteBoostEst

/-!
# Paper II, Part II: Concrete Physical Mean-Field Bridge (`lem:Wpm`, `prop:MF`, `lem:avg`, `prop:SM`)

This module bridges the continuum Pauli–Fierz Q-space and configuration-space mean-field tools of
Paper I (`PaperI.{QSpaceForm,ConfigBO,ModelAndScaling,Localization}`) with the concrete physical
Q-space channel and ground-state measure of Paper II (`PaperII.Model.CitedFacts`,
`PaperII.PartII.{PhysicalChannel,LevelKappaEstimator,CoreAssembly,BlockDeficit,MassLocalization,ShellAndEdgeAssembly}`):

1. **Sharp-cutoff congruence & exact Q-space law bridge (`bandContField` ↔ `physFieldA`)**:
   - Exact a.e. coincidence of `PaperI.bandCouplingData` and `PaperII.PartI.pfSharpCutoffData π`,
     identifying their `fullForm` and `fullHamiltonian`.
   - Continuous cube-to-`RealFieldL2` embedding (`cubeTranslateCLM`), `L²`-to-`L^∞` Lipschitz
     transfer, and exact pushforward law identity on `RealFieldL2` between `bandContField`
     (under `bandFockToQSpace`) and `physFieldA` (under `stateMeasure`) via
     `wisEquiv_expField_real_coeFn` and `Measure.ext_of_charFun`.
2. **Concrete Lemma F.1 (`lem:Wpm`)**:
   - Form-level and ground-energy `(W±)` inequalities on `C(closedCenteredCube n'_e, Vec3)` for
     `h̃[a] = (c/2) (p + e a)² + t' F (1 - Ξ(x, a)) + σ` with `C'_W = (c/2) e² + (t' F L_Ξ)² / (4 σ)`,
     automatic `L^∞` Lipschitz bound from `RealFieldL2`-Lipschitz functionals, and periodization
     spectral transfer (`δ → 0+`).
3. **Concrete Proposition 7.7 (`prop:MF(a)–(c)`), Lemma 11.3 (`lem:avg`), and Fiber Inequality (`eq:630P`)**:
   - Torus configuration-wise Born–Oppenheimer lower bounds (`prop:MF(a)–(c)`) and `[0, s)^3`-averaged
     deficit volume bounds (`lem:avg`) directly on `PaperI.ConfigBO`.
   - Complete proof of the fiber operator inequality `eq:630P` on `partIIFiberHamiltonian c (-e) hc 0`
     (`Statements.pfFiberComp c π e`) via `lem:Wpm` + `QSpaceForm` + continuous IMS localization
     (`PaperI.Localization`) + `fullHamiltonian_hasCore` + `PhysicalChannel.fullHamiltonian_wavePacket_fiber_lower`.
4. **Concrete Mass-Cutoff `InClassC` Calculus & Proposition 11.6 (`prop:massloc`)**:
   - `ContDiff ℝ 1`, `DependsOnBall`, `C^{1,1}` translation derivatives (vanishing outside `Γ'_R`),
     explicit carré du champ bounds, and `InClassC` membership for `f = F_max (1 - Σ₂)` on
     `physFieldChannel`.
5. **Concrete Proposition 7.5 / 11.7 (`prop:SM` / `prop:SMexpl`) on `pfCompGroundState`**:
   - Finite-`λ` and asymptotic `P_{ψ₀}(S_M) ≤ ℓ^{-κ_p}` bounds directly on the canonical ground state
     `pfCompGroundState` and `stateMeasure (reflectionConj 3) physRealBasis physRealBasis_isReal`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped InnerProductSpace BigOperators ComplexConjugate ENNReal NNReal LinearPMap

namespace PauliFierzUV.PaperII.PartII

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Analysis.Fourier
open PauliFierzUV.Foundations.Operators
open PauliFierzUV.Foundations.Fock
open PauliFierzUV.Foundations.Gaussian
open PauliFierzUV.Foundations.MinimalCoupling
open PauliFierzUV.PaperI
open PauliFierzUV.PaperII

/-! ### Section 1: Sharp-Cutoff Congruence, Cube-to-`L²` Embedding, and Q-Space Law Bridge -/

section QSpaceLawBridge

private lemma sqrt_two_pi_cube_eq :
    Real.sqrt (2 * Real.pi) ^ 3 = Real.sqrt ((2 * Real.pi) ^ 3) := by
  have h0 : 0 ≤ 2 * Real.pi := Real.two_pi_pos.le
  rw [pow_three, pow_three, Real.sqrt_mul h0, Real.sqrt_mul h0]

/-! #### 1.1 Congruence between `PaperI.bandCouplingData` and `PaperII.PartI.pfSharpCutoffData π` -/

/-- `PaperI.bandCouplingData` (`|k| < π`) and `PaperII.PartI.pfSharpCutoffData π` (`|k| ≤ π`)
have a.e.-equal form factors on `ℝ³` (differing only on the measure-zero sphere `{‖k‖ = π}`). -/
theorem bandFormFactor_ae_eq_pfSharpCutoffData :
    bandCouplingData.formFactor =ᵐ[volume]
      (PartI.pfSharpCutoffData Real.pi Real.pi_pos).formFactor := by
  have hzero : volume {k : Vec3 | ‖k‖ = Real.pi} = 0 := by
    have hs : {k : Vec3 | ‖k‖ = Real.pi} = Metric.sphere (0 : Vec3) Real.pi := by
      ext k; simp
    rw [hs]
    exact Measure.addHaar_sphere volume (0 : Vec3) Real.pi
  have hae : ∀ᵐ k : Vec3 ∂volume, ‖k‖ ≠ Real.pi := by
    rw [ae_iff]
    simpa only [not_not] using hzero
  filter_upwards [hae] with k hk
  change bandFormFactor k =
    if ‖k‖ ≤ Real.pi then (((Real.sqrt ((2 * Real.pi) ^ 3))⁻¹ : ℝ) : ℂ) else 0
  unfold bandFormFactor
  by_cases hlt : ‖k‖ < Real.pi
  · rw [ite_eq_left hlt, ite_eq_left hlt.le, sqrt_two_pi_cube_eq]
  · have hnotle : ¬ ‖k‖ ≤ Real.pi := fun hle => hlt (lt_of_le_of_ne hle hk)
    rw [ite_eq_right hlt, ite_eq_right hnotle]

/-- Exact equality of `fullForm` for `bandCouplingData` and `pfSharpCutoffData π`. -/
theorem fullForm_bandCouplingData_eq_pfSharpCutoffData (c e κ : ℝ) (hc : 0 < c) (hκ : 0 < κ) :
    fullForm bandCouplingData c e κ hc hκ =
      fullForm (PartI.pfSharpCutoffData Real.pi Real.pi_pos) c e κ hc hκ :=
  fullForm_congr_formFactor bandFormFactor_ae_eq_pfSharpCutoffData c e κ hc hκ

/-- Exact equality of `fullHamiltonian` for `bandCouplingData` and `partIIFullHamiltonian`. -/
theorem fullHamiltonian_bandCouplingData_eq_partII (c e : ℝ) (hc : 0 < c) :
    fullHamiltonian bandCouplingData c e 1 hc zero_lt_one =
      partIIFullHamiltonian c e hc :=
  fullHamiltonian_congr_formFactor bandFormFactor_ae_eq_pfSharpCutoffData c e 1 hc zero_lt_one

/-- Exact equality of `fullForm` for `bandCouplingData` and `partIIFullHamiltonian` (`κ = 1`). -/
theorem fullForm_bandCouplingData_eq_partII (c e : ℝ) (hc : 0 < c) :
    fullForm bandCouplingData c e 1 hc zero_lt_one =
      fullForm (PartI.pfSharpCutoffData Real.pi Real.pi_pos) c e 1 hc zero_lt_one :=
  fullForm_bandCouplingData_eq_pfSharpCutoffData c e 1 hc zero_lt_one

/-! #### 1.2 Cube Geometry, Continuous-to-`RealFieldL2` Embedding, and Lipschitz Transfer -/

lemma closedBall_subset_closedCenteredCube {R n' : ℝ} (h : 2 * R ≤ n') :
    Metric.closedBall (0 : Vec3) R ⊆ closedCenteredCube n' := by
  intro y hy
  rw [mem_closedCenteredCube_iff]
  intro i
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  have hcoord : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
  have habs : |y i| ≤ n' / 2 := hcoord.trans (hy.trans (by linarith))
  have h1 := abs_le.1 habs
  exact ⟨by linarith [h1.1], h1.2⟩

lemma add_mem_closedCenteredCube_of_cube_ball {n_e ρ n'_e : ℝ}
    (hle : n_e + 2 * ρ ≤ n'_e) {x y : Vec3}
    (hx : x ∈ closedCenteredCube n_e) (hy : y ∈ Metric.closedBall (0 : Vec3) ρ) :
    x + y ∈ closedCenteredCube n'_e := by
  rw [mem_closedCenteredCube_iff] at hx ⊢
  intro i
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  have hxi : |x i| ≤ n_e / 2 := abs_le.2 ⟨by linarith [(hx i).1], (hx i).2⟩
  have hyi : |y i| ≤ ρ := (show |y i| ≤ ‖y‖ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i).trans hy
  have habs : |(x + y) i| ≤ n'_e / 2 := by
    rw [PiLp.add_apply]
    calc |x i + y i| ≤ |x i| + |y i| := abs_add_le _ _
      _ ≤ n_e / 2 + ρ := add_le_add hxi hyi
      _ ≤ n'_e / 2 := by linarith
  have h1 := abs_le.1 habs
  exact ⟨by linarith [h1.1], h1.2⟩

lemma mem_closedBall_of_mem_closedCenteredCube {n_e : ℝ} {x : Vec3}
    (hx : x ∈ closedCenteredCube n_e) :
    ‖x‖ ≤ Real.sqrt 3 * (n_e / 2) := by
  rw [mem_closedCenteredCube_iff] at hx
  have hnn : 0 ≤ n_e / 2 := by
    have h0 := hx 0; linarith [h0.1, h0.2]
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt 3 * (n_e / 2)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, mul_pow, Real.sq_sqrt (by norm_num)]
    have hc : ∀ i : Fin 3, ‖x i‖ ^ 2 ≤ (n_e / 2) ^ 2 := fun i => by
      have hi : |x i| ≤ n_e / 2 := abs_le.2 ⟨by linarith [(hx i).1], (hx i).2⟩
      simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi 2
    linarith [hc 0, hc 1, hc 2]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hnn)).1 hsq

/-- Raw ball-truncated shifted cube field `y ↦ 1_{closedBall 0 ρ}(y) · a(clampCube (x + y))`. -/
def cubeTranslateFun (n'_e : ℝ) (hn' : 0 < n'_e) (ρ : ℝ) (x : Vec3)
    (a : C(closedCenteredCube n'_e, Vec3)) (y : Vec3) : Vec3 :=
  (Metric.closedBall (0 : Vec3) ρ).indicator (fun z => a (clampCube n'_e hn' (x + z))) y

lemma cubeTranslateFun_memLp (n'_e : ℝ) (hn' : 0 < n'_e) (ρ : ℝ) (x : Vec3)
    (a : C(closedCenteredCube n'_e, Vec3)) :
    MemLp (cubeTranslateFun n'_e hn' ρ x a) 2 (volume : Measure Vec3) := by
  have hcont : Continuous (fun z : Vec3 => a (clampCube n'_e hn' (x + z))) :=
    a.continuous.comp ((continuous_clampCube n'_e hn').comp (continuous_const.add continuous_id))
  have hmeas : AEStronglyMeasurable (cubeTranslateFun n'_e hn' ρ x a) volume :=
    hcont.aestronglyMeasurable.indicator measurableSet_closedBall
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hdom : IntegrableOn (fun _ : Vec3 => ‖a‖ ^ 2) (Metric.closedBall (0 : Vec3) ρ) volume :=
    integrableOn_const (measure_closedBall_lt_top (x := (0 : Vec3)) (r := ρ)).ne
  refine (hdom.integrable_indicator measurableSet_closedBall).mono' (hmeas.norm.pow 2)
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hy : y ∈ Metric.closedBall (0 : Vec3) ρ
  · simp only [cubeTranslateFun, Set.indicator_of_mem hy]
    exact pow_le_pow_left₀ (norm_nonneg _) (a.norm_coe_le_norm _) 2
  · simp [cubeTranslateFun, Set.indicator_of_notMem hy]

private lemma lp_norm_sq_eq_integral {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : Lp E 2 μ) :
    ‖f‖ ^ 2 = ∫ x : X, ‖(f : X → E) x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x => real_inner_self_eq_norm_sq _)

lemma norm_cubeTranslateFun_toLp_le (n'_e : ℝ) (hn' : 0 < n'_e) (ρ : ℝ) (x : Vec3)
    (a : C(closedCenteredCube n'_e, Vec3)) :
    ‖(cubeTranslateFun_memLp n'_e hn' ρ x a).toLp (cubeTranslateFun n'_e hn' ρ x a)‖ ≤
      Real.sqrt (volume.real (Metric.closedBall (0 : Vec3) ρ)) * ‖a‖ := by
  have hvol_nn : 0 ≤ volume.real (Metric.closedBall (0 : Vec3) ρ) := ENNReal.toReal_nonneg
  have hsq : ‖(cubeTranslateFun_memLp n'_e hn' ρ x a).toLp (cubeTranslateFun n'_e hn' ρ x a)‖ ^ 2 ≤
      (Real.sqrt (volume.real (Metric.closedBall (0 : Vec3) ρ)) * ‖a‖) ^ 2 := by
    rw [lp_norm_sq_eq_integral, mul_pow, Real.sq_sqrt hvol_nn]
    have hcongr : ∫ y : Vec3, ‖((cubeTranslateFun_memLp n'_e hn' ρ x a).toLp
          (cubeTranslateFun n'_e hn' ρ x a) : Vec3 → Vec3) y‖ ^ 2 ∂volume =
        ∫ y : Vec3, ‖cubeTranslateFun n'_e hn' ρ x a y‖ ^ 2 ∂volume :=
      integral_congr_ae ((cubeTranslateFun_memLp n'_e hn' ρ x a).coeFn_toLp.mono fun y hy => by
        dsimp only; rw [hy])
    rw [hcongr]
    have hdom : IntegrableOn (fun _ : Vec3 => ‖a‖ ^ 2) (Metric.closedBall (0 : Vec3) ρ) volume :=
      integrableOn_const (measure_closedBall_lt_top (x := (0 : Vec3)) (r := ρ)).ne
    have hle : ∫ y : Vec3, ‖cubeTranslateFun n'_e hn' ρ x a y‖ ^ 2 ∂volume ≤
        ∫ y : Vec3, (Metric.closedBall (0 : Vec3) ρ).indicator (fun _ => ‖a‖ ^ 2) y ∂volume := by
      refine integral_mono ((cubeTranslateFun_memLp n'_e hn' ρ x a).norm.integrable_sq)
        (hdom.integrable_indicator measurableSet_closedBall) fun y => ?_
      by_cases hy : y ∈ Metric.closedBall (0 : Vec3) ρ
      · simp only [cubeTranslateFun, Set.indicator_of_mem hy]
        exact pow_le_pow_left₀ (norm_nonneg _) (a.norm_coe_le_norm _) 2
      · simp [cubeTranslateFun, Set.indicator_of_notMem hy]
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul] at hle
    exact hle
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg a))).1 hsq

/-- Continuous real-linear map `C(closedCenteredCube n'_e, Vec3) →L[ℝ] RealFieldL2` sending `a` to
the ball-truncated shifted field `y ↦ 1_{closedBall 0 ρ}(y) · a(clampCube (x + y))` (representing
`τ_{-x} a` on `closedBall 0 ρ` whenever `x ∈ closedCenteredCube n_e` and `n_e + 2 ρ ≤ n'_e`). -/
def cubeTranslateCLM (n'_e : ℝ) (hn' : 0 < n'_e) (ρ : ℝ) (x : Vec3) :
    C(closedCenteredCube n'_e, Vec3) →L[ℝ] RealFieldL2 :=
  LinearMap.mkContinuous
    { toFun := fun a => (cubeTranslateFun_memLp n'_e hn' ρ x a).toLp (cubeTranslateFun n'_e hn' ρ x a)
      map_add' := fun a b => by
        apply Lp.ext
        filter_upwards [(cubeTranslateFun_memLp n'_e hn' ρ x (a + b)).coeFn_toLp,
          Lp.coeFn_add ((cubeTranslateFun_memLp n'_e hn' ρ x a).toLp _)
            ((cubeTranslateFun_memLp n'_e hn' ρ x b).toLp _),
          (cubeTranslateFun_memLp n'_e hn' ρ x a).coeFn_toLp,
          (cubeTranslateFun_memLp n'_e hn' ρ x b).coeFn_toLp] with y h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4]
        by_cases hy : y ∈ Metric.closedBall (0 : Vec3) ρ
        · simp [cubeTranslateFun, Set.indicator_of_mem hy]
        · simp [cubeTranslateFun, Set.indicator_of_notMem hy]
      map_smul' := fun r a => by
        apply Lp.ext
        simp only [RingHom.id_apply]
        filter_upwards [(cubeTranslateFun_memLp n'_e hn' ρ x (r • a)).coeFn_toLp,
          Lp.coeFn_smul r ((cubeTranslateFun_memLp n'_e hn' ρ x a).toLp _),
          (cubeTranslateFun_memLp n'_e hn' ρ x a).coeFn_toLp] with y h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3]
        by_cases hy : y ∈ Metric.closedBall (0 : Vec3) ρ
        · simp [cubeTranslateFun, Set.indicator_of_mem hy]
        · simp [cubeTranslateFun, Set.indicator_of_notMem hy] }
    (Real.sqrt (volume.real (Metric.closedBall (0 : Vec3) ρ)))
    (norm_cubeTranslateFun_toLp_le n'_e hn' ρ x)

lemma cubeTranslateCLM_coeFn_ae (n'_e : ℝ) (hn' : 0 < n'_e) (ρ : ℝ) (x : Vec3)
    (a : C(closedCenteredCube n'_e, Vec3)) :
    (cubeTranslateCLM n'_e hn' ρ x a : Vec3 → Vec3) =ᵐ[volume] cubeTranslateFun n'_e hn' ρ x a :=
  (cubeTranslateFun_memLp n'_e hn' ρ x a).coeFn_toLp

lemma norm_cubeTranslateCLM_le (n'_e : ℝ) (hn' : 0 < n'_e) (ρ : ℝ) (x : Vec3)
    (a : C(closedCenteredCube n'_e, Vec3)) :
    ‖cubeTranslateCLM n'_e hn' ρ x a‖ ≤
      Real.sqrt (volume.real (Metric.closedBall (0 : Vec3) ρ)) * ‖a‖ :=
  norm_cubeTranslateFun_toLp_le n'_e hn' ρ x a

/-- Joint continuity of `(x, a) ↦ cubeTranslateCLM n'_e hn' ρ x a` from
`Vec3 × C(closedCenteredCube n'_e, Vec3)` to `RealFieldL2`. -/
lemma continuous_cubeTranslateCLM_uncurry (n'_e : ℝ) (hn' : 0 < n'_e) (ρ : ℝ) :
    Continuous (fun p : Vec3 × C(closedCenteredCube n'_e, Vec3) =>
      cubeTranslateCLM n'_e hn' ρ p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, a₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hvol_nn : 0 ≤ volume.real (Metric.closedBall (0 : Vec3) ρ) := ENNReal.toReal_nonneg
  set Vρ : ℝ := Real.sqrt (volume.real (Metric.closedBall (0 : Vec3) ρ))
  have hVρ_nn : 0 ≤ Vρ := Real.sqrt_nonneg _
  set C : ℝ := Vρ + 1
  have hC_pos : 0 < C := by dsimp only [C]; linarith
  have hcomp_uc : UniformContinuousOn (fun z : Vec3 => a₀ (clampCube n'_e hn' z))
      (Metric.closedBall x₀ (ρ + 1)) :=
    (isCompact_closedBall x₀ (ρ + 1)).uniformContinuousOn_of_continuous
      (a₀.continuous.comp (continuous_clampCube n'_e hn')).continuousOn
  rw [Metric.uniformContinuousOn_iff] at hcomp_uc
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hcomp_uc (ε / (2 * C)) (by positivity)
  set δ : ℝ := min 1 (min δ₁ (ε / (2 * C)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min hδ₁_pos (by positivity))
  refine ⟨δ, hδ_pos, fun ⟨x, a⟩ hxa => ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hxa
  have hx_lt1 : dist x x₀ < 1 := lt_of_lt_of_le hxa.1 (min_le_left _ _)
  have hx_ltδ1 : dist x x₀ < δ₁ := lt_of_lt_of_le hxa.1 ((min_le_right _ _).trans (min_le_left _ _))
  have ha_lt : dist a a₀ < ε / (2 * C) := lt_of_lt_of_le hxa.2 ((min_le_right _ _).trans (min_le_right _ _))
  rw [dist_eq_norm]
  have hsplit : cubeTranslateCLM n'_e hn' ρ x a - cubeTranslateCLM n'_e hn' ρ x₀ a₀ =
      cubeTranslateCLM n'_e hn' ρ x (a - a₀) +
        (cubeTranslateCLM n'_e hn' ρ x a₀ - cubeTranslateCLM n'_e hn' ρ x₀ a₀) := by
    rw [map_sub]; abel
  rw [hsplit]
  have hterm1 : ‖cubeTranslateCLM n'_e hn' ρ x (a - a₀)‖ < ε / 2 := by
    have h1 := norm_cubeTranslateCLM_le n'_e hn' ρ x (a - a₀)
    have h2 : ‖a - a₀‖ < ε / (2 * C) := by rwa [← dist_eq_norm]
    calc ‖cubeTranslateCLM n'_e hn' ρ x (a - a₀)‖
        ≤ Vρ * ‖a - a₀‖ := h1
      _ < C * (ε / (2 * C)) := by
          have hVC : Vρ < C := by dsimp only [C]; linarith
          calc Vρ * ‖a - a₀‖ ≤ Vρ * (ε / (2 * C)) := mul_le_mul_of_nonneg_left h2.le hVρ_nn
            _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_right hVC (by positivity)
      _ = ε / 2 := by field_simp [hC_pos.ne']
  have hterm2 : ‖cubeTranslateCLM n'_e hn' ρ x a₀ - cubeTranslateCLM n'_e hn' ρ x₀ a₀‖ < ε / 2 := by
    have hsq : ‖cubeTranslateCLM n'_e hn' ρ x a₀ - cubeTranslateCLM n'_e hn' ρ x₀ a₀‖ ^ 2 ≤
        (Vρ * (ε / (2 * C))) ^ 2 := by
      rw [lp_norm_sq_eq_integral, mul_pow, show Vρ ^ 2 = volume.real (Metric.closedBall (0 : Vec3) ρ) from
        Real.sq_sqrt hvol_nn]
      have hcongr : ∫ y : Vec3, ‖((cubeTranslateCLM n'_e hn' ρ x a₀ - cubeTranslateCLM n'_e hn' ρ x₀ a₀ :
            RealFieldL2) : Vec3 → Vec3) y‖ ^ 2 ∂volume =
          ∫ y : Vec3, ‖cubeTranslateFun n'_e hn' ρ x a₀ y - cubeTranslateFun n'_e hn' ρ x₀ a₀ y‖ ^ 2 ∂volume := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (cubeTranslateCLM n'_e hn' ρ x a₀) (cubeTranslateCLM n'_e hn' ρ x₀ a₀),
          cubeTranslateCLM_coeFn_ae n'_e hn' ρ x a₀,
          cubeTranslateCLM_coeFn_ae n'_e hn' ρ x₀ a₀] with y h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]
      rw [hcongr]
      have hdom : IntegrableOn (fun _ : Vec3 => (ε / (2 * C)) ^ 2) (Metric.closedBall (0 : Vec3) ρ) volume :=
        integrableOn_const (measure_closedBall_lt_top (x := (0 : Vec3)) (r := ρ)).ne
      have hint_lhs : Integrable (fun y : Vec3 =>
          ‖cubeTranslateFun n'_e hn' ρ x a₀ y - cubeTranslateFun n'_e hn' ρ x₀ a₀ y‖ ^ 2) volume :=
        ((cubeTranslateFun_memLp n'_e hn' ρ x a₀).sub (cubeTranslateFun_memLp n'_e hn' ρ x₀ a₀)).norm.integrable_sq
      have hle : ∫ y : Vec3, ‖cubeTranslateFun n'_e hn' ρ x a₀ y - cubeTranslateFun n'_e hn' ρ x₀ a₀ y‖ ^ 2 ∂volume ≤
          ∫ y : Vec3, (Metric.closedBall (0 : Vec3) ρ).indicator (fun _ => (ε / (2 * C)) ^ 2) y ∂volume := by
        refine integral_mono hint_lhs (hdom.integrable_indicator measurableSet_closedBall) fun y => ?_
        by_cases hy : y ∈ Metric.closedBall (0 : Vec3) ρ
        · simp only [cubeTranslateFun, Set.indicator_of_mem hy]
          have hy_norm : ‖y‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
          have hmem1 : x + y ∈ Metric.closedBall x₀ (ρ + 1) := by
            rw [Metric.mem_closedBall, dist_eq_norm]
            calc ‖x + y - x₀‖ = ‖(x - x₀) + y‖ := by abel_nf
              _ ≤ ‖x - x₀‖ + ‖y‖ := norm_add_le _ _
              _ ≤ 1 + ρ := add_le_add (by rw [← dist_eq_norm]; exact hx_lt1.le) hy_norm
              _ = ρ + 1 := add_comm _ _
          have hmem2 : x₀ + y ∈ Metric.closedBall x₀ (ρ + 1) := by
            rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
            linarith
          have hdist_xy : dist (x + y) (x₀ + y) < δ₁ := by
            rw [dist_eq_norm, show (x + y) - (x₀ + y) = x - x₀ by abel, ← dist_eq_norm]
            exact hx_ltδ1
          have hval : ‖a₀ (clampCube n'_e hn' (x + y)) - a₀ (clampCube n'_e hn' (x₀ + y))‖ < ε / (2 * C) := by
            rw [← dist_eq_norm]
            exact hδ₁ (x + y) hmem1 (x₀ + y) hmem2 hdist_xy
          exact pow_le_pow_left₀ (norm_nonneg _) hval.le 2
        · simp [cubeTranslateFun, Set.indicator_of_notMem hy]
      rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul] at hle
      exact hle
    have hnorm_le : ‖cubeTranslateCLM n'_e hn' ρ x a₀ - cubeTranslateCLM n'_e hn' ρ x₀ a₀‖ ≤
        Vρ * (ε / (2 * C)) :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hVρ_nn (by positivity))).1 hsq
    calc ‖cubeTranslateCLM n'_e hn' ρ x a₀ - cubeTranslateCLM n'_e hn' ρ x₀ a₀‖
        ≤ Vρ * (ε / (2 * C)) := hnorm_le
      _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_right (by dsimp only [C]; linarith) (by positivity)
      _ = ε / 2 := by field_simp [hC_pos.ne']
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- `L²`-to-`L^∞` Lipschitz transfer: any `L₂`-Lipschitz functional `Ξ₀ : RealFieldL2 → ℝ` gives an
`L^∞(closedCenteredCube n'_e)`-Lipschitz shifted functional `a ↦ Ξ₀ (cubeTranslateCLM n'_e hn' ρ x a)`
with Lipschitz constant `L₂ * √|B(0, ρ)|`. -/
theorem cubeTranslateCLM_lipschitz {n'_e ρ L₂ : ℝ} (hn' : 0 < n'_e) (hL₂ : 0 ≤ L₂)
    {Ξ₀ : RealFieldL2 → ℝ} (hΞ_lip : ∀ A B : RealFieldL2, |Ξ₀ A - Ξ₀ B| ≤ L₂ * ‖A - B‖)
    (x : Vec3) (a b : C(closedCenteredCube n'_e, Vec3)) :
    |Ξ₀ (cubeTranslateCLM n'_e hn' ρ x (a + b)) - Ξ₀ (cubeTranslateCLM n'_e hn' ρ x a)| ≤
      (L₂ * Real.sqrt (volume.real (Metric.closedBall (0 : Vec3) ρ))) * ‖b‖ := by
  have hdiff : cubeTranslateCLM n'_e hn' ρ x (a + b) - cubeTranslateCLM n'_e hn' ρ x a =
      cubeTranslateCLM n'_e hn' ρ x b := by
    rw [map_add, add_sub_cancel_left]
  calc |Ξ₀ (cubeTranslateCLM n'_e hn' ρ x (a + b)) - Ξ₀ (cubeTranslateCLM n'_e hn' ρ x a)|
      ≤ L₂ * ‖cubeTranslateCLM n'_e hn' ρ x (a + b) - cubeTranslateCLM n'_e hn' ρ x a‖ :=
        hΞ_lip _ _
    _ = L₂ * ‖cubeTranslateCLM n'_e hn' ρ x b‖ := by rw [hdiff]
    _ ≤ L₂ * (Real.sqrt (volume.real (Metric.closedBall (0 : Vec3) ρ)) * ‖b‖) :=
        mul_le_mul_of_nonneg_left (norm_cubeTranslateCLM_le n'_e hn' ρ x b) hL₂
    _ = (L₂ * Real.sqrt (volume.real (Metric.closedBall (0 : Vec3) ρ))) * ‖b‖ := by ring

/-! #### 1.3 Exact Q-Space Law Equivalence (`bandContField` ↔ `physFieldA`) on `RealFieldL2` -/

private lemma lpUnitMul_memLp {X K : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (u : X → ℂ) (hu_m : AEStronglyMeasurable u μ) (hu_n : ∀ᵐ x ∂μ, ‖u x‖ = 1) (G : Lp K 2 μ) :
    MemLp (fun x => u x • (G : X → K) x) 2 μ :=
  (Lp.memLp G).mono (hu_m.smul (Lp.aestronglyMeasurable G))
    (hu_n.mono fun x hx => by rw [norm_smul, hx, one_mul])

private def lpUnitMulCLM {X K : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (u : X → ℂ) (hu_m : AEStronglyMeasurable u μ) (hu_n : ∀ᵐ x ∂μ, ‖u x‖ = 1) :
    Lp K 2 μ →L[ℂ] Lp K 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun G => (lpUnitMul_memLp u hu_m hu_n G).toLp (fun x => u x • (G : X → K) x)
      map_add' := fun G₁ G₂ => by
        apply Lp.ext
        filter_upwards [(lpUnitMul_memLp u hu_m hu_n (G₁ + G₂)).coeFn_toLp,
          Lp.coeFn_add ((lpUnitMul_memLp u hu_m hu_n G₁).toLp _) ((lpUnitMul_memLp u hu_m hu_n G₂).toLp _),
          (lpUnitMul_memLp u hu_m hu_n G₁).coeFn_toLp, (lpUnitMul_memLp u hu_m hu_n G₂).coeFn_toLp,
          Lp.coeFn_add G₁ G₂] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, smul_add]
      map_smul' := fun α G => by
        apply Lp.ext
        simp only [RingHom.id_apply]
        filter_upwards [(lpUnitMul_memLp u hu_m hu_n (α • G)).coeFn_toLp,
          Lp.coeFn_smul α ((lpUnitMul_memLp u hu_m hu_n G).toLp _),
          (lpUnitMul_memLp u hu_m hu_n G).coeFn_toLp, Lp.coeFn_smul α G] with x h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_comm] }
    1 (fun G => by
      rw [one_mul]
      have hsq : ‖(lpUnitMul_memLp u hu_m hu_n G).toLp (fun x => u x • (G : X → K) x)‖ ^ 2 = ‖G‖ ^ 2 := by
        rw [DirectIntegral.norm_sq_eq_integral, DirectIntegral.norm_sq_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [(lpUnitMul_memLp u hu_m hu_n G).coeFn_toLp, hu_n] with x hx1 hx2
        rw [hx1, norm_smul, hx2, one_mul]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq.le)

private lemma lpUnitMulCLM_coeFn_ae {X K : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (u : X → ℂ) (hu_m : AEStronglyMeasurable u μ) (hu_n : ∀ᵐ x ∂μ, ‖u x‖ = 1) (G : Lp K 2 μ) :
    (lpUnitMulCLM u hu_m hu_n G : X → K) =ᵐ[μ] fun x => u x • (G : X → K) x :=
  (lpUnitMul_memLp u hu_m hu_n G).coeFn_toLp

private def transverseProjCCLM (k : Vec3) : VecC 3 →L[ℂ] VecC 3 :=
  LinearMap.mkContinuous
    { toFun := Foundations.Fock.transverseProjC k
      map_add' := Foundations.Fock.transverseProjC_add k
      map_smul' := fun c z => Foundations.Fock.transverseProjC_smul k c z }
    1 (fun z => by rw [one_mul]; exact Foundations.Fock.norm_transverseProjC_le k z)

@[simp]
private lemma transverseProjCCLM_apply (k : Vec3) (z : VecC 3) :
    transverseProjCCLM k z = Foundations.Fock.transverseProjC k z := rfl

private lemma smearVecBall_ae_zero_outer (R : ℝ) (hR : 0 < R) (v : RealFieldL2) :
    ∀ᵐ k : Vec3 ∂volume, Real.pi ≤ ‖k‖ →
      ((smearVecBall Real.pi R Real.pi_pos hR v).toLp : Vec3 → VecC 3) k = 0 := by
  have hzero : volume {k : Vec3 | ‖k‖ = Real.pi} = 0 := by
    have hs : {k : Vec3 | ‖k‖ = Real.pi} = Metric.sphere (0 : Vec3) Real.pi := by
      ext k; simp
    rw [hs]; exact Measure.addHaar_sphere volume (0 : Vec3) Real.pi
  have hne : ∀ᵐ k : Vec3 ∂volume, ‖k‖ ≠ Real.pi := by
    rw [ae_iff]; simpa only [not_not] using hzero
  filter_upwards [smearVecBall_coeFn_ae Real.pi R Real.pi_pos hR v, hne] with k hk hne' hge
  have hnotle : ¬ ‖k‖ ≤ Real.pi := fun hle => hne' (le_antisymm hle hge)
  rw [hk]
  change (if ‖k‖ ≤ Real.pi then _ else (0 : VecC 3)) = 0
  rw [ite_eq_right hnotle]

/-- The ball-band projection `smearVecBall π R v` lies in `BallTransverse`. -/
def smearVecBallInBall (R : ℝ) (hR : 0 < R) (v : RealFieldL2) : BallTransverse :=
  ⟨smearVecBall Real.pi R Real.pi_pos hR v, smearVecBall_ae_zero_outer R hR v⟩

lemma ballFieldConj_ballInclField_smear (R : ℝ) (hR : 0 < R) (v : RealFieldL2) :
    ballFieldConj.IsReal (ballInclField (smearVecBallInBall R hR v)) := by
  change ballFieldConj.toEquiv (ballInclField (smearVecBallInBall R hR v)) =
    ballInclField (smearVecBallInBall R hR v)
  have hreal := smearVecBall_isReal Real.pi R Real.pi_pos hR v
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [ballFieldConj_coeFn_ae (ballInclField (smearVecBallInBall R hR v)),
    reflectionConj_coeFn_ae (smearVecBall Real.pi R Real.pi_pos hR v)] with k h1 h2
  have h3 : (((reflectionConj 3).toEquiv (smearVecBall Real.pi R Real.pi_pos hR v)).toLp : Vec3 → VecC 3) =
      ((smearVecBall Real.pi R Real.pi_pos hR v).toLp : Vec3 → VecC 3) := by
    rw [hreal]
  exact h1.trans (h2.symm.trans (congrFun h3 k))

private lemma tmulHilbert_smul_left' {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (c : ℂ) (u : H₁) (v : H₂) :
    tmulHilbert (c • u) v = c • tmulHilbert u v := by
  unfold tmulHilbert
  rw [← TensorProduct.smul_tmul', UniformSpace.Completion.coe_smul]

private lemma fockBandSplitEquiv_expVec' (f : TransversePhotonSpace 3) :
    fockBandSplitEquiv (expVec f) =
      tmulHilbert (expVec (transverseSplitEquiv f).ofLp.1)
        (expVec (transverseSplitEquiv f).ofLp.2) := by
  unfold fockBandSplitEquiv
  rw [LinearIsometryEquiv.trans_apply, expVec_apply_secondQuantUnitary]
  have hpair : transverseSplitEquiv f =
      WithLp.toLp 2 ((transverseSplitEquiv f).ofLp.1, (transverseSplitEquiv f).ofLp.2) := rfl
  rw [hpair, fockProdEquiv_expVec]

private lemma expField_ball_apply_expVec (h : BallTransverse) (f : TransversePhotonSpace 3) :
    expField 1 h.1 (expVec f) = fockBandSplitEquiv.symm
      (tmulHilbert (expField 1 h (expVec (transverseSplitEquiv f).ofLp.1))
        (expVec (transverseSplitEquiv f).ofLp.2)) := by
  rw [expField, expField, Complex.ofReal_one, mul_one, weylOp_apply_expVec, weylOp_apply_expVec,
    tmulHilbert_smul_left', map_smul]
  have hinner_eq : ⟪Complex.I • h.1, f⟫_ℂ =
      ⟪Complex.I • h, (transverseSplitEquiv f).ofLp.1⟫_ℂ := by
    rw [← transverseSplitEquiv.inner_map_map, map_smul, transverseSplitEquiv_ball]
    rw [inner_smul_left, inner_smul_left]
    congr 1
    rw [WithLp.prod_inner_apply]
    simp
  have hnorm_eq : ‖Complex.I • h.1‖ = ‖Complex.I • h‖ := by
    rw [norm_smul, norm_smul]; rfl
  rw [hinner_eq, hnorm_eq]
  congr 1
  apply fockBandSplitEquiv.injective
  rw [LinearIsometryEquiv.apply_symm_apply, fockBandSplitEquiv_expVec']
  have h1 : transverseSplitEquiv (f + Complex.I • h.1) =
      transverseSplitEquiv f + Complex.I • transverseSplitEquiv h.1 := by
    rw [map_add, map_smul]
  have hp1 : (transverseSplitEquiv (f + Complex.I • h.1)).ofLp.1 =
      (transverseSplitEquiv f).ofLp.1 + Complex.I • h := by
    have h2 := congrArg (fun p => p.ofLp.1) h1
    simpa only [transverseSplitEquiv_ball, WithLp.ofLp_add, WithLp.ofLp_smul,
      Prod.fst_add, Prod.smul_fst, WithLp.ofLp_toLp] using h2
  have hp2 : (transverseSplitEquiv (f + Complex.I • h.1)).ofLp.2 =
      (transverseSplitEquiv f).ofLp.2 := by
    have h2 := congrArg (fun p => p.ofLp.2) h1
    simpa only [transverseSplitEquiv_ball, WithLp.ofLp_add, WithLp.ofLp_smul,
      Prod.snd_add, Prod.smul_snd, WithLp.ofLp_toLp, smul_zero, add_zero] using h2
  rw [hp1, hp2]

private lemma secondQuantIsometry_expVec {ℌ₁ ℌ₂ : Type*}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁] [CompleteSpace ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂] [CompleteSpace ℌ₂]
    (V : ℌ₁ →ₗᵢ[ℂ] ℌ₂) (f : ℌ₁) :
    secondQuantIsometry V (expVec f) = expVec (V f) :=
  expVec_apply_secondQuantContraction V.toContinuousLinearMap V.norm_toContinuousLinearMap_le f

private lemma secondQuantIsometry_expField_expVec {ℌ₁ ℌ₂ : Type*}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁] [CompleteSpace ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂] [CompleteSpace ℌ₂]
    (V : ℌ₁ →ₗᵢ[ℂ] ℌ₂) (h f : ℌ₁) :
    secondQuantIsometry V (expField 1 h (expVec f)) =
      expField 1 (V h) (secondQuantIsometry V (expVec f)) := by
  rw [expField, expField, weylOp_apply_expVec, map_smul, secondQuantIsometry_expVec,
    secondQuantIsometry_expVec, weylOp_apply_expVec, map_add, map_smul,
    norm_smul, norm_smul, inner_smul_left, inner_smul_left, V.norm_map, V.inner_map_map]

/-- Exact intertwining of `bandFockToQSpace b hb` with `expField 1 h.1` for any `ballFieldConj`-real
`h : BallTransverse`. -/
theorem bandFockToQSpace_expField_ball_coeFn {ι : Type*}
    (b : HilbertBasis ι ℂ BallFieldSpace) (hb : ∀ m : ι, ballFieldConj.IsReal (b m))
    (h : BallTransverse) (hh : ballFieldConj.IsReal (ballInclField h))
    (ψ : FockSpace (TransversePhotonSpace 3)) :
    (bandFockToQSpace b hb (expField 1 h.1 ψ) : QSpace ι → FockSpace OuterTransverse) =ᵐ[qMeasure ι]
      fun q => Complex.exp (Complex.I * (qField b (ballInclField h) : QSpace ι → ℂ) q) •
        (bandFockToQSpace b hb ψ : QSpace ι → FockSpace OuterTransverse) q := by
  let u : QSpace ι → ℂ := fun q => Complex.exp (Complex.I * (qField b (ballInclField h) : QSpace ι → ℂ) q)
  have hu_meas : AEStronglyMeasurable u (qMeasure ι) :=
    Complex.continuous_exp.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.mul (Lp.aestronglyMeasurable (qField b (ballInclField h))))
  have hu_norm : ∀ᵐ q ∂qMeasure ι, ‖u q‖ = 1 := by
    filter_upwards [qField_real_im_zero hb hh] with q hq
    dsimp only [u]
    rw [Complex.norm_exp]
    have hre : (Complex.I * (qField b (ballInclField h) : QSpace ι → ℂ) q).re = 0 := by
      simp [Complex.mul_re, hq]
    rw [hre, Real.exp_zero]
  let M : Lp (FockSpace OuterTransverse) 2 (qMeasure ι) →L[ℂ]
      Lp (FockSpace OuterTransverse) 2 (qMeasure ι) :=
    lpUnitMulCLM u hu_meas hu_norm
  have hclm :
      (bandFockToQSpace b hb).toContinuousLinearMap.comp
        (expField 1 h.1).toLinearIsometry.toContinuousLinearMap =
      M.comp (bandFockToQSpace b hb).toContinuousLinearMap := by
    refine ext_expVec fun f => ?_
    change bandFockToQSpace b hb (expField 1 h.1 (expVec f)) = M (bandFockToQSpace b hb (expVec f))
    have hf_split : expVec f = fockBandSplitEquiv.symm
        (tmulHilbert (expVec (transverseSplitEquiv f).ofLp.1)
          (expVec (transverseSplitEquiv f).ofLp.2)) := by
      apply fockBandSplitEquiv.injective
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact fockBandSplitEquiv_expVec' f
    rw [expField_ball_apply_expVec h f, hf_split, bandFockToQSpace_tmul, bandFockToQSpace_tmul,
      secondQuantIsometry_expField_expVec ballInclField h (transverseSplitEquiv f).ofLp.1]
    apply Lp.ext
    filter_upwards [prodState_coeFn (wisEquiv ballFieldConj b hb
        (expField 1 (ballInclField h) (secondQuantIsometry ballInclField (expVec (transverseSplitEquiv f).ofLp.1))))
        (expVec (transverseSplitEquiv f).ofLp.2),
      lpUnitMulCLM_coeFn_ae u hu_meas hu_norm (prodState (wisEquiv ballFieldConj b hb
        (secondQuantIsometry ballInclField (expVec (transverseSplitEquiv f).ofLp.1)))
        (expVec (transverseSplitEquiv f).ofLp.2)),
      prodState_coeFn (wisEquiv ballFieldConj b hb
        (secondQuantIsometry ballInclField (expVec (transverseSplitEquiv f).ofLp.1)))
        (expVec (transverseSplitEquiv f).ofLp.2),
      wisEquiv_expField_real_coeFn ballFieldConj b hb 1 hh
        (secondQuantIsometry ballInclField (expVec (transverseSplitEquiv f).ofLp.1))] with q h1 h2 h3 h4
    exact h1.trans (by
      rw [h2, h3, h4, Complex.ofReal_one, mul_one, mul_smul])
  have hval := congrArg (fun T => T ψ) hclm
  change bandFockToQSpace b hb (expField 1 h.1 ψ) = M (bandFockToQSpace b hb ψ) at hval
  rw [hval]
  exact lpUnitMulCLM_coeFn_ae u hu_meas hu_norm (bandFockToQSpace b hb ψ)

private lemma integrableOn_norm_realFieldL2 (v : RealFieldL2) {s : Set Vec3} (hs : volume s ≠ ⊤) :
    IntegrableOn (fun y : Vec3 => ‖(v : Vec3 → Vec3) y‖) s volume := by
  have : IsFiniteMeasure (volume.restrict s) := ⟨by rw [Measure.restrict_apply_univ]; exact hs.lt_top⟩
  have hmem2 : MemLp (v : Vec3 → Vec3) 2 (volume.restrict s) := (Lp.memLp v).restrict s
  have hmem1 : MemLp (v : Vec3 → Vec3) 1 (volume.restrict s) :=
    hmem2.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  exact (hmem1.integrable le_rfl).norm

private lemma continuous_ballFormVec_shift (x : Vec3) (i : Fin 3) :
    Continuous (fun y : Vec3 => ballFormVec (x + y) i) := by
  have hc : Continuous (fun z : Vec3 => couplingVec bandCouplingData z i) :=
    continuous_couplingVec bandCouplingData i
  have hcomp : Continuous (fun y : Vec3 => couplingVec bandCouplingData (x + y) i) :=
    hc.comp (continuous_const.add continuous_id)
  rw [continuous_iff_continuousAt]
  intro y
  have hca := hcomp.continuousAt (x := y)
  rw [Metric.continuousAt_iff] at hca ⊢
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := hca ε hε
  refine ⟨δ, hδ, fun y' hy' => ?_⟩
  have h1 := hd hy'
  rw [dist_eq_norm] at h1 ⊢
  exact h1

private lemma norm_ballFormVec_shift (x y : Vec3) (i : Fin 3) :
    ‖ballFormVec (x + y) i‖ = ‖couplingVec bandCouplingData 0 i‖ := by
  change ‖(couplingVec bandCouplingData (x + y) i).toLp‖ = ‖(couplingVec bandCouplingData 0 i).toLp‖
  have h1 := (phaseShiftUnitary (x + y)).norm_map (couplingVec bandCouplingData (x + y) i)
  rw [phaseShiftUnitary_self_couplingVec] at h1
  exact h1.symm

private lemma integrableOn_finsetSum_realSmul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ρ : ℝ) (v : RealFieldL2) (f : Fin 3 → Vec3 → E)
    (hf_cont : ∀ i, Continuous (f i)) {C : ℝ} (hf_bd : ∀ i y, ‖f i y‖ ≤ C) :
    IntegrableOn (fun y : Vec3 => ∑ i : Fin 3, (((v : Vec3 → Vec3) y i : ℝ) : ℂ) • f i y)
      (Metric.closedBall (0 : Vec3) ρ) volume := by
  set Bρ : Set Vec3 := Metric.closedBall (0 : Vec3) ρ
  have hv_int : IntegrableOn (fun y : Vec3 => ‖(v : Vec3 → Vec3) y‖) Bρ volume :=
    integrableOn_norm_realFieldL2 v measure_closedBall_lt_top.ne
  have hint_term : ∀ i : Fin 3, Integrable
      (fun y : Vec3 => (((v : Vec3 → Vec3) y i : ℝ) : ℂ) • f i y) (volume.restrict Bρ) := fun i => by
    have hmeas : AEStronglyMeasurable
        (fun y : Vec3 => (((v : Vec3 → Vec3) y i : ℝ) : ℂ) • f i y) (volume.restrict Bρ) :=
      ((Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i)).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable v).restrict).smul (hf_cont i).aestronglyMeasurable
    refine (hv_int.mul_const (max C 0)).mono' hmeas (Eventually.of_forall fun y => ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((v : Vec3 → Vec3) y) i)
      ((hf_bd i y).trans (le_max_left C 0)) (norm_nonneg _) (norm_nonneg _)
  exact integrable_finsetSum Finset.univ fun i _ => hint_term i

private lemma integrableOn_smear_ballFormVec (ρ : ℝ) (x : Vec3) (v : RealFieldL2) :
    IntegrableOn (fun y : Vec3 =>
      ∑ i : Fin 3, (((v : Vec3 → Vec3) y i : ℝ) : ℂ) • ballFormVec (x + y) i)
      (Metric.closedBall (0 : Vec3) ρ) volume :=
  integrableOn_finsetSum_realSmul ρ v (fun i y => ballFormVec (x + y) i)
    (fun i => continuous_ballFormVec_shift x i)
    (C := ∑ i : Fin 3, ‖couplingVec bandCouplingData 0 i‖)
    (fun i y => by
      rw [norm_ballFormVec_shift x y i]
      exact Finset.single_le_sum (fun j _ => norm_nonneg (couplingVec bandCouplingData 0 j)) (Finset.mem_univ i))

private lemma memLp_cosVecFun_bridge (R : ℝ) (k : Vec3) (μ : Fin 3) :
    MemLp ((Metric.closedBall (0 : Vec3) R).indicator (fun x : Vec3 => Real.cos ⟪k, x⟫_ℝ • stdBasis μ))
      2 (volume : Measure Vec3) := by
  have hs : MeasurableSet (Metric.closedBall (0 : Vec3) R) := measurableSet_closedBall
  have hmeas : AEStronglyMeasurable
      ((Metric.closedBall (0 : Vec3) R).indicator (fun x : Vec3 => Real.cos ⟪k, x⟫_ℝ • stdBasis μ))
      volume :=
    ((Real.continuous_cos.comp (continuous_const.inner continuous_id)).smul
      continuous_const).aestronglyMeasurable.indicator hs
  have hdom : MemLp ((Metric.closedBall (0 : Vec3) R).indicator (fun _ : Vec3 => (1 : ℝ))) 2 volume :=
    memLp_indicator_const 2 hs.nullMeasurableSet (1 : ℝ)
      (Or.inr (measure_closedBall_lt_top (μ := volume) (x := (0 : Vec3)) (r := R)).ne)
  refine hdom.mono' hmeas (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Metric.closedBall (0 : Vec3) R
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, norm_smul, Real.norm_eq_abs]
    have hstd : ‖stdBasis μ‖ = 1 := by simp [stdBasis]
    rw [hstd, mul_one]; exact Real.abs_cos_le_one _
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, norm_zero]

private lemma memLp_sinVecFun_bridge (R : ℝ) (k : Vec3) (μ : Fin 3) :
    MemLp ((Metric.closedBall (0 : Vec3) R).indicator (fun x : Vec3 => Real.sin ⟪k, x⟫_ℝ • stdBasis μ))
      2 (volume : Measure Vec3) := by
  have hs : MeasurableSet (Metric.closedBall (0 : Vec3) R) := measurableSet_closedBall
  have hmeas : AEStronglyMeasurable
      ((Metric.closedBall (0 : Vec3) R).indicator (fun x : Vec3 => Real.sin ⟪k, x⟫_ℝ • stdBasis μ))
      volume :=
    ((Real.continuous_sin.comp (continuous_const.inner continuous_id)).smul
      continuous_const).aestronglyMeasurable.indicator hs
  have hdom : MemLp ((Metric.closedBall (0 : Vec3) R).indicator (fun _ : Vec3 => (1 : ℝ))) 2 volume :=
    memLp_indicator_const 2 hs.nullMeasurableSet (1 : ℝ)
      (Or.inr (measure_closedBall_lt_top (μ := volume) (x := (0 : Vec3)) (r := R)).ne)
  refine hdom.mono' hmeas (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Metric.closedBall (0 : Vec3) R
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, norm_smul, Real.norm_eq_abs]
    have hstd : ‖stdBasis μ‖ = 1 := by simp [stdBasis]
    rw [hstd, mul_one]; exact Real.abs_sin_le_one _
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, norm_zero]

private lemma smearVecBall_coeFn_integral_ae (Λ R : ℝ) (hΛ : 0 < Λ) (hR : 0 < R) (v : RealFieldL2) :
    ((smearVecBall Λ R hΛ hR v).toLp : Vec3 → VecC 3) =ᵐ[volume] fun k =>
      if ‖k‖ ≤ Λ then
        ((((Real.sqrt (2 * ‖k‖))⁻¹ * (Real.sqrt ((2 * Real.pi) ^ 3))⁻¹ : ℝ) : ℂ)) •
          Foundations.Fock.transverseProjC k
            (WithLp.toLp 2 fun μ : Fin 3 =>
              ∫ z : Vec3, Complex.exp (-Complex.I * (⟪k, z⟫_ℝ : ℂ)) *
                (((Metric.closedBall (0 : Vec3) R).indicator (v : Vec3 → Vec3) z μ : ℝ) : ℂ) ∂volume)
      else 0 := by
  have hBR_m : MeasurableSet (Metric.closedBall (0 : Vec3) R) := measurableSet_closedBall
  have hv_int : IntegrableOn (fun z : Vec3 => ‖(v : Vec3 → Vec3) z‖)
      (Metric.closedBall (0 : Vec3) R) volume :=
    integrableOn_norm_realFieldL2 v measure_closedBall_lt_top.ne
  filter_upwards [smearVecBall_coeFn_ae Λ R hΛ hR v] with k hk
  rw [hk]
  change (if ‖k‖ ≤ Λ then
      ((((Real.sqrt (2 * ‖k‖))⁻¹ * (Real.sqrt ((2 * Real.pi) ^ 3))⁻¹ : ℝ) : ℂ)) •
        Foundations.Fock.transverseProjC k
          (WithLp.toLp 2 fun μ : Fin 3 =>
            ((⟪(memLp_cosVecFun_bridge R k μ).toLp _, v⟫_ℝ : ℝ) : ℂ) -
              Complex.I * ((⟪(memLp_sinVecFun_bridge R k μ).toLp _, v⟫_ℝ : ℝ) : ℂ))
    else 0) = _
  by_cases hle : ‖k‖ ≤ Λ
  · simp only [hle, ↓reduceIte]
    congr 2
    ext μ
    have hcos : ⟪(memLp_cosVecFun_bridge R k μ).toLp _, v⟫_ℝ =
        ∫ z : Vec3, Real.cos ⟪k, z⟫_ℝ *
          ((Metric.closedBall (0 : Vec3) R).indicator (v : Vec3 → Vec3) z μ) ∂volume := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_cosVecFun_bridge R k μ).coeFn_toLp] with z hz
      rw [hz]
      by_cases hm : z ∈ Metric.closedBall (0 : Vec3) R
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, inner_smul_left, RCLike.conj_to_real]
        simp [stdBasis, EuclideanSpace.inner_single_left]
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, inner_zero_left]
        simp
    have hsin : ⟪(memLp_sinVecFun_bridge R k μ).toLp _, v⟫_ℝ =
        ∫ z : Vec3, Real.sin ⟪k, z⟫_ℝ *
          ((Metric.closedBall (0 : Vec3) R).indicator (v : Vec3 → Vec3) z μ) ∂volume := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_sinVecFun_bridge R k μ).coeFn_toLp] with z hz
      rw [hz]
      by_cases hm : z ∈ Metric.closedBall (0 : Vec3) R
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, inner_smul_left, RCLike.conj_to_real]
        simp [stdBasis, EuclideanSpace.inner_single_left]
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, inner_zero_left]
        simp
    have hdom : Integrable ((Metric.closedBall (0 : Vec3) R).indicator (fun z : Vec3 => ‖(v : Vec3 → Vec3) z‖))
        volume := hv_int.integrable_indicator hBR_m
    have hcoord_m : AEStronglyMeasurable (fun z : Vec3 =>
        (Metric.closedBall (0 : Vec3) R).indicator (v : Vec3 → Vec3) z μ) volume :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) μ).comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable v).indicator hBR_m)
    have hint_c : Integrable (fun z : Vec3 =>
        (((Real.cos ⟪k, z⟫_ℝ *
          (Metric.closedBall (0 : Vec3) R).indicator (v : Vec3 → Vec3) z μ : ℝ) : ℂ))) volume := by
      have hcos_c : Continuous (fun z : Vec3 => Real.cos ⟪k, z⟫_ℝ) :=
        Real.continuous_cos.comp (continuous_const.inner continuous_id)
      have hm : AEStronglyMeasurable (fun z : Vec3 =>
          (((Real.cos ⟪k, z⟫_ℝ *
            (Metric.closedBall (0 : Vec3) R).indicator (v : Vec3 → Vec3) z μ : ℝ) : ℂ))) volume :=
        Complex.continuous_ofReal.comp_aestronglyMeasurable (hcos_c.aestronglyMeasurable.mul hcoord_m)
      refine hdom.mono' hm (Eventually.of_forall fun z => ?_)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      by_cases hz : z ∈ Metric.closedBall (0 : Vec3) R
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
        calc |Real.cos ⟪k, z⟫_ℝ| * |(v : Vec3 → Vec3) z μ|
            ≤ 1 * ‖(v : Vec3 → Vec3) z‖ :=
              mul_le_mul (Real.abs_cos_le_one _)
                (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((v : Vec3 → Vec3) z) μ)
                (abs_nonneg _) zero_le_one
          _ = ‖(v : Vec3 → Vec3) z‖ := one_mul _
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]; simp
    have hint_s : Integrable (fun z : Vec3 =>
        Complex.I * (((Real.sin ⟪k, z⟫_ℝ *
          (Metric.closedBall (0 : Vec3) R).indicator (v : Vec3 → Vec3) z μ : ℝ) : ℂ))) volume := by
      have hsin_c : Continuous (fun z : Vec3 => Real.sin ⟪k, z⟫_ℝ) :=
        Real.continuous_sin.comp (continuous_const.inner continuous_id)
      have hm : AEStronglyMeasurable (fun z : Vec3 =>
          (((Real.sin ⟪k, z⟫_ℝ *
            (Metric.closedBall (0 : Vec3) R).indicator (v : Vec3 → Vec3) z μ : ℝ) : ℂ))) volume :=
        Complex.continuous_ofReal.comp_aestronglyMeasurable (hsin_c.aestronglyMeasurable.mul hcoord_m)
      refine (hdom.mono' hm (Eventually.of_forall fun z => ?_)).const_mul Complex.I
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      by_cases hz : z ∈ Metric.closedBall (0 : Vec3) R
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
        calc |Real.sin ⟪k, z⟫_ℝ| * |(v : Vec3 → Vec3) z μ|
            ≤ 1 * ‖(v : Vec3 → Vec3) z‖ :=
              mul_le_mul (Real.abs_sin_le_one _)
                (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((v : Vec3 → Vec3) z) μ)
                (abs_nonneg _) zero_le_one
          _ = ‖(v : Vec3 → Vec3) z‖ := one_mul _
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]; simp
    dsimp only
    rw [hcos, hsin, ← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_const_mul,
      ← integral_sub hint_c hint_s]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have hexp : Complex.exp (-Complex.I * (⟪k, z⟫_ℝ : ℂ)) =
        ((Real.cos ⟪k, z⟫_ℝ : ℝ) : ℂ) - Complex.I * ((Real.sin ⟪k, z⟫_ℝ : ℝ) : ℂ) := by
      have h1 := Complex.exp_mul_I (-(⟪k, z⟫_ℝ : ℂ))
      rw [show -(⟪k, z⟫_ℝ : ℂ) * Complex.I = -Complex.I * (⟪k, z⟫_ℝ : ℂ) by ring,
        Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h1
      rw [h1]; ring
    dsimp only
    rw [hexp, Complex.ofReal_mul, Complex.ofReal_mul]; ring
  · simp [hle]

/-- Bochner-integral identification of `smearVecBall π R (fieldTranslate x w)` with
`∫_y ∑_i v_i(y) • ballFormVec (x + y) i` in `BallFieldSpace` when `w = ballIndicatorL2 ρ v`
and `‖x‖ + ρ ≤ R`. -/
private lemma ballInclField_smear_eq_bochner_integral
    {ρ R : ℝ} (hR : 0 < R) {x : Vec3} (hxR : ‖x‖ + ρ ≤ R) (v : RealFieldL2) :
    let w : RealFieldL2 := ballIndicatorL2 ρ v
    let wx : RealFieldL2 := fieldTranslate x w
    ballInclField (smearVecBallInBall R hR wx) =
      ∫ y in Metric.closedBall (0 : Vec3) ρ,
        ∑ i : Fin 3, (((v : Vec3 → Vec3) y i : ℝ) : ℂ) • ballFormVec (x + y) i := by
  intro w wx
  set Bρ : Set Vec3 := Metric.closedBall (0 : Vec3) ρ
  have hBρ_m : MeasurableSet Bρ := measurableSet_closedBall
  have hBρ_fin : volume Bρ ≠ ⊤ := measure_closedBall_lt_top.ne
  have hv_int : IntegrableOn (fun y : Vec3 => ‖(v : Vec3 → Vec3) y‖) Bρ volume :=
    integrableOn_norm_realFieldL2 v hBρ_fin
  have hint_bf := integrableOn_smear_ballFormVec ρ x v
  refine ext_inner_left ℂ fun g => ?_
  have hinner_int :
      ⟪g, ∫ y in Bρ, ∑ i : Fin 3, (((v : Vec3 → Vec3) y i : ℝ) : ℂ) • ballFormVec (x + y) i⟫_ℂ =
        ∫ y in Bρ, ∑ i : Fin 3, (((v : Vec3 → Vec3) y i : ℝ) : ℂ) * ⟪g, ballFormVec (x + y) i⟫_ℂ := by
    have hcomm := ContinuousLinearMap.integral_comp_comm (innerSL ℂ g) hint_bf
    change (innerSL ℂ g) (∫ y in Bρ, ∑ i : Fin 3, (((v : Vec3 → Vec3) y i : ℝ) : ℂ) • ballFormVec (x + y) i) = _
    rw [← hcomm]
    refine setIntegral_congr_fun hBρ_m fun y _ => ?_
    change ⟪g, ∑ i : Fin 3, (((v : Vec3 → Vec3) y i : ℝ) : ℂ) • ballFormVec (x + y) i⟫_ℂ = _
    rw [inner_sum]
    exact Finset.sum_congr rfl fun i _ => inner_smul_right g (ballFormVec (x + y) i) (((v : Vec3 → Vec3) y i : ℝ) : ℂ)
  rw [hinner_int]
  have hL_inner : ⟪g, ballInclField (smearVecBallInBall R hR wx)⟫_ℂ =
      ∫ k : Vec3, ⟪(g.1 : Vec3 → VecC 3) k,
        ((smearVecBall Real.pi R Real.pi_pos hR wx).toLp : Vec3 → VecC 3) k⟫_ℂ ∂volume :=
    L2.inner_def g.1 (smearVecBall Real.pi R Real.pi_pos hR wx).toLp
  let kernel (y k : Vec3) (i : Fin 3) : VecC 3 :=
    if ‖k‖ < Real.pi then
      ((((Real.sqrt (2 * ‖k‖))⁻¹ * (Real.sqrt ((2 * Real.pi) ^ 3))⁻¹ : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * (⟪k, x + y⟫_ℝ : ℂ)))) •
        Foundations.Fock.transverseProjC k (vecToComplex 3 (stdBasis i))
    else 0
  have hkern_ae : ∀ (y : Vec3) (i : Fin 3),
      ((couplingVec bandCouplingData (x + y) i).toLp : Vec3 → VecC 3) =ᵐ[volume]
        fun k => kernel y k i := fun y i => by
    filter_upwards [couplingVec_coeFn_ae bandCouplingData (x + y) i] with k hk
    rw [hk]
    unfold couplingVecFun bandCouplingData bandFormFactor kernel
    by_cases hlt : ‖k‖ < Real.pi
    · simp only [hlt, ↓reduceIte]
      rw [smul_smul, vecToComplex_transverseProj, ← sqrt_two_pi_cube_eq]
      congr 1
      push_cast; ring
    · simp [hlt]
  have hbf_pt : ∀ (y : Vec3) (i : Fin 3),
      ⟪g, ballFormVec (x + y) i⟫_ℂ = ∫ k : Vec3, ⟪(g.1 : Vec3 → VecC 3) k, kernel y k i⟫_ℂ ∂volume := fun y i => by
    change ⟪g.1, (couplingVec bandCouplingData (x + y) i).toLp⟫_ℂ = _
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hkern_ae y i] with k hk
    rw [hk]
  have hprod_int : Integrable (fun p : Vec3 × Vec3 =>
      ∑ i : Fin 3, (((v : Vec3 → Vec3) p.1 i : ℝ) : ℂ) *
        ⟪(g.1 : Vec3 → VecC 3) p.2, kernel p.1 p.2 i⟫_ℂ) ((volume.restrict Bρ).prod volume) := by
    refine integrable_finsetSum Finset.univ fun i _ => ?_
    have hk_int : Integrable (fun k : Vec3 =>
        ‖(g.1 : Vec3 → VecC 3) k‖ * ‖((couplingVec bandCouplingData 0 i).toLp : Vec3 → VecC 3) k‖) volume :=
      (Lp.memLp g.1).norm.integrable_mul (Lp.memLp (couplingVec bandCouplingData 0 i).toLp).norm
    have hdom := hv_int.mul_prod hk_int
    have hmeas : AEStronglyMeasurable (fun p : Vec3 × Vec3 =>
        (((v : Vec3 → Vec3) p.1 i : ℝ) : ℂ) *
          ⟪(g.1 : Vec3 → VecC 3) p.2, kernel p.1 p.2 i⟫_ℂ) ((volume.restrict Bρ).prod volume) := by
      have hm1 : AEStronglyMeasurable (fun p : Vec3 × Vec3 => (((v : Vec3 → Vec3) p.1 i : ℝ) : ℂ))
          ((volume.restrict Bρ).prod volume) :=
        ((Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i)).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable v).restrict).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
      have hm2 : AEStronglyMeasurable (fun p : Vec3 × Vec3 => (g.1 : Vec3 → VecC 3) p.2)
          ((volume.restrict Bρ).prod volume) :=
        (Lp.aestronglyMeasurable g.1).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      have hm3 : Measurable (fun p : Vec3 × Vec3 => kernel p.1 p.2 i) := by
        unfold kernel
        refine Measurable.ite (measurableSet_lt (continuous_norm.comp continuous_snd).measurable measurable_const) ?_ measurable_const
        have hsc : Measurable (fun p : Vec3 × Vec3 =>
            ((((Real.sqrt (2 * ‖p.2‖))⁻¹ * (Real.sqrt ((2 * Real.pi) ^ 3))⁻¹ : ℝ) : ℂ) *
              Complex.exp (-(Complex.I * (⟪p.2, x + p.1⟫_ℝ : ℂ))))) := by fun_prop
        have htr : Measurable (fun p : Vec3 × Vec3 =>
            Foundations.Fock.transverseProjC p.2 (vecToComplex 3 (stdBasis i))) :=
          (measurable_transverseProjC 3).comp (measurable_snd.prodMk measurable_const)
        exact hsc.smul htr
      exact hm1.mul (hm2.inner hm3.aestronglyMeasurable)
    refine hdom.mono' hmeas ?_
    have hcoeff_ae := (Measure.quasiMeasurePreserving_snd (μ := volume.restrict Bρ) (ν := (volume : Measure Vec3))).ae
      (couplingVec_coeFn_ae bandCouplingData 0 i)
    filter_upwards [hcoeff_ae] with ⟨y, k⟩ hk
    dsimp only at hk ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hv_le : |(v : Vec3 → Vec3) y i| ≤ ‖(v : Vec3 → Vec3) y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((v : Vec3 → Vec3) y) i
    have hk_le : ‖⟪(g.1 : Vec3 → VecC 3) k, kernel y k i⟫_ℂ‖ ≤
        ‖(g.1 : Vec3 → VecC 3) k‖ * ‖((couplingVec bandCouplingData 0 i).toLp : Vec3 → VecC 3) k‖ := by
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [hk]; unfold couplingVecFun bandCouplingData bandFormFactor kernel
      by_cases hlt : ‖k‖ < Real.pi
      · simp only [hlt, ↓reduceIte, norm_smul, norm_mul, inner_zero_right, Complex.ofReal_zero,
          mul_zero, neg_zero, Complex.exp_zero, mul_one]
        have hexp : ‖Complex.exp (-(Complex.I * (⟪k, x + y⟫_ℝ : ℂ)))‖ = 1 := by
          rw [show -(Complex.I * (⟪k, x + y⟫_ℝ : ℂ)) = ((-⟪k, x + y⟫_ℝ : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        rw [hexp, mul_one, vecToComplex_transverseProj, ← sqrt_two_pi_cube_eq, Complex.ofReal_mul, norm_mul]
        exact le_of_eq (by ring)
      · simp [hlt]
    exact mul_le_mul hv_le hk_le (norm_nonneg _) (norm_nonneg _)
  have hrhs_eq : ∫ y in Bρ, ∑ i : Fin 3, (((v : Vec3 → Vec3) y i : ℝ) : ℂ) * ⟪g, ballFormVec (x + y) i⟫_ℂ =
      ∫ y in Bρ, ∫ k : Vec3, ∑ i : Fin 3, (((v : Vec3 → Vec3) y i : ℝ) : ℂ) *
        ⟪(g.1 : Vec3 → VecC 3) k, kernel y k i⟫_ℂ ∂volume := by
    refine setIntegral_congr_fun hBρ_m fun y _ => ?_
    simp_rw [hbf_pt y, ← integral_const_mul]
    have hint_k : ∀ i : Fin 3, Integrable (fun k : Vec3 =>
        (((v : Vec3 → Vec3) y i : ℝ) : ℂ) * ⟪(g.1 : Vec3 → VecC 3) k, kernel y k i⟫_ℂ) volume := fun i => by
      have hsub := (L2.integrable_inner g.1 (couplingVec bandCouplingData (x + y) i).toLp).const_mul
        (((v : Vec3 → Vec3) y i : ℝ) : ℂ)
      refine hsub.congr ?_
      filter_upwards [hkern_ae y i] with k hk
      rw [hk]
    rw [← integral_finsetSum Finset.univ fun i _ => hint_k i]
  rw [hrhs_eq, integral_integral_swap hprod_int, hL_inner]
  have hzero : volume {k : Vec3 | ‖k‖ = Real.pi} = 0 := by
    have hs : {k : Vec3 | ‖k‖ = Real.pi} = Metric.sphere (0 : Vec3) Real.pi := by
      ext k; simp
    rw [hs]; exact Measure.addHaar_sphere volume (0 : Vec3) Real.pi
  have hne : ∀ᵐ k : Vec3 ∂volume, ‖k‖ ≠ Real.pi := by rw [ae_iff]; simpa only [not_not] using hzero
  refine integral_congr_ae ?_
  filter_upwards [smearVecBall_coeFn_integral_ae Real.pi R Real.pi_pos hR wx, hne] with k hk hne'
  rw [hk]
  by_cases hlt : ‖k‖ < Real.pi
  · have hle : ‖k‖ ≤ Real.pi := hlt.le
    have hcoeff_out : ∀ y : Vec3,
        ∑ i : Fin 3, (((v : Vec3 → Vec3) y i : ℝ) : ℂ) *
          ⟪(g.1 : Vec3 → VecC 3) k, kernel y k i⟫_ℂ =
        ⟪(g.1 : Vec3 → VecC 3) k,
          ((((Real.sqrt (2 * ‖k‖))⁻¹ * (Real.sqrt ((2 * Real.pi) ^ 3))⁻¹ : ℝ) : ℂ)) •
            transverseProjCCLM k
              (Complex.exp (-(Complex.I * (⟪k, x + y⟫_ℝ : ℂ))) •
                vecToComplex 3 ((v : Vec3 → Vec3) y))⟫_ℂ := fun y => by
      have hvec : Complex.exp (-(Complex.I * (⟪k, x + y⟫_ℝ : ℂ))) • vecToComplex 3 ((v : Vec3 → Vec3) y) =
          ∑ i : Fin 3, (Complex.exp (-(Complex.I * (⟪k, x + y⟫_ℝ : ℂ))) * (((v : Vec3 → Vec3) y i : ℝ) : ℂ)) •
            vecToComplex 3 (stdBasis i) := by
        ext j
        rw [PiLp.smul_apply, smul_eq_mul, vecToComplex_apply, WithLp.ofLp_sum, Finset.sum_apply]
        fin_cases j <;> simp [Fin.sum_univ_three, stdBasis, EuclideanSpace.single, vecToComplex_apply]
      rw [hvec, map_sum]
      simp_rw [map_smul, transverseProjCCLM_apply]
      rw [Finset.smul_sum, inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [kernel]
      rw [ite_eq_left hlt, inner_smul_right, inner_smul_right, inner_smul_right]
      ring
    simp_rw [hcoeff_out]
    let L : VecC 3 →L[ℂ] ℂ :=
      (innerSL ℂ ((g.1 : Vec3 → VecC 3) k)).comp
        (((((Real.sqrt (2 * ‖k‖))⁻¹ * (Real.sqrt ((2 * Real.pi) ^ 3))⁻¹ : ℝ) : ℂ)) •
          transverseProjCCLM k)
    have hF_int : IntegrableOn (fun y : Vec3 =>
        Complex.exp (-(Complex.I * (⟪k, x + y⟫_ℝ : ℂ))) •
          vecToComplex 3 ((v : Vec3 → Vec3) y)) Bρ volume := by
      have hm : AEStronglyMeasurable (fun y : Vec3 =>
          Complex.exp (-(Complex.I * (⟪k, x + y⟫_ℝ : ℂ))) •
            vecToComplex 3 ((v : Vec3 → Vec3) y)) (volume.restrict Bρ) :=
        ((by fun_prop : Continuous fun y : Vec3 =>
            Complex.exp (-(Complex.I * (⟪k, x + y⟫_ℝ : ℂ)))).aestronglyMeasurable).smul
          ((vecToComplex 3).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v).restrict)
      refine hv_int.mono' hm (Eventually.of_forall fun y => ?_)
      have hexp : ‖Complex.exp (-(Complex.I * (⟪k, x + y⟫_ℝ : ℂ)))‖ = 1 := by
        rw [show -(Complex.I * (⟪k, x + y⟫_ℝ : ℂ)) = ((-⟪k, x + y⟫_ℝ : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [norm_smul, hexp, one_mul, (vecToComplex 3).norm_map]
    have hL_comm := ContinuousLinearMap.integral_comp_comm L hF_int
    change _ = ∫ y in Bρ, L (Complex.exp (-(Complex.I * (⟪k, x + y⟫_ℝ : ℂ))) •
        vecToComplex 3 ((v : Vec3 → Vec3) y))
    rw [hL_comm, ite_eq_left hle]
    dsimp only [L, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rw [smul_apply, transverseProjCCLM_apply]
    congr 3
    ext i
    rw [show (∫ y in Bρ, Complex.exp (-(Complex.I * (⟪k, x + y⟫_ℝ : ℂ))) •
          vecToComplex 3 ((v : Vec3 → Vec3) y)).ofLp i =
        ∫ y in Bρ, Complex.exp (-(Complex.I * (⟪k, x + y⟫_ℝ : ℂ))) * (((v : Vec3 → Vec3) y i : ℝ) : ℂ) from by
      simpa [PiLp.smul_apply, smul_eq_mul, vecToComplex_apply] using
        (ContinuousLinearMap.integral_comp_comm (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 3 => ℂ) i) hF_int).symm]
    dsimp only [WithLp.ofLp_toLp]
    rw [← MeasureTheory.integral_add_left_eq_self (μ := (volume : Measure Vec3))
      (fun z : Vec3 => Complex.exp (-Complex.I * (⟪k, z⟫_ℝ : ℂ)) *
        (((Metric.closedBall (0 : Vec3) R).indicator (wx : Vec3 → Vec3) z i : ℝ) : ℂ)) x]
    rw [← integral_indicator hBρ_m]
    refine integral_congr_ae ?_
    have hwx_sh := (MeasureTheory.measurePreserving_add_left (volume : Measure Vec3) x).quasiMeasurePreserving.ae
      (fieldTranslate_coeFn_ae x w)
    filter_upwards [hwx_sh, ballIndicatorL2_coeFn_ae ρ v] with y h1 h2
    have h1' : (wx : Vec3 → Vec3) (x + y) = (w : Vec3 → Vec3) y := by
      simpa only [add_sub_cancel_left] using h1
    by_cases hy : y ∈ Bρ
    · have hxyR : x + y ∈ Metric.closedBall (0 : Vec3) R := by
        rw [Metric.mem_closedBall, dist_zero_right] at hy ⊢
        exact (norm_add_le x y).trans (by linarith)
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hxyR, h1', h2, Set.indicator_of_mem hy]
      congr 1; ring_nf
    · rw [Set.indicator_of_notMem hy]
      by_cases hxyR : x + y ∈ Metric.closedBall (0 : Vec3) R
      · rw [Set.indicator_of_mem hxyR, h1', h2, Set.indicator_of_notMem hy]; simp
      · rw [Set.indicator_of_notMem hxyR]; simp
  · have hnotle : ¬ ‖k‖ ≤ Real.pi := fun hle => hne' (le_antisymm hle (not_lt.1 hlt))
    rw [ite_eq_right hnotle, inner_zero_right]
    symm
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    refine Finset.sum_eq_zero fun i _ => ?_
    dsimp only [kernel]
    rw [ite_eq_right hlt, inner_zero_right, mul_zero]

/-- Exact a.e. linear-functional pairing identity for `cubeTranslateCLM n'_e hn' ρ x (bandContField b n'_e hn' q)`:
for every `v : RealFieldL2`, `⟪cubeTranslateCLM n'_e hn' ρ x (bandContField q), v⟫_ℝ` equals
`qFieldReRep b (ballInclField (smearVecBallInBall R hR (fieldTranslate x (ballIndicatorL2 ρ v)))) q`
almost everywhere in `qMeasure ι`. -/
theorem cubeTranslateCLM_bandContField_pair_ae {ι : Type*}
    (b : HilbertBasis ι ℂ BallFieldSpace) (hb : ∀ m : ι, ballFieldConj.IsReal (b m))
    {n_e ρ n'_e R : ℝ} (hn' : 0 < n'_e) (hR : 0 < R)
    (hle : n_e + 2 * ρ ≤ n'_e) {x : Vec3} (hx : x ∈ closedCenteredCube n_e) (hxR : ‖x‖ + ρ ≤ R)
    (v : RealFieldL2) :
    (fun q : QSpace ι =>
      ⟪cubeTranslateCLM n'_e hn' ρ x
        ((bandContField b n'_e hn' : QSpace ι → C(closedCenteredCube n'_e, Vec3)) q), v⟫_ℝ) =ᵐ[qMeasure ι]
      qFieldReRep b (ballInclField (smearVecBallInBall R hR (fieldTranslate x (ballIndicatorL2 ρ v)))) := by
  set Bρ : Set Vec3 := Metric.closedBall (0 : Vec3) ρ
  have hBρ_m : MeasurableSet Bρ := measurableSet_closedBall
  have hBρ_fin : volume Bρ ≠ ⊤ := measure_closedBall_lt_top.ne
  have hv_int : IntegrableOn (fun y : Vec3 => ‖(v : Vec3 → Vec3) y‖) Bρ volume :=
    integrableOn_norm_realFieldL2 v hBρ_fin
  let A_cont : QSpace ι → C(closedCenteredCube n'_e, Vec3) := bandContField b n'_e hn'
  let lhsFun : QSpace ι → ℂ := fun q =>
    (⟪cubeTranslateCLM n'_e hn' ρ x (A_cont q), v⟫_ℝ : ℂ)
  have hlhs_memLp : MemLp lhsFun 2 (qMeasure ι) := by
    have hcont : Continuous (fun a : C(closedCenteredCube n'_e, Vec3) =>
        ((⟪cubeTranslateCLM n'_e hn' ρ x a, v⟫_ℝ : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((cubeTranslateCLM n'_e hn' ρ x).continuous.inner continuous_const)
    have hm : AEStronglyMeasurable lhsFun (qMeasure ι) :=
      hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (bandContField b n'_e hn'))
    refine ((Lp.memLp (bandContField b n'_e hn')).norm.const_mul
      (Real.sqrt (volume.real Bρ) * ‖v‖)).mono' hm (Eventually.of_forall fun q => ?_)
    dsimp only [lhsFun]
    rw [Complex.norm_real, Real.norm_eq_abs]
    calc |⟪cubeTranslateCLM n'_e hn' ρ x (A_cont q), v⟫_ℝ|
        ≤ ‖cubeTranslateCLM n'_e hn' ρ x (A_cont q)‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ ≤ (Real.sqrt (volume.real Bρ) * ‖A_cont q‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (norm_cubeTranslateCLM_le n'_e hn' ρ x (A_cont q)) (norm_nonneg _)
      _ = Real.sqrt (volume.real Bρ) * ‖v‖ * ‖A_cont q‖ := by ring
  let h_target : BallFieldSpace :=
    ballInclField (smearVecBallInBall R hR (fieldTranslate x (ballIndicatorL2 ρ v)))
  have hLp_eq : hlhs_memLp.toLp lhsFun = qField b h_target := by
    refine ext_inner_left ℂ fun G => ?_
    rw [L2.inner_def]
    have h1 : ∫ q : QSpace ι, ⟪(G : QSpace ι → ℂ) q, (hlhs_memLp.toLp lhsFun : QSpace ι → ℂ) q⟫_ℂ ∂qMeasure ι =
        ∫ q : QSpace ι, starRingEnd ℂ ((G : QSpace ι → ℂ) q) *
          (∫ y in Bρ, ∑ i : Fin 3,
            (((v : Vec3 → Vec3) y i : ℝ) : ℂ) * ((A_cont q (clampCube n'_e hn' (x + y)) i : ℝ) : ℂ)) ∂qMeasure ι := by
      refine integral_congr_ae ?_
      filter_upwards [hlhs_memLp.coeFn_toLp] with q hq
      rw [hq, RCLike.inner_apply']
      refine congrArg (starRingEnd ℂ ((G : QSpace ι → ℂ) q) * ·) ?_
      dsimp only [lhsFun]
      rw [L2.inner_def]
      have hcongr : ∫ y : Vec3, ⟪(cubeTranslateCLM n'_e hn' ρ x (A_cont q) : Vec3 → Vec3) y,
            (v : Vec3 → Vec3) y⟫_ℝ ∂volume =
          ∫ y in Bρ, ∑ i : Fin 3, (v : Vec3 → Vec3) y i * A_cont q (clampCube n'_e hn' (x + y)) i := by
        rw [← integral_indicator hBρ_m]
        refine integral_congr_ae ?_
        filter_upwards [cubeTranslateCLM_coeFn_ae n'_e hn' ρ x (A_cont q)] with y hy
        rw [hy]
        by_cases hyB : y ∈ Bρ
        · simp only [cubeTranslateFun, Bρ, Set.indicator_of_mem hyB, PiLp.inner_apply, RCLike.inner_apply,
            conj_trivial]
        · simp [cubeTranslateFun, Bρ, Set.indicator_of_notMem hyB]
      rw [hcongr]
      have hof : ((∫ y in Bρ, ∑ i : Fin 3, (v : Vec3 → Vec3) y i *
            A_cont q (clampCube n'_e hn' (x + y)) i : ℝ) : ℂ) =
          ∫ y in Bρ, (((∑ i : Fin 3, (v : Vec3 → Vec3) y i *
            A_cont q (clampCube n'_e hn' (x + y)) i : ℝ) : ℂ)) :=
        (Complex.ofRealCLM.integral_comp_comm (by
          refine integrable_finsetSum Finset.univ fun i _ => ?_
          have hm : AEStronglyMeasurable (fun y : Vec3 =>
              (v : Vec3 → Vec3) y i * A_cont q (clampCube n'_e hn' (x + y)) i) (volume.restrict Bρ) :=
            ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp_aestronglyMeasurable
              (Lp.aestronglyMeasurable v).restrict).mul
              (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp
                ((A_cont q).continuous.comp ((continuous_clampCube n'_e hn').comp
                  (continuous_const.add continuous_id)))).aestronglyMeasurable)
          refine (hv_int.mul_const ‖A_cont q‖).mono' hm (Eventually.of_forall fun y => ?_)
          rw [Real.norm_eq_abs, abs_mul]
          have h1 : |(v : Vec3 → Vec3) y i| ≤ ‖(v : Vec3 → Vec3) y‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((v : Vec3 → Vec3) y) i
          have h2 : |A_cont q (clampCube n'_e hn' (x + y)) i| ≤ ‖A_cont q‖ :=
            (show |A_cont q (clampCube n'_e hn' (x + y)) i| ≤ ‖A_cont q (clampCube n'_e hn' (x + y))‖ by
              simpa [Real.norm_eq_abs] using
                PiLp.norm_apply_le (A_cont q (clampCube n'_e hn' (x + y))) i).trans
              ((A_cont q).norm_coe_le_norm _)
          exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _))).symm
      rw [hof]
      refine setIntegral_congr_fun hBρ_m fun y _ => by push_cast; rfl
    rw [h1]
    have hjoint : Integrable (fun p : QSpace ι × Vec3 =>
        starRingEnd ℂ ((G : QSpace ι → ℂ) p.1) *
          (∑ i : Fin 3, (((v : Vec3 → Vec3) p.2 i : ℝ) : ℂ) *
            ((A_cont p.1 (clampCube n'_e hn' (x + p.2)) i : ℝ) : ℂ)))
        ((qMeasure ι).prod (volume.restrict Bρ)) := by
      have hq_int : Integrable (fun q : QSpace ι => ‖(G : QSpace ι → ℂ) q‖ * ‖A_cont q‖) (qMeasure ι) :=
        (Lp.memLp G).norm.integrable_mul (Lp.memLp (bandContField b n'_e hn')).norm
      have hy_int : Integrable (fun y : Vec3 => (3 : ℝ) * ‖(v : Vec3 → Vec3) y‖) (volume.restrict Bρ) :=
        hv_int.const_mul 3
      have hdom := hq_int.mul_prod hy_int
      have hmeas : AEStronglyMeasurable (fun p : QSpace ι × Vec3 =>
          starRingEnd ℂ ((G : QSpace ι → ℂ) p.1) *
            (∑ i : Fin 3, (((v : Vec3 → Vec3) p.2 i : ℝ) : ℂ) *
              ((A_cont p.1 (clampCube n'_e hn' (x + p.2)) i : ℝ) : ℂ)))
          ((qMeasure ι).prod (volume.restrict Bρ)) := by
        have hG : AEStronglyMeasurable (fun p : QSpace ι × Vec3 => starRingEnd ℂ ((G : QSpace ι → ℂ) p.1))
            ((qMeasure ι).prod (volume.restrict Bρ)) :=
          (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable G)).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst
        have hsum : AEStronglyMeasurable (fun p : QSpace ι × Vec3 =>
            ∑ i : Fin 3, (((v : Vec3 → Vec3) p.2 i : ℝ) : ℂ) *
              ((A_cont p.1 (clampCube n'_e hn' (x + p.2)) i : ℝ) : ℂ))
            ((qMeasure ι).prod (volume.restrict Bρ)) := by
          have heq : (fun p : QSpace ι × Vec3 =>
              ∑ i : Fin 3, (((v : Vec3 → Vec3) p.2 i : ℝ) : ℂ) *
                ((A_cont p.1 (clampCube n'_e hn' (x + p.2)) i : ℝ) : ℂ)) =
              ∑ i : Fin 3, fun p : QSpace ι × Vec3 =>
                (((v : Vec3 → Vec3) p.2 i : ℝ) : ℂ) *
                  ((A_cont p.1 (clampCube n'_e hn' (x + p.2)) i : ℝ) : ℂ) := by
            ext p; simp
          rw [heq]
          refine Finset.aestronglyMeasurable_sum Finset.univ fun i _ => ?_
          have hm_v : AEStronglyMeasurable (fun p : QSpace ι × Vec3 => (((v : Vec3 → Vec3) p.2 i : ℝ) : ℂ))
              ((qMeasure ι).prod (volume.restrict Bρ)) :=
            ((Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i)).comp_aestronglyMeasurable
              (Lp.aestronglyMeasurable v).restrict).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
          have hm_pair : AEStronglyMeasurable (fun p : QSpace ι × Vec3 =>
              (A_cont p.1, clampCube n'_e hn' (x + p.2)))
              ((qMeasure ι).prod (volume.restrict Bρ)) :=
            ((Lp.aestronglyMeasurable (bandContField b n'_e hn')).comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_fst).prodMk
              (((continuous_clampCube n'_e hn').comp (continuous_const.add continuous_id)).aestronglyMeasurable.comp_quasiMeasurePreserving
                Measure.quasiMeasurePreserving_snd)
          have hm_A : AEStronglyMeasurable (fun p : QSpace ι × Vec3 =>
              ((A_cont p.1 (clampCube n'_e hn' (x + p.2)) i : ℝ) : ℂ))
              ((qMeasure ι).prod (volume.restrict Bρ)) :=
            (Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp continuous_eval)).comp_aestronglyMeasurable
              hm_pair
          exact hm_v.mul hm_A
        exact hG.mul hsum
      refine hdom.mono' hmeas (Eventually.of_forall fun ⟨q, y⟩ => ?_)
      rw [norm_mul, RCLike.norm_conj]
      have hs : ‖∑ i : Fin 3, (((v : Vec3 → Vec3) y i : ℝ) : ℂ) *
            ((A_cont q (clampCube n'_e hn' (x + y)) i : ℝ) : ℂ)‖ ≤
          3 * (‖(v : Vec3 → Vec3) y‖ * ‖A_cont q‖) := by
        calc ‖∑ i : Fin 3, (((v : Vec3 → Vec3) y i : ℝ) : ℂ) *
                ((A_cont q (clampCube n'_e hn' (x + y)) i : ℝ) : ℂ)‖
            ≤ ∑ i : Fin 3, ‖(((v : Vec3 → Vec3) y i : ℝ) : ℂ) *
                ((A_cont q (clampCube n'_e hn' (x + y)) i : ℝ) : ℂ)‖ := norm_sum_le _ _
          _ ≤ ∑ _i : Fin 3, (‖(v : Vec3 → Vec3) y‖ * ‖A_cont q‖) := Finset.sum_le_sum fun i _ => by
                rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
                have h1 : |(v : Vec3 → Vec3) y i| ≤ ‖(v : Vec3 → Vec3) y‖ := by
                  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((v : Vec3 → Vec3) y) i
                have h2 : |A_cont q (clampCube n'_e hn' (x + y)) i| ≤ ‖A_cont q‖ :=
                  (show |A_cont q (clampCube n'_e hn' (x + y)) i| ≤ ‖A_cont q (clampCube n'_e hn' (x + y))‖ by
                    simpa [Real.norm_eq_abs] using
                      PiLp.norm_apply_le (A_cont q (clampCube n'_e hn' (x + y))) i).trans
                    ((A_cont q).norm_coe_le_norm _)
                exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
          _ = 3 * (‖(v : Vec3 → Vec3) y‖ * ‖A_cont q‖) := by simp [Finset.sum_const, nsmul_eq_mul]
      calc ‖(G : QSpace ι → ℂ) q‖ * ‖∑ i : Fin 3, (((v : Vec3 → Vec3) y i : ℝ) : ℂ) *
              ((A_cont q (clampCube n'_e hn' (x + y)) i : ℝ) : ℂ)‖
          ≤ ‖(G : QSpace ι → ℂ) q‖ * (3 * (‖(v : Vec3 → Vec3) y‖ * ‖A_cont q‖)) :=
            mul_le_mul_of_nonneg_left hs (norm_nonneg _)
        _ = ‖(G : QSpace ι → ℂ) q‖ * ‖A_cont q‖ * (3 * ‖(v : Vec3 → Vec3) y‖) := by ring
    simp_rw [← integral_const_mul]
    rw [integral_integral_swap hjoint]
    let Lq : BallFieldSpace →L[ℂ] ℂ :=
      (innerSL ℂ G).comp ((gaussField ι).comp b.repr.toLinearIsometry).toContinuousLinearMap
    have hinner_y : ∀ y ∈ Bρ,
        ∫ q : QSpace ι, starRingEnd ℂ ((G : QSpace ι → ℂ) q) *
          (∑ i : Fin 3, (((v : Vec3 → Vec3) y i : ℝ) : ℂ) *
            ((A_cont q (clampCube n'_e hn' (x + y)) i : ℝ) : ℂ)) ∂qMeasure ι =
        Lq (∑ i : Fin 3, (((v : Vec3 → Vec3) y i : ℝ) : ℂ) • ballFormVec (x + y) i) := fun y hy => by
      have hxy : x + y ∈ closedCenteredCube n'_e := add_mem_closedCenteredCube_of_cube_ball hle hx hy
      rw [clampCube_of_mem hn' hxy]
      have hmul_sum : ∀ q : QSpace ι,
          starRingEnd ℂ ((G : QSpace ι → ℂ) q) *
            (∑ i : Fin 3, (((v : Vec3 → Vec3) y i : ℝ) : ℂ) * ((A_cont q ⟨x + y, hxy⟩ i : ℝ) : ℂ)) =
          ∑ i : Fin 3, (((v : Vec3 → Vec3) y i : ℝ) : ℂ) *
            (starRingEnd ℂ ((G : QSpace ι → ℂ) q) * ((A_cont q ⟨x + y, hxy⟩ i : ℝ) : ℂ)) := fun q => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      simp_rw [hmul_sum]
      have hint_qi : ∀ i : Fin 3, Integrable (fun q : QSpace ι =>
          (((v : Vec3 → Vec3) y i : ℝ) : ℂ) *
            (starRingEnd ℂ ((G : QSpace ι → ℂ) q) * ((A_cont q ⟨x + y, hxy⟩ i : ℝ) : ℂ))) (qMeasure ι) := fun i => by
        have hbase : Integrable (fun q : QSpace ι =>
            starRingEnd ℂ ((G : QSpace ι → ℂ) q) * (qField b (ballFormVec (x + y) i) : QSpace ι → ℂ) q) (qMeasure ι) := by
          have h := L2.integrable_inner (𝕜 := ℂ) G (qField b (ballFormVec (x + y) i))
          refine h.congr (Eventually.of_forall fun q => by
            exact RCLike.inner_apply' (𝕜 := ℂ) ((G : QSpace ι → ℂ) q) _)
        refine (hbase.const_mul (((v : Vec3 → Vec3) y i : ℝ) : ℂ)).congr ?_
        filter_upwards [bandContField_eval_ae b hb n'_e hn' ⟨x + y, hxy⟩ i] with q hq
        rw [hq]
      rw [integral_finsetSum Finset.univ fun i _ => hint_qi i, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul, map_smul, smul_eq_mul]
      congr 1
      change ∫ q : QSpace ι, starRingEnd ℂ ((G : QSpace ι → ℂ) q) * ((A_cont q ⟨x + y, hxy⟩ i : ℝ) : ℂ) ∂qMeasure ι =
        ⟪G, qField b (ballFormVec (x + y) i)⟫_ℂ
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [bandContField_eval_ae b hb n'_e hn' ⟨x + y, hxy⟩ i] with q hq
      rw [hq, RCLike.inner_apply' (𝕜 := ℂ)]
    rw [setIntegral_congr_fun hBρ_m hinner_y]
    have hint_bf := integrableOn_smear_ballFormVec ρ x v
    have hcomm := ContinuousLinearMap.integral_comp_comm Lq hint_bf
    have hboch := ballInclField_smear_eq_bochner_integral hR hxR v
    exact hcomm.trans (congrArg Lq hboch.symm)
  filter_upwards [hlhs_memLp.coeFn_toLp, qFieldReRep_ae_eq b h_target] with q hq1 hq2
  have hq3 : ((qField b h_target : QSpace ι → ℂ) q).re = (lhsFun q).re := by
    rw [← hLp_eq, hq1]
  rw [← hq2, hq3]
  exact Complex.ofReal_re _

/-- **Exact Q-Space State-Measure Law Equivalence on `RealFieldL2`** (with Borel σ-algebra on `RealFieldL2`):
for any state `ψ : FockSpace (TransversePhotonSpace 3)`, any `x ∈ closedCenteredCube n_e`
(`n_e + 2 ρ ≤ n'_e`, `‖x‖ + ρ ≤ R`), and any `ballFieldConj`-real Hilbert basis `b` of `BallFieldSpace`,
the pushforward of `stateMeasure (reflectionConj 3) physRealBasis physRealBasis_isReal ψ` along
`q ↦ ballIndicatorL2 ρ (fieldTranslate (-x) (physFieldA π R q))` EQUALS the pushforward of the
`QSpace ι` state density `‖(bandFockToQSpace b hb ψ) q‖² dμ_ι(q)` along
`q ↦ cubeTranslateCLM n'_e hn' ρ x (bandContField b n'_e hn' q)` as finite Borel measures on `RealFieldL2`! -/
theorem law_physFieldA_eq_law_bandContField {ι : Type*}
    (b : HilbertBasis ι ℂ BallFieldSpace) (hb : ∀ m : ι, ballFieldConj.IsReal (b m))
    {n_e ρ n'_e R : ℝ} (hn' : 0 < n'_e) (hR : 0 < R)
    (hle : n_e + 2 * ρ ≤ n'_e) {x : Vec3} (hx : x ∈ closedCenteredCube n_e) (hxR : ‖x‖ + ρ ≤ R)
    (ψ : FockSpace (TransversePhotonSpace 3)) :
    letI : MeasurableSpace RealFieldL2 := borel RealFieldL2
    let μ_phys : Measure (QSpace PhysQIdx) :=
      stateMeasure (reflectionConj 3) physRealBasis physRealBasis_isReal ψ
    let Φ_phys : QSpace PhysQIdx → RealFieldL2 := fun q =>
      ballIndicatorL2 ρ (fieldTranslate (-x) (physFieldA Real.pi R Real.pi_pos hR q))
    let μ_band : Measure (QSpace ι) :=
      (qMeasure ι).withDensity (fun q => ENNReal.ofReal
        (‖(bandFockToQSpace b hb ψ : QSpace ι → FockSpace OuterTransverse) q‖ ^ 2))
    let Φ_band : QSpace ι → RealFieldL2 := fun q =>
      cubeTranslateCLM n'_e hn' ρ x
        ((bandContField b n'_e hn' : QSpace ι → C(closedCenteredCube n'_e, Vec3)) q)
    μ_phys.map Φ_phys = μ_band.map Φ_band := by
  let _ : MeasurableSpace RealFieldL2 := borel RealFieldL2
  have : BorelSpace RealFieldL2 := ⟨rfl⟩
  intro μ_phys Φ_phys μ_band Φ_band
  have hΦ_phys_m : AEMeasurable Φ_phys μ_phys := by
    have hq : AEMeasurable Φ_phys (qMeasure PhysQIdx) :=
      (((ballIndicatorL2 ρ).continuous.comp (fieldTranslate (-x)).continuous).comp_aestronglyMeasurable
        (physFieldChannel Real.pi R Real.pi_pos hR).aestronglyMeasurable_A).aemeasurable
    exact hq.mono_ac (withDensity_absolutelyContinuous _ _)
  have hΦ_band_m : AEMeasurable Φ_band μ_band := by
    have hq : AEMeasurable Φ_band (qMeasure ι) :=
      ((cubeTranslateCLM n'_e hn' ρ x).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (bandContField b n'_e hn'))).aemeasurable
    exact hq.mono_ac (withDensity_absolutelyContinuous _ _)
  have hfin_phys : IsFiniteMeasure μ_phys := by
    refine ⟨?_⟩
    change stateMeasure (reflectionConj 3) physRealBasis physRealBasis_isReal ψ Set.univ < ⊤
    rw [stateMeasure_univ]
    exact ENNReal.ofReal_lt_top
  have hfin_band : IsFiniteMeasure μ_band := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (Lp.memLp (bandFockToQSpace b hb ψ)).norm.integrable_sq
        (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (μ_phys.map Φ_phys) := Measure.isFiniteMeasure_map μ_phys Φ_phys
  have : IsFiniteMeasure (μ_band.map Φ_band) := Measure.isFiniteMeasure_map μ_band Φ_band
  refine Measure.ext_of_charFun (funext fun v => ?_)
  rw [charFun_apply, charFun_apply,
    integral_map hΦ_phys_m (by fun_prop), integral_map hΦ_band_m (by fun_prop)]
  let w : RealFieldL2 := ballIndicatorL2 ρ v
  let wx : RealFieldL2 := fieldTranslate x w
  let h_full : TransversePhotonSpace 3 := smearVecBall Real.pi R Real.pi_pos hR wx
  let h_ball : BallTransverse := smearVecBallInBall R hR wx
  have hh_full_real : (reflectionConj 3).IsReal h_full := smearVecBall_isReal Real.pi R Real.pi_pos hR wx
  have hh_field_real : ballFieldConj.IsReal (ballInclField h_ball) :=
    ballFieldConj_ballInclField_smear R hR wx
  have hLHS : ∫ q : QSpace PhysQIdx, Complex.exp ((⟪Φ_phys q, v⟫_ℝ : ℂ) * Complex.I) ∂μ_phys =
      ⟪ψ, expField 1 h_full ψ⟫_ℂ := by
    have hpair_phys : ∀ᵐ q ∂qMeasure PhysQIdx,
        ⟪Φ_phys q, v⟫_ℝ = qFieldReRep physRealBasis h_full q := by
      filter_upwards [physFieldChannel_pair_ae Real.pi R Real.pi_pos hR wx] with q hq
      dsimp only [Φ_phys, h_full, wx, w]
      rw [ballIndicatorL2_symm]
      have hadj : ⟪fieldTranslate (-x) (physFieldA Real.pi R Real.pi_pos hR q), ballIndicatorL2 ρ v⟫_ℝ =
          ⟪physFieldA Real.pi R Real.pi_pos hR q, fieldTranslate x (ballIndicatorL2 ρ v)⟫_ℝ := by
        calc ⟪fieldTranslate (-x) (physFieldA Real.pi R Real.pi_pos hR q), ballIndicatorL2 ρ v⟫_ℝ
            = ⟪(fieldTranslate (-x)).symm (fieldTranslate (-x) (physFieldA Real.pi R Real.pi_pos hR q)),
                (fieldTranslate (-x)).symm (ballIndicatorL2 ρ v)⟫_ℝ :=
              ((fieldTranslate (-x)).symm.inner_map_map _ _).symm
          _ = ⟪physFieldA Real.pi R Real.pi_pos hR q, fieldTranslate x (ballIndicatorL2 ρ v)⟫_ℝ := by
              rw [LinearIsometryEquiv.symm_apply_apply, fieldTranslate_symm, neg_neg]
      exact hadj.trans hq
    rw [← (wisEquiv (reflectionConj 3) physRealBasis physRealBasis_isReal).inner_map_map, L2.inner_def]
    dsimp only [μ_phys, stateMeasure]
    rw [integral_withDensity_eq_integral_toReal_smul (measurable_stateDensity _ _ _ _)
      (Eventually.of_forall fun q => stateDensity_lt_top _ _ _ _ q)]
    refine integral_congr_ae ?_
    filter_upwards [hpair_phys, qFieldReRep_ae_eq physRealBasis h_full,
      qField_real_im_zero physRealBasis_isReal hh_full_real,
      wisEquiv_expField_real_coeFn (reflectionConj 3) physRealBasis physRealBasis_isReal 1 hh_full_real ψ,
      stateWaveRep_ae_eq (reflectionConj 3) physRealBasis physRealBasis_isReal ψ] with q hp hre him hexp hsw
    have hqf_eq : (qField physRealBasis h_full : QSpace PhysQIdx → ℂ) q =
        ((qFieldReRep physRealBasis h_full q : ℝ) : ℂ) := by
      rw [← hre]; exact Complex.ext rfl (by simp [him])
    rw [hp, stateDensity_toReal, hexp, Complex.ofReal_one, mul_one, hqf_eq,
      RCLike.inner_apply' (𝕜 := ℂ), hsw, Complex.real_smul, Complex.ofReal_pow, ← Complex.mul_conj',
      mul_comm Complex.I]
    ring
  have hRHS : ∫ q : QSpace ι, Complex.exp ((⟪Φ_band q, v⟫_ℝ : ℂ) * Complex.I) ∂μ_band =
      ⟪ψ, expField 1 h_full ψ⟫_ℂ := by
    rw [← (bandFockToQSpace b hb).inner_map_map, L2.inner_def]
    dsimp only [μ_band]
    have hd_meas : AEMeasurable (fun q : QSpace ι => ENNReal.ofReal
        (‖(bandFockToQSpace b hb ψ : QSpace ι → FockSpace OuterTransverse) q‖ ^ 2)) (qMeasure ι) :=
      ((Lp.aestronglyMeasurable (bandFockToQSpace b hb ψ)).norm.pow 2).aemeasurable.ennreal_ofReal
    rw [integral_withDensity_eq_integral_toReal_smul₀ hd_meas
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [cubeTranslateCLM_bandContField_pair_ae b hb hn' hR hle hx hxR v,
      qFieldReRep_ae_eq b (ballInclField h_ball),
      qField_real_im_zero hb hh_field_real,
      bandFockToQSpace_expField_ball_coeFn b hb h_ball hh_field_real ψ] with q hp hre him hexp
    have hexp' : (bandFockToQSpace b hb (expField 1 h_full ψ) : QSpace ι → FockSpace OuterTransverse) q =
        Complex.exp (Complex.I * (qField b (ballInclField h_ball) : QSpace ι → ℂ) q) •
          (bandFockToQSpace b hb ψ : QSpace ι → FockSpace OuterTransverse) q := hexp
    have hqf_eq : (qField b (ballInclField h_ball) : QSpace ι → ℂ) q =
        ((qFieldReRep b (ballInclField h_ball) q : ℝ) : ℂ) := by
      rw [← hre]; exact Complex.ext rfl (by simp [him])
    change (ENNReal.ofReal (‖(bandFockToQSpace b hb ψ : QSpace ι → FockSpace OuterTransverse) q‖ ^ 2)).toReal •
        Complex.exp ((⟪Φ_band q, v⟫_ℝ : ℂ) * Complex.I) = _
    rw [hp, ENNReal.toReal_ofReal (sq_nonneg _), hexp', hqf_eq, inner_smul_right,
      inner_self_eq_norm_sq_to_K, Complex.real_smul, Complex.ofReal_pow, mul_comm Complex.I]
    dsimp only [h_ball, wx, w, RCLike.ofReal_eq_complex_ofReal]
    exact mul_comm _ _
  exact hLHS.trans hRHS.symm

/-- **Exact Q-Space Potential Expectation Bridge (`physFieldA` ↔ `bandContField`)**:
for any continuous functional `Ξ₀ : RealFieldL2 → ℝ` with `DependsOnBall ρ Ξ₀`,
any `x ∈ closedCenteredCube n_e` (`n_e + 2 ρ ≤ n'_e`, `‖x‖ + ρ ≤ R`), and any
`ψ : FockSpace (TransversePhotonSpace 3)`,
`∫ q, Ξ₀ (fieldTranslate (-x) (physFieldA π R q)) ∂stateMeasure physRealBasis ψ`
`= ∫ q, Ξ₀ (cubeTranslateCLM n'_e hn' ρ x (bandContField b n'_e hn' q)) * ‖(bandFockToQSpace b hb ψ) q‖² ∂qMeasure ι`. -/
theorem integral_physFieldA_eq_integral_bandContField {ι : Type*}
    (b : HilbertBasis ι ℂ BallFieldSpace) (hb : ∀ m : ι, ballFieldConj.IsReal (b m))
    {n_e ρ n'_e R : ℝ} (hn' : 0 < n'_e) (hR : 0 < R)
    (hle : n_e + 2 * ρ ≤ n'_e) {x : Vec3} (hx : x ∈ closedCenteredCube n_e) (hxR : ‖x‖ + ρ ≤ R)
    {Ξ₀ : RealFieldL2 → ℝ} (hΞ_loc : DependsOnBall ρ Ξ₀) (hΞ_cont : Continuous Ξ₀)
    (ψ : FockSpace (TransversePhotonSpace 3)) :
    ∫ q : QSpace PhysQIdx, Ξ₀ (fieldTranslate (-x) (physFieldA Real.pi R Real.pi_pos hR q))
        ∂stateMeasure (reflectionConj 3) physRealBasis physRealBasis_isReal ψ =
      ∫ q : QSpace ι,
        Ξ₀ (cubeTranslateCLM n'_e hn' ρ x
          ((bandContField b n'_e hn' : QSpace ι → C(closedCenteredCube n'_e, Vec3)) q)) *
          ‖(bandFockToQSpace b hb ψ : QSpace ι → FockSpace OuterTransverse) q‖ ^ 2 ∂qMeasure ι := by
  let _ : MeasurableSpace RealFieldL2 := borel RealFieldL2
  have : BorelSpace RealFieldL2 := ⟨rfl⟩
  let μ_phys : Measure (QSpace PhysQIdx) :=
    stateMeasure (reflectionConj 3) physRealBasis physRealBasis_isReal ψ
  let Φ_phys : QSpace PhysQIdx → RealFieldL2 := fun q =>
    ballIndicatorL2 ρ (fieldTranslate (-x) (physFieldA Real.pi R Real.pi_pos hR q))
  let μ_band : Measure (QSpace ι) :=
    (qMeasure ι).withDensity (fun q => ENNReal.ofReal
      (‖(bandFockToQSpace b hb ψ : QSpace ι → FockSpace OuterTransverse) q‖ ^ 2))
  let Φ_band : QSpace ι → RealFieldL2 := fun q =>
    cubeTranslateCLM n'_e hn' ρ x
      ((bandContField b n'_e hn' : QSpace ι → C(closedCenteredCube n'_e, Vec3)) q)
  have hΦ_phys_m : AEMeasurable Φ_phys μ_phys :=
    ((((ballIndicatorL2 ρ).continuous.comp (fieldTranslate (-x)).continuous).comp_aestronglyMeasurable
      (physFieldChannel Real.pi R Real.pi_pos hR).aestronglyMeasurable_A).aemeasurable).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hΦ_band_m : AEMeasurable Φ_band μ_band :=
    (((cubeTranslateCLM n'_e hn' ρ x).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (bandContField b n'_e hn'))).aemeasurable).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hΞ_eq : ∀ q : QSpace PhysQIdx,
      Ξ₀ (fieldTranslate (-x) (physFieldA Real.pi R Real.pi_pos hR q)) = Ξ₀ (Φ_phys q) := fun q => by
    refine hΞ_loc _ _ ?_
    filter_upwards [ballIndicatorL2_coeFn_ae ρ (fieldTranslate (-x) (physFieldA Real.pi R Real.pi_pos hR q))]
      with y hy hmem
    rw [hy, Set.indicator_of_mem hmem]
  have hlaw := law_physFieldA_eq_law_bandContField b hb hn' hR hle hx hxR ψ
  have hmap_eq : ∫ q : QSpace PhysQIdx, Ξ₀ (Φ_phys q) ∂μ_phys =
      ∫ q : QSpace ι, Ξ₀ (Φ_band q) ∂μ_band := by
    rw [← integral_map hΦ_phys_m hΞ_cont.aestronglyMeasurable,
      ← integral_map hΦ_band_m hΞ_cont.aestronglyMeasurable]
    exact congrArg (fun m => ∫ A, Ξ₀ A ∂m) hlaw
  have hLHS : ∫ q : QSpace PhysQIdx, Ξ₀ (fieldTranslate (-x) (physFieldA Real.pi R Real.pi_pos hR q)) ∂μ_phys =
      ∫ q : QSpace PhysQIdx, Ξ₀ (Φ_phys q) ∂μ_phys :=
    integral_congr_ae (Eventually.of_forall hΞ_eq)
  have hRHS : ∫ q : QSpace ι, Ξ₀ (Φ_band q) ∂μ_band =
      ∫ q : QSpace ι, Ξ₀ (Φ_band q) *
        ‖(bandFockToQSpace b hb ψ : QSpace ι → FockSpace OuterTransverse) q‖ ^ 2 ∂qMeasure ι := by
    dsimp only [μ_band]
    have hd_meas : AEMeasurable (fun q : QSpace ι => ENNReal.ofReal
        (‖(bandFockToQSpace b hb ψ : QSpace ι → FockSpace OuterTransverse) q‖ ^ 2)) (qMeasure ι) :=
      ((Lp.aestronglyMeasurable (bandFockToQSpace b hb ψ)).norm.pow 2).aemeasurable.ennreal_ofReal
    rw [integral_withDensity_eq_integral_toReal_smul₀ hd_meas
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    change (ENNReal.ofReal (‖(bandFockToQSpace b hb ψ : QSpace ι → FockSpace OuterTransverse) q‖ ^ 2)).toReal •
        Ξ₀ (Φ_band q) = Ξ₀ (Φ_band q) * ‖(bandFockToQSpace b hb ψ : QSpace ι → FockSpace OuterTransverse) q‖ ^ 2
    rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, mul_comm]
  exact hLHS.trans (hmap_eq.trans hRHS)

end QSpaceLawBridge

/-! ### Section 2: Concrete Paper II Lemma F.1 (`lem:Wpm`, `appC_core.tex:5-22`) -/

section ConcreteLemmaWpm

/-- Normalized `C¹` electron trial state supported in `closedCenteredCube n_e`. -/
structure CubeElectronState (n_e : ℝ) where
  val : Vec3 → ℂ
  contDiff : ContDiff ℝ 1 val
  support_sub : Function.support val ⊆ closedCenteredCube n_e
  norm_sq_eq : ∫ x : Vec3, ‖val x‖ ^ 2 ∂volume = 1

private lemma closedCenteredCube_eq_closedBox (n_e : ℝ) :
    closedCenteredCube n_e = closedBox (fun _ : Fin 3 => -n_e / 2) (fun _ => n_e / 2) := by
  ext x
  simp only [closedCenteredCube, closedBox, mem_ofPred_eq, Set.mem_Icc, abs_le]
  refine forall_congr' fun i => ?_
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private lemma hasCompactSupport_norm_sq_c {f : Vec3 → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x => ‖f x‖ ^ 2) :=
  hf.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)

lemma CubeElectronState.tsupport_sub {n_e : ℝ} (ψ : CubeElectronState n_e) :
    tsupport ψ.val ⊆ closedCenteredCube n_e := by
  rw [closedCenteredCube_eq_closedBox]
  exact closure_minimal (closedCenteredCube_eq_closedBox n_e ▸ ψ.support_sub) (isClosed_closedBox _ _)

lemma CubeElectronState.hasCompactSupport {n_e : ℝ} (ψ : CubeElectronState n_e) :
    HasCompactSupport ψ.val :=
  (isCompact_closedBox (fun _ : Fin 3 => -n_e / 2) (fun _ => n_e / 2)).of_isClosed_subset
    (isClosed_tsupport ψ.val) (closedCenteredCube_eq_closedBox n_e ▸ ψ.tsupport_sub)

lemma CubeElectronState.integrable_norm_sq {n_e : ℝ} (ψ : CubeElectronState n_e) :
    Integrable (fun x : Vec3 => ‖ψ.val x‖ ^ 2) volume :=
  (ψ.contDiff.continuous.norm.pow 2).integrable_of_hasCompactSupport
    (hasCompactSupport_norm_sq_c ψ.hasCompactSupport)

/-- Nonemptiness of `CubeElectronState n_e` for every `n_e > 0`, witnessed by the smooth
normalized IMS window `imsWindowScaled 3 n_e`. -/
lemma CubeElectronState.nonempty {n_e : ℝ} (hn : 0 < n_e) : Nonempty (CubeElectronState n_e) := by
  refine ⟨⟨fun x => (imsWindowScaled 3 n_e x : ℂ), ?_, ?_, ?_⟩⟩
  · exact Complex.ofRealCLM.contDiff.comp ((contDiff_imsWindowScaled 3 n_e).of_le (by simp))
  · intro x hx
    have hx' : x ∈ tsupport (imsWindowScaled 3 n_e) := by
      refine subset_tsupport _ ?_
      simpa [Function.mem_support] using hx
    have ho := tsupport_imsWindowScaled_subset 3 hn hx'
    intro i
    have hi : x i ∈ Set.Ioo ((0 : Vec3) i - n_e / 2) ((0 : Vec3) i + n_e / 2) := ho i
    simp only [PiLp.zero_apply, zero_sub, zero_add, Set.mem_Ioo] at hi
    exact abs_le.2 ⟨by linarith [hi.1], by linarith [hi.2]⟩
  · have hpt : (fun x : Vec3 => ‖(imsWindowScaled 3 n_e x : ℂ)‖ ^ 2) =
        fun x : Vec3 => (imsWindowScaled 3 n_e x) ^ 2 := by
      funext x; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hpt]
    exact integral_imsWindowScaled_sq 3 hn

/-- Classical magnetic kinetic energy `(c/2) ∑_μ ∫ |-i ∂_μ ψ(x) - e a_μ(x) ψ(x)|² dx` on
`closedCenteredCube n_e` for a classical vector potential `a : C(closedCenteredCube n'_e, Vec3)`
(with `e` arbitrary; passing `-e` gives the `(p + e a)²` sign convention). -/
def cubeMagKinForm (n'_e : ℝ) (hn' : 0 < n'_e) (c e : ℝ)
    (a : C(closedCenteredCube n'_e, Vec3)) (ψ : Vec3 → ℂ) : ℝ :=
  (c / 2) * ∑ μ : Fin 3,
    ∫ x : Vec3, ‖-Complex.I * fderiv ℝ ψ x (stdBasis μ) -
      ((e * (a (clampCube n'_e hn' x) μ) : ℝ) : ℂ) * ψ x‖ ^ 2 ∂volume

lemma cubeMagKinForm_nonneg {n'_e : ℝ} (hn' : 0 < n'_e) {c : ℝ} (hc : 0 ≤ c) (e : ℝ)
    (a : C(closedCenteredCube n'_e, Vec3)) (ψ : Vec3 → ℂ) :
    0 ≤ cubeMagKinForm n'_e hn' c e a ψ :=
  mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)

/-- Potential expectation `∫ t' F (1 - Ξ(x, a)) |ψ(x)|² dx` for a box-supported field functional
`Ξ : Vec3 → C(closedCenteredCube n'_e, Vec3) → ℝ`. -/
def cubePotentialForm (n'_e : ℝ) (t' F : ℝ)
    (Ξ : Vec3 → C(closedCenteredCube n'_e, Vec3) → ℝ)
    (a : C(closedCenteredCube n'_e, Vec3)) (ψ : Vec3 → ℂ) : ℝ :=
  ∫ x : Vec3, (t' * F * (1 - Ξ x a)) * ‖ψ x‖ ^ 2 ∂volume

/-- Shifted electronic quadratic form `h̃[a](ψ) = T_el[a](ψ) + ∫ t' F (1 - Ξ(x, a)) |ψ|² + σ ∫ |ψ|²`
of Paper II Lemma F.1 (`appC_core.tex:8`). -/
def cubeShiftedForm (n'_e : ℝ) (hn' : 0 < n'_e) (c e t' F σ : ℝ)
    (Ξ : Vec3 → C(closedCenteredCube n'_e, Vec3) → ℝ)
    (a : C(closedCenteredCube n'_e, Vec3)) (ψ : Vec3 → ℂ) : ℝ :=
  cubeMagKinForm n'_e hn' c e a ψ + cubePotentialForm n'_e t' F Ξ a ψ +
    σ * ∫ x : Vec3, ‖ψ x‖ ^ 2 ∂volume

/-- Ground-state energy `inf σ(h'[a])` of `h'[a] = T_el[a] + t' F (1 - Ξ(·, a))` on `L²(𝒞_e)`. -/
def cubePerturbedGroundEnergy (n_e n'_e : ℝ) (hn' : 0 < n'_e) (c e t' F : ℝ)
    (Ξ : Vec3 → C(closedCenteredCube n'_e, Vec3) → ℝ)
    (a : C(closedCenteredCube n'_e, Vec3)) : ℝ :=
  ⨅ ψ : CubeElectronState n_e,
    (cubeMagKinForm n'_e hn' c e a ψ.val + cubePotentialForm n'_e t' F Ξ a ψ.val)

/-- Ground-state energy `inf σ(h̃[a])` of the shifted operator `h̃[a] = h'[a] + σ` on `L²(𝒞_e)`. -/
def cubeShiftedGroundEnergy (n_e n'_e : ℝ) (hn' : 0 < n'_e) (c e t' F σ : ℝ)
    (Ξ : Vec3 → C(closedCenteredCube n'_e, Vec3) → ℝ)
    (a : C(closedCenteredCube n'_e, Vec3)) : ℝ :=
  ⨅ ψ : CubeElectronState n_e,
    cubeShiftedForm n'_e hn' c e t' F σ Ξ a ψ.val

private lemma complex_norm_sq_Wpm (u v : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    (1 - δ) * ‖u‖ ^ 2 - δ⁻¹ * ‖v‖ ^ 2 ≤ ‖u - v‖ ^ 2 ∧
    ‖u - v‖ ^ 2 ≤ (1 + δ) * ‖u‖ ^ 2 + (1 + δ⁻¹) * ‖v‖ ^ 2 := by
  have hlo0 : (‖u‖ - ‖v‖) ^ 2 ≤ ‖u - v‖ ^ 2 := by
    have h1 : |‖u‖ - ‖v‖| ≤ ‖u - v‖ := abs_norm_sub_norm_le u v
    calc (‖u‖ - ‖v‖) ^ 2 = |‖u‖ - ‖v‖| ^ 2 := (sq_abs _).symm
      _ ≤ ‖u - v‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hhi0 : ‖u - v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2
  constructor
  · have hmul : δ * ((1 - δ) * ‖u‖ ^ 2 - δ⁻¹ * ‖v‖ ^ 2) ≤ δ * (‖u‖ - ‖v‖) ^ 2 := by
      have hrew : δ * ((1 - δ) * ‖u‖ ^ 2 - δ⁻¹ * ‖v‖ ^ 2) =
          δ * (1 - δ) * ‖u‖ ^ 2 - ‖v‖ ^ 2 := by field_simp [hδ.ne']
      rw [hrew]
      nlinarith [sq_nonneg (δ * ‖u‖ - ‖v‖), sq_nonneg ‖v‖]
    exact (le_of_mul_le_mul_left hmul hδ).trans hlo0
  · have hmul : δ * (‖u‖ + ‖v‖) ^ 2 ≤ δ * ((1 + δ) * ‖u‖ ^ 2 + (1 + δ⁻¹) * ‖v‖ ^ 2) := by
      have hrew : δ * ((1 + δ) * ‖u‖ ^ 2 + (1 + δ⁻¹) * ‖v‖ ^ 2) =
          δ * (1 + δ) * ‖u‖ ^ 2 + (δ + 1) * ‖v‖ ^ 2 := by field_simp [hδ.ne']
      rw [hrew]
      nlinarith [sq_nonneg (δ * ‖u‖ - ‖v‖)]
    exact hhi0.trans (le_of_mul_le_mul_left hmul hδ)

private lemma integrable_cubeMagKin_integrand {n_e n'_e : ℝ} (hn' : 0 < n'_e) (e : ℝ)
    (a : C(closedCenteredCube n'_e, Vec3)) (ψ : CubeElectronState n_e) (μ : Fin 3) :
    Integrable (fun x : Vec3 =>
      ‖-Complex.I * fderiv ℝ ψ.val x (stdBasis μ) -
        ((e * (a (clampCube n'_e hn' x) μ) : ℝ) : ℂ) * ψ.val x‖ ^ 2) volume := by
  have hcont_d : Continuous (fun x : Vec3 => fderiv ℝ ψ.val x (stdBasis μ)) :=
    (ψ.contDiff.continuous_fderiv (by decide)).clm_apply continuous_const
  have hcont_a : Continuous (fun x : Vec3 => ((e * (a (clampCube n'_e hn' x) μ) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) μ).comp
        (a.continuous.comp (continuous_clampCube n'_e hn'))))
  have hcont : Continuous (fun x : Vec3 =>
      ‖-Complex.I * fderiv ℝ ψ.val x (stdBasis μ) -
        ((e * (a (clampCube n'_e hn' x) μ) : ℝ) : ℂ) * ψ.val x‖ ^ 2) :=
    ((continuous_const.mul hcont_d).sub (hcont_a.mul ψ.contDiff.continuous)).norm.pow 2
  have hcs_d : HasCompactSupport (fun x : Vec3 => -Complex.I * fderiv ℝ ψ.val x (stdBasis μ)) :=
    ((ψ.hasCompactSupport.fderiv (𝕜 := ℝ)).comp_left
      (g := fun L : Vec3 →L[ℝ] ℂ => L (stdBasis μ)) (by simp)).mul_left
  have hcs_a : HasCompactSupport (fun x : Vec3 =>
      ((e * (a (clampCube n'_e hn' x) μ) : ℝ) : ℂ) * ψ.val x) :=
    ψ.hasCompactSupport.mul_left
  exact hcont.integrable_of_hasCompactSupport (hasCompactSupport_norm_sq_c (hcs_d.sub hcs_a))

/-- **Exact Magnetic Kinetic `(W±)` Inequality on `closedCenteredCube n_e`**:
for `c ≥ 0`, `e : ℝ`, `δ > 0`, `a, b : C(closedCenteredCube n'_e, Vec3)`, and any normalized
`ψ : CubeElectronState n_e`, the magnetic kinetic energy `T_el[a](ψ)` satisfies `(W±)` with
exact constant `C_W = (c / 2) e²` in `‖b‖ = ‖b‖_{∞, 𝒞'_e}`. -/
theorem cubeMagKinForm_Wpm {n_e n'_e : ℝ} (hn' : 0 < n'_e) {c : ℝ} (hc : 0 ≤ c) (e : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (a b : C(closedCenteredCube n'_e, Vec3))
    (ψ : CubeElectronState n_e) :
    (1 - δ) * cubeMagKinForm n'_e hn' c e a ψ.val - ((c / 2) * e ^ 2) / δ * ‖b‖ ^ 2 ≤
      cubeMagKinForm n'_e hn' c e (a + b) ψ.val ∧
    cubeMagKinForm n'_e hn' c e (a + b) ψ.val ≤
      (1 + δ) * cubeMagKinForm n'_e hn' c e a ψ.val +
        ((c / 2) * e ^ 2) * (1 + δ⁻¹) * ‖b‖ ^ 2 := by
  let u (μ : Fin 3) (x : Vec3) : ℂ :=
    -Complex.I * fderiv ℝ ψ.val x (stdBasis μ) - ((e * (a (clampCube n'_e hn' x) μ) : ℝ) : ℂ) * ψ.val x
  let v (μ : Fin 3) (x : Vec3) : ℂ :=
    ((e * (b (clampCube n'_e hn' x) μ) : ℝ) : ℂ) * ψ.val x
  have huv_eq : ∀ (μ : Fin 3) (x : Vec3),
      -Complex.I * fderiv ℝ ψ.val x (stdBasis μ) -
        ((e * ((a + b) (clampCube n'_e hn' x) μ) : ℝ) : ℂ) * ψ.val x =
      u μ x - v μ x := fun μ x => by
    dsimp only [u, v]
    rw [ContinuousMap.add_apply, PiLp.add_apply, mul_add, Complex.ofReal_add, add_mul]; ring
  have hint_u : ∀ μ : Fin 3, Integrable (fun x : Vec3 => ‖u μ x‖ ^ 2) volume :=
    fun μ => integrable_cubeMagKin_integrand hn' e a ψ μ
  have hint_ab : ∀ μ : Fin 3, Integrable (fun x : Vec3 => ‖u μ x - v μ x‖ ^ 2) volume := fun μ => by
    have h := integrable_cubeMagKin_integrand hn' e (a + b) ψ μ
    exact h.congr (Eventually.of_forall fun x => by dsimp only; rw [huv_eq μ x])
  have hint_v : ∀ μ : Fin 3, Integrable (fun x : Vec3 => ‖v μ x‖ ^ 2) volume := fun μ => by
    have hcont : Continuous (fun x : Vec3 => ‖v μ x‖ ^ 2) :=
      ((Complex.continuous_ofReal.comp (continuous_const.mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) μ).comp
          (b.continuous.comp (continuous_clampCube n'_e hn'))))).mul ψ.contDiff.continuous).norm.pow 2
    exact hcont.integrable_of_hasCompactSupport (hasCompactSupport_norm_sq_c ψ.hasCompactSupport.mul_left)
  have hv_sum_le : ∑ μ : Fin 3, ∫ x : Vec3, ‖v μ x‖ ^ 2 ∂volume ≤ e ^ 2 * ‖b‖ ^ 2 := by
    rw [← integral_finsetSum Finset.univ fun μ _ => hint_v μ]
    have hpt : ∀ x : Vec3, ∑ μ : Fin 3, ‖v μ x‖ ^ 2 ≤ (e ^ 2 * ‖b‖ ^ 2) * ‖ψ.val x‖ ^ 2 := fun x => by
      have hrew : ∑ μ : Fin 3, ‖v μ x‖ ^ 2 =
          (e ^ 2 * ‖b (clampCube n'_e hn' x)‖ ^ 2) * ‖ψ.val x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun μ _ => ?_
        dsimp only [v]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow]
        simp only [Real.norm_eq_abs, sq_abs]
      rw [hrew]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (b.norm_coe_le_norm _) 2) (sq_nonneg e))
        (sq_nonneg _)
    calc ∫ x : Vec3, ∑ μ : Fin 3, ‖v μ x‖ ^ 2 ∂volume
        ≤ ∫ x : Vec3, (e ^ 2 * ‖b‖ ^ 2) * ‖ψ.val x‖ ^ 2 ∂volume :=
          integral_mono (integrable_finsetSum Finset.univ fun μ _ => hint_v μ)
            (ψ.integrable_norm_sq.const_mul _) hpt
      _ = (e ^ 2 * ‖b‖ ^ 2) * ∫ x : Vec3, ‖ψ.val x‖ ^ 2 ∂volume := integral_const_mul _ _
      _ = e ^ 2 * ‖b‖ ^ 2 := by rw [ψ.norm_sq_eq, mul_one]
  have hlo_μ : ∀ μ : Fin 3,
      (1 - δ) * (∫ x : Vec3, ‖u μ x‖ ^ 2 ∂volume) - δ⁻¹ * (∫ x : Vec3, ‖v μ x‖ ^ 2 ∂volume) ≤
        ∫ x : Vec3, ‖u μ x - v μ x‖ ^ 2 ∂volume := fun μ => by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub ((hint_u μ).const_mul (1 - δ)) ((hint_v μ).const_mul δ⁻¹)]
    exact integral_mono (((hint_u μ).const_mul (1 - δ)).sub ((hint_v μ).const_mul δ⁻¹))
      (hint_ab μ) fun x => (complex_norm_sq_Wpm (u μ x) (v μ x) hδ).1
  have hhi_μ : ∀ μ : Fin 3,
      ∫ x : Vec3, ‖u μ x - v μ x‖ ^ 2 ∂volume ≤
        (1 + δ) * (∫ x : Vec3, ‖u μ x‖ ^ 2 ∂volume) +
          (1 + δ⁻¹) * (∫ x : Vec3, ‖v μ x‖ ^ 2 ∂volume) := fun μ => by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint_u μ).const_mul (1 + δ)) ((hint_v μ).const_mul (1 + δ⁻¹))]
    exact integral_mono (hint_ab μ)
      (((hint_u μ).const_mul (1 + δ)).add ((hint_v μ).const_mul (1 + δ⁻¹)))
      fun x => (complex_norm_sq_Wpm (u μ x) (v μ x) hδ).2
  have hab_eq : cubeMagKinForm n'_e hn' c e (a + b) ψ.val =
      (c / 2) * ∑ μ : Fin 3, ∫ x : Vec3, ‖u μ x - v μ x‖ ^ 2 ∂volume := by
    unfold cubeMagKinForm
    congr 1; refine Finset.sum_congr rfl fun μ _ => integral_congr_ae (Eventually.of_forall fun x => by
      dsimp only; rw [huv_eq μ x])
  rw [hab_eq]
  change (1 - δ) * ((c / 2) * ∑ μ : Fin 3, ∫ x : Vec3, ‖u μ x‖ ^ 2 ∂volume) -
        ((c / 2) * e ^ 2) / δ * ‖b‖ ^ 2 ≤ _ ∧
      _ ≤ (1 + δ) * ((c / 2) * ∑ μ : Fin 3, ∫ x : Vec3, ‖u μ x‖ ^ 2 ∂volume) +
        ((c / 2) * e ^ 2) * (1 + δ⁻¹) * ‖b‖ ^ 2
  have hsum_lo := Finset.sum_le_sum fun μ (_ : μ ∈ Finset.univ) => hlo_μ μ
  have hsum_hi := Finset.sum_le_sum fun μ (_ : μ ∈ Finset.univ) => hhi_μ μ
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_lo
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_hi
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hsum_lo (by linarith : 0 ≤ c / 2)
    have h2 : (c / 2) * (δ⁻¹ * ∑ μ : Fin 3, ∫ x : Vec3, ‖v μ x‖ ^ 2 ∂volume) ≤
        ((c / 2) * e ^ 2) / δ * ‖b‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hv_sum_le (by positivity : 0 ≤ (c / 2) * δ⁻¹)
      have hrw : (c / 2) * δ⁻¹ * (e ^ 2 * ‖b‖ ^ 2) = ((c / 2) * e ^ 2) / δ * ‖b‖ ^ 2 := by
        field_simp [hδ.ne']
      linarith
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hsum_hi (by linarith : 0 ≤ c / 2)
    have h2 : (c / 2) * ((1 + δ⁻¹) * ∑ μ : Fin 3, ∫ x : Vec3, ‖v μ x‖ ^ 2 ∂volume) ≤
        ((c / 2) * e ^ 2) * (1 + δ⁻¹) * ‖b‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hv_sum_le (by positivity : 0 ≤ (c / 2) * (1 + δ⁻¹))
      linarith
    linarith

/-- **Paper II, Lemma F.1 (`lem:Wpm`, form inequalities on `L²(𝒞_e)`)**:
if `Ξ : Vec3 → C(closedCenteredCube n'_e, Vec3) → ℝ` is continuous in `x`, takes values in `[0, 1]`,
and is `L_Ξ`-Lipschitz in `a` (`|Ξ x (a + b) - Ξ x a| ≤ L_Ξ ‖b‖`), then `h̃[a](ψ) = T_el[a](ψ) +
∫ t' F (1 - Ξ(x, a)) |ψ(x)|² dx + σ` satisfies `(W±)` with `C'_W = (c/2) e² + (t' F L_Ξ)² / (4 σ)`
for every normalized `ψ : CubeElectronState n_e`, `a, b : C(closedCenteredCube n'_e, Vec3)`, `δ > 0`. -/
theorem paperII_lem_Wpm_form {n_e n'_e : ℝ} (hn' : 0 < n'_e)
    {c : ℝ} (e : ℝ) {t' F L_Xi σ δ : ℝ} (hc : 0 ≤ c) (ht' : 0 ≤ t') (hF : 0 ≤ F) (hσ : 0 < σ) (hδ : 0 < δ)
    {Ξ : Vec3 → C(closedCenteredCube n'_e, Vec3) → ℝ}
    (hΞ_cont : ∀ a, Continuous (fun x : Vec3 => Ξ x a))
    (hΞ_Icc : ∀ x a, 0 ≤ Ξ x a ∧ Ξ x a ≤ 1)
    (hΞ_lip : ∀ x a b, |Ξ x (a + b) - Ξ x a| ≤ L_Xi * ‖b‖)
    (a b : C(closedCenteredCube n'_e, Vec3)) (ψ : CubeElectronState n_e) :
    let C'_W := lemWpmConst ((c / 2) * e ^ 2) t' F L_Xi σ
    0 ≤ cubeShiftedForm n'_e hn' c e t' F σ Ξ a ψ.val ∧
    ((1 - δ) * cubeShiftedForm n'_e hn' c e t' F σ Ξ a ψ.val - C'_W / δ * ‖b‖ ^ 2 ≤
        cubeShiftedForm n'_e hn' c e t' F σ Ξ (a + b) ψ.val ∧
      cubeShiftedForm n'_e hn' c e t' F σ Ξ (a + b) ψ.val ≤
        (1 + δ) * cubeShiftedForm n'_e hn' c e t' F σ Ξ a ψ.val +
          C'_W * (1 + δ⁻¹) * ‖b‖ ^ 2) := by
  intro C'_W
  have hint_Ξ : ∀ a' : C(closedCenteredCube n'_e, Vec3),
      Integrable (fun x : Vec3 => Ξ x a' * ‖ψ.val x‖ ^ 2) volume := fun a' =>
    ((hΞ_cont a').mul (ψ.contDiff.continuous.norm.pow 2)).integrable_of_hasCompactSupport
      ((hasCompactSupport_norm_sq_c ψ.hasCompactSupport).mul_left)
  let Xi_a : ℝ := ∫ x : Vec3, Ξ x a * ‖ψ.val x‖ ^ 2 ∂volume
  let Xi_ab : ℝ := ∫ x : Vec3, Ξ x (a + b) * ‖ψ.val x‖ ^ 2 ∂volume
  have hXi_a_Icc : 0 ≤ Xi_a ∧ Xi_a ≤ 1 := by
    refine ⟨integral_nonneg fun x => mul_nonneg (hΞ_Icc x a).1 (sq_nonneg _), ?_⟩
    calc Xi_a ≤ ∫ x : Vec3, ‖ψ.val x‖ ^ 2 ∂volume :=
          integral_mono (hint_Ξ a) ψ.integrable_norm_sq fun x => by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right (hΞ_Icc x a).2 (sq_nonneg _)
      _ = 1 := ψ.norm_sq_eq
  have hXi_lip : |Xi_ab - Xi_a| ≤ L_Xi * ‖b‖ := by
    have hdiff : Xi_ab - Xi_a = ∫ x : Vec3, (Ξ x (a + b) - Ξ x a) * ‖ψ.val x‖ ^ 2 ∂volume := by
      dsimp only [Xi_ab, Xi_a]
      rw [← integral_sub (hint_Ξ (a + b)) (hint_Ξ a)]
      refine integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [hdiff]
    calc |∫ x : Vec3, (Ξ x (a + b) - Ξ x a) * ‖ψ.val x‖ ^ 2 ∂volume|
        ≤ ∫ x : Vec3, |(Ξ x (a + b) - Ξ x a) * ‖ψ.val x‖ ^ 2| ∂volume :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x : Vec3, (L_Xi * ‖b‖) * ‖ψ.val x‖ ^ 2 ∂volume := by
          refine integral_mono (((hint_Ξ (a + b)).sub (hint_Ξ a)).congr
              (Eventually.of_forall fun x => by dsimp only [Pi.sub_apply]; ring)).abs
            (ψ.integrable_norm_sq.const_mul _) fun x => ?_
          rw [abs_mul, abs_of_nonneg (sq_nonneg ‖ψ.val x‖)]
          exact mul_le_mul_of_nonneg_right (hΞ_lip x a b) (sq_nonneg _)
      _ = (L_Xi * ‖b‖) * ∫ x : Vec3, ‖ψ.val x‖ ^ 2 ∂volume := integral_const_mul _ _
      _ = L_Xi * ‖b‖ := by rw [ψ.norm_sq_eq, mul_one]
  have hpot_eq : ∀ a' : C(closedCenteredCube n'_e, Vec3),
      cubePotentialForm n'_e t' F Ξ a' ψ.val =
        t' * F * (1 - ∫ x : Vec3, Ξ x a' * ‖ψ.val x‖ ^ 2 ∂volume) := fun a' => by
    unfold cubePotentialForm
    have hrew : (fun x : Vec3 => (t' * F * (1 - Ξ x a')) * ‖ψ.val x‖ ^ 2) =
        fun x => (t' * F) * (‖ψ.val x‖ ^ 2 - Ξ x a' * ‖ψ.val x‖ ^ 2) := by
      funext x; ring
    rw [hrew, integral_const_mul, integral_sub ψ.integrable_norm_sq (hint_Ξ a'), ψ.norm_sq_eq]
  have hsh_a : cubeShiftedForm n'_e hn' c e t' F σ Ξ a ψ.val =
      cubeMagKinForm n'_e hn' c e a ψ.val + t' * F * (1 - Xi_a) + σ := by
    unfold cubeShiftedForm; rw [hpot_eq a, ψ.norm_sq_eq, mul_one]
  have hsh_ab : cubeShiftedForm n'_e hn' c e t' F σ Ξ (a + b) ψ.val =
      cubeMagKinForm n'_e hn' c e (a + b) ψ.val + t' * F * (1 - Xi_ab) + σ := by
    unfold cubeShiftedForm; rw [hpot_eq (a + b), ψ.norm_sq_eq, mul_one]
  have hnn : 0 ≤ cubeShiftedForm n'_e hn' c e t' F σ Ξ a ψ.val := by
    rw [hsh_a]
    have h1 := cubeMagKinForm_nonneg hn' hc e a ψ.val
    have h2 : 0 ≤ t' * F * (1 - Xi_a) := mul_nonneg (mul_nonneg ht' hF) (by linarith [hXi_a_Icc.2])
    linarith
  have hkin := cubeMagKinForm_Wpm hn' hc e hδ a b ψ
  have hWpm := lem_Wpm_form_bounds ht' hF hσ hδ hXi_a_Icc hXi_lip hkin.1 hkin.2
  rw [hsh_a, hsh_ab]
  exact ⟨by rw [← hsh_a]; exact hnn, hWpm⟩

lemma cubeShiftedGroundEnergy_eq_add_sigma {n_e n'_e : ℝ} (hn : 0 < n_e) (hn' : 0 < n'_e)
    {c e t' F σ : ℝ} (hc : 0 ≤ c) (ht' : 0 ≤ t') (hF : 0 ≤ F)
    {Ξ : Vec3 → C(closedCenteredCube n'_e, Vec3) → ℝ}
    (hΞ_Icc : ∀ x a, 0 ≤ Ξ x a ∧ Ξ x a ≤ 1)
    (a : C(closedCenteredCube n'_e, Vec3)) :
    cubeShiftedGroundEnergy n_e n'_e hn' c e t' F σ Ξ a =
      cubePerturbedGroundEnergy n_e n'_e hn' c e t' F Ξ a + σ := by
  have : Nonempty (CubeElectronState n_e) := CubeElectronState.nonempty hn
  have hbdd : BddBelow (Set.range fun ψ : CubeElectronState n_e =>
      cubeMagKinForm n'_e hn' c e a ψ.val + cubePotentialForm n'_e t' F Ξ a ψ.val) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨ψ, rfl⟩
    exact add_nonneg (cubeMagKinForm_nonneg hn' hc e a ψ.val)
      (integral_nonneg fun x => mul_nonneg (mul_nonneg (mul_nonneg ht' hF) (by linarith [(hΞ_Icc x a).2]))
        (sq_nonneg _))
  have hbdd_s : BddBelow (Set.range fun ψ : CubeElectronState n_e =>
      (cubeMagKinForm n'_e hn' c e a ψ.val + cubePotentialForm n'_e t' F Ξ a ψ.val) + σ) := by
    refine ⟨σ, ?_⟩
    rintro _ ⟨ψ, rfl⟩
    have h0 : 0 ≤ cubeMagKinForm n'_e hn' c e a ψ.val + cubePotentialForm n'_e t' F Ξ a ψ.val :=
      add_nonneg (cubeMagKinForm_nonneg hn' hc e a ψ.val)
        (integral_nonneg fun x => mul_nonneg (mul_nonneg (mul_nonneg ht' hF) (by linarith [(hΞ_Icc x a).2]))
          (sq_nonneg _))
    linarith
  unfold cubeShiftedGroundEnergy cubePerturbedGroundEnergy cubeShiftedForm
  have hrew : (fun ψ : CubeElectronState n_e =>
        cubeMagKinForm n'_e hn' c e a ψ.val + cubePotentialForm n'_e t' F Ξ a ψ.val +
          σ * ∫ x : Vec3, ‖ψ.val x‖ ^ 2 ∂volume) =
      fun ψ => (cubeMagKinForm n'_e hn' c e a ψ.val + cubePotentialForm n'_e t' F Ξ a ψ.val) + σ := by
    funext ψ; rw [ψ.norm_sq_eq, mul_one]
  rw [hrew]
  refine le_antisymm ?_ ?_
  · rw [← sub_le_iff_le_add]
    exact le_ciInf fun ψ => sub_le_iff_le_add.2 (ciInf_le hbdd_s ψ)
  · exact le_ciInf fun ψ => add_le_add (ciInf_le hbdd ψ) le_rfl

/-- **Paper II, Lemma F.1 (`lem:Wpm`, ground-state energy `(W±)` on `C(closedCenteredCube n'_e, Vec3)`)**:
for `0 < δ ≤ 1`, `W̃(a) = cubeShiftedGroundEnergy ... a ≥ 0` satisfies `(W±)` with exact constant
`C'_W = (c/2) e² + (t' F L_Ξ)² / (4 σ)`! -/
theorem paperII_lem_Wpm_ground_energy {n_e n'_e : ℝ} (hn : 0 < n_e) (hn' : 0 < n'_e)
    {c : ℝ} (e : ℝ) {t' F L_Xi σ δ : ℝ} (hc : 0 ≤ c) (ht' : 0 ≤ t') (hF : 0 ≤ F) (hσ : 0 < σ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {Ξ : Vec3 → C(closedCenteredCube n'_e, Vec3) → ℝ}
    (hΞ_cont : ∀ a, Continuous (fun x : Vec3 => Ξ x a))
    (hΞ_Icc : ∀ x a, 0 ≤ Ξ x a ∧ Ξ x a ≤ 1)
    (hΞ_lip : ∀ x a b, |Ξ x (a + b) - Ξ x a| ≤ L_Xi * ‖b‖)
    (a b : C(closedCenteredCube n'_e, Vec3)) :
    let W_a := cubeShiftedGroundEnergy n_e n'_e hn' c e t' F σ Ξ a
    let W_ab := cubeShiftedGroundEnergy n_e n'_e hn' c e t' F σ Ξ (a + b)
    let C'_W := lemWpmConst ((c / 2) * e ^ 2) t' F L_Xi σ
    0 ≤ W_a ∧
    (1 - δ) * W_a - C'_W / δ * ‖b‖ ^ 2 ≤ W_ab ∧
    W_ab ≤ (1 + δ) * W_a + C'_W * (1 + δ⁻¹) * ‖b‖ ^ 2 := by
  intro W_a W_ab C'_W
  have : Nonempty (CubeElectronState n_e) := CubeElectronState.nonempty hn
  have hbdd : ∀ a' : C(closedCenteredCube n'_e, Vec3),
      BddBelow (Set.range fun ψ : CubeElectronState n_e =>
        cubeShiftedForm n'_e hn' c e t' F σ Ξ a' ψ.val) := fun a' =>
    ⟨0, by
      rintro _ ⟨ψ, rfl⟩
      exact (paperII_lem_Wpm_form hn' e hc ht' hF hσ hδ0 hΞ_cont hΞ_Icc hΞ_lip a' 0 ψ).1⟩
  have hWa_nn : 0 ≤ W_a :=
    le_ciInf fun ψ => (paperII_lem_Wpm_form hn' e hc ht' hF hσ hδ0 hΞ_cont hΞ_Icc hΞ_lip a b ψ).1
  refine ⟨hWa_nn, ?_, ?_⟩
  · refine le_ciInf fun ψ => ?_
    have hform := (paperII_lem_Wpm_form hn' e hc ht' hF hσ hδ0 hΞ_cont hΞ_Icc hΞ_lip a b ψ).2.1
    have hinf_le : W_a ≤ cubeShiftedForm n'_e hn' c e t' F σ Ξ a ψ.val := ciInf_le (hbdd a) ψ
    have hmul := mul_le_mul_of_nonneg_left hinf_le (by linarith : 0 ≤ 1 - δ)
    linarith
  · have hstep : ∀ ψ : CubeElectronState n_e,
        W_ab ≤ (1 + δ) * cubeShiftedForm n'_e hn' c e t' F σ Ξ a ψ.val +
          C'_W * (1 + δ⁻¹) * ‖b‖ ^ 2 := fun ψ =>
      (ciInf_le (hbdd (a + b)) ψ).trans
        (paperII_lem_Wpm_form hn' e hc ht' hF hσ hδ0 hΞ_cont hΞ_Icc hΞ_lip a b ψ).2.2
    have hdiv : ∀ ψ : CubeElectronState n_e,
        (W_ab - C'_W * (1 + δ⁻¹) * ‖b‖ ^ 2) / (1 + δ) ≤
          cubeShiftedForm n'_e hn' c e t' F σ Ξ a ψ.val := fun ψ => by
      rw [div_le_iff₀ (by linarith : 0 < 1 + δ)]
      linarith [hstep ψ]
    have hle : (W_ab - C'_W * (1 + δ⁻¹) * ‖b‖ ^ 2) / (1 + δ) ≤ W_a := le_ciInf hdiv
    rw [div_le_iff₀ (by linarith : 0 < 1 + δ)] at hle
    linarith

/-- **Automatic `RealFieldL2`-Lipschitz Specialization of Lemma F.1 (`lem:Wpm`)**:
any `L₂`-Lipschitz functional `Ξ₀ : RealFieldL2 → [0, 1]` induces via `cubeTranslateCLM n'_e hn' ρ x`
a box-supported functional `Ξ(x, a) = Ξ₀(cubeTranslateCLM n'_e hn' ρ x a)` satisfying `(W±)` on
`C(closedCenteredCube n'_e, Vec3)` with `L_Ξ = L₂ * √(volume.real (closedBall 0 ρ))`! -/
theorem paperII_lem_Wpm_realFieldL2 {n_e ρ n'_e : ℝ} (hn : 0 < n_e) (hn' : 0 < n'_e)
    {c : ℝ} (e : ℝ) {t' F L₂ σ δ : ℝ} (hc : 0 ≤ c) (ht' : 0 ≤ t') (hF : 0 ≤ F) (hL₂ : 0 ≤ L₂)
    (hσ : 0 < σ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {Ξ₀ : RealFieldL2 → ℝ} (hΞ_Icc : ∀ A, 0 ≤ Ξ₀ A ∧ Ξ₀ A ≤ 1)
    (hΞ_lip : ∀ A B, |Ξ₀ A - Ξ₀ B| ≤ L₂ * ‖A - B‖)
    (a b : C(closedCenteredCube n'_e, Vec3)) :
    let Ξ : Vec3 → C(closedCenteredCube n'_e, Vec3) → ℝ :=
      fun x a' => Ξ₀ (cubeTranslateCLM n'_e hn' ρ x a')
    let L_Xi := L₂ * Real.sqrt (volume.real (Metric.closedBall (0 : Vec3) ρ))
    let W_a := cubeShiftedGroundEnergy n_e n'_e hn' c e t' F σ Ξ a
    let W_ab := cubeShiftedGroundEnergy n_e n'_e hn' c e t' F σ Ξ (a + b)
    let C'_W := lemWpmConst ((c / 2) * e ^ 2) t' F L_Xi σ
    0 ≤ W_a ∧
    (1 - δ) * W_a - C'_W / δ * ‖b‖ ^ 2 ≤ W_ab ∧
    W_ab ≤ (1 + δ) * W_a + C'_W * (1 + δ⁻¹) * ‖b‖ ^ 2 := by
  have hΞ₀_cont : Continuous Ξ₀ := by
    rw [Metric.continuous_iff]
    intro A ε hε
    refine ⟨ε / (L₂ + 1), div_pos hε (by linarith), fun B hB => ?_⟩
    rw [dist_eq_norm] at hB
    rw [Real.dist_eq]
    calc |Ξ₀ B - Ξ₀ A| ≤ L₂ * ‖B - A‖ := hΞ_lip B A
      _ ≤ (L₂ + 1) * ‖B - A‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (L₂ + 1) * (ε / (L₂ + 1)) := mul_lt_mul_of_pos_left hB (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  exact paperII_lem_Wpm_ground_energy hn hn' e hc ht' hF hσ hδ0 hδ1
    (fun a' => hΞ₀_cont.comp ((continuous_cubeTranslateCLM_uncurry n'_e hn' ρ).comp
      (continuous_id.prodMk continuous_const)))
    (fun x a' => hΞ_Icc _)
    (fun x a' b' => cubeTranslateCLM_lipschitz hn' hL₂ hΞ_lip x a' b') a b

/-- **Paper II, Lemma F.1 (`lem:Wpm`, Periodization Spectral Transfer & `δ → 0+` Odd-`L` Limit)**:
given any `E_inf, M ∈ ℝ` and a sequence of odd-torus energies `E_L : ℕ → ℝ` satisfying:
1. the uniform torus lower bound `M ≤ E_L L` for all sufficiently large odd `L ≥ L_min`, and
2. Paper I `thm:periodization(a)` applied to the shifted operator `h̃ = h' + σ` (`σ > 0`): for every
   `δ ∈ (0, 1/2]` there exists `L₀` such that every `L ≥ L₀` obeys
   `E_inf + σ ≥ ((1 - δ)/(1 + δ)) (E_L L + σ) - δ`,
we conclude `M ≤ E_inf` (removing the torus along the odd-`L` subsequence with zero additive loss!). -/
theorem paperII_lem_Wpm_periodization_limit {E_inf M σ : ℝ} (hσ : 0 < σ)
    (E_L : ℕ → ℝ) (L_min : ℕ)
    (hTorus : ∀ L : ℕ, Odd L → L_min ≤ L → M ≤ E_L L)
    (hPer : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
        E_inf + σ ≥ (1 - δ) / (1 + δ) * (E_L L + σ) - δ) :
    M ≤ E_inf := by
  refine lem_Wpm_limit_lower hσ fun δ hδ0 hδ1 => ?_
  obtain ⟨L₀, hL₀⟩ := hPer δ hδ0 hδ1
  let L : ℕ := 2 * max L₀ L_min + 1
  have hL_odd : Odd L := ⟨max L₀ L_min, rfl⟩
  have hL_ge0 : L₀ ≤ L := by omega
  have hL_gem : L_min ≤ L := by omega
  exact ⟨E_L L, hTorus L hL_odd hL_gem, lem_Wpm_spectral_transfer hδ0 (hL₀ L hL_ge0)⟩

end ConcreteLemmaWpm

/-! ### Section 3: Concrete `prop:MF(a)–(c)`, `lem:avg`, and Fiber Inequality `eq:630P` -/

section PropMFAndAvg

/-- Exact equality of coupling data `PartI.pfSharpCutoffData Λ hΛ = Statements.sharpCutoffData Λ hΛ`. -/
theorem pfSharpCutoffData_eq_sharpCutoffData (Λ : ℝ) (hΛ : 0 < Λ) :
    PartI.pfSharpCutoffData Λ hΛ = Statements.sharpCutoffData Λ hΛ := by
  rcases h1 : PartI.pfSharpCutoffData Λ hΛ with ⟨f1, _, _, _, _⟩
  rcases h2 : Statements.sharpCutoffData Λ hΛ with ⟨f2, _, _, _, _⟩
  congr 1
  funext k
  have h1' : f1 k = if ‖k‖ ≤ Λ then (((Real.sqrt ((2 * Real.pi) ^ 3))⁻¹ : ℝ) : ℂ) else 0 := by
    have := congrFun (congrArg CouplingData.formFactor h1.symm) k
    exact this
  have h2' : f2 k = if ‖k‖ ≤ Λ then (((2 * Real.pi : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) else 0 := by
    have := congrFun (congrArg CouplingData.formFactor h2.symm) k
    exact this
  rw [h1', h2']
  by_cases hle : ‖k‖ ≤ Λ
  · simp only [hle, ↓reduceIte]
    congr 1
    rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3,
      ← Real.rpow_mul (by positivity)]
    norm_num
  · simp [hle]

/-- Exact operator equality `partIIFiberHamiltonian c (-e) hc P = Statements.pfFiberComp c π e hc π_pos P`. -/
theorem partIIFiberHamiltonian_eq_pfFiberComp (c e : ℝ) (hc : 0 < c) (P : Vec3) :
    partIIFiberHamiltonian c (-e) hc P =
      Statements.pfFiberComp c Real.pi e hc Real.pi_pos P := by
  unfold partIIFiberHamiltonian Statements.pfFiberComp
  rw [pfSharpCutoffData_eq_sharpCutoffData Real.pi Real.pi_pos]

/-- Exact equality of `fullHamiltonian` for `bandCouplingData` and `Statements.sharpCutoffData π`. -/
theorem fullHamiltonian_bandCouplingData_eq_sharpCutoff (c e : ℝ) (hc : 0 < c) :
    fullHamiltonian bandCouplingData c e 1 hc zero_lt_one =
      fullHamiltonian (Statements.sharpCutoffData Real.pi Real.pi_pos) c e 1 hc zero_lt_one := by
  rw [← pfSharpCutoffData_eq_sharpCutoffData Real.pi Real.pi_pos]
  exact fullHamiltonian_bandCouplingData_eq_partII c e hc

/-- Uniform probability measure on the open cube `(0, s)³` for lattice-shift averaging in
Paper II Proposition 7.7(b) (`appC_core.tex:31`). -/
def uniformCubeMeasure (s : ℝ) : Measure Vec3 :=
  (ENNReal.ofReal (s ^ 3))⁻¹ • (volume : Measure Vec3).restrict (openOriginCube s)

lemma uniformCubeMeasure_isProbabilityMeasure {s : ℝ} (hs : 0 < s) :
    IsProbabilityMeasure (uniformCubeMeasure s) := by
  refine ⟨?_⟩
  unfold uniformCubeMeasure
  rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, volume_openOriginCube hs.le]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (pow_pos hs 3)).ne' ENNReal.ofReal_ne_top

lemma uniformCubeMeasure_ae_mem {s : ℝ} :
    ∀ᵐ τ : Vec3 ∂uniformCubeMeasure s, τ ∈ openOriginCube s := by
  rw [ae_iff]
  unfold uniformCubeMeasure
  have hm : MeasurableSet {τ : Vec3 | τ ∉ openOriginCube s} :=
    (measurableSet_openBox _ _).compl
  rw [Measure.smul_apply, Measure.restrict_apply hm, smul_eq_mul]
  have hemp : {τ : Vec3 | τ ∉ openOriginCube s} ∩ openOriginCube s = ∅ := by
    ext τ; simp
  rw [hemp, measure_empty, mul_zero]

/-- Concentric box containment (`appC_core.tex:25,31`): for `n_e = 2 k_e s ∈ 2 s ℕ`,
`r_+ = k_p s ∈ s ℕ`, `m = 2 k_e + 2 k_p + 1`, and `n₀ = (-(k_e + k_p + 1) s, ...)`,
EVERY lattice translate `τ ∈ (0, s)³` satisfies `𝒞_e ⊆ 𝒞_e^+ ⊆ 𝒞_b + τ = blockBox n₀ τ m s`. -/
lemma concentricBox_subset_blockBox {k_e k_p s : ℕ} (τ : Vec3)
    (hτ : τ ∈ openOriginCube (s : ℝ)) :
    let n_e : ℝ := ((2 * k_e * s : ℕ) : ℝ)
    let r_p : ℝ := ((k_p * s : ℕ) : ℝ)
    let m : ℕ := 2 * k_e + 2 * k_p + 1
    let n₀ : Fin 3 → ℤ := fun _ => -(((k_e + k_p + 1) * s : ℕ) : ℤ)
    openCube (0 : Vec3) n_e ⊆ openCube (0 : Vec3) (n_e + 2 * r_p) ∧
    openCube (0 : Vec3) (n_e + 2 * r_p) ⊆ blockBox n₀ τ m s := by
  intro n_e r_p m n₀
  constructor
  · intro x hx i
    have hi : x i ∈ Set.Ioo ((0 : Vec3) i - n_e / 2) ((0 : Vec3) i + n_e / 2) := hx i
    simp only [PiLp.zero_apply, zero_sub, zero_add, Set.mem_Ioo] at hi
    change x i ∈ Set.Ioo ((0 : Vec3) i - (n_e + 2 * r_p) / 2) ((0 : Vec3) i + (n_e + 2 * r_p) / 2)
    have hrp : 0 ≤ r_p := by dsimp only [r_p]; positivity
    simp only [PiLp.zero_apply, zero_sub, zero_add, Set.mem_Ioo]
    exact ⟨by linarith, by linarith⟩
  · intro x hx i
    have hi : x i ∈ Set.Ioo ((0 : Vec3) i - (n_e + 2 * r_p) / 2) ((0 : Vec3) i + (n_e + 2 * r_p) / 2) := hx i
    have hτi : τ i ∈ Set.Ioo (0 : ℝ) (s : ℝ) := hτ i
    simp only [PiLp.zero_apply, zero_sub, zero_add, Set.mem_Ioo] at hi hτi
    change x i ∈ Set.Ioo ((n₀ i : ℝ) + τ i) ((n₀ i : ℝ) + τ i + ((m * s : ℕ) : ℝ))
    have hn0 : (n₀ i : ℝ) = -(((k_e : ℝ) + (k_p : ℝ) + 1) * (s : ℝ)) := by
      dsimp only [n₀]; push_cast; ring
    have hne_eq : n_e / 2 + r_p = ((k_e : ℝ) + (k_p : ℝ)) * (s : ℝ) := by
      dsimp only [n_e, r_p]; push_cast; ring
    have hms_eq : ((m * s : ℕ) : ℝ) = (2 * (k_e : ℝ) + 2 * (k_p : ℝ) + 1) * (s : ℝ) := by
      dsimp only [m]; push_cast; ring
    simp only [Set.mem_Ioo]
    rw [hn0, hms_eq]
    exact ⟨by linarith [hi.1, hτi.2, hne_eq], by linarith [hi.2, hτi.1, hne_eq]⟩

/-- **Paper II, Proposition 7.7(a)–(b) (`prop:MF`, torus lattice-shift averaged Born–Oppenheimer
lower bound on `𝒞_e ⊆ 𝒞_e^+ ⊆ 𝒞_b + τ`)**:
applies Paper I Proposition 6.9(v) with the uniform probability measure `uniformCubeMeasure s` on
`(0, s)³` and `U = openCube 0 n_e`, yielding the `τ`-averaged functional `JavgShift`, explicit
volume bounds `V0 ≤ (3 √3 π / 2) n_b³` and `Dθ ≤ 30 n_b³` (`n_b = n_e + 2 r_+ + s`), the
torus quadratic-form lower bound, and the pointwise infimum lower bound `⨅ ψ, avg_τ J^τ_q(ψ) ≤ JavgShift q`. -/
theorem paperII_prop_MF_a_b_torus
    {L k_e k_p s ν : ℕ} (hL : Odd L) (hL4 : 4 ≤ L) (hke : 0 < k_e) (hs : 1 ≤ s)
    (hnbL : (2 * k_e + 2 * k_p + 1) * s ≤ L) (hLG : gramThresholdL s ≤ L) (hν : 1 ≤ ν)
    {lam e η u_b : ℝ} (hlam : 0 < lam) (he : 0 < e) (hη0 : 0 < η) (hη1 : η < 1) (hub : 0 < u_b)
    (hF : NeumannLowerBoundCond L s ν η e u_b (2 * Cw * (1 - η) * lam * e ^ 2 / (s : ℝ) ^ 3) halfVec) :
    let hLpos : 0 < L := by omega
    let hs0 : 0 < (s : ℝ) := by exact_mod_cast hs
    let n_e : ℝ := ((2 * k_e * s : ℕ) : ℝ)
    let m : ℕ := 2 * k_e + 2 * k_p + 1
    let n_b : ℝ := ((m * s : ℕ) : ℝ)
    let n₀ : Fin 3 → ℤ := fun _ => -(((k_e + k_p + 1) * s : ℕ) : ℤ)
    let γ : ℝ := (1 - η) * lam * e ^ 2 / 2
    let V0 := torusBlockV0 (m := m) (s := s) hLpos n₀ halfVec
    let Dθ := torusBlockDtheta L m s n₀ halfVec 0
    let ν_tr := uniformCubeMeasure (s : ℝ)
    let JavgShift : EuclideanSpace ℝ (Fin (3 * L ^ 3)) → ℝ≥0∞ := fun q =>
      ENNReal.ofReal (electronGroundEnergy (openCube (0 : Vec3) n_e) lam e L halfVec ((sincVecEquiv L).symm q)) +
        ∫⁻ τ, torusBlockHardyWeight (m := m) hs0 L n₀ halfVec τ ((sincVecEquiv L).symm q) ∂ν_tr
    (0 ≤ V0 ∧ V0 ≤ (3 * Real.sqrt 3 * Real.pi / 2) * n_b ^ 3) ∧
    (0 ≤ Dθ ∧ Dθ ≤ 30 * n_b ^ 3) ∧
    Measurable JavgShift ∧
    (∀ {μ : Measure (EuclideanSpace ℝ (Fin (3 * L ^ 3)))} [μ.IsAddHaarMeasure]
      {Ψ : EuclideanSpace ℝ (Fin (3 * L ^ 3)) → ℂ} (hΨ : ContDiff ℝ 1 Ψ) (hc : HasCompactSupport Ψ)
      (hW_int : Integrable (fun q =>
        electronGroundEnergy (openCube (0 : Vec3) n_e) lam e L halfVec ((sincVecEquiv L).symm q) * ‖Ψ q‖ ^ 2) μ),
      ∫⁻ q, JavgShift q * ENNReal.ofReal (‖Ψ q‖ ^ 2) ∂μ ≤
        ENNReal.ofReal (torusHfForm L halfVec μ Ψ +
          ∫ q, electronGroundEnergy (openCube (0 : Vec3) n_e) lam e L halfVec ((sincVecEquiv L).symm q) * ‖Ψ q‖ ^ 2 ∂μ +
          (V0 + Dθ) * ∫ q, ‖Ψ q‖ ^ 2 ∂μ)) ∧
    (∀ q : EuclideanSpace ℝ (Fin (3 * L ^ 3)),
      (⨅ ψ : ElectronState (openCube (0 : Vec3) n_e),
        ∫⁻ τ, torusBlockJShift (m := m) hs0 L ν lam γ u_b n₀ halfVec τ ((sincVecEquiv L).symm q) ψ ∂ν_tr) ≤
        JavgShift q) := by
  intro hLpos hs0 n_e m n_b n₀ γ V0 Dθ ν_tr JavgShift
  have hm_pos : 0 < m := by dsimp only [m]; omega
  have hne_pos : 0 < n_e := by
    dsimp only [n_e]; exact_mod_cast (Nat.mul_pos (Nat.mul_pos (by norm_num) hke) (by omega : 0 < s))
  have hU_open : IsOpen (openCube (0 : Vec3) n_e) := isOpen_openCube _ _
  have hU_ne : (openCube (0 : Vec3) n_e).Nonempty := by
    refine ⟨0, fun i => ?_⟩
    change (0 : Vec3) i ∈ Set.Ioo ((0 : Vec3) i - n_e / 2) ((0 : Vec3) i + n_e / 2)
    simp only [PiLp.zero_apply, zero_sub, zero_add, Set.mem_Ioo]
    exact ⟨by linarith, by linarith⟩
  have : IsProbabilityMeasure ν_tr := uniformCubeMeasure_isProbabilityMeasure hs0
  have hU_ae : ∀ᵐ τ ∂ν_tr, openCube (0 : Vec3) n_e ⊆ blockBox n₀ τ m s := by
    filter_upwards [uniformCubeMeasure_ae_mem (s := (s : ℝ))] with τ hτ
    have hsub := concentricBox_subset_blockBox (k_e := k_e) (k_p := k_p) (s := s) τ hτ
    exact hsub.1.trans hsub.2
  have h69_ii := paperI_proposition_6_9_ii (m := m) (s := s) hL hL4 hm_pos hs hnbL hLG n₀ 0
  have h69_v := paperI_proposition_6_9_v hU_open hU_ne hL hL4 hm_pos hs hnbL hν n₀ hU_ae hlam he hη0 hη1 hub hF
  refine ⟨⟨h69_ii.1.1, h69_ii.1.2.1.trans h69_ii.1.2.2⟩, h69_ii.2.1, h69_v.1, h69_v.2.1, h69_v.2.2⟩

/-- **Paper II, Proposition 7.7(c) (`prop:MF(c)`, full configuration-wise block-sum assembly)**:
combines `CoreAssembly.prop_MF_ceiling_loss_le`, `CoreAssembly.prop_MF_rescaling_identity`,
and `CoreAssembly.prop_MF_c_assembly` for a block partition `P_blocks`, isolating the nonnegative
block deficits `Δ_Q` and the `r_+`-independent ceiling loss bound. -/
theorem paperII_prop_MF_c_assembly {ι : Type*} (P_blocks : Finset ι) [DecidableEq ι]
    (h_Q u'_Q x_Q : ι → ℝ)
    {c n_e s ν e N_b u_b V₀ D_θ β_MF R_star F F₁ gradPhiSq l1Phi ε₁ : ℝ}
    (hs : 0 < s) (hNb : 0 < N_b) (hν : ν ≠ 0) (he : e ≠ 0) (hR : 0 < R_star) (hF₁ : 0 < F₁)
    (hT_nn : 0 ≤ (c / 2) * (gradPhiSq / R_star ^ 2))
    (hub_eq : u_b = N_b / (ν ^ 2 * e ^ 2))
    (hu_pos : ∀ Q ∈ P_blocks, 0 < u'_Q Q)
    (hx_nn : ∀ Q ∈ P_blocks, 0 ≤ x_Q Q)
    (hh_nn : ∀ Q ∈ P_blocks, 0 ≤ h_Q Q)
    (hh_le : ∀ Q ∈ P_blocks, h_Q Q ≤ Real.pi * s ^ 3)
    (hcard_active : ((P_blocks.filter fun Q => u_b < u'_Q Q ∧ 0 < x_Q Q).card : ℝ) ≤
      ((n_e + 2 * s) / s) ^ 3)
    (hMF_sum : (1 - ε₁) * (β_MF * (R_star ^ (3 / 2 : ℝ) * l1Phi)) ≤
      ∑ Q ∈ P_blocks, h_Q Q * Real.sqrt (x_Q Q / 2))
    (hε_kin : 1 - ε₁ ≤ 1 - 1 / ν ^ 2)
    (hscale : c / R_star ^ 2 = β_MF * R_star ^ (3 / 2 : ℝ))
    (hF_eq : F = c * F₁ / R_star ^ 2) :
    let Δ_Q : ι → ℝ := fun Q =>
      if x_Q Q = 0 then h_Q Q ^ 2 / (8 * u'_Q Q)
      else blockDeficit (h_Q Q) (u'_Q Q) u_b (x_Q Q)
    let ceil_bound : ℝ := Real.pi ^ 2 / 2 * ν ^ 2 * e ^ 2 * (n_e + 2 * s) ^ 3 * s ^ 3 / N_b
    let E_loss : ℝ := V₀ + D_θ + ceil_bound
    let E₁ : ℝ := (1 / 2) * gradPhiSq + l1Phi
    let J_q : ℝ := (1 - 1 / ν ^ 2) * ((c / 2) * (gradPhiSq / R_star ^ 2)) +
      (∑ Q ∈ P_blocks, (h_Q Q ^ 2 / (8 * u'_Q Q) + x_Q Q * min (u'_Q Q) u_b)) - V₀ - D_θ
    (1 - ε₁) * F * (E₁ / F₁) + (∑ Q ∈ P_blocks, Δ_Q Q) - E_loss ≤ J_q := by
  have hub_pos : 0 < u_b := by rw [hub_eq]; positivity
  have hceil : ∑ Q ∈ P_blocks, (if u_b < u'_Q Q ∧ 0 < x_Q Q then h_Q Q ^ 2 / (2 * u_b) else 0) ≤
      Real.pi ^ 2 / 2 * ν ^ 2 * e ^ 2 * (n_e + 2 * s) ^ 3 * s ^ 3 / N_b := by
    rw [← Finset.sum_filter]
    exact prop_MF_ceiling_loss_le (P_blocks.filter fun Q => u_b < u'_Q Q ∧ 0 < x_Q Q) h_Q
      hs hNb hν he hub_eq hcard_active
      (fun Q hQ => hh_nn Q (Finset.mem_filter.1 hQ).1)
      (fun Q hQ => hh_le Q (Finset.mem_filter.1 hQ).1)
  have hresc := prop_MF_rescaling_identity (gradPhiSq := gradPhiSq) (l1Phi := l1Phi) hR hF₁ hscale hF_eq
  exact prop_MF_c_assembly P_blocks h_Q u'_Q x_Q hT_nn hub_pos hu_pos hx_nn hMF_sum hε_kin hceil hresc

/-- **Paper II, Lemma 11.3 (`lem:avg`, Averaged Deficits & Bad-Center Volume Bounds)**
(`sec8_constructive.tex:28-33`):
from the averaged Proposition 7.7(c) lower bound `(1 - ε₁) F (E₁ / F₁) + avgDelta - E_loss ≤ (1 + t_*) F`
where `avgDelta = volQ⁻¹ * ∫_c Δ(c) dc` (`Δ(c) = blockDeficit h (u c) u_b (γ * ρ_bar c)`),
derives `E₁ ≤ (1 + 2 t_*) F₁`, `avgDelta ≤ 2 t_* F`, and BOTH dimensionless volume bounds
`volume.real {c | 2 σ'_s ≤ ρ_bar c ∧ u'_s < u c} / R_*³ ≤ cDeltaB F volQ h u'_s R_* * t_*` and
`volume.real {c | ρ_bar c ≤ σ_s / 4 ∧ u c ≤ u_s} / R_*³ ≤ cDeltaA F volQ h u_s R_* * t_*`! -/
theorem paperII_lem_avg
    {F F₁ E₁ ε₁ E_loss t_star volQ h γ u_b u'_s u_s R_star : ℝ}
    (hF : 0 < F) (hF₁ : 0 < F₁) (hE₁ : F₁ ≤ E₁) (hEloss : 0 ≤ E_loss)
    (ht0 : 0 ≤ t_star) (ht1 : t_star ≤ 1)
    (hvolQ : 0 < volQ) (hh : 0 < h) (hγ : 0 < γ) (hub : 0 < u_b)
    (hu'_s : 0 < u'_s) (hu_s : 0 < u_s) (hR : 0 < R_star)
    (herr : ε₁ + E_loss / F ≤ t_star / 4)
    {u_blk ρ_bar : Vec3 → ℝ}
    (hu_pos : ∀ c : Vec3, 0 < u_blk c) (hρ_nn : ∀ c : Vec3, 0 ≤ ρ_bar c)
    (hΔ_int : Integrable (fun c : Vec3 => blockDeficit h (u_blk c) u_b (γ * ρ_bar c)) volume)
    (hJ_avg : (1 - ε₁) * F * (E₁ / F₁) +
      volQ⁻¹ * (∫ c : Vec3, blockDeficit h (u_blk c) u_b (γ * ρ_bar c) ∂volume) - E_loss ≤
      (1 + t_star) * F)
    {S_b S_a : Set Vec3} (hSb_m : MeasurableSet S_b) (hSa_m : MeasurableSet S_a)
    (hSb_sub : S_b ⊆ {c : Vec3 | 2 * (h ^ 2 / (8 * u'_s ^ 2) / γ) ≤ ρ_bar c ∧ u'_s ≤ u_blk c})
    (hSa_sub : S_a ⊆ {c : Vec3 | ρ_bar c ≤ h ^ 2 / (8 * u_s ^ 2) / γ / 4 ∧ u_blk c ≤ u_s}) :
    let avgDelta := volQ⁻¹ * ∫ c : Vec3, blockDeficit h (u_blk c) u_b (γ * ρ_bar c) ∂volume
    E₁ ≤ (1 + 2 * t_star) * F₁ ∧
    avgDelta ≤ 2 * t_star * F ∧
    volume.real S_b / R_star ^ 3 ≤ cDeltaB F volQ h u'_s R_star * t_star ∧
    volume.real S_a / R_star ^ 3 ≤ cDeltaA F volQ h u_s R_star * t_star := by
  intro avgDelta
  have hΔ_nn : ∀ c : Vec3, 0 ≤ blockDeficit h (u_blk c) u_b (γ * ρ_bar c) := fun c =>
    blockDeficit_nonneg (hu_pos c) hub
  have havg_nn : 0 ≤ avgDelta := mul_nonneg (inv_nonneg.2 hvolQ.le) (integral_nonneg hΔ_nn)
  obtain ⟨hE1_le, havg_le⟩ :=
    averaged_deficit_algebra hF hF₁ hE₁ havg_nn hEloss ht0 ht1 herr hJ_avg
  have hint_le : ∫ c : Vec3, blockDeficit h (u_blk c) u_b (γ * ρ_bar c) ∂volume ≤
      2 * t_star * F * volQ := by
    have hmul := mul_le_mul_of_nonneg_left havg_le hvolQ.le
    dsimp only [avgDelta] at hmul
    rw [← mul_assoc, mul_inv_cancel₀ hvolQ.ne', one_mul] at hmul
    linarith
  -- Markov bound for any measurable `S` on which `Δ ≥ e_min > 0`: `volume.real S ≤ (2 t_* F volQ) / e_min`
  have hmarkov : ∀ {S : Set Vec3} {e_min : ℝ}, MeasurableSet S → 0 < e_min →
      (∀ c ∈ S, e_min ≤ blockDeficit h (u_blk c) u_b (γ * ρ_bar c)) →
      volume.real S ≤ (2 * t_star * F * volQ) / e_min := fun {S} {e_min} hSm he_pos hlo => by
    have hmeas_lt : volume S < ⊤ := by
      have h1 : ENNReal.ofReal e_min * volume S ≤
          ∫⁻ c : Vec3, ENNReal.ofReal (blockDeficit h (u_blk c) u_b (γ * ρ_bar c)) ∂volume := by
        calc ENNReal.ofReal e_min * volume S
            = ∫⁻ _c in S, ENNReal.ofReal e_min ∂volume := by rw [setLIntegral_const]
          _ ≤ ∫⁻ c in S, ENNReal.ofReal (blockDeficit h (u_blk c) u_b (γ * ρ_bar c)) ∂volume :=
              setLIntegral_mono' hSm fun c hc => ENNReal.ofReal_le_ofReal (hlo c hc)
          _ ≤ ∫⁻ c : Vec3, ENNReal.ofReal (blockDeficit h (u_blk c) u_b (γ * ρ_bar c)) ∂volume :=
              setLIntegral_le_lintegral _ _
      have hfin : ∫⁻ c : Vec3, ENNReal.ofReal (blockDeficit h (u_blk c) u_b (γ * ρ_bar c)) ∂volume < ⊤ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hΔ_int (Eventually.of_forall hΔ_nn)]
        exact ENNReal.ofReal_lt_top
      have hprod_lt : ENNReal.ofReal e_min * volume S < ⊤ := lt_of_le_of_lt h1 hfin
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 he_pos).ne'] at hprod_lt
      exact lt_irrefl _ hprod_lt
    rw [le_div_iff₀ he_pos]
    calc volume.real S * e_min = ∫ _c in S, e_min ∂volume := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ c in S, blockDeficit h (u_blk c) u_b (γ * ρ_bar c) ∂volume :=
          setIntegral_mono_on (integrableOn_const hmeas_lt.ne) hΔ_int.integrableOn hSm hlo
      _ ≤ ∫ c : Vec3, blockDeficit h (u_blk c) u_b (γ * ρ_bar c) ∂volume :=
          setIntegral_le_integral hΔ_int (Eventually.of_forall hΔ_nn)
      _ ≤ 2 * t_star * F * volQ := hint_le
  refine ⟨hE1_le, havg_le, ?_, ?_⟩
  · -- Bound (b): `η = 1 ≤ 3 + 2 √3`, `e'_b = (h² / (8 u'_s)) (√2 - 1)² > 0`
    set e'_b : ℝ := h ^ 2 / (8 * u'_s) * (Real.sqrt 2 - 1) ^ 2
    have hsqrt2_gt : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have heb_pos : 0 < e'_b := mul_pos (by positivity) (sq_pos_of_pos (sub_pos.2 hsqrt2_gt))
    have hη_le : (1 : ℝ) ≤ 3 + 2 * Real.sqrt 3 := by linarith [Real.sqrt_nonneg 3]
    have hlo_b : ∀ c ∈ S_b, e'_b ≤ blockDeficit h (u_blk c) u_b (γ * ρ_bar c) := fun c hc => by
      obtain ⟨hρ, hu⟩ := hSb_sub hc
      have hx_ge : (1 + 1) * (h ^ 2 / (8 * u'_s ^ 2)) ≤ γ * ρ_bar c := by
        have hmul := mul_le_mul_of_nonneg_left hρ hγ.le
        have hrw : γ * (2 * (h ^ 2 / (8 * u'_s ^ 2) / γ)) = (1 + 1) * (h ^ 2 / (8 * u'_s ^ 2)) := by
          field_simp [hγ.ne']; ring
        linarith
      have hbd := blockDeficit_lower_b (h := h) (u := u_blk c) (u_b := u_b) (x := γ * ρ_bar c)
        (u_t := u'_s) (η := 1) hh.le hu'_s hu hub zero_le_one hη_le hx_ge
      norm_num at hbd
      exact hbd
    have hvol_b := hmarkov hSb_m heb_pos hlo_b
    calc volume.real S_b / R_star ^ 3
        ≤ (2 * t_star * F * volQ / e'_b) / R_star ^ 3 :=
          div_le_div_of_nonneg_right hvol_b (pow_nonneg hR.le 3)
      _ = cDeltaB F volQ h u'_s R_star * t_star := by
          unfold cDeltaB; dsimp only [e'_b]
          field_simp [heb_pos.ne', (pow_pos hR 3).ne']
  · -- Bound (a): `e_a = h² / (32 u_s) > 0`
    set e_a : ℝ := h ^ 2 / (32 * u_s)
    have hea_pos : 0 < e_a := by dsimp only [e_a]; positivity
    have hlo_a : ∀ c ∈ S_a, e_a ≤ blockDeficit h (u_blk c) u_b (γ * ρ_bar c) := fun c hc => by
      obtain ⟨hρ, hu⟩ := hSa_sub hc
      have hx_le : γ * ρ_bar c ≤ h ^ 2 / (8 * u_s ^ 2) / 4 := by
        have hmul := mul_le_mul_of_nonneg_left hρ hγ.le
        have hrw : γ * (h ^ 2 / (8 * u_s ^ 2) / γ / 4) = h ^ 2 / (8 * u_s ^ 2) / 4 := by
          field_simp [hγ.ne']
        linarith
      exact blockDeficit_lower_a hh.le (hu_pos c) hub hu (mul_nonneg hγ.le (hρ_nn c)) hx_le
    have hvol_a := hmarkov hSa_m hea_pos hlo_a
    calc volume.real S_a / R_star ^ 3
        ≤ (2 * t_star * F * volQ / e_a) / R_star ^ 3 :=
          div_le_div_of_nonneg_right hvol_a (pow_nonneg hR.le 3)
      _ = cDeltaA F volQ h u_s R_star * t_star := by
          unfold cDeltaA; dsimp only [e_a]
          field_simp [hh.ne', hu_s.ne', (pow_pos hR 3).ne']
          ring

end PropMFAndAvg

/-! #### 3.3 Concrete Fiber Inequality `eq:630P` (`prop:MF(b)`, `appC_core.tex:31-36`) -/

section FiberEq630P

/-- Local copy of `unitaryToLp` (definitionally identical to `PhysicalChannel`'s private helper). -/
private def bridgeUnitaryToLp {ι ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (b : HilbertBasis ι ℂ ℌ) (T : ℌ ≃ₗᵢ[ℂ] ℌ) :
    lp (fun _ : ι => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ι => ℂ) 2 :=
  b.repr.symm.trans (T.trans b.repr)

private lemma bridgeUnitaryToLp_comm_conjLp {ι ℌ : Type*} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    {T : ℌ ≃ₗᵢ[ℂ] ℌ} (hTJ : ∀ h : ℌ, J.toEquiv (T h) = T (J.toEquiv h))
    (z : lp (fun _ : ι => ℂ) 2) :
    (bridgeUnitaryToLp b T).toLinearIsometry (conjLp z) =
      conjLp ((bridgeUnitaryToLp b T).toLinearIsometry z) := by
  have hrepr : ∀ h : ℌ, b.repr (J.toEquiv h) = conjLp (b.repr h) := fun h => by
    ext i
    rw [conjLp_apply, b.repr_apply_apply, b.repr_apply_apply]
    calc ⟪b i, J.toEquiv h⟫_ℂ = ⟪J.toEquiv (b i), J.toEquiv h⟫_ℂ := by rw [hb i]
      _ = ⟪h, b i⟫_ℂ := J.inner_map_map (b i) h
      _ = starRingEnd ℂ ⟪b i, h⟫_ℂ := (inner_conj_symm _ _).symm
  change b.repr (T (b.repr.symm (conjLp z))) = conjLp (b.repr (T (b.repr.symm z)))
  have h1 : b.repr.symm (conjLp z) = J.toEquiv (b.repr.symm z) := by
    apply b.repr.injective
    rw [b.repr.apply_symm_apply, hrepr, b.repr.apply_symm_apply]
  rw [h1, ← hTJ, hrepr]

/-- Arbitrary-vector local translation identity on `physFieldA Λ R`:
for ANY `a : Vec3` with `R_loc + ‖a‖ ≤ R` and ANY `DependsOnBall R_loc Θ`,
`transConj (secondQuantUnitary (phaseShiftUnitary a)) (fockMulOp (Θ ∘ physFieldA)) = fockMulOp (Θ ∘ fieldTranslate a ∘ physFieldA)`. -/
theorem transConj_physFieldA_shift {Λ R R_loc : ℝ} (hΛ : 0 < Λ) (hR : 0 < R)
    {a : Vec3} (hRad : R_loc + ‖a‖ ≤ R)
    {Θ : RealFieldL2 → ℝ} (hΘ : DependsOnBall R_loc Θ)
    (h0 : MemLp (fun q : QSpace PhysQIdx => (Θ (physFieldA Λ R hΛ hR q) : ℂ)) ⊤ (qMeasure PhysQIdx))
    (ha : MemLp (fun q : QSpace PhysQIdx => (Θ (fieldTranslate a (physFieldA Λ R hΛ hR q)) : ℂ)) ⊤
      (qMeasure PhysQIdx)) :
    transConj (secondQuantUnitary (phaseShiftUnitary a))
      (fockMulOp (reflectionConj 3) physRealBasis physRealBasis_isReal
        (fun q => (Θ (physFieldA Λ R hΛ hR q) : ℂ)) h0) =
    fockMulOp (reflectionConj 3) physRealBasis physRealBasis_isReal
      (fun q => (Θ (fieldTranslate a (physFieldA Λ R hΛ hR q)) : ℂ)) ha := by
  let T := phaseShiftUnitary a
  have hTJ := phaseShiftUnitary_comm_reflectionConj a
  have hmp := measurePreserving_koopmanMap
    (bridgeUnitaryToLp_comm_conjLp (reflectionConj 3) physRealBasis physRealBasis_isReal hTJ)
  let φ : QSpace PhysQIdx → QSpace PhysQIdx :=
    koopmanMap (bridgeUnitaryToLp physRealBasis T).toLinearIsometry
  have hall_n : ∀ᵐ q ∂qMeasure PhysQIdx, ∀ n : ℕ,
      ⟪ballIndicatorL2 R_loc (physFieldA Λ R hΛ hR (φ q)), realFieldL2Basis n⟫_ℝ =
        ⟪ballIndicatorL2 R_loc (fieldTranslate a (physFieldA Λ R hΛ hR q)), realFieldL2Basis n⟫_ℝ := by
    rw [ae_all_iff]
    intro n
    let v : RealFieldL2 := ballIndicatorL2 R_loc (realFieldL2Basis n)
    have hv_supp : ∀ᵐ x : Vec3 ∂volume, x ∉ Metric.closedBall (0 : Vec3) R_loc →
        (v : Vec3 → Vec3) x = 0 := by
      filter_upwards [ballIndicatorL2_coeFn_ae R_loc (realFieldL2Basis n)] with x hx hnot
      rw [hx, Set.indicator_of_notMem hnot]
    have htr := smearVecBall_translate hΛ hR hRad hv_supp
    filter_upwards [hmp.quasiMeasurePreserving.ae (physFieldChannel_pair_ae Λ R hΛ hR v),
      qFieldReRep_koopmanMap_ae (reflectionConj 3) physRealBasis physRealBasis_isReal hTJ
        (smearVecBall Λ R hΛ hR v),
      physFieldChannel_pair_ae Λ R hΛ hR (fieldTranslate (-a) v)] with q h1 h2 h3
    have h1' : ⟪physFieldA Λ R hΛ hR (φ q), v⟫_ℝ =
        qFieldReRep physRealBasis (smearVecBall Λ R hΛ hR v) (φ q) := h1
    have h2' : qFieldReRep physRealBasis (smearVecBall Λ R hΛ hR v) (φ q) =
        qFieldReRep physRealBasis (phaseShiftUnitary a (smearVecBall Λ R hΛ hR v)) q := h2
    have hadj : ⟪fieldTranslate a (physFieldA Λ R hΛ hR q), v⟫_ℝ =
        ⟪physFieldA Λ R hΛ hR q, fieldTranslate (-a) v⟫_ℝ := by
      calc ⟪fieldTranslate a (physFieldA Λ R hΛ hR q), v⟫_ℝ
          = ⟪(fieldTranslate a).symm (fieldTranslate a (physFieldA Λ R hΛ hR q)),
              (fieldTranslate a).symm v⟫_ℝ :=
            ((fieldTranslate a).symm.inner_map_map _ _).symm
        _ = ⟪physFieldA Λ R hΛ hR q, fieldTranslate (-a) v⟫_ℝ := by
            rw [LinearIsometryEquiv.symm_apply_apply]; rfl
    rw [ballIndicatorL2_symm, ballIndicatorL2_symm, hadj, h1', h2', htr, h3]
  have hΘ_ae : (fun q => (Θ (physFieldA Λ R hΛ hR (φ q)) : ℂ)) =ᵐ[qMeasure PhysQIdx]
      fun q => (Θ (fieldTranslate a (physFieldA Λ R hΛ hR q)) : ℂ) := by
    filter_upwards [hall_n] with q hq
    have hball_eq : ballIndicatorL2 R_loc (physFieldA Λ R hΛ hR (φ q)) =
        ballIndicatorL2 R_loc (fieldTranslate a (physFieldA Λ R hΛ hR q)) := by
      apply realFieldL2Basis.repr.injective
      ext n
      rw [realFieldL2Basis.repr_apply_apply, realFieldL2Basis.repr_apply_apply]
      exact (real_inner_comm _ _).trans ((hq n).trans (real_inner_comm _ _))
    exact congrArg Complex.ofReal (hΘ _ _ (ballIndicatorL2_eq_iff_ae_eq.1 hball_eq))
  exact (transConj_secondQuantUnitary_fockMulOp (reflectionConj 3) physRealBasis physRealBasis_isReal hTJ h0).trans
    (fockMulOp_congr_ae (reflectionConj 3) physRealBasis physRealBasis_isReal _ ha hΘ_ae)

/-- Globally translation-covariant bounded self-adjoint Fock potential operator
`M_x = transConj (Γ(phaseShiftUnitary (-x))) (fockMulOp (t' F (1 - Ξ₀ (physFieldA π R ·))))`. -/
private lemma memLp_top_physPot {R t' F : ℝ} (hR : 0 < R) (ht' : 0 ≤ t') (hF : 0 ≤ F)
    {Ξ₀ : RealFieldL2 → ℝ} (hΞ_cont : Continuous Ξ₀) (hΞ_Icc : ∀ A, 0 ≤ Ξ₀ A ∧ Ξ₀ A ≤ 1)
    (a : Vec3) :
    MemLp (fun q : QSpace PhysQIdx =>
      ((t' * F * (1 - Ξ₀ (fieldTranslate a (physFieldA Real.pi R Real.pi_pos hR q))) : ℝ) : ℂ))
      ⊤ (qMeasure PhysQIdx) := by
  have hm : AEStronglyMeasurable (fun q : QSpace PhysQIdx =>
      ((t' * F * (1 - Ξ₀ (fieldTranslate a (physFieldA Real.pi R Real.pi_pos hR q))) : ℝ) : ℂ))
      (qMeasure PhysQIdx) :=
    (Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_const.sub (hΞ_cont.comp (fieldTranslate a).continuous)))).comp_aestronglyMeasurable
      (physFieldChannel Real.pi R Real.pi_pos hR).aestronglyMeasurable_A
  refine memLp_top_of_bound (C := t' * F) hm (Eventually.of_forall fun q => ?_)
  have hIcc := hΞ_Icc (fieldTranslate a (physFieldA Real.pi R Real.pi_pos hR q))
  have hnn : 0 ≤ t' * F * (1 - Ξ₀ (fieldTranslate a (physFieldA Real.pi R Real.pi_pos hR q))) :=
    mul_nonneg (mul_nonneg ht' hF) (by linarith [hIcc.2])
  rw [Complex.norm_real, Real.norm_of_nonneg hnn]
  have hle1 : 1 - Ξ₀ (fieldTranslate a (physFieldA Real.pi R Real.pi_pos hR q)) ≤ 1 := by linarith [hIcc.1]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hle1 (mul_nonneg ht' hF)

private lemma memLp_top_physPot0 {R t' F : ℝ} (hR : 0 < R) (ht' : 0 ≤ t') (hF : 0 ≤ F)
    {Ξ₀ : RealFieldL2 → ℝ} (hΞ_cont : Continuous Ξ₀) (hΞ_Icc : ∀ A, 0 ≤ Ξ₀ A ∧ Ξ₀ A ≤ 1) :
    MemLp (fun q : QSpace PhysQIdx =>
      ((t' * F * (1 - Ξ₀ (physFieldA Real.pi R Real.pi_pos hR q)) : ℝ) : ℂ))
      ⊤ (qMeasure PhysQIdx) :=
  (memLp_top_physPot hR ht' hF hΞ_cont hΞ_Icc 0).ae_eq (Eventually.of_forall fun q => by
    simp [fieldTranslate_zero])

private def physPotOp0 {R t' F : ℝ} (hR : 0 < R) (ht' : 0 ≤ t') (hF : 0 ≤ F)
    {Ξ₀ : RealFieldL2 → ℝ} (hΞ_cont : Continuous Ξ₀) (hΞ_Icc : ∀ A, 0 ≤ Ξ₀ A ∧ Ξ₀ A ≤ 1) :
    FockSpace (TransversePhotonSpace 3) →L[ℂ] FockSpace (TransversePhotonSpace 3) :=
  fockMulOp (reflectionConj 3) physRealBasis physRealBasis_isReal
    (fun q => ((t' * F * (1 - Ξ₀ (physFieldA Real.pi R Real.pi_pos hR q)) : ℝ) : ℂ))
    (memLp_top_physPot0 hR ht' hF hΞ_cont hΞ_Icc)

private def covPhysPotOp {R t' F : ℝ} (hR : 0 < R) (ht' : 0 ≤ t') (hF : 0 ≤ F)
    {Ξ₀ : RealFieldL2 → ℝ} (hΞ_cont : Continuous Ξ₀) (hΞ_Icc : ∀ A, 0 ≤ Ξ₀ A ∧ Ξ₀ A ≤ 1)
    (x : Vec3) :
    FockSpace (TransversePhotonSpace 3) →L[ℂ] FockSpace (TransversePhotonSpace 3) :=
  transConj (secondQuantUnitary (phaseShiftUnitary (-x)))
    (physPotOp0 hR ht' hF hΞ_cont hΞ_Icc)

private lemma secondQuantUnitary_phaseShift_comp (a b : Vec3)
    (ψ : FockSpace (TransversePhotonSpace 3)) :
    secondQuantUnitary (phaseShiftUnitary a) (secondQuantUnitary (phaseShiftUnitary b) ψ) =
      secondQuantUnitary (phaseShiftUnitary (a + b)) ψ := by
  have hcl : IsClosed {φ : FockSpace (TransversePhotonSpace 3) |
      secondQuantUnitary (phaseShiftUnitary a) (secondQuantUnitary (phaseShiftUnitary b) φ) =
        secondQuantUnitary (phaseShiftUnitary (a + b)) φ} :=
    isClosed_eq ((secondQuantUnitary (phaseShiftUnitary a)).continuous.comp
        (secondQuantUnitary (phaseShiftUnitary b)).continuous)
      (secondQuantUnitary (phaseShiftUnitary (a + b))).continuous
  have hspan : (Submodule.span ℂ (Set.range (expVec (ℌ := TransversePhotonSpace 3))) :
      Set (FockSpace (TransversePhotonSpace 3))) ⊆
      {φ | secondQuantUnitary (phaseShiftUnitary a) (secondQuantUnitary (phaseShiftUnitary b) φ) =
        secondQuantUnitary (phaseShiftUnitary (a + b)) φ} := by
    intro φ hφ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hφ
    · rintro _ ⟨f, rfl⟩
      change secondQuantUnitary (phaseShiftUnitary a) (secondQuantUnitary (phaseShiftUnitary b) (expVec f)) =
        secondQuantUnitary (phaseShiftUnitary (a + b)) (expVec f)
      rw [expVec_apply_secondQuantUnitary, expVec_apply_secondQuantUnitary,
        expVec_apply_secondQuantUnitary, phaseShiftUnitary_add]
    · simp
    · intro x y _ _ hx hy; simp only [Set.mem_ofPred_eq, map_add] at hx hy ⊢; rw [hx, hy]
    · intro c x _ hx; simp only [Set.mem_ofPred_eq, map_smul] at hx ⊢; rw [hx]
  have hmem : ψ ∈ closure (Submodule.span ℂ (Set.range (expVec (ℌ := TransversePhotonSpace 3))) :
      Set (FockSpace (TransversePhotonSpace 3))) := by
    change ψ ∈ (Submodule.span ℂ (Set.range (expVec (ℌ := TransversePhotonSpace 3)))).topologicalClosure
    rw [dense_span_expVec (TransversePhotonSpace 3)]; trivial
  exact hcl.closure_subset_iff.2 hspan hmem

private lemma covPhysPotOp_norm_le {R t' F : ℝ} (hR : 0 < R) (ht' : 0 ≤ t') (hF : 0 ≤ F)
    {Ξ₀ : RealFieldL2 → ℝ} (hΞ_cont : Continuous Ξ₀) (hΞ_Icc : ∀ A, 0 ≤ Ξ₀ A ∧ Ξ₀ A ≤ 1)
    (x : Vec3) (ψ : FockSpace (TransversePhotonSpace 3)) :
    ‖covPhysPotOp hR ht' hF hΞ_cont hΞ_Icc x ψ‖ ≤ (t' * F) * ‖ψ‖ := by
  unfold covPhysPotOp
  rw [transConj_apply, (secondQuantUnitary (phaseShiftUnitary (-x))).norm_map]
  have hop : ‖physPotOp0 hR ht' hF hΞ_cont hΞ_Icc‖ ≤ t' * F := by
    refine norm_fockMulOp_le_of_ae_bound (reflectionConj 3) physRealBasis physRealBasis_isReal
      (memLp_top_physPot0 hR ht' hF hΞ_cont hΞ_Icc) (mul_nonneg ht' hF) (Eventually.of_forall fun q => ?_)
    have hIcc := hΞ_Icc (physFieldA Real.pi R Real.pi_pos hR q)
    have hnn : 0 ≤ t' * F * (1 - Ξ₀ (physFieldA Real.pi R Real.pi_pos hR q)) :=
      mul_nonneg (mul_nonneg ht' hF) (by linarith [hIcc.2])
    rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    have hle1 : 1 - Ξ₀ (physFieldA Real.pi R Real.pi_pos hR q) ≤ 1 := by linarith [hIcc.1]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hle1 (mul_nonneg ht' hF)
  calc ‖physPotOp0 hR ht' hF hΞ_cont hΞ_Icc ((secondQuantUnitary (phaseShiftUnitary (-x))).symm ψ)‖
      ≤ ‖physPotOp0 hR ht' hF hΞ_cont hΞ_Icc‖ * ‖(secondQuantUnitary (phaseShiftUnitary (-x))).symm ψ‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (t' * F) * ‖(secondQuantUnitary (phaseShiftUnitary (-x))).symm ψ‖ :=
        mul_le_mul_of_nonneg_right hop (norm_nonneg _)
    _ = (t' * F) * ‖ψ‖ := by rw [(secondQuantUnitary (phaseShiftUnitary (-x))).symm.norm_map]

private lemma covPhysPotOp_re_inner_shift {R t' F : ℝ} (hR : 0 < R) (ht' : 0 ≤ t') (hF : 0 ≤ F)
    {Ξ₀ : RealFieldL2 → ℝ} (hΞ_cont : Continuous Ξ₀) (hΞ_Icc : ∀ A, 0 ≤ Ξ₀ A ∧ Ξ₀ A ≤ 1)
    (x y : Vec3) (ψ : FockSpace (TransversePhotonSpace 3)) :
    (⟪secondQuantUnitary (phaseShiftUnitary y) ψ,
        covPhysPotOp hR ht' hF hΞ_cont hΞ_Icc x (secondQuantUnitary (phaseShiftUnitary y) ψ)⟫_ℂ).re =
      (⟪ψ, covPhysPotOp hR ht' hF hΞ_cont hΞ_Icc (x + y) ψ⟫_ℂ).re := by
  congr 1
  unfold covPhysPotOp
  rw [transConj_apply, transConj_apply]
  have h1 : (secondQuantUnitary (phaseShiftUnitary (-x))).symm (secondQuantUnitary (phaseShiftUnitary y) ψ) =
      (secondQuantUnitary (phaseShiftUnitary (-(x + y)))).symm ψ := by
    rw [secondQuantUnitary_symm, phaseShiftUnitary_symm, neg_neg,
      secondQuantUnitary_symm, phaseShiftUnitary_symm, neg_neg,
      secondQuantUnitary_phaseShift_comp]
  rw [h1]
  have h2 := (secondQuantUnitary (phaseShiftUnitary (-x))).symm.inner_map_map
    (secondQuantUnitary (phaseShiftUnitary y) ψ)
    (secondQuantUnitary (phaseShiftUnitary (-x)) (physPotOp0 hR ht' hF hΞ_cont hΞ_Icc
      ((secondQuantUnitary (phaseShiftUnitary (-(x + y)))).symm ψ)))
  rw [LinearIsometryEquiv.symm_apply_apply, h1] at h2
  have h3 := (secondQuantUnitary (phaseShiftUnitary (-(x + y)))).symm.inner_map_map ψ
    (secondQuantUnitary (phaseShiftUnitary (-(x + y))) (physPotOp0 hR ht' hF hΞ_cont hΞ_Icc
      ((secondQuantUnitary (phaseShiftUnitary (-(x + y)))).symm ψ)))
  rw [LinearIsometryEquiv.symm_apply_apply] at h3
  exact h2.symm.trans h3

private lemma covPhysPotOp_re_inner_llp {R t' F : ℝ} (hR : 0 < R) (ht' : 0 ≤ t') (hF : 0 ≤ F)
    {Ξ₀ : RealFieldL2 → ℝ} (hΞ_cont : Continuous Ξ₀) (hΞ_Icc : ∀ A, 0 ≤ Ξ₀ A ∧ Ξ₀ A ≤ 1)
    (x : Vec3) (Φ : FockSpace (TransversePhotonSpace 3)) :
    (⟪secondQuantUnitary (phaseShiftUnitary (-x)) Φ,
        covPhysPotOp hR ht' hF hΞ_cont hΞ_Icc x (secondQuantUnitary (phaseShiftUnitary (-x)) Φ)⟫_ℂ).re =
      ∫ q : QSpace PhysQIdx, (t' * F * (1 - Ξ₀ (physFieldA Real.pi R Real.pi_pos hR q)))
        ∂stateMeasure (reflectionConj 3) physRealBasis physRealBasis_isReal Φ := by
  unfold covPhysPotOp physPotOp0
  rw [transConj_apply, LinearIsometryEquiv.symm_apply_apply,
    (secondQuantUnitary (phaseShiftUnitary (-x))).inner_map_map]
  exact re_inner_fockMulOp_eq_integral_stateMeasure (reflectionConj 3) physRealBasis
    physRealBasis_isReal Φ _

private lemma covPhysPotOp_re_inner_of_le {ρ R t' F : ℝ} (hR : 0 < R) (ht' : 0 ≤ t') (hF : 0 ≤ F)
    {Ξ₀ : RealFieldL2 → ℝ} (hΞ_loc : DependsOnBall ρ Ξ₀) (hΞ_cont : Continuous Ξ₀)
    (hΞ_Icc : ∀ A, 0 ≤ Ξ₀ A ∧ Ξ₀ A ≤ 1)
    {x : Vec3} (hxR : ‖x‖ + ρ ≤ R) (ψ : FockSpace (TransversePhotonSpace 3)) :
    (⟪ψ, covPhysPotOp hR ht' hF hΞ_cont hΞ_Icc x ψ⟫_ℂ).re =
      ∫ q : QSpace PhysQIdx,
        (t' * F * (1 - Ξ₀ (fieldTranslate (-x) (physFieldA Real.pi R Real.pi_pos hR q))))
        ∂stateMeasure (reflectionConj 3) physRealBasis physRealBasis_isReal ψ := by
  have hΘ_loc : DependsOnBall ρ (fun A => t' * F * (1 - Ξ₀ A)) := fun A B hAB => by
    dsimp only; rw [hΞ_loc A B hAB]
  have hRad : ρ + ‖-x‖ ≤ R := by rw [norm_neg]; linarith
  have hshift := transConj_physFieldA_shift Real.pi_pos hR hRad hΘ_loc
    (memLp_top_physPot0 hR ht' hF hΞ_cont hΞ_Icc)
    (memLp_top_physPot hR ht' hF hΞ_cont hΞ_Icc (-x))
  unfold covPhysPotOp physPotOp0
  rw [hshift]
  exact re_inner_fockMulOp_eq_integral_stateMeasure (reflectionConj 3) physRealBasis
    physRealBasis_isReal ψ _

private lemma continuous_covPhysPotOp_apply {R t' F : ℝ} (hR : 0 < R) (ht' : 0 ≤ t') (hF : 0 ≤ F)
    {Ξ₀ : RealFieldL2 → ℝ} (hΞ_cont : Continuous Ξ₀) (hΞ_Icc : ∀ A, 0 ≤ Ξ₀ A ∧ Ξ₀ A ≤ 1)
    (ψ : FockSpace (TransversePhotonSpace 3)) :
    Continuous (fun x : Vec3 => covPhysPotOp hR ht' hF hΞ_cont hΞ_Icc x ψ) := by
  let M₀ := physPotOp0 hR ht' hF hΞ_cont hΞ_Icc
  have hfun : (fun x : Vec3 => covPhysPotOp hR ht' hF hΞ_cont hΞ_Icc x ψ) =
      fun x => secondQuantUnitary (phaseShiftUnitary (-x)) (M₀ (secondQuantUnitary (phaseShiftUnitary x) ψ)) := by
    funext x
    unfold covPhysPotOp
    rw [transConj_apply, secondQuantUnitary_symm, phaseShiftUnitary_symm, neg_neg]
  rw [hfun, continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hc1 := (continuous_secondQuantUnitary_phaseShift (M₀ (secondQuantUnitary (phaseShiftUnitary x₀) ψ))).comp
    continuous_neg
  have hc2 := M₀.continuous.comp (continuous_secondQuantUnitary_phaseShift ψ)
  obtain ⟨δ₁, hδ₁, hd₁⟩ := Metric.continuousAt_iff.1 (hc1.continuousAt (x := x₀)) (ε / 2) (by linarith)
  obtain ⟨δ₂, hδ₂, hd₂⟩ := Metric.continuousAt_iff.1 (hc2.continuousAt (x := x₀)) (ε / 2) (by linarith)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx => ?_⟩
  have h1 := hd₁ (lt_of_lt_of_le hx (min_le_left _ _))
  have h2 := hd₂ (lt_of_lt_of_le hx (min_le_right _ _))
  rw [dist_eq_norm] at h1 h2 ⊢
  have hsplit : secondQuantUnitary (phaseShiftUnitary (-x)) (M₀ (secondQuantUnitary (phaseShiftUnitary x) ψ)) -
      secondQuantUnitary (phaseShiftUnitary (-x₀)) (M₀ (secondQuantUnitary (phaseShiftUnitary x₀) ψ)) =
      secondQuantUnitary (phaseShiftUnitary (-x))
        (M₀ (secondQuantUnitary (phaseShiftUnitary x) ψ) - M₀ (secondQuantUnitary (phaseShiftUnitary x₀) ψ)) +
      (secondQuantUnitary (phaseShiftUnitary (-x)) (M₀ (secondQuantUnitary (phaseShiftUnitary x₀) ψ)) -
        secondQuantUnitary (phaseShiftUnitary (-x₀)) (M₀ (secondQuantUnitary (phaseShiftUnitary x₀) ψ))) := by
    rw [map_sub]; abel
  rw [hsplit]
  calc ‖_ + _‖ ≤ ‖secondQuantUnitary (phaseShiftUnitary (-x))
          (M₀ (secondQuantUnitary (phaseShiftUnitary x) ψ) - M₀ (secondQuantUnitary (phaseShiftUnitary x₀) ψ))‖ +
        ‖secondQuantUnitary (phaseShiftUnitary (-x)) (M₀ (secondQuantUnitary (phaseShiftUnitary x₀) ψ)) -
          secondQuantUnitary (phaseShiftUnitary (-x₀)) (M₀ (secondQuantUnitary (phaseShiftUnitary x₀) ψ))‖ :=
        norm_add_le _ _
    _ = ‖M₀ (secondQuantUnitary (phaseShiftUnitary x) ψ) - M₀ (secondQuantUnitary (phaseShiftUnitary x₀) ψ)‖ +
        ‖secondQuantUnitary (phaseShiftUnitary (-x)) (M₀ (secondQuantUnitary (phaseShiftUnitary x₀) ψ)) -
          secondQuantUnitary (phaseShiftUnitary (-x₀)) (M₀ (secondQuantUnitary (phaseShiftUnitary x₀) ψ))‖ := by
        rw [(secondQuantUnitary (phaseShiftUnitary (-x))).norm_map]
    _ < ε / 2 + ε / 2 := add_lt_add h2 h1
    _ = ε := add_halves ε

private lemma covPhysPotOp_meas_apply {R t' F : ℝ} (hR : 0 < R) (ht' : 0 ≤ t') (hF : 0 ≤ F)
    {Ξ₀ : RealFieldL2 → ℝ} (hΞ_cont : Continuous Ξ₀) (hΞ_Icc : ∀ A, 0 ≤ Ξ₀ A ∧ Ξ₀ A ≤ 1)
    (Ψ : Lp (FockSpace (TransversePhotonSpace 3)) 2 (volume : Measure Vec3)) :
    AEStronglyMeasurable (fun x : Vec3 => covPhysPotOp hR ht' hF hΞ_cont hΞ_Icc x
      ((Ψ : Vec3 → FockSpace (TransversePhotonSpace 3)) x)) volume := by
  let M₀ := physPotOp0 hR ht' hF hΞ_cont hΞ_Icc
  let Φ : Lp (FockSpace (TransversePhotonSpace 3)) 2 (volume : Measure Vec3) :=
    (leeLowPinesUnitary 3).symm (M₀.compLpL 2 (volume : Measure Vec3) (leeLowPinesUnitary 3 Ψ))
  refine (Lp.aestronglyMeasurable Φ).congr ?_
  filter_upwards [leeLowPinesUnitary_symm_coeFn_ae (M₀.compLpL 2 (volume : Measure Vec3) (leeLowPinesUnitary 3 Ψ)),
    M₀.coeFn_compLp (leeLowPinesUnitary 3 Ψ),
    leeLowPinesUnitary_coeFn_ae Ψ] with x h1 h2 h3
  have h2' : (M₀.compLpL 2 (volume : Measure Vec3) (leeLowPinesUnitary 3 Ψ) :
      Vec3 → FockSpace (TransversePhotonSpace 3)) x =
      M₀ ((leeLowPinesUnitary 3 Ψ : Vec3 → FockSpace (TransversePhotonSpace 3)) x) := h2
  rw [h1, h2', h3]
  unfold covPhysPotOp
  rw [transConj_apply, secondQuantUnitary_symm, phaseShiftUnitary_symm, neg_neg]

private lemma integrable_covPhysPotOp_re_inner {R t' F : ℝ} (hR : 0 < R) (ht' : 0 ≤ t') (hF : 0 ≤ F)
    {Ξ₀ : RealFieldL2 → ℝ} (hΞ_cont : Continuous Ξ₀) (hΞ_Icc : ∀ A, 0 ≤ Ξ₀ A ∧ Ξ₀ A ≤ 1)
    (Ψ : Lp (FockSpace (TransversePhotonSpace 3)) 2 (volume : Measure Vec3)) :
    Integrable (fun x : Vec3 => (⟪(Ψ : Vec3 → FockSpace (TransversePhotonSpace 3)) x,
      covPhysPotOp hR ht' hF hΞ_cont hΞ_Icc x ((Ψ : Vec3 → FockSpace (TransversePhotonSpace 3)) x)⟫_ℂ).re)
      volume := by
  have hm : AEStronglyMeasurable (fun x : Vec3 => (⟪(Ψ : Vec3 → FockSpace (TransversePhotonSpace 3)) x,
      covPhysPotOp hR ht' hF hΞ_cont hΞ_Icc x ((Ψ : Vec3 → FockSpace (TransversePhotonSpace 3)) x)⟫_ℂ).re)
      volume :=
    Complex.continuous_re.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable Ψ).inner (covPhysPotOp_meas_apply hR ht' hF hΞ_cont hΞ_Icc Ψ))
  refine ((Lp.memLp Ψ).norm.integrable_sq.const_mul (t' * F)).mono' hm (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  calc |(⟪(Ψ : Vec3 → _) x, covPhysPotOp hR ht' hF hΞ_cont hΞ_Icc x ((Ψ : Vec3 → _) x)⟫_ℂ).re|
      ≤ ‖⟪(Ψ : Vec3 → _) x, covPhysPotOp hR ht' hF hΞ_cont hΞ_Icc x ((Ψ : Vec3 → _) x)⟫_ℂ‖ :=
        Complex.abs_re_le_norm _
    _ ≤ ‖(Ψ : Vec3 → _) x‖ * ‖covPhysPotOp hR ht' hF hΞ_cont hΞ_Icc x ((Ψ : Vec3 → _) x)‖ :=
        norm_inner_le_norm _ _
    _ ≤ ‖(Ψ : Vec3 → _) x‖ * ((t' * F) * ‖(Ψ : Vec3 → _) x‖) :=
        mul_le_mul_of_nonneg_left (covPhysPotOp_norm_le hR ht' hF hΞ_cont hΞ_Icc x _) (norm_nonneg _)
    _ = (t' * F) * ‖(Ψ : Vec3 → _) x‖ ^ 2 := by ring

private lemma abs_sub_integral_covPhysPotOp_le {R t' F : ℝ} (hR : 0 < R) (ht' : 0 ≤ t') (hF : 0 ≤ F)
    {Ξ₀ : RealFieldL2 → ℝ} (hΞ_cont : Continuous Ξ₀) (hΞ_Icc : ∀ A, 0 ≤ Ξ₀ A ∧ Ξ₀ A ≤ 1)
    (Ψ₁ Ψ₂ : Lp (FockSpace (TransversePhotonSpace 3)) 2 (volume : Measure Vec3)) :
    |(∫ x : Vec3, (⟪(Ψ₁ : Vec3 → _) x, covPhysPotOp hR ht' hF hΞ_cont hΞ_Icc x ((Ψ₁ : Vec3 → _) x)⟫_ℂ).re) -
      (∫ x : Vec3, (⟪(Ψ₂ : Vec3 → _) x, covPhysPotOp hR ht' hF hΞ_cont hΞ_Icc x ((Ψ₂ : Vec3 → _) x)⟫_ℂ).re)| ≤
      (t' * F) * ‖Ψ₁ - Ψ₂‖ * (‖Ψ₁‖ + ‖Ψ₂‖) := by
  let M₀ := physPotOp0 hR ht' hF hΞ_cont hΞ_Icc
  let liftM : Lp (FockSpace (TransversePhotonSpace 3)) 2 (volume : Measure Vec3) →L[ℂ]
      Lp (FockSpace (TransversePhotonSpace 3)) 2 (volume : Measure Vec3) :=
    (leeLowPinesUnitary 3).symm.toLinearIsometry.toContinuousLinearMap.comp
      ((M₀.compLpL 2 (volume : Measure Vec3)).comp (leeLowPinesUnitary 3).toLinearIsometry.toContinuousLinearMap)
  have hlM_inner : ∀ Ψ : Lp (FockSpace (TransversePhotonSpace 3)) 2 (volume : Measure Vec3),
      ∫ x : Vec3, (⟪(Ψ : Vec3 → _) x, covPhysPotOp hR ht' hF hΞ_cont hΞ_Icc x ((Ψ : Vec3 → _) x)⟫_ℂ).re =
        (⟪Ψ, liftM Ψ⟫_ℂ).re := fun Ψ => by
    rw [L2.inner_def]
    change _ = Complex.reCLM (∫ x : Vec3, ⟪(Ψ : Vec3 → _) x, (liftM Ψ : Vec3 → _) x⟫_ℂ)
    rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) Ψ (liftM Ψ))]
    refine integral_congr_ae ?_
    filter_upwards [leeLowPinesUnitary_symm_coeFn_ae (M₀.compLpL 2 (volume : Measure Vec3) (leeLowPinesUnitary 3 Ψ)),
      M₀.coeFn_compLp (leeLowPinesUnitary 3 Ψ),
      leeLowPinesUnitary_coeFn_ae Ψ] with x h1 h2 h3
    change _ = (⟪(Ψ : Vec3 → _) x, (liftM Ψ : Vec3 → _) x⟫_ℂ).re
    have h2' : (M₀.compLpL 2 (volume : Measure Vec3) (leeLowPinesUnitary 3 Ψ) :
        Vec3 → FockSpace (TransversePhotonSpace 3)) x =
        M₀ ((leeLowPinesUnitary 3 Ψ : Vec3 → FockSpace (TransversePhotonSpace 3)) x) := h2
    have hlift : (liftM Ψ : Vec3 → _) x = covPhysPotOp hR ht' hF hΞ_cont hΞ_Icc x ((Ψ : Vec3 → _) x) := by
      change ((leeLowPinesUnitary 3).symm (M₀.compLpL 2 volume (leeLowPinesUnitary 3 Ψ)) : Vec3 → _) x = _
      rw [h1, h2', h3]; unfold covPhysPotOp; rw [transConj_apply, secondQuantUnitary_symm, phaseShiftUnitary_symm, neg_neg]
    rw [hlift]
  have hlM_norm : ∀ Ψ, ‖liftM Ψ‖ ≤ (t' * F) * ‖Ψ‖ := fun Ψ => by
    have hsq : ‖liftM Ψ‖ ^ 2 ≤ ((t' * F) * ‖Ψ‖) ^ 2 := by
      rw [DirectIntegral.norm_sq_eq_integral, mul_pow, DirectIntegral.norm_sq_eq_integral, ← integral_const_mul]
      refine integral_mono_ae (Lp.memLp _).norm.integrable_sq ((Lp.memLp Ψ).norm.integrable_sq.const_mul _) ?_
      filter_upwards [leeLowPinesUnitary_symm_coeFn_ae (M₀.compLpL 2 (volume : Measure Vec3) (leeLowPinesUnitary 3 Ψ)),
        M₀.coeFn_compLp (leeLowPinesUnitary 3 Ψ),
        leeLowPinesUnitary_coeFn_ae Ψ] with x h1 h2 h3
      have h2' : (M₀.compLpL 2 (volume : Measure Vec3) (leeLowPinesUnitary 3 Ψ) :
          Vec3 → FockSpace (TransversePhotonSpace 3)) x =
          M₀ ((leeLowPinesUnitary 3 Ψ : Vec3 → FockSpace (TransversePhotonSpace 3)) x) := h2
      have hlift : (liftM Ψ : Vec3 → _) x = covPhysPotOp hR ht' hF hΞ_cont hΞ_Icc x ((Ψ : Vec3 → _) x) := by
        change ((leeLowPinesUnitary 3).symm (M₀.compLpL 2 volume (leeLowPinesUnitary 3 Ψ)) : Vec3 → _) x = _
        rw [h1, h2', h3]; unfold covPhysPotOp; rw [transConj_apply, secondQuantUnitary_symm, phaseShiftUnitary_symm, neg_neg]
      rw [hlift]
      calc ‖covPhysPotOp hR ht' hF hΞ_cont hΞ_Icc x ((Ψ : Vec3 → _) x)‖ ^ 2
          ≤ ((t' * F) * ‖(Ψ : Vec3 → _) x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (covPhysPotOp_norm_le hR ht' hF hΞ_cont hΞ_Icc x _) 2
        _ = (t' * F) ^ 2 * ‖(Ψ : Vec3 → _) x‖ ^ 2 := mul_pow _ _ 2
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg ht' hF) (norm_nonneg _))).1 hsq
  rw [hlM_inner Ψ₁, hlM_inner Ψ₂, ← Complex.sub_re]
  have hsp : ⟪Ψ₁, liftM Ψ₁⟫_ℂ - ⟪Ψ₂, liftM Ψ₂⟫_ℂ = ⟪Ψ₁ - Ψ₂, liftM Ψ₁⟫_ℂ + ⟪Ψ₂, liftM (Ψ₁ - Ψ₂)⟫_ℂ := by
    rw [inner_sub_left, map_sub, inner_sub_right]; ring
  rw [hsp]
  calc |(⟪Ψ₁ - Ψ₂, liftM Ψ₁⟫_ℂ + ⟪Ψ₂, liftM (Ψ₁ - Ψ₂)⟫_ℂ).re|
      ≤ ‖⟪Ψ₁ - Ψ₂, liftM Ψ₁⟫_ℂ + ⟪Ψ₂, liftM (Ψ₁ - Ψ₂)⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖⟪Ψ₁ - Ψ₂, liftM Ψ₁⟫_ℂ‖ + ‖⟪Ψ₂, liftM (Ψ₁ - Ψ₂)⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖Ψ₁ - Ψ₂‖ * ‖liftM Ψ₁‖ + ‖Ψ₂‖ * ‖liftM (Ψ₁ - Ψ₂)‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ ‖Ψ₁ - Ψ₂‖ * ((t' * F) * ‖Ψ₁‖) + ‖Ψ₂‖ * ((t' * F) * ‖Ψ₁ - Ψ₂‖) :=
        add_le_add (mul_le_mul_of_nonneg_left (hlM_norm Ψ₁) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (hlM_norm (Ψ₁ - Ψ₂)) (norm_nonneg _))
    _ = (t' * F) * ‖Ψ₁ - Ψ₂‖ * (‖Ψ₁‖ + ‖Ψ₂‖) := by ring

/-- Restriction of `phaseShiftUnitary y` to `BallTransverse`. -/
private lemma phaseShiftUnitary_mem_ballTransverse (y : Vec3) (f : BallTransverse) :
    phaseShiftUnitary y f.1 ∈ ballTransverseSubmodule := by
  change ∀ᵐ k : Vec3 ∂volume, Real.pi ≤ ‖k‖ → (phaseShiftUnitary y f.1).toLp k = 0
  filter_upwards [phaseShiftUnitary_coeFn_ae y f.1, f.2] with k h1 h2 hge
  rw [h1, h2 hge, smul_zero]

private lemma phaseShiftUnitary_mem_outerTransverse (y : Vec3) (f : OuterTransverse) :
    phaseShiftUnitary y f.1 ∈ outerTransverseSubmodule := by
  change ∀ᵐ k : Vec3 ∂volume, ‖k‖ < Real.pi → (phaseShiftUnitary y f.1).toLp k = 0
  filter_upwards [phaseShiftUnitary_coeFn_ae y f.1, f.2] with k h1 h2 hlt
  rw [h1, h2 hlt, smul_zero]

private def ballPhaseShiftUnitary (y : Vec3) : BallTransverse ≃ₗᵢ[ℂ] BallTransverse where
  toFun := fun f => ⟨phaseShiftUnitary y f.1, phaseShiftUnitary_mem_ballTransverse y f⟩
  invFun := fun f => ⟨phaseShiftUnitary (-y) f.1, phaseShiftUnitary_mem_ballTransverse (-y) f⟩
  left_inv := fun f => Subtype.ext (by
    change phaseShiftUnitary (-y) (phaseShiftUnitary y f.1) = f.1
    rw [← phaseShiftUnitary_add, neg_add_cancel, phaseShiftUnitary_zero]; rfl)
  right_inv := fun f => Subtype.ext (by
    change phaseShiftUnitary y (phaseShiftUnitary (-y) f.1) = f.1
    rw [← phaseShiftUnitary_add, add_neg_cancel, phaseShiftUnitary_zero]; rfl)
  map_add' := fun f g => Subtype.ext (map_add (phaseShiftUnitary y) f.1 g.1)
  map_smul' := fun c f => Subtype.ext (map_smul (phaseShiftUnitary y) c f.1)
  norm_map' := fun f => (phaseShiftUnitary y).norm_map f.1

private def outerPhaseShiftUnitary (y : Vec3) : OuterTransverse ≃ₗᵢ[ℂ] OuterTransverse where
  toFun := fun f => ⟨phaseShiftUnitary y f.1, phaseShiftUnitary_mem_outerTransverse y f⟩
  invFun := fun f => ⟨phaseShiftUnitary (-y) f.1, phaseShiftUnitary_mem_outerTransverse (-y) f⟩
  left_inv := fun f => Subtype.ext (by
    change phaseShiftUnitary (-y) (phaseShiftUnitary y f.1) = f.1
    rw [← phaseShiftUnitary_add, neg_add_cancel, phaseShiftUnitary_zero]; rfl)
  right_inv := fun f => Subtype.ext (by
    change phaseShiftUnitary y (phaseShiftUnitary (-y) f.1) = f.1
    rw [← phaseShiftUnitary_add, add_neg_cancel, phaseShiftUnitary_zero]; rfl)
  map_add' := fun f g => Subtype.ext (map_add (phaseShiftUnitary y) f.1 g.1)
  map_smul' := fun c f => Subtype.ext (map_smul (phaseShiftUnitary y) c f.1)
  norm_map' := fun f => (phaseShiftUnitary y).norm_map f.1

private lemma outerPhaseShiftUnitary_mem_domain (y : Vec3) (f₂ : outerTransverseFreqOp.toPMap.domain) :
    outerPhaseShiftUnitary y f₂.1 ∈ outerTransverseFreqOp.toPMap.domain := by
  rw [outerTransverseFreqOp_mem_domain_iff]
  have hf := (outerTransverseFreqOp_mem_domain_iff f₂.1).mp f₂.2
  have hm : AEStronglyMeasurable
      (fun k : Vec3 => ((‖k‖ : ℝ) : ℂ) • ((outerPhaseShiftUnitary y f₂.1).1.toLp : Vec3 → Vec3C) k) volume :=
    (Complex.continuous_ofReal.comp continuous_norm).aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)
  refine hf.norm.mono' hm ?_
  filter_upwards [phaseShiftUnitary_coeFn_ae y f₂.1.1] with k hk
  have hval : (outerPhaseShiftUnitary y f₂.1).1 = phaseShiftUnitary y f₂.1.1 := rfl
  rw [hval, hk, norm_smul, norm_smul, norm_smul]
  have hexp : ‖Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ))‖ = 1 := by
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  rw [hexp, one_mul]

private lemma secondQuantUnitary_phaseShift_tmul_expVec (y : Vec3)
    (f₁ : BallTransverse) (f₂ : OuterTransverse) :
    secondQuantUnitary (phaseShiftUnitary y)
      (fockBandSplitEquiv.symm (tmulHilbert (expVec f₁) (expVec f₂))) =
    fockBandSplitEquiv.symm
      (tmulHilbert (expVec (ballPhaseShiftUnitary y f₁)) (expVec (outerPhaseShiftUnitary y f₂))) := by
  have h1 : fockBandSplitEquiv.symm (tmulHilbert (expVec f₁) (expVec f₂)) = expVec (f₁.1 + f₂.1) := by
    apply fockBandSplitEquiv.injective
    rw [LinearIsometryEquiv.apply_symm_apply, fockBandSplitEquiv_expVec']
    have hsp : transverseSplitEquiv (f₁.1 + f₂.1) = WithLp.toLp 2 (f₁, f₂) := by
      apply transverseSplitEquiv.symm.injective
      rw [LinearIsometryEquiv.symm_apply_apply, transverseSplitEquiv_symm_apply]
    rw [hsp]
  have h2 : fockBandSplitEquiv.symm
      (tmulHilbert (expVec (ballPhaseShiftUnitary y f₁)) (expVec (outerPhaseShiftUnitary y f₂))) =
      expVec (phaseShiftUnitary y (f₁.1 + f₂.1)) := by
    apply fockBandSplitEquiv.injective
    rw [LinearIsometryEquiv.apply_symm_apply, fockBandSplitEquiv_expVec']
    have hsp : transverseSplitEquiv (phaseShiftUnitary y (f₁.1 + f₂.1)) =
        WithLp.toLp 2 (ballPhaseShiftUnitary y f₁, outerPhaseShiftUnitary y f₂) := by
      apply transverseSplitEquiv.symm.injective
      rw [LinearIsometryEquiv.symm_apply_apply, transverseSplitEquiv_symm_apply, map_add]
      rfl
    rw [hsp]
  rw [h1, h2, expVec_apply_secondQuantUnitary]

/-- Band-split coherent-vector core `span { Γ_split⁻¹(expVec f₁ ⊗ expVec f₂) }` of `Hf 3`. -/
private def bandSplitExpCore : Submodule ℂ (FockSpace (TransversePhotonSpace 3)) :=
  Submodule.span ℂ { ψ | ∃ (f₁ : BallTransverse) (f₂ : outerTransverseFreqOp.toPMap.domain),
    ψ = fockBandSplitEquiv.symm (tmulHilbert (expVec f₁) (expVec f₂.1)) }

private lemma hasCore_mono_of_isClosed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →ₗ.[ℂ] H} (hT : T.IsClosed) {S₁ S₂ : Submodule ℂ H}
    (h1 : T.HasCore S₁) (hsub : S₁ ≤ S₂) (h2 : S₂ ≤ T.domain) : T.HasCore S₂ := by
  have hc1 : (T.domRestrict S₁).IsClosable := hT.isClosable.leIsClosable LinearPMap.domRestrict_le
  have hc2 : (T.domRestrict S₂).IsClosable := hT.isClosable.leIsClosable LinearPMap.domRestrict_le
  refine ⟨h2, LinearPMap.eq_of_eq_graph (le_antisymm ?_ ?_)⟩
  · rw [← hc2.graph_closure_eq_closure_graph, ← hT.submodule_topologicalClosure_eq]
    refine Submodule.topologicalClosure_mono ?_
    rintro ⟨x, y⟩ hxy
    rw [LinearPMap.mem_graph_iff] at hxy ⊢
    obtain ⟨w, hw1, hw2⟩ := hxy
    exact ⟨⟨w.1, w.2.2⟩, hw1, hw2⟩
  · have hres_gr : (T.domRestrict S₁).graph ≤ (T.domRestrict S₂).graph := by
      rintro ⟨x, y⟩ hxy
      rw [LinearPMap.mem_graph_iff] at hxy ⊢
      obtain ⟨w, hw1, hw2⟩ := hxy
      exact ⟨⟨w.1, hsub w.2.1, w.2.2⟩, hw1, hw2⟩
    have h1_gr : T.graph = (T.domRestrict S₁).graph.topologicalClosure :=
      (congrArg LinearPMap.graph h1.2.symm).trans hc1.graph_closure_eq_closure_graph.symm
    rw [h1_gr, ← hc2.graph_closure_eq_closure_graph]
    exact Submodule.topologicalClosure_mono hres_gr

private lemma Hf_hasCore_bandSplitExpCore : (Hf 3).toPMap.HasCore bandSplitExpCore := by
  have hle : bandSplitExpCore ≤ (Hf 3).toPMap.domain := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨f₁, f₂, rfl⟩
    exact (fockBandSplitEquiv_Hf_mem_and_apply
      ⟨expVec f₁, expVec_mem_dGamma ballTransverseFreqOp ⟨f₁, Submodule.mem_top⟩⟩
      ⟨expVec f₂.1, expVec_mem_dGamma outerTransverseFreqOp f₂⟩).1
  have hexp_core : (Hf 3).toPMap.HasCore (Submodule.span ℂ
      { ψ | ∃ g : (photonEnergyOp 3).toPMap.domain, ψ = expVec g.1 }) :=
    dGamma_hasCore_expVec (photonEnergyOp 3)
  have hsub : Submodule.span ℂ { ψ | ∃ g : (photonEnergyOp 3).toPMap.domain, ψ = expVec g.1 } ≤
      bandSplitExpCore := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g, rfl⟩
    refine Submodule.subset_span ⟨(transverseSplitEquiv g.1).ofLp.1,
      ⟨(transverseSplitEquiv g.1).ofLp.2,
        (transverseSplitEquiv_photonEnergyOp_mem_iff g.1).mp g.2⟩, ?_⟩
    apply fockBandSplitEquiv.injective
    rw [LinearIsometryEquiv.apply_symm_apply, fockBandSplitEquiv_expVec']
  exact hasCore_mono_of_isClosed (Hf 3).isClosed hexp_core hsub hle

/-- Polymorphic core transfer: any operator core `S` of a nonnegative self-adjoint operator `T`
is a form core of `T.form ⟨0, hT⟩` (kept polymorphic in `H` to avoid `whnf` unfolding of `Lp`). -/
private lemma selfAdjointOperator_form_hasFormCore_of_hasCore {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : SelfAdjointOperator H) (hT : T.toPMap.IsSemiboundedBelow 0)
    {S : Submodule ℂ H} (hS : T.toPMap.HasCore S) :
    (T.form ⟨0, hT⟩).HasFormCore S := by
  let q := T.form ⟨0, hT⟩
  have hq_nn : ∀ Φ : q.domain, 0 ≤ q.eval Φ := by
    have hcore := T.form_hasFormCore_domain ⟨0, hT⟩
    obtain ⟨m, hm⟩ := q.bddBelow
    let γ : ℝ := 1 - m
    have hγ : q.IsCoerciveShift γ := fun Φ => by
      have hm' : m * ‖Φ.1‖ ^ 2 ≤ q.eval Φ := hm Φ
      dsimp only [γ]; linarith
    have hcd := (SemiboundedForm.hasFormCore_iff_of_shift hγ).mp hcore
    intro Φ
    have hmem : (⟨Φ⟩ : SemiboundedForm.FormSpace q γ hγ) ∈
        closure ({u : SemiboundedForm.FormSpace q γ hγ | u.val.1 ∈ T.toPMap.domain}) := by
      rw [hcd.2.closure_eq]; trivial
    obtain ⟨u, hu_dom, hu_lim⟩ := mem_closure_iff_seq_limit.mp hmem
    have h1_lim : Tendsto (fun n => (u n).val.1) atTop (𝓝 Φ.1) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (tendsto_iff_norm_sub_tendsto_zero.mp hu_lim)
      have hsq : ‖(u n).val.1 - Φ.1‖ ^ 2 ≤ ‖u n - ⟨Φ⟩‖ ^ 2 := by
        have hcs := hγ (u n - ⟨Φ⟩).val
        rw [SemiboundedForm.FormSpace.norm_sq_eq]
        have hcoe : ((u n - ⟨Φ⟩).val : H) = (u n).val.1 - Φ.1 := rfl
        rw [hcoe] at hcs ⊢; linarith
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
    have hq_lim : Tendsto (fun n => q.eval (u n).val) atTop (𝓝 (q.eval Φ)) := by
      have h1 := ((hu_lim.norm).pow 2).sub (((h1_lim.norm).pow 2).const_mul γ)
      have hlim_eq : ‖(⟨Φ⟩ : SemiboundedForm.FormSpace q γ hγ)‖ ^ 2 - γ * ‖Φ.1‖ ^ 2 = q.eval Φ := by
        rw [SemiboundedForm.FormSpace.norm_sq_eq]; ring
      rw [hlim_eq] at h1
      refine h1.congr fun n => ?_
      rw [SemiboundedForm.FormSpace.norm_sq_eq]; ring
    exact ge_of_tendsto' hq_lim fun n => by
      have hev : q.eval (u n).val = (⟪(u n).val.1, T.toPMap ⟨(u n).val.1, hu_dom n⟩⟫_ℂ).re :=
        T.form_eval_domain ⟨0, hT⟩ ⟨(u n).val.1, hu_dom n⟩
      rw [hev]
      simpa only [zero_mul] using hT.2 ⟨(u n).val.1, hu_dom n⟩
  have hγ : q.IsCoerciveShift 1 := fun Φ => by linarith [hq_nn Φ]
  rw [SemiboundedForm.hasFormCore_iff_of_shift hγ]
  have hle : S ≤ q.domain := hS.1.trans (T.form_hasFormCore_domain ⟨0, hT⟩).le_domain
  refine ⟨hle, ?_⟩
  rw [Metric.dense_iff]
  intro Φ ε hε
  obtain ⟨Ψ, hΨ_dist, hΨ_dom⟩ := Metric.dense_iff.mp ((T.form_hasFormCore_domain ⟨0, hT⟩).2 1 hγ)
    Φ (ε / 2) (by linarith)
  rw [Metric.mem_ball, dist_eq_norm] at hΨ_dist
  have hcl_T := T.isClosed.isClosable.leIsClosable
    (LinearPMap.domRestrict_le : T.toPMap.domRestrict S ≤ T.toPMap)
  have hmem_gr : (Ψ.val.1, T.toPMap ⟨Ψ.val.1, hΨ_dom⟩) ∈
      closure (((T.toPMap.domRestrict S).graph : Set _)) := by
    rw [← Submodule.topologicalClosure_coe, hcl_T.graph_closure_eq_closure_graph, hS.2]
    exact T.toPMap.mem_graph ⟨Ψ.val.1, hΨ_dom⟩
  obtain ⟨p, hp_mem, hp_lim⟩ := mem_closure_iff_seq_limit.mp hmem_gr
  have hpn_spec : ∀ n, ∃ u : S, (p n).1 = u.1 ∧ (p n).2 = T.toPMap ⟨u.1, hS.1 u.2⟩ := fun n => by
    have hm := hp_mem n
    rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hm
    obtain ⟨w, hw1, hw2⟩ := hm
    exact ⟨⟨w.1, w.2.1⟩, hw1.symm, hw2.symm⟩
  choose un hun1 hun2 using hpn_spec
  have h1_lim : Tendsto (fun n => (un n).1) atTop (𝓝 Ψ.val.1) :=
    (continuous_fst.continuousAt.tendsto.comp hp_lim).congr hun1
  have h2_lim : Tendsto (fun n => T.toPMap ⟨(un n).1, hS.1 (un n).2⟩) atTop
      (𝓝 (T.toPMap ⟨Ψ.val.1, hΨ_dom⟩)) :=
    (continuous_snd.continuousAt.tendsto.comp hp_lim).congr hun2
  have hform_lim : Tendsto (fun n => (⟨⟨(un n).1, hle (un n).2⟩⟩ : SemiboundedForm.FormSpace q 1 hγ))
      atTop (𝓝 Ψ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ n, ‖(⟨⟨(un n).1, hle (un n).2⟩⟩ : SemiboundedForm.FormSpace q 1 hγ) - Ψ‖ ^ 2 ≤
        ‖(un n).1 - Ψ.val.1‖ * ‖T.toPMap ⟨(un n).1, hS.1 (un n).2⟩ - T.toPMap ⟨Ψ.val.1, hΨ_dom⟩‖ +
        ‖(un n).1 - Ψ.val.1‖ ^ 2 := fun n => by
      rw [SemiboundedForm.FormSpace.norm_sq_eq, one_mul]
      let dn : T.toPMap.domain := ⟨(un n).1, hS.1 (un n).2⟩ - ⟨Ψ.val.1, hΨ_dom⟩
      have hev : q.eval ⟨dn.1, q.domain.sub_mem (hle (un n).2) Ψ.val.2⟩ = (⟪dn.1, T.toPMap dn⟫_ℂ).re :=
        T.form_eval_domain ⟨0, hT⟩ dn
      have hdn_coe : dn.1 = (un n).1 - Ψ.val.1 := rfl
      have hsub_val : ((⟨⟨(un n).1, hle (un n).2⟩⟩ : SemiboundedForm.FormSpace q 1 hγ) - Ψ).val =
          ⟨dn.1, q.domain.sub_mem (hle (un n).2) Ψ.val.2⟩ := rfl
      rw [hsub_val, hev, hdn_coe, T.toPMap.map_sub]
      have hcs := (Complex.re_le_norm _).trans (norm_inner_le_norm
        ((un n).1 - Ψ.val.1) (T.toPMap ⟨(un n).1, hS.1 (un n).2⟩ - T.toPMap ⟨Ψ.val.1, hΨ_dom⟩))
      linarith
    have hrhs : Tendsto (fun n => ‖(un n).1 - Ψ.val.1‖ *
        ‖T.toPMap ⟨(un n).1, hS.1 (un n).2⟩ - T.toPMap ⟨Ψ.val.1, hΨ_dom⟩‖ +
        ‖(un n).1 - Ψ.val.1‖ ^ 2) atTop (𝓝 0) := by
      have ha := tendsto_iff_norm_sub_tendsto_zero.mp h1_lim
      have hb := tendsto_iff_norm_sub_tendsto_zero.mp h2_lim
      simpa using (ha.mul hb).add (ha.pow 2)
    have hsq0 : Tendsto (fun n => ‖(⟨⟨(un n).1, hle (un n).2⟩⟩ : SemiboundedForm.FormSpace q 1 hγ) - Ψ‖ ^ 2)
        atTop (𝓝 0) := squeeze_zero (fun _ => sq_nonneg _) hbound hrhs
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq0.sqrt
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hform_lim (ε / 2) (by linarith)).exists
  refine ⟨⟨⟨(un n).1, hle (un n).2⟩⟩, ?_, (un n).2⟩
  rw [Metric.mem_ball]
  calc dist (⟨⟨(un n).1, hle (un n).2⟩⟩ : SemiboundedForm.FormSpace q 1 hγ) Φ
      ≤ dist (⟨⟨(un n).1, hle (un n).2⟩⟩ : SemiboundedForm.FormSpace q 1 hγ) Ψ + dist Ψ Φ := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hn (by rwa [dist_eq_norm])
    _ = ε := add_halves ε

private lemma fullForm_hasFormCore_bandSplitExpCore (c e : ℝ) (hc : 0 < c) :
    (fullForm bandCouplingData c e 1 hc zero_lt_one).HasFormCore (tensorCore 3 bandSplitExpCore) := by
  let H := fullHamiltonian bandCouplingData c e 1 hc zero_lt_one
  let H0 := freeCombinedOp 3 (a := c / 2) (b := (1 : ℝ) ^ 2) (sq_pos_of_pos zero_lt_one) (Hf 3)
  have hdom : H.toPMap.domain = H0.toPMap.domain :=
    (fullHamiltonian_domain_eq bandCouplingData c e 1 hc zero_lt_one).trans
      (freeCombinedOp_domain_eq 3 (by positivity : 0 < c / 2) (sq_pos_of_pos zero_lt_one)
        (Hf_isSemiboundedBelow_zero 3)).symm
  have hcore_H : H.toPMap.HasCore (tensorCore 3 bandSplitExpCore) :=
    (hasCore_iff_of_domain_eq H.isClosed H0.isClosed hdom _).mpr
      (freeCombinedOp_hasCore 3 (by positivity : 0 < c / 2) (sq_pos_of_pos zero_lt_one)
        (Hf_isSemiboundedBelow_zero 3) Hf_hasCore_bandSplitExpCore)
  have hH0 : H.toPMap.IsSemiboundedBelow 0 :=
    fullHamiltonian_isSemiboundedBelow_zero bandCouplingData c e 1 hc zero_lt_one
  have hq_eq : H.form ⟨0, hH0⟩ = fullForm bandCouplingData c e 1 hc zero_lt_one :=
    fullHamiltonian_form_eq bandCouplingData c e 1 hc zero_lt_one
  rw [← hq_eq]
  exact selfAdjointOperator_form_hasFormCore_of_hasCore H hH0 hcore_H

private lemma hasCompactSupport_of_support_subset_cube' {n_e : ℝ} {φ : Vec3 → ℂ}
    (hsupp : Function.support φ ⊆ closedCenteredCube n_e) :
    HasCompactSupport φ :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedCenteredCube n_e) hsupp

private lemma memLp_of_contDiff_support_subset_cube' {n_e : ℝ} {φ : Vec3 → ℂ}
    (hcd : ContDiff ℝ 1 φ) (hsupp : Function.support φ ⊆ closedCenteredCube n_e) :
    MemLp φ 2 (volume : Measure Vec3) :=
  hcd.continuous.memLp_of_hasCompactSupport (hasCompactSupport_of_support_subset_cube' hsupp)

private lemma lp_coeFn_finsetSum' {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {ι : Type*} (s : Finset ι) (f : ι → Lp E 2 μ) :
    ((∑ i ∈ s, f i : Lp E 2 μ) : α → E) =ᵐ[μ] fun x => ∑ i ∈ s, (f i : α → E) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero E 2 μ] with x hx
    simpa only [Finset.sum_empty, Pi.zero_apply] using hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hih
    rw [hadd, Pi.add_apply, hih, Finset.sum_insert ha]

private lemma aestronglyMeasurable_comp_bandContField {ι Y : Type*} [TopologicalSpace Y]
    (b : HilbertBasis ι ℂ BallFieldSpace) {n'_e : ℝ} (hn' : 0 < n'_e)
    (F : Vec3 × C(closedCenteredCube n'_e, Vec3) → Y) (hF : Continuous F) :
    AEStronglyMeasurable
      (fun p : Vec3 × QSpace ι =>
        F (p.1, (bandContField b n'_e hn' : QSpace ι → C(closedCenteredCube n'_e, Vec3)) p.2))
      ((volume : Measure Vec3).prod (qMeasure ι)) := by
  have hcf : AEStronglyMeasurable
      (bandContField b n'_e hn' : QSpace ι → C(closedCenteredCube n'_e, Vec3)) (qMeasure ι) :=
    Lp.aestronglyMeasurable _
  have hpair : AEStronglyMeasurable
      (fun p : Vec3 × QSpace ι =>
        (p.1, (bandContField b n'_e hn' : QSpace ι → C(closedCenteredCube n'_e, Vec3)) p.2))
      ((volume : Measure Vec3).prod (qMeasure ι)) :=
    measurable_fst.aestronglyMeasurable.prodMk
      (hcf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  exact hF.comp_aestronglyMeasurable hpair

/-- Step 1 of `eq:630P`: lifting a box-model scalar-fiber lower bound with `W_pot(x, a) = t' F (1 - Ξ₀(τ_{-x} a))`
to a full-Fock `bandTensorState` inequality with the physical covariant potential `covPhysPotOp`. -/
private lemma box_fullForm_plus_covPhysPot_bandTensorState
    {n_e ρ n'_e R c t' F E_box : ℝ} (hn : 0 < n_e) (hρ : 0 ≤ ρ) (hn' : 0 < n'_e) (hR : 0 < R)
    (hc : 0 < c) (ht' : 0 ≤ t') (hF : 0 ≤ F) (e : ℝ)
    (hle : n_e + 2 * ρ ≤ n'_e) (hRad : Real.sqrt 3 * (n_e / 2) + ρ ≤ R)
    {Ξ₀ : RealFieldL2 → ℝ} (hΞ_loc : DependsOnBall ρ Ξ₀) (hΞ_cont : Continuous Ξ₀)
    (hΞ_Icc : ∀ A, 0 ≤ Ξ₀ A ∧ Ξ₀ A ≤ 1)
    (hBox : ∀ {ι : Type} (b : HilbertBasis ι ℂ BallFieldSpace)
      (hb : ∀ m : ι, ballFieldConj.IsReal (b m))
      {N' : ℕ} (ψ : Fin N' → (Vec3 → ℂ))
      (hψ_cd : ∀ k : Fin N', ContDiff ℝ 1 (ψ k))
      (hψ_supp : ∀ k : Fin N', Function.support (ψ k) ⊆ closedCenteredCube n_e)
      (Fb : Fin N' → (dGamma bandFreqOp).toPMap.domain),
      E_box * ‖bandScalarTensorState ψ hψ_cd hψ_supp Fb‖ ^ 2 ≤
        ∫ q : QSpace ι,
          ((c / 2) * ∑ μ : Fin 3,
              ∫ x : Vec3, ‖bandScalarKinFiber b hb n_e hn (-e) μ ψ Fb q x‖ ^ 2 ∂volume +
            ∫ x : Vec3,
              (t' * F * (1 - Ξ₀ (cubeTranslateCLM n'_e hn' ρ x
                ((bandContField b n'_e hn' : QSpace ι → C(closedCenteredCube n'_e, Vec3)) q)))) *
                ‖bandScalarFiber b hb ψ Fb q x‖ ^ 2 ∂volume) ∂qMeasure ι +
        (⟪bandScalarTensorState ψ hψ_cd hψ_supp Fb,
          (liftConstOp 3 (dGamma bandFreqOp)).toPMap
            ⟨bandScalarTensorState ψ hψ_cd hψ_supp Fb,
              (bandScalarTensorState_mem_bandBoxDomain ψ hψ_cd hψ_supp Fb).2.1⟩⟫_ℂ).re)
    {N : ℕ} (φ : Fin N → (Vec3 → ℂ))
    (hφ_cd : ∀ k : Fin N, ContDiff ℝ 1 (φ k))
    (hφ_supp : ∀ k : Fin N, Function.support (φ k) ⊆ closedCenteredCube n_e)
    (F_b : Fin N → (dGamma ballTransverseFreqOp).toPMap.domain)
    (G_b : Fin N → (dGamma outerTransverseFreqOp).toPMap.domain) :
    let Ψ := bandTensorState φ hφ_cd hφ_supp F_b G_b
    E_box * ‖Ψ‖ ^ 2 ≤
      (fullForm bandCouplingData c (-e) 1 hc zero_lt_one).eval
        ⟨Ψ, ⟨bandTensorState_mem_fullFormDomain φ hφ_cd hφ_supp F_b G_b,
          (bandTensorState_mem_fullFormDomain φ hφ_cd hφ_supp F_b G_b).2⟩⟩ +
      ∫ x : Vec3, (⟪(Ψ : Vec3 → _) x,
        covPhysPotOp hR ht' hF hΞ_cont hΞ_Icc x ((Ψ : Vec3 → _) x)⟫_ℂ).re ∂volume := by
  intro Ψ
  obtain ⟨ι, b, hb⟩ := exists_ballField_real_hilbertBasis
  have hle_ne : n_e ≤ n'_e := by linarith
  let W : Vec3 → C(closedCenteredCube n'_e, Vec3) → ℝ :=
    fun x a => t' * F * (1 - Ξ₀ (cubeTranslateCLM n'_e hn' ρ x a))
  have hW_meas : AEStronglyMeasurable
      (fun p : Vec3 × QSpace ι =>
        W p.1 ((bandContField b n'_e (lt_of_lt_of_le hn hle_ne) :
          QSpace ι → C(closedCenteredCube n'_e, Vec3)) p.2))
      ((volume : Measure Vec3).prod (qMeasure ι)) :=
    aestronglyMeasurable_comp_bandContField b (lt_of_lt_of_le hn hle_ne)
      (fun p => W p.1 p.2)
      (continuous_const.mul (continuous_const.sub (hΞ_cont.comp (continuous_cubeTranslateCLM_uncurry n'_e hn' ρ))))
  have hW_bdd : ∀ x a, |W x a| ≤ t' * F := fun x a => by
    dsimp only [W]
    have hIcc := hΞ_Icc (cubeTranslateCLM n'_e hn' ρ x a)
    have hnn : 0 ≤ t' * F * (1 - Ξ₀ (cubeTranslateCLM n'_e hn' ρ x a)) :=
      mul_nonneg (mul_nonneg ht' hF) (by linarith [hIcc.2])
    rw [abs_of_nonneg hnn]
    have hle1 : 1 - Ξ₀ (cubeTranslateCLM n'_e hn' ρ x a) ≤ 1 := by linarith [hIcc.1]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hle1 (mul_nonneg ht' hF)
  have h81 := paperI_lemma_8_1_qform_of_box_bound_box_potential b hb hn hle_ne hc zero_lt_one (-e)
    W hW_meas hW_bdd E_box
    (fun {N'} ψ hψ_cd hψ_supp Fb => by simpa only [one_pow, one_mul] using hBox b hb ψ hψ_cd hψ_supp Fb)
    φ hφ_cd hφ_supp F_b G_b
  refine h81.trans_eq ?_
  congr 1
  -- Identify the `x`-integral of the band potential with the `x`-integral of `covPhysPotOp`
  have hΨ_zero_out : ∀ᵐ x : Vec3 ∂volume, x ∉ closedCenteredCube n_e →
      (Ψ : Vec3 → FockSpace (TransversePhotonSpace 3)) x = 0 := by
    have hterm_ae : ∀ k : Fin N, ∀ᵐ x : Vec3 ∂volume,
        (lpSmulVec ((memLp_of_contDiff_support_subset_cube' (hφ_cd k) (hφ_supp k)).toLp (φ k))
          (fockBandSplitEquiv.symm (tmulHilbert (F_b k).1 (G_b k).1)) : Vec3 → _) x =
        φ k x • fockBandSplitEquiv.symm (tmulHilbert (F_b k).1 (G_b k).1) := fun k => by
      filter_upwards [lpSmulVec_coeFn_ae
          ((memLp_of_contDiff_support_subset_cube' (hφ_cd k) (hφ_supp k)).toLp (φ k))
          (fockBandSplitEquiv.symm (tmulHilbert (F_b k).1 (G_b k).1)),
        (memLp_of_contDiff_support_subset_cube' (hφ_cd k) (hφ_supp k)).coeFn_toLp]
        with x h1 h2; rw [h1, h2]
    filter_upwards [lp_coeFn_finsetSum' Finset.univ (fun k : Fin N =>
        lpSmulVec ((memLp_of_contDiff_support_subset_cube' (hφ_cd k) (hφ_supp k)).toLp (φ k))
          (fockBandSplitEquiv.symm (tmulHilbert (F_b k).1 (G_b k).1))),
      ae_all_iff.mpr hterm_ae] with x hsum hterms hxnot
    change (bandTensorState φ hφ_cd hφ_supp F_b G_b : Vec3 → _) x = 0
    dsimp only [bandTensorState]
    rw [hsum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [hterms k]
    have hφ0 : φ k x = 0 := by by_contra hne; exact hxnot (hφ_supp k hne)
    rw [hφ0, zero_smul]
  refine integral_congr_ae ?_
  filter_upwards [bandFockToQSpace_bandTensorState_coeFn_ae b hb φ hφ_cd hφ_supp F_b G_b, hΨ_zero_out]
    with x hx hzero
  by_cases hx_mem : x ∈ closedCenteredCube n_e
  · have hxR : ‖x‖ + ρ ≤ R := by
      have hb := mem_closedBall_of_mem_closedCenteredCube hx_mem
      linarith
    have hbr := integral_physFieldA_eq_integral_bandContField b hb hn' hR hle hx_mem hxR
      (Ξ₀ := fun A => t' * F * (1 - Ξ₀ A))
      (fun A B hAB => by dsimp only; rw [hΞ_loc A B hAB])
      (continuous_const.mul (continuous_const.sub hΞ_cont))
      ((Ψ : Vec3 → _) x)
    rw [covPhysPotOp_re_inner_of_le hR ht' hF hΞ_loc hΞ_cont hΞ_Icc hxR ((Ψ : Vec3 → _) x), hbr]
    refine integral_congr_ae ?_
    filter_upwards [hx] with q hq
    rw [hq]
  · rw [hzero hx_mem, map_zero, inner_zero_right, Complex.zero_re]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hx] with q _
    have hfib0 : bandTensorFiber b hb φ F_b G_b q x = 0 := by
      unfold bandTensorFiber
      refine Finset.sum_eq_zero fun k _ => ?_
      have hφ0 : φ k x = 0 := by by_contra hne; exact hx_mem (hφ_supp k hne)
      rw [hφ0, zero_mul, zero_smul]
    change W x _ * ‖bandTensorFiber b hb φ F_b G_b q x‖ ^ 2 = 0
    rw [hfib0, norm_zero, zero_pow two_ne_zero, mul_zero]

private lemma lpSmulVec_sum_right' {d : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (φ : Lp ℂ 2 (volume : Measure (Vec d))) {ι : Type*} (s : Finset ι) (v : ι → K) :
    lpSmulVec φ (∑ i ∈ s, v i) = ∑ i ∈ s, lpSmulVec φ (v i) := by
  apply Lp.ext
  have ht : ∀ i : ι, (lpSmulVec φ (v i) : Vec d → K) =ᵐ[volume] fun x => (φ : Vec d → ℂ) x • v i :=
    fun i => lpSmulVec_coeFn_ae φ (v i)
  filter_upwards [lpSmulVec_coeFn_ae φ (∑ i ∈ s, v i),
    lp_coeFn_finsetSum' s (fun i => lpSmulVec φ (v i)),
    (ae_ball_iff s.countable_toSet).mpr (fun i _ => ht i)] with x h1 h2 h3
  rw [h1, h2, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i hi => (h3 i hi).symm

/-- Unpacks any element of `tensorCore 3 bandSplitExpCore` as a finite smooth-compact linear
combination of `bandSplitExpCore` generators. -/
private lemma exists_bandSplitExpSum_of_mem_tensorCore
    {Ψ : Lp (FockSpace (TransversePhotonSpace 3)) 2 (volume : Measure Vec3)}
    (hΨ : Ψ ∈ tensorCore 3 bandSplitExpCore) :
    ∃ (N : ℕ) (u : Fin N → (Vec3 → ℂ))
      (hu_cd : ∀ k : Fin N, ContDiff ℝ (⊤ : ℕ∞) (u k))
      (hu_cs : ∀ k : Fin N, HasCompactSupport (u k))
      (f₁ : Fin N → BallTransverse)
      (f₂ : Fin N → outerTransverseFreqOp.toPMap.domain),
      Ψ = ∑ k : Fin N, lpSmulVec
        ((hu_cd k).continuous.memLp_of_hasCompactSupport (p := 2) (μ := (volume : Measure Vec3)) (hu_cs k) |>.toLp (u k))
        (fockBandSplitEquiv.symm (tmulHilbert (expVec (f₁ k)) (expVec (f₂ k).1))) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hΨ
  · rintro _ ⟨⟨φ, u, hu_cd, hu_cs, rfl⟩, ⟨v, hv⟩, rfl⟩
    -- Expand `v ∈ bandSplitExpCore` as a finite sum of generators
    have hv_exp : ∃ (N : ℕ) (c : Fin N → ℂ) (f₁ : Fin N → BallTransverse)
        (f₂ : Fin N → outerTransverseFreqOp.toPMap.domain),
        v = ∑ k : Fin N, c k • fockBandSplitEquiv.symm (tmulHilbert (expVec (f₁ k)) (expVec (f₂ k).1)) := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨f₁, f₂, rfl⟩
        exact ⟨1, fun _ => 1, fun _ => f₁, fun _ => f₂, by simp⟩
      · exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, by simp⟩
      · rintro x y _ _ ⟨N₁, c₁, f₁, g₁, rfl⟩ ⟨N₂, c₂, f₂, g₂, rfl⟩
        refine ⟨N₁ + N₂, Fin.append c₁ c₂, Fin.append f₁ f₂, Fin.append g₁ g₂, ?_⟩
        rw [Fin.sum_univ_add]
        congr 1 <;> refine Finset.sum_congr rfl fun k _ => by simp [Fin.append_left, Fin.append_right]
      · rintro a x _ ⟨N, c, f₁, g₁, rfl⟩
        refine ⟨N, fun k => a * c k, f₁, g₁, ?_⟩
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [smul_smul]
    obtain ⟨N, c, f₁, f₂, hv_eq⟩ := hv_exp
    refine ⟨N, fun k x => c k * u x, fun k => contDiff_const.mul hu_cd,
      fun k => hu_cs.mul_left, f₁, f₂, ?_⟩
    dsimp only
    rw [hv_eq, lpSmulVec_sum_right']
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [lpSmulVec_smul_right, ← lpSmulVec_smul_left]
    congr 1
  · exact ⟨0, Fin.elim0, fun k => k.elim0, fun k => k.elim0, Fin.elim0, Fin.elim0, by simp⟩
  · rintro x y _ _ ⟨N₁, u₁, hcd₁, hcs₁, f₁, g₁, rfl⟩ ⟨N₂, u₂, hcd₂, hcs₂, f₂, g₂, rfl⟩
    refine ⟨N₁ + N₂, Fin.append u₁ u₂,
      fun k => Fin.addCases (motive := fun k => ContDiff ℝ (⊤ : ℕ∞) (Fin.append u₁ u₂ k))
        (fun i => by simpa [Fin.append_left] using hcd₁ i)
        (fun j => by simpa [Fin.append_right] using hcd₂ j) k,
      fun k => Fin.addCases (motive := fun k => HasCompactSupport (Fin.append u₁ u₂ k))
        (fun i => by simpa [Fin.append_left] using hcs₁ i)
        (fun j => by simpa [Fin.append_right] using hcs₂ j) k,
      Fin.append f₁ f₂, Fin.append g₁ g₂, ?_⟩
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Fin.append_left]
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Fin.append_right]
  · rintro a x _ ⟨N, u, hcd, hcs, f₁, g₁, rfl⟩
    refine ⟨N, fun k z => a * u k z, fun k => contDiff_const.mul (hcd k),
      fun k => (hcs k).mul_left, f₁, g₁, ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← lpSmulVec_smul_left]
    congr 1

/-- Helper for `fullSpace_fullForm_plus_covPhysPot_tensorCore`: pointwise formula for
`fullKinMap bandCouplingData (-e) μ Ψ` on a finite band-split smooth-compact sum `Ψ`. -/
private lemma bandSplitExpSum_kin_pt_ae
    {N : ℕ} (u : Fin N → (Vec3 → ℂ))
    (hu_cd : ∀ k : Fin N, ContDiff ℝ (⊤ : ℕ∞) (u k))
    (hu_cs : ∀ k : Fin N, HasCompactSupport (u k))
    (f₁ : Fin N → BallTransverse) (f₂ : Fin N → outerTransverseFreqOp.toPMap.domain)
    (e : ℝ)
    (Ψ : fullFormDomain 3)
    (hΨ_eq : Ψ.1 = ∑ k : Fin N, lpSmulVec
      ((hu_cd k).continuous.memLp_of_hasCompactSupport (p := 2) (μ := (volume : Measure Vec3)) (hu_cs k) |>.toLp (u k))
      (fockBandSplitEquiv.symm (tmulHilbert (expVec (f₁ k)) (expVec (f₂ k).1))))
    (μ : Fin 3) :
    let v : Fin N → FockSpace (TransversePhotonSpace 3) := fun k =>
      fockBandSplitEquiv.symm (tmulHilbert (expVec (f₁ k)) (expVec (f₂ k).1))
    let hv_Hf_form : ∀ k : Fin N, v k ∈ ((Hf 3).form (Hf_bddBelow 3)).domain := fun k =>
      ((Hf 3).form_hasFormCore_domain (Hf_bddBelow 3)).le_domain
        (fockBandSplitEquiv_Hf_mem_and_apply
          ⟨expVec (f₁ k), expVec_mem_dGamma ballTransverseFreqOp ⟨f₁ k, Submodule.mem_top⟩⟩
          ⟨expVec (f₂ k).1, expVec_mem_dGamma outerTransverseFreqOp (f₂ k)⟩).1
    (fullKinMap bandCouplingData (-e) μ Ψ : Vec3 → _) =ᵐ[volume]
      fun x => ∑ k : Fin N, (((-Complex.I) * fderiv ℝ (u k) x (stdBasis μ)) • v k -
        ((-e : ℝ) : ℂ) • (u k x • fieldOp (couplingVec bandCouplingData x μ)
          ⟨v k, Hf_form_domain_le_createDomain_couplingVec bandCouplingData x μ (hv_Hf_form k)⟩)) := by
  intro v hv_Hf_form
  have hu_memLp : ∀ k : Fin N, MemLp (u k) 2 (volume : Measure Vec3) := fun k =>
    (hu_cd k).continuous.memLp_of_hasCompactSupport (p := 2) (μ := (volume : Measure Vec3)) (hu_cs k)
  let uLp : Fin N → Lp ℂ 2 (volume : Measure Vec3) := fun k => (hu_memLp k).toLp (u k)
  have hterm_mem : ∀ k : Fin N, lpSmulVec (uLp k) (v k) ∈ fullFormDomain 3 := fun k =>
    ⟨(Submodule.mem_iInf _).mpr fun ν =>
        (momOpVec_apply_lpSmulVec ((hu_cd k).of_le (by simp)) (hu_cs k) ν (v k)).1,
      (fullFieldMultOp_lpSmulVec bandCouplingData 0 (uLp k) ⟨v k, hv_Hf_form k⟩).1⟩
  have hsum_op : fullKinMap bandCouplingData (-e) μ Ψ =
      ∑ k : Fin N, fullKinMap bandCouplingData (-e) μ ⟨lpSmulVec (uLp k) (v k), hterm_mem k⟩ := by
    have hsub : Ψ = ∑ k : Fin N, ⟨lpSmulVec (uLp k) (v k), hterm_mem k⟩ := by
      apply Subtype.ext; rw [AddSubmonoidClass.coe_finsetSum]; exact hΨ_eq
    rw [hsub, map_sum]
  have hterm_ae : ∀ k : Fin N, ∀ᵐ x : Vec3 ∂volume,
      (fullKinMap bandCouplingData (-e) μ ⟨lpSmulVec (uLp k) (v k), hterm_mem k⟩ : Vec3 → _) x =
      ((-Complex.I) * fderiv ℝ (u k) x (stdBasis μ)) • v k -
        ((-e : ℝ) : ℂ) • (u k x • fieldOp (couplingVec bandCouplingData x μ)
          ⟨v k, Hf_form_domain_le_createDomain_couplingVec bandCouplingData x μ (hv_Hf_form k)⟩) := fun k => by
    have hu1 : ContDiff ℝ 1 (u k) := (hu_cd k).of_le (by simp)
    obtain ⟨hdm, hmom⟩ := momOpVec_apply_lpSmulVec hu1 (hu_cs k) μ (v k)
    obtain ⟨hdf, hfld⟩ := fullFieldMultOp_lpSmulVec bandCouplingData μ (uLp k) ⟨v k, hv_Hf_form k⟩
    have hmom_eq : (momOpTensor 3 μ).toPMap ⟨lpSmulVec (uLp k) (v k), ((Submodule.mem_iInf _).mp (hterm_mem k).1) μ⟩ =
        lpSmulVec _ (v k) := (congrArg (momOpTensor 3 μ).toPMap (Subtype.ext rfl)).trans hmom
    have hfld_eq : fullFieldMultOp bandCouplingData μ ⟨lpSmulVec (uLp k) (v k), (hterm_mem k).2⟩ =
        fullFieldMultOp bandCouplingData μ ⟨lpSmulVec (uLp k) (v k), hdf⟩ :=
      congrArg (fullFieldMultOp bandCouplingData μ) (Subtype.ext rfl)
    rw [fullKinMap_apply, hmom_eq, hfld_eq]
    have hdu_memLp : MemLp (fun x : Vec3 => (-Complex.I) * fderiv ℝ (u k) x (stdBasis μ)) 2 volume :=
      ((hu1.continuous_fderiv (by simp)).clm_apply continuous_const |>.memLp_of_hasCompactSupport
        (((hu_cs k).fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec3 →L[ℝ] ℂ => L (stdBasis μ)) (by simp)) |>.const_mul (-Complex.I))
    filter_upwards [Lp.coeFn_sub (lpSmulVec (hdu_memLp.toLp _) (v k))
        (((-e : ℝ) : ℂ) • fullFieldMultOp bandCouplingData μ ⟨lpSmulVec (uLp k) (v k), hdf⟩),
      Lp.coeFn_smul ((-e : ℝ) : ℂ) (fullFieldMultOp bandCouplingData μ ⟨lpSmulVec (uLp k) (v k), hdf⟩),
      lpSmulVec_coeFn_ae (hdu_memLp.toLp _) (v k),
      hdu_memLp.coeFn_toLp, hfld, (hu_memLp k).coeFn_toLp] with x h1 h2 h3 h4 h5 h6
    simp only [Pi.sub_apply, Pi.smul_apply] at h1 h2
    rw [h1, h2, h3, h4, h5, h6]
  rw [hsum_op]
  filter_upwards [lp_coeFn_finsetSum' Finset.univ (fun k : Fin N =>
      fullKinMap bandCouplingData (-e) μ ⟨lpSmulVec (uLp k) (v k), hterm_mem k⟩),
    ae_all_iff.mpr hterm_ae] with x hsum hterms
  rw [hsum]; exact Finset.sum_congr rfl fun k _ => hterms k

/-- Helper for `fullSpace_fullForm_plus_covPhysPot_tensorCore`: pointwise covariant-kinetic
Leibniz formula for the shifted windowed state `Ψ_y y`. -/
private lemma bandSplitExpSum_window_kin_ae
    {n_e : ℝ} (e : ℝ)
    {N : ℕ} (u : Fin N → (Vec3 → ℂ))
    (hu_cd : ∀ k : Fin N, ContDiff ℝ (⊤ : ℕ∞) (u k))
    (f₁ : Fin N → BallTransverse) (f₂ : Fin N → outerTransverseFreqOp.toPMap.domain)
    (y : Vec3) (μ : Fin 3)
    (hφ_y_cd : ∀ k, ContDiff ℝ 1 (fun x : Vec3 => (imsWindowScaled 3 n_e x : ℂ) * u k (x + y)))
    (hφ_y_supp : ∀ k, Function.support (fun x : Vec3 => (imsWindowScaled 3 n_e x : ℂ) * u k (x + y)) ⊆
      closedCenteredCube n_e) :
    let v : Fin N → FockSpace (TransversePhotonSpace 3) := fun k =>
      fockBandSplitEquiv.symm (tmulHilbert (expVec (f₁ k)) (expVec (f₂ k).1))
    let hv_Hf_form : ∀ k : Fin N, v k ∈ ((Hf 3).form (Hf_bddBelow 3)).domain := fun k =>
      ((Hf 3).form_hasFormCore_domain (Hf_bddBelow 3)).le_domain
        (fockBandSplitEquiv_Hf_mem_and_apply
          ⟨expVec (f₁ k), expVec_mem_dGamma ballTransverseFreqOp ⟨f₁ k, Submodule.mem_top⟩⟩
          ⟨expVec (f₂ k).1, expVec_mem_dGamma outerTransverseFreqOp (f₂ k)⟩).1
    let F_y : Fin N → (dGamma ballTransverseFreqOp).toPMap.domain := fun k =>
      ⟨expVec (ballPhaseShiftUnitary y (f₁ k)),
        expVec_mem_dGamma ballTransverseFreqOp ⟨ballPhaseShiftUnitary y (f₁ k), Submodule.mem_top⟩⟩
    let G_y : Fin N → (dGamma outerTransverseFreqOp).toPMap.domain := fun k =>
      ⟨expVec (outerPhaseShiftUnitary y (f₂ k).1),
        expVec_mem_dGamma outerTransverseFreqOp ⟨outerPhaseShiftUnitary y (f₂ k).1,
          outerPhaseShiftUnitary_mem_domain y (f₂ k)⟩⟩
    let Ψ_y := bandTensorState (fun k x => (imsWindowScaled 3 n_e x : ℂ) * u k (x + y)) hφ_y_cd hφ_y_supp F_y G_y
    let Ψ_pt : Vec3 → FockSpace (TransversePhotonSpace 3) := fun x => ∑ k : Fin N, u k x • v k
    let K_pt : Vec3 → FockSpace (TransversePhotonSpace 3) := fun x =>
      ∑ k : Fin N, (((-Complex.I) * fderiv ℝ (u k) x (stdBasis μ)) • v k -
        ((-e : ℝ) : ℂ) • (u k x • fieldOp (couplingVec bandCouplingData x μ)
          ⟨v k, Hf_form_domain_le_createDomain_couplingVec bandCouplingData x μ (hv_Hf_form k)⟩))
    (fullKinMap bandCouplingData (-e) μ
      ⟨Ψ_y, bandTensorState_mem_fullFormDomain _ hφ_y_cd hφ_y_supp F_y G_y⟩ : Vec3 → _)
    =ᵐ[volume] fun x =>
      secondQuantUnitary (phaseShiftUnitary y)
        ((imsWindowScaled 3 n_e x : ℂ) • K_pt (x + y) +
          ((-Complex.I) * (fderiv ℝ (imsWindowScaled 3 n_e) x (stdBasis μ) : ℂ)) • Ψ_pt (x + y)) := by
  intro v hv_Hf_form F_y G_y Ψ_y Ψ_pt K_pt
  let φ_y (k : Fin N) (x : Vec3) : ℂ := (imsWindowScaled 3 n_e x : ℂ) * u k (x + y)
  have hvy_eq : ∀ k, fockBandSplitEquiv.symm (tmulHilbert (F_y k).1 (G_y k).1) =
      secondQuantUnitary (phaseShiftUnitary y) (v k) := fun k =>
    (secondQuantUnitary_phaseShift_tmul_expVec y (f₁ k) (f₂ k).1).symm
  let φLp (k : Fin N) := (memLp_of_contDiff_support_subset_cube' (hφ_y_cd k) (hφ_y_supp k)).toLp (φ_y k)
  have hvy_form : ∀ k : Fin N, secondQuantUnitary (phaseShiftUnitary y) (v k) ∈ ((Hf 3).form (Hf_bddBelow 3)).domain := fun k => by
    rw [← hvy_eq k]
    exact ((Hf 3).form_hasFormCore_domain (Hf_bddBelow 3)).le_domain
      (fockBandSplitEquiv_Hf_mem_and_apply (F_y k) (G_y k)).1
  have hterm_mem : ∀ k : Fin N, lpSmulVec (φLp k) (secondQuantUnitary (phaseShiftUnitary y) (v k)) ∈ fullFormDomain 3 := fun k =>
    ⟨(Submodule.mem_iInf _).mpr fun ν =>
        (momOpVec_apply_lpSmulVec (hφ_y_cd k) (hasCompactSupport_of_support_subset_cube' (hφ_y_supp k)) ν _).1,
      (fullFieldMultOp_lpSmulVec bandCouplingData 0 (φLp k) ⟨_, hvy_form k⟩).1⟩
  have hsum_op : fullKinMap bandCouplingData (-e) μ
        ⟨Ψ_y, bandTensorState_mem_fullFormDomain _ hφ_y_cd hφ_y_supp F_y G_y⟩ =
      ∑ k : Fin N, fullKinMap bandCouplingData (-e) μ ⟨lpSmulVec (φLp k) (secondQuantUnitary (phaseShiftUnitary y) (v k)), hterm_mem k⟩ := by
    have hsub : (⟨Ψ_y, bandTensorState_mem_fullFormDomain _ hφ_y_cd hφ_y_supp F_y G_y⟩ : fullFormDomain 3) =
        ∑ k : Fin N, ⟨lpSmulVec (φLp k) (secondQuantUnitary (phaseShiftUnitary y) (v k)), hterm_mem k⟩ := by
      apply Subtype.ext; rw [AddSubmonoidClass.coe_finsetSum]
      dsimp only [Ψ_y, bandTensorState]; exact Finset.sum_congr rfl fun k _ => by rw [hvy_eq k]
    rw [hsub, map_sum]
  have hterm_ae : ∀ k : Fin N, ∀ᵐ x : Vec3 ∂volume,
      (fullKinMap bandCouplingData (-e) μ ⟨lpSmulVec (φLp k) (secondQuantUnitary (phaseShiftUnitary y) (v k)), hterm_mem k⟩ : Vec3 → _) x =
      secondQuantUnitary (phaseShiftUnitary y)
        ((imsWindowScaled 3 n_e x : ℂ) • (((-Complex.I) * fderiv ℝ (u k) (x + y) (stdBasis μ)) • v k -
            ((-e : ℝ) : ℂ) • (u k (x + y) • fieldOp (couplingVec bandCouplingData (x + y) μ)
              ⟨v k, Hf_form_domain_le_createDomain_couplingVec bandCouplingData (x + y) μ (hv_Hf_form k)⟩)) +
          ((-Complex.I) * (fderiv ℝ (imsWindowScaled 3 n_e) x (stdBasis μ) : ℂ)) • (u k (x + y) • v k)) := fun k => by
    obtain ⟨hdm, hmom⟩ := momOpVec_apply_lpSmulVec (hφ_y_cd k) (hasCompactSupport_of_support_subset_cube' (hφ_y_supp k)) μ
      (secondQuantUnitary (phaseShiftUnitary y) (v k))
    obtain ⟨hdf, hfld⟩ := fullFieldMultOp_lpSmulVec bandCouplingData μ (φLp k) ⟨_, hvy_form k⟩
    have hmom_eq : (momOpTensor 3 μ).toPMap ⟨lpSmulVec (φLp k) _, ((Submodule.mem_iInf _).mp (hterm_mem k).1) μ⟩ =
        lpSmulVec _ _ := (congrArg (momOpTensor 3 μ).toPMap (Subtype.ext rfl)).trans hmom
    have hfld_eq : fullFieldMultOp bandCouplingData μ ⟨lpSmulVec (φLp k) _, (hterm_mem k).2⟩ =
        fullFieldMultOp bandCouplingData μ ⟨lpSmulVec (φLp k) _, hdf⟩ :=
      congrArg (fullFieldMultOp bandCouplingData μ) (Subtype.ext rfl)
    rw [fullKinMap_apply, hmom_eq, hfld_eq]
    have hdφ_memLp : MemLp (fun x : Vec3 => (-Complex.I) * fderiv ℝ (φ_y k) x (stdBasis μ)) 2 volume :=
      ((((hφ_y_cd k).continuous_fderiv (by simp)).clm_apply continuous_const |>.memLp_of_hasCompactSupport
        (((hasCompactSupport_of_support_subset_cube' (hφ_y_supp k)).fderiv (𝕜 := ℝ)).comp_left
          (g := fun L : Vec3 →L[ℝ] ℂ => L (stdBasis μ)) (by simp)) |>.const_mul (-Complex.I)))
    filter_upwards [Lp.coeFn_sub (lpSmulVec (hdφ_memLp.toLp _) (secondQuantUnitary (phaseShiftUnitary y) (v k)))
        (((-e : ℝ) : ℂ) • fullFieldMultOp bandCouplingData μ ⟨lpSmulVec (φLp k) (secondQuantUnitary (phaseShiftUnitary y) (v k)), hdf⟩),
      Lp.coeFn_smul ((-e : ℝ) : ℂ)
        (fullFieldMultOp bandCouplingData μ ⟨lpSmulVec (φLp k) (secondQuantUnitary (phaseShiftUnitary y) (v k)), hdf⟩),
      lpSmulVec_coeFn_ae (hdφ_memLp.toLp _) (secondQuantUnitary (phaseShiftUnitary y) (v k)),
      hdφ_memLp.coeFn_toLp, hfld,
      (memLp_of_contDiff_support_subset_cube' (hφ_y_cd k) (hφ_y_supp k)).coeFn_toLp] with x h1 h2 h3 h4 h5 h6
    simp only [Pi.sub_apply, Pi.smul_apply] at h1 h2
    rw [h1, h2, h3, h4, h5, h6]
    have hfd : fderiv ℝ (φ_y k) x (stdBasis μ) =
        (fderiv ℝ (imsWindowScaled 3 n_e) x (stdBasis μ) : ℂ) * u k (x + y) +
          (imsWindowScaled 3 n_e x : ℂ) * fderiv ℝ (u k) (x + y) (stdBasis μ) := by
      have hd1 : HasFDerivAt (fun z : Vec3 => (imsWindowScaled 3 n_e z : ℂ))
          (Complex.ofRealCLM.comp (fderiv ℝ (imsWindowScaled 3 n_e) x)) x :=
        Complex.ofRealCLM.hasFDerivAt.comp x
          (((contDiff_imsWindowScaled 3 n_e).differentiable (by simp)) x).hasFDerivAt
      have hd2 : HasFDerivAt (fun z : Vec3 => u k (z + y)) (fderiv ℝ (u k) (x + y)) x := by
        have hadd : HasFDerivAt (fun z : Vec3 => z + y) (ContinuousLinearMap.id ℝ Vec3) x :=
          (hasFDerivAt_id x).add_const y
        have hu1 : ContDiff ℝ 1 (u k) := (hu_cd k).of_le (by simp)
        simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
          ((hu1.differentiable (by simp)) (x + y)).hasFDerivAt.comp x hadd
      have hmul : HasFDerivAt (φ_y k)
          ((imsWindowScaled 3 n_e x : ℂ) • fderiv ℝ (u k) (x + y) +
            u k (x + y) • (Complex.ofRealCLM.comp (fderiv ℝ (imsWindowScaled 3 n_e) x))) x :=
        hd1.mul hd2
      have hval := congrArg (fun L : Vec3 →L[ℝ] ℂ => L (stdBasis μ)) hmul.fderiv
      simpa only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
        Complex.ofRealCLM_apply, mul_comm, add_comm] using hval
    have hfld_cov : fieldOp (couplingVec bandCouplingData x μ)
          ⟨secondQuantUnitary (phaseShiftUnitary y) (v k),
            Hf_form_domain_le_createDomain_couplingVec bandCouplingData x μ (hvy_form k)⟩ =
        secondQuantUnitary (phaseShiftUnitary y) (fieldOp (couplingVec bandCouplingData (x + y) μ)
          ⟨v k, Hf_form_domain_le_createDomain_couplingVec bandCouplingData (x + y) μ (hv_Hf_form k)⟩) := by
      have hsu := secondQuantUnitary_fieldOp (phaseShiftUnitary y) (couplingVec bandCouplingData (x + y) μ)
        ⟨v k, Hf_form_domain_le_createDomain_couplingVec bandCouplingData (x + y) μ (hv_Hf_form k)⟩
      have hcv : phaseShiftUnitary y (couplingVec bandCouplingData (x + y) μ) =
          couplingVec bandCouplingData x μ := by
        rw [phaseShiftUnitary_couplingVec, add_sub_cancel_right]
      have haux : ∀ (f g : TransversePhotonSpace 3) (hfg : f = g) (w : FockSpace (TransversePhotonSpace 3))
          (hf : w ∈ (fieldOp f).domain) (hg : w ∈ (fieldOp g).domain),
          fieldOp f ⟨w, hf⟩ = fieldOp g ⟨w, hg⟩ := by rintro f _ rfl w _ _; rfl
      exact (haux _ _ hcv.symm _ _ _).trans hsu.symm
    rw [hfd, hfld_cov, map_add, map_smul, map_sub, map_smul, map_smul, map_smul, map_smul, map_smul]
    have hc1 : (-Complex.I * ((fderiv ℝ (imsWindowScaled 3 n_e) x (stdBasis μ) : ℂ) * u k (x + y))) =
        ((-Complex.I) * (fderiv ℝ (imsWindowScaled 3 n_e) x (stdBasis μ) : ℂ)) * u k (x + y) := by ring
    have hc2 : (-Complex.I * ((imsWindowScaled 3 n_e x : ℂ) * fderiv ℝ (u k) (x + y) (stdBasis μ))) =
        (imsWindowScaled 3 n_e x : ℂ) * ((-Complex.I) * fderiv ℝ (u k) (x + y) (stdBasis μ)) := by ring
    have hc3 : ((-e : ℝ) : ℂ) * ((imsWindowScaled 3 n_e x : ℂ) * u k (x + y)) =
        (imsWindowScaled 3 n_e x : ℂ) * (((-e : ℝ) : ℂ) * u k (x + y)) := by ring
    simp only [mul_add, add_smul, smul_sub, smul_smul, hc1, hc2, hc3]
    abel
  rw [hsum_op]
  filter_upwards [lp_coeFn_finsetSum' Finset.univ (fun k : Fin N =>
      fullKinMap bandCouplingData (-e) μ ⟨lpSmulVec (φLp k) (secondQuantUnitary (phaseShiftUnitary y) (v k)), hterm_mem k⟩),
    ae_all_iff.mpr hterm_ae] with x hsum hterms
  rw [hsum]
  calc ∑ k : Fin N, _ = ∑ k : Fin N, secondQuantUnitary (phaseShiftUnitary y) _ :=
        Finset.sum_congr rfl fun k _ => hterms k
    _ = secondQuantUnitary (phaseShiftUnitary y) _ := by
        rw [← map_sum]; congr 1
        dsimp only [K_pt, Ψ_pt]
        rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]

/-- Helper for `fullSpace_fullForm_plus_covPhysPot_tensorCore`: field-energy form evaluation
on the shifted windowed state `Ψ_y y` via `Hf_phaseShiftUnitary`. -/
private lemma bandSplitExpSum_window_Hf_eq
    {n_e : ℝ}
    {N : ℕ} (u : Fin N → (Vec3 → ℂ))
    (f₁ : Fin N → BallTransverse) (f₂ : Fin N → outerTransverseFreqOp.toPMap.domain)
    (y : Vec3)
    (hφ_y_cd : ∀ k, ContDiff ℝ 1 (fun x : Vec3 => (imsWindowScaled 3 n_e x : ℂ) * u k (x + y)))
    (hφ_y_supp : ∀ k, Function.support (fun x : Vec3 => (imsWindowScaled 3 n_e x : ℂ) * u k (x + y)) ⊆
      closedCenteredCube n_e) :
    let v : Fin N → FockSpace (TransversePhotonSpace 3) := fun k =>
      fockBandSplitEquiv.symm (tmulHilbert (expVec (f₁ k)) (expVec (f₂ k).1))
    let hv_Hf_dom : ∀ k : Fin N, v k ∈ (Hf 3).toPMap.domain := fun k =>
      (fockBandSplitEquiv_Hf_mem_and_apply
        ⟨expVec (f₁ k), expVec_mem_dGamma ballTransverseFreqOp ⟨f₁ k, Submodule.mem_top⟩⟩
        ⟨expVec (f₂ k).1, expVec_mem_dGamma outerTransverseFreqOp (f₂ k)⟩).1
    let F_y : Fin N → (dGamma ballTransverseFreqOp).toPMap.domain := fun k =>
      ⟨expVec (ballPhaseShiftUnitary y (f₁ k)),
        expVec_mem_dGamma ballTransverseFreqOp ⟨ballPhaseShiftUnitary y (f₁ k), Submodule.mem_top⟩⟩
    let G_y : Fin N → (dGamma outerTransverseFreqOp).toPMap.domain := fun k =>
      ⟨expVec (outerPhaseShiftUnitary y (f₂ k).1),
        expVec_mem_dGamma outerTransverseFreqOp ⟨outerPhaseShiftUnitary y (f₂ k).1,
          outerPhaseShiftUnitary_mem_domain y (f₂ k)⟩⟩
    let Ψ_y := bandTensorState (fun k x => (imsWindowScaled 3 n_e x : ℂ) * u k (x + y)) hφ_y_cd hφ_y_supp F_y G_y
    let Ψ_pt : Vec3 → FockSpace (TransversePhotonSpace 3) := fun x => ∑ k : Fin N, u k x • v k
    let HΨ_pt : Vec3 → FockSpace (TransversePhotonSpace 3) := fun x =>
      ∑ k : Fin N, u k x • (Hf 3).toPMap ⟨v k, hv_Hf_dom k⟩
    (Ψ_y : Vec3 → _) =ᵐ[volume]
      (fun x => (imsWindowScaled 3 n_e x : ℂ) • secondQuantUnitary (phaseShiftUnitary y) (Ψ_pt (x + y))) →
    ((HfTensor 3).form (HfTensor_bddBelow 3)).eval
      ⟨Ψ_y, (bandTensorState_mem_fullFormDomain _ hφ_y_cd hφ_y_supp F_y G_y).2⟩ =
    ∫ x : Vec3, (imsWindowScaled 3 n_e (x - y)) ^ 2 * (⟪Ψ_pt x, HΨ_pt x⟫_ℂ).re ∂volume := by
  intro v hv_Hf_dom F_y G_y Ψ_y Ψ_pt HΨ_pt hΨ_y_pt_ae
  let φ_y (k : Fin N) (x : Vec3) : ℂ := (imsWindowScaled 3 n_e x : ℂ) * u k (x + y)
  have hvy_eq : ∀ k, fockBandSplitEquiv.symm (tmulHilbert (F_y k).1 (G_y k).1) =
      secondQuantUnitary (phaseShiftUnitary y) (v k) := fun k =>
    (secondQuantUnitary_phaseShift_tmul_expVec y (f₁ k) (f₂ k).1).symm
  have hdom_y := bandTensorState_mem_HfTensor_domain _ hφ_y_cd hφ_y_supp F_y G_y
  rw [(HfTensor 3).form_eval_domain (HfTensor_bddBelow 3) ⟨Ψ_y, hdom_y⟩, L2.inner_def]
  change Complex.reCLM (∫ x : Vec3, ⟪(Ψ_y : Vec3 → _) x, ((HfTensor 3).toPMap ⟨Ψ_y, hdom_y⟩ : Vec3 → _) x⟫_ℂ) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) Ψ_y ((HfTensor 3).toPMap ⟨Ψ_y, hdom_y⟩))]
  have hU_Hf : ∀ k : Fin N, ∃ hd : secondQuantUnitary (phaseShiftUnitary y) (v k) ∈ (Hf 3).toPMap.domain,
      (Hf 3).toPMap ⟨secondQuantUnitary (phaseShiftUnitary y) (v k), hd⟩ =
        secondQuantUnitary (phaseShiftUnitary y) ((Hf 3).toPMap ⟨v k, hv_Hf_dom k⟩) := fun k => by
    have hconj := Hf_phaseShiftUnitary y
    have hdom_eq : (SelfAdjointOperator.conjUnitary (secondQuantUnitary (phaseShiftUnitary y)) (Hf 3)).toPMap.domain =
        (Hf 3).toPMap.domain := congrArg (fun S : SelfAdjointOperator _ => S.toPMap.domain) hconj
    have hmem_c : secondQuantUnitary (phaseShiftUnitary y) (v k) ∈
        (SelfAdjointOperator.conjUnitary (secondQuantUnitary (phaseShiftUnitary y)) (Hf 3)).toPMap.domain :=
      conjUnitary_mem (secondQuantUnitary (phaseShiftUnitary y)) (Hf 3).toPMap (hv_Hf_dom k)
    refine ⟨hdom_eq ▸ hmem_c, ?_⟩
    have haux : ∀ (S₁ S₂ : SelfAdjointOperator (FockSpace (TransversePhotonSpace 3))) (hS : S₁ = S₂)
        (w : FockSpace (TransversePhotonSpace 3)) (h1 : w ∈ S₁.toPMap.domain) (h2 : w ∈ S₂.toPMap.domain),
        S₁.toPMap ⟨w, h1⟩ = S₂.toPMap ⟨w, h2⟩ := by rintro S _ rfl w _ _; rfl
    rw [← haux _ _ hconj _ hmem_c (hdom_eq ▸ hmem_c)]
    exact conjUnitary_apply (secondQuantUnitary (phaseShiftUnitary y)) (Hf 3).toPMap ⟨v k, hv_Hf_dom k⟩
  let φLp (k : Fin N) := (memLp_of_contDiff_support_subset_cube' (hφ_y_cd k) (hφ_y_supp k)).toLp (φ_y k)
  have hact_y : (HfTensor 3).toPMap ⟨Ψ_y, hdom_y⟩ =
      ∑ k : Fin N, lpSmulVec (φLp k) (secondQuantUnitary (phaseShiftUnitary y) ((Hf 3).toPMap ⟨v k, hv_Hf_dom k⟩)) := by
    have hsub : (⟨Ψ_y, hdom_y⟩ : (HfTensor 3).toPMap.domain) =
        ∑ k : Fin N, ⟨lpSmulVec (φLp k) (secondQuantUnitary (phaseShiftUnitary y) (v k)),
          (liftConstOp_apply_lpSmulVec (Hf 3) (φLp k) ⟨_, (hU_Hf k).1⟩).1⟩ := by
      apply Subtype.ext; rw [AddSubmonoidClass.coe_finsetSum]
      dsimp only [Ψ_y, bandTensorState]; exact Finset.sum_congr rfl fun k _ => by rw [hvy_eq k]
    rw [hsub]
    change (HfTensor 3).toPMap.toFun _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (liftConstOp 3 (Hf 3)).toPMap ⟨lpSmulVec (φLp k) _, (liftConstOp_apply_lpSmulVec (Hf 3) (φLp k) ⟨_, (hU_Hf k).1⟩).1⟩ = _
    rw [(liftConstOp_apply_lpSmulVec (Hf 3) (φLp k) ⟨_, (hU_Hf k).1⟩).2, (hU_Hf k).2]
  have hHy_ae : ((HfTensor 3).toPMap ⟨Ψ_y, hdom_y⟩ : Vec3 → _) =ᵐ[volume]
      fun x => (imsWindowScaled 3 n_e x : ℂ) • secondQuantUnitary (phaseShiftUnitary y) (HΨ_pt (x + y)) := by
    have ht : ∀ k : Fin N, (lpSmulVec (φLp k) (secondQuantUnitary (phaseShiftUnitary y) ((Hf 3).toPMap ⟨v k, hv_Hf_dom k⟩)) :
        Vec3 → _) =ᵐ[volume] fun x => φ_y k x • secondQuantUnitary (phaseShiftUnitary y) ((Hf 3).toPMap ⟨v k, hv_Hf_dom k⟩) := fun k => by
      filter_upwards [lpSmulVec_coeFn_ae (φLp k) (secondQuantUnitary (phaseShiftUnitary y) ((Hf 3).toPMap ⟨v k, hv_Hf_dom k⟩)),
        (memLp_of_contDiff_support_subset_cube' (hφ_y_cd k) (hφ_y_supp k)).coeFn_toLp] with x h1 h2
      rw [h1, h2]
    rw [hact_y]
    filter_upwards [lp_coeFn_finsetSum' Finset.univ (fun k : Fin N =>
        lpSmulVec (φLp k) (secondQuantUnitary (phaseShiftUnitary y) ((Hf 3).toPMap ⟨v k, hv_Hf_dom k⟩))),
      ae_all_iff.mpr ht] with x hsum hterms
    rw [hsum]
    calc ∑ k : Fin N, _ = ∑ k : Fin N, φ_y k x • secondQuantUnitary (phaseShiftUnitary y) ((Hf 3).toPMap ⟨v k, hv_Hf_dom k⟩) :=
          Finset.sum_congr rfl fun k _ => hterms k
      _ = (imsWindowScaled 3 n_e x : ℂ) • secondQuantUnitary (phaseShiftUnitary y) (HΨ_pt (x + y)) := by
          dsimp only [HΨ_pt]; rw [map_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ => by dsimp only [φ_y]; rw [map_smul, smul_smul]
  have h1 : ∫ x : Vec3, (⟪(Ψ_y : Vec3 → _) x, ((HfTensor 3).toPMap ⟨Ψ_y, hdom_y⟩ : Vec3 → _) x⟫_ℂ).re ∂volume =
      ∫ x : Vec3, (imsWindowScaled 3 n_e x) ^ 2 * (⟪Ψ_pt (x + y), HΨ_pt (x + y)⟫_ℂ).re ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [hΨ_y_pt_ae, hHy_ae] with x h1 h2
    rw [h1, h2, inner_smul_left, inner_smul_right, (secondQuantUnitary (phaseShiftUnitary y)).inner_map_map,
      Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← sq, Complex.re_ofReal_mul]
  change ∫ x : Vec3, (⟪(Ψ_y : Vec3 → _) x, ((HfTensor 3).toPMap ⟨Ψ_y, hdom_y⟩ : Vec3 → _) x⟫_ℂ).re ∂volume = _
  rw [h1]
  have hchg := MeasureTheory.integral_sub_right_eq_self (μ := (volume : Measure Vec3))
    (fun x : Vec3 => (imsWindowScaled 3 n_e x) ^ 2 * (⟪Ψ_pt (x + y), HΨ_pt (x + y)⟫_ℂ).re) y
  rw [← hchg]
  refine integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [sub_add_cancel])

/-- Helper for `fullSpace_fullForm_plus_covPhysPot_tensorCore`: pointwise `HfTensor 3` formula
on a finite band-split smooth-compact sum `Ψ`. -/
private lemma bandSplitExpSum_Hf_pt_ae
    {N : ℕ} (u : Fin N → (Vec3 → ℂ))
    (hu_cd : ∀ k : Fin N, ContDiff ℝ (⊤ : ℕ∞) (u k))
    (hu_cs : ∀ k : Fin N, HasCompactSupport (u k))
    (f₁ : Fin N → BallTransverse) (f₂ : Fin N → outerTransverseFreqOp.toPMap.domain)
    (Ψ : Lp (FockSpace (TransversePhotonSpace 3)) 2 (volume : Measure Vec3))
    (hΨ_eq : Ψ = ∑ k : Fin N, lpSmulVec
      ((hu_cd k).continuous.memLp_of_hasCompactSupport (p := 2) (μ := (volume : Measure Vec3)) (hu_cs k) |>.toLp (u k))
      (fockBandSplitEquiv.symm (tmulHilbert (expVec (f₁ k)) (expVec (f₂ k).1)))) :
    let v : Fin N → FockSpace (TransversePhotonSpace 3) := fun k =>
      fockBandSplitEquiv.symm (tmulHilbert (expVec (f₁ k)) (expVec (f₂ k).1))
    let hv_Hf_dom : ∀ k : Fin N, v k ∈ (Hf 3).toPMap.domain := fun k =>
      (fockBandSplitEquiv_Hf_mem_and_apply
        ⟨expVec (f₁ k), expVec_mem_dGamma ballTransverseFreqOp ⟨f₁ k, Submodule.mem_top⟩⟩
        ⟨expVec (f₂ k).1, expVec_mem_dGamma outerTransverseFreqOp (f₂ k)⟩).1
    ∃ hΨ_Hf_dom : Ψ ∈ (HfTensor 3).toPMap.domain,
      ((HfTensor 3).toPMap ⟨Ψ, hΨ_Hf_dom⟩ : Vec3 → _) =ᵐ[volume]
        fun x => ∑ k : Fin N, u k x • (Hf 3).toPMap ⟨v k, hv_Hf_dom k⟩ := by
  intro v hv_Hf_dom
  have hu_memLp : ∀ k : Fin N, MemLp (u k) 2 (volume : Measure Vec3) := fun k =>
    (hu_cd k).continuous.memLp_of_hasCompactSupport (p := 2) (μ := (volume : Measure Vec3)) (hu_cs k)
  let uLp : Fin N → Lp ℂ 2 (volume : Measure Vec3) := fun k => (hu_memLp k).toLp (u k)
  have hΨ_Hf_dom : Ψ ∈ (HfTensor 3).toPMap.domain := by
    rw [hΨ_eq]
    exact (HfTensor 3).toPMap.domain.sum_mem fun k _ =>
      (liftConstOp_apply_lpSmulVec (Hf 3) (uLp k) ⟨v k, hv_Hf_dom k⟩).1
  refine ⟨hΨ_Hf_dom, ?_⟩
  have hact : (HfTensor 3).toPMap ⟨Ψ, hΨ_Hf_dom⟩ =
      ∑ k : Fin N, lpSmulVec (uLp k) ((Hf 3).toPMap ⟨v k, hv_Hf_dom k⟩) := by
    have hsub : (⟨Ψ, hΨ_Hf_dom⟩ : (HfTensor 3).toPMap.domain) =
        ∑ k : Fin N, ⟨lpSmulVec (uLp k) (v k),
          (liftConstOp_apply_lpSmulVec (Hf 3) (uLp k) ⟨v k, hv_Hf_dom k⟩).1⟩ := by
      apply Subtype.ext; rw [AddSubmonoidClass.coe_finsetSum]; exact hΨ_eq
    rw [hsub]
    change (HfTensor 3).toPMap.toFun _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (liftConstOp 3 (Hf 3)).toPMap ⟨lpSmulVec (uLp k) _, (liftConstOp_apply_lpSmulVec (Hf 3) (uLp k) ⟨v k, hv_Hf_dom k⟩).1⟩ = _
    exact (liftConstOp_apply_lpSmulVec (Hf 3) (uLp k) ⟨v k, hv_Hf_dom k⟩).2
  have ht : ∀ k : Fin N, (lpSmulVec (uLp k) ((Hf 3).toPMap ⟨v k, hv_Hf_dom k⟩) : Vec3 → _) =ᵐ[volume]
      fun x => u k x • (Hf 3).toPMap ⟨v k, hv_Hf_dom k⟩ := fun k => by
    filter_upwards [lpSmulVec_coeFn_ae (uLp k) ((Hf 3).toPMap ⟨v k, hv_Hf_dom k⟩),
      (hu_memLp k).coeFn_toLp] with x h1 h2; rw [h1, h2]
  rw [hact]
  filter_upwards [lp_coeFn_finsetSum' Finset.univ (fun k : Fin N =>
      lpSmulVec (uLp k) ((Hf 3).toPMap ⟨v k, hv_Hf_dom k⟩)),
    ae_all_iff.mpr ht] with x hsum hterms
  rw [hsum]; exact Finset.sum_congr rfl fun k _ => hterms k

/-- Helper for `fullSpace_fullForm_plus_covPhysPot_tensorCore`: change-of-variables rewrite
for the kinetic norm sum of `Ψ_y`. -/
private lemma window_kin_sum_eq_integral
    {n_e c : ℝ} (y : Vec3)
    {Ψ_pt : Vec3 → FockSpace (TransversePhotonSpace 3)}
    {K_pt : Vec3 → Fin 3 → FockSpace (TransversePhotonSpace 3)}
    (kin_y : Fin 3 → Lp (FockSpace (TransversePhotonSpace 3)) 2 (volume : Measure Vec3))
    (hKy : ∀ μ : Fin 3, (kin_y μ : Vec3 → _) =ᵐ[volume] fun x =>
      secondQuantUnitary (phaseShiftUnitary y)
        ((imsWindowScaled 3 n_e x : ℂ) • K_pt (x + y) μ +
          ((-Complex.I) * (fderiv ℝ (imsWindowScaled 3 n_e) x (stdBasis μ) : ℂ)) • Ψ_pt (x + y))) :
    (c / 2) * ∑ μ : Fin 3, ‖kin_y μ‖ ^ 2 =
      (c / 2) * ∫ x : Vec3, ∑ μ : Fin 3,
        ‖(imsWindowScaled 3 n_e (x - y) : ℂ) • K_pt x μ +
          ((-Complex.I) * (fderiv ℝ (imsWindowScaled 3 n_e) (x - y) (stdBasis μ) : ℂ)) • Ψ_pt x‖ ^ 2 ∂volume := by
  congr 1
  have hμ : ∀ μ : Fin 3, ‖kin_y μ‖ ^ 2 =
      ∫ x : Vec3, ‖(imsWindowScaled 3 n_e (x - y) : ℂ) • K_pt x μ +
        ((-Complex.I) * (fderiv ℝ (imsWindowScaled 3 n_e) (x - y) (stdBasis μ) : ℂ)) • Ψ_pt x‖ ^ 2 ∂volume := fun μ => by
    rw [DirectIntegral.norm_sq_eq_integral]
    have h1 : ∫ x : Vec3, ‖(kin_y μ : Vec3 → _) x‖ ^ 2 ∂volume =
        ∫ x : Vec3, ‖(imsWindowScaled 3 n_e x : ℂ) • K_pt (x + y) μ +
          ((-Complex.I) * (fderiv ℝ (imsWindowScaled 3 n_e) x (stdBasis μ) : ℂ)) • Ψ_pt (x + y)‖ ^ 2 ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [hKy μ] with x hx
      rw [hx, (secondQuantUnitary (phaseShiftUnitary y)).norm_map]
    rw [h1, ← MeasureTheory.integral_sub_right_eq_self (μ := (volume : Measure Vec3))
      (fun x : Vec3 => ‖(imsWindowScaled 3 n_e x : ℂ) • K_pt (x + y) μ +
        ((-Complex.I) * (fderiv ℝ (imsWindowScaled 3 n_e) x (stdBasis μ) : ℂ)) • Ψ_pt (x + y)‖ ^ 2) y]
    refine integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [sub_add_cancel])
  simp_rw [hμ]
  have hint_μ : ∀ μ : Fin 3, Integrable (fun x : Vec3 =>
      ‖(imsWindowScaled 3 n_e (x - y) : ℂ) • K_pt x μ +
        ((-Complex.I) * (fderiv ℝ (imsWindowScaled 3 n_e) (x - y) (stdBasis μ) : ℂ)) • Ψ_pt x‖ ^ 2) volume := fun μ => by
    have hsub := ((MeasureTheory.measurePreserving_sub_right (volume : Measure Vec3) y).integrable_comp_emb
      (MeasurableEquiv.subRight y).measurableEmbedding).2
      ((DirectIntegral.integrable_norm_sq (kin_y μ)).congr (by
        filter_upwards [hKy μ] with x hx
        rw [hx, (secondQuantUnitary (phaseShiftUnitary y)).norm_map]))
    exact hsub.congr (Eventually.of_forall fun x => by dsimp only [Function.comp_apply]; rw [sub_add_cancel])
  rw [integral_finsetSum Finset.univ fun μ _ => hint_μ μ]

/-- Polymorphic continuous IMS integration over `y : Vec3` with exact constant `3 π² c / n_e²`. -/
private lemma ims_integrate_box_bound {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {n_e c E_box : ℝ} (hn : 0 < n_e) (hc : 0 < c)
    (Ψ_pt : Vec3 → K) (K_pt : Vec3 → Fin 3 → K) (f_Hf f_pot : Vec3 → ℝ)
    (hΨ_memLp : MemLp Ψ_pt 2 volume) (hK_memLp : ∀ μ : Fin 3, MemLp (fun x => K_pt x μ) 2 volume)
    (hHf_int_x : Integrable f_Hf volume) (hpot_int_x : Integrable f_pot volume)
    (hstep1_y : ∀ y : Vec3,
      E_box * (∫ x : Vec3, (imsWindowScaled 3 n_e (x - y)) ^ 2 * ‖Ψ_pt x‖ ^ 2 ∂volume) ≤
      (c / 2) * (∫ x : Vec3, ∑ μ : Fin 3,
        ‖(imsWindowScaled 3 n_e (x - y) : ℂ) • K_pt x μ +
          ((-Complex.I) * (fderiv ℝ (imsWindowScaled 3 n_e) (x - y) (stdBasis μ) : ℂ)) • Ψ_pt x‖ ^ 2 ∂volume) +
      (∫ x : Vec3, (imsWindowScaled 3 n_e (x - y)) ^ 2 * f_Hf x ∂volume) +
      (∫ x : Vec3, (imsWindowScaled 3 n_e (x - y)) ^ 2 * f_pot x ∂volume)) :
    (E_box - 3 * Real.pi ^ 2 * c / n_e ^ 2) * (∫ x : Vec3, ‖Ψ_pt x‖ ^ 2 ∂volume) ≤
      (c / 2) * (∫ x : Vec3, ∑ μ : Fin 3, ‖K_pt x μ‖ ^ 2 ∂volume) +
        (∫ x : Vec3, f_Hf x ∂volume) + (∫ x : Vec3, f_pot x ∂volume) := by
  have hnorm_int := ims_continuous_commuting (contDiff_imsWindowScaled 3 n_e)
    (hasCompactSupport_imsWindowScaled 3 hn) (integral_imsWindowScaled_sq 3 hn) hΨ_memLp.norm.integrable_sq
  have hHf_int := ims_continuous_commuting (contDiff_imsWindowScaled 3 n_e)
    (hasCompactSupport_imsWindowScaled 3 hn) (integral_imsWindowScaled_sq 3 hn) hHf_int_x
  have hpot_int := ims_continuous_commuting (contDiff_imsWindowScaled 3 n_e)
    (hasCompactSupport_imsWindowScaled 3 hn) (integral_imsWindowScaled_sq 3 hn) hpot_int_x
  have hims := paperI_lemma_8_2_ims_hilbert_eq (d := 3)
    (contDiff_imsWindowScaled 3 n_e) (hasCompactSupport_imsWindowScaled 3 hn)
    (integral_imsWindowScaled_sq 3 hn) (phase := -Complex.I) (by simp) hΨ_memLp hK_memLp
  have hint_y_L : Integrable (fun y : Vec3 =>
      E_box * ∫ x : Vec3, (imsWindowScaled 3 n_e (x - y)) ^ 2 * ‖Ψ_pt x‖ ^ 2 ∂volume) volume :=
    (hnorm_int.1.integral_prod_left).const_mul E_box
  have hint_y_K : Integrable (fun y : Vec3 =>
      (c / 2) * ∫ x : Vec3, ∑ μ : Fin 3,
        ‖(imsWindowScaled 3 n_e (x - y) : ℂ) • K_pt x μ +
          ((-Complex.I) * (fderiv ℝ (imsWindowScaled 3 n_e) (x - y) (stdBasis μ) : ℂ)) • Ψ_pt x‖ ^ 2 ∂volume) volume :=
    (hims.1.integral_prod_left).const_mul (c / 2)
  have hint_y_H : Integrable (fun y : Vec3 =>
      ∫ x : Vec3, (imsWindowScaled 3 n_e (x - y)) ^ 2 * f_Hf x ∂volume) volume :=
    hHf_int.1.integral_prod_left
  have hint_y_P : Integrable (fun y : Vec3 =>
      ∫ x : Vec3, (imsWindowScaled 3 n_e (x - y)) ^ 2 * f_pot x ∂volume) volume :=
    hpot_int.1.integral_prod_left
  have hint_KH : Integrable (fun y : Vec3 =>
      (c / 2) * (∫ x : Vec3, ∑ μ : Fin 3,
        ‖(imsWindowScaled 3 n_e (x - y) : ℂ) • K_pt x μ +
          ((-Complex.I) * (fderiv ℝ (imsWindowScaled 3 n_e) (x - y) (stdBasis μ) : ℂ)) • Ψ_pt x‖ ^ 2 ∂volume) +
      (∫ x : Vec3, (imsWindowScaled 3 n_e (x - y)) ^ 2 * f_Hf x ∂volume)) volume :=
    hint_y_K.add hint_y_H
  have hint_KHP : Integrable (fun y : Vec3 =>
      ((c / 2) * (∫ x : Vec3, ∑ μ : Fin 3,
        ‖(imsWindowScaled 3 n_e (x - y) : ℂ) • K_pt x μ +
          ((-Complex.I) * (fderiv ℝ (imsWindowScaled 3 n_e) (x - y) (stdBasis μ) : ℂ)) • Ψ_pt x‖ ^ 2 ∂volume) +
      (∫ x : Vec3, (imsWindowScaled 3 n_e (x - y)) ^ 2 * f_Hf x ∂volume)) +
      (∫ x : Vec3, (imsWindowScaled 3 n_e (x - y)) ^ 2 * f_pot x ∂volume)) volume :=
    hint_KH.add hint_y_P
  have htot_y := integral_mono hint_y_L hint_KHP hstep1_y
  rw [integral_const_mul, integral_add hint_KH hint_y_P,
    integral_add hint_y_K hint_y_H, integral_const_mul,
    hnorm_int.2, hims.2, hHf_int.2, hpot_int.2] at htot_y
  have hgrad_bd := integral_grad_imsWindowScaled3_sq_le hn
  have hN_nn : 0 ≤ ∫ x : Vec3, ‖Ψ_pt x‖ ^ 2 ∂volume := integral_nonneg fun _ => sq_nonneg _
  have hims_err : (c / 2) * ((∫ z : Vec3, ∑ k : Fin 3, (fderiv ℝ (imsWindowScaled 3 n_e) z (stdBasis k)) ^ 2) *
      (∫ x : Vec3, ‖Ψ_pt x‖ ^ 2 ∂volume)) ≤
      (3 * Real.pi ^ 2 * c / n_e ^ 2) * (∫ x : Vec3, ‖Ψ_pt x‖ ^ 2 ∂volume) := by
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgrad_bd hN_nn) (by positivity : 0 ≤ c / 2)
    have hrw : (c / 2) * ((6 * Real.pi ^ 2 / n_e ^ 2) * (∫ x : Vec3, ‖Ψ_pt x‖ ^ 2 ∂volume)) =
        (3 * Real.pi ^ 2 * c / n_e ^ 2) * (∫ x : Vec3, ‖Ψ_pt x‖ ^ 2 ∂volume) := by ring
    linarith
  linarith

/-- Helper: pointwise formula for the shifted windowed `bandTensorState`. -/
private lemma bandSplitExpSum_window_pt_ae
    {n_e : ℝ} {N : ℕ} (u : Fin N → (Vec3 → ℂ))
    (f₁ : Fin N → BallTransverse) (f₂ : Fin N → outerTransverseFreqOp.toPMap.domain)
    (y : Vec3)
    (hφ_y_cd : ∀ k, ContDiff ℝ 1 (fun x : Vec3 => (imsWindowScaled 3 n_e x : ℂ) * u k (x + y)))
    (hφ_y_supp : ∀ k, Function.support (fun x : Vec3 => (imsWindowScaled 3 n_e x : ℂ) * u k (x + y)) ⊆
      closedCenteredCube n_e) :
    let v : Fin N → FockSpace (TransversePhotonSpace 3) := fun k =>
      fockBandSplitEquiv.symm (tmulHilbert (expVec (f₁ k)) (expVec (f₂ k).1))
    let F_y : Fin N → (dGamma ballTransverseFreqOp).toPMap.domain := fun k =>
      ⟨expVec (ballPhaseShiftUnitary y (f₁ k)),
        expVec_mem_dGamma ballTransverseFreqOp ⟨ballPhaseShiftUnitary y (f₁ k), Submodule.mem_top⟩⟩
    let G_y : Fin N → (dGamma outerTransverseFreqOp).toPMap.domain := fun k =>
      ⟨expVec (outerPhaseShiftUnitary y (f₂ k).1),
        expVec_mem_dGamma outerTransverseFreqOp ⟨outerPhaseShiftUnitary y (f₂ k).1,
          outerPhaseShiftUnitary_mem_domain y (f₂ k)⟩⟩
    let Ψ_y := bandTensorState (fun k x => (imsWindowScaled 3 n_e x : ℂ) * u k (x + y)) hφ_y_cd hφ_y_supp F_y G_y
    let Ψ_pt : Vec3 → FockSpace (TransversePhotonSpace 3) := fun x => ∑ k : Fin N, u k x • v k
    (Ψ_y : Vec3 → FockSpace (TransversePhotonSpace 3)) =ᵐ[volume]
      fun x => (imsWindowScaled 3 n_e x : ℂ) • secondQuantUnitary (phaseShiftUnitary y) (Ψ_pt (x + y)) := by
  intro v F_y G_y Ψ_y Ψ_pt
  let φ_y (k : Fin N) (x : Vec3) : ℂ := (imsWindowScaled 3 n_e x : ℂ) * u k (x + y)
  have hvy_eq : ∀ k, fockBandSplitEquiv.symm (tmulHilbert (F_y k).1 (G_y k).1) =
      secondQuantUnitary (phaseShiftUnitary y) (v k) := fun k =>
    (secondQuantUnitary_phaseShift_tmul_expVec y (f₁ k) (f₂ k).1).symm
  have ht : ∀ k : Fin N, (lpSmulVec ((memLp_of_contDiff_support_subset_cube' (hφ_y_cd k) (hφ_y_supp k)).toLp (φ_y k))
      (fockBandSplitEquiv.symm (tmulHilbert (F_y k).1 (G_y k).1)) : Vec3 → _) =ᵐ[volume]
      fun x => φ_y k x • secondQuantUnitary (phaseShiftUnitary y) (v k) := fun k => by
    filter_upwards [lpSmulVec_coeFn_ae
        ((memLp_of_contDiff_support_subset_cube' (hφ_y_cd k) (hφ_y_supp k)).toLp (φ_y k))
        (fockBandSplitEquiv.symm (tmulHilbert (F_y k).1 (G_y k).1)),
      (memLp_of_contDiff_support_subset_cube' (hφ_y_cd k) (hφ_y_supp k)).coeFn_toLp] with x h1 h2
    rw [h1, h2, hvy_eq k]
  filter_upwards [lp_coeFn_finsetSum' Finset.univ (fun k : Fin N =>
      lpSmulVec ((memLp_of_contDiff_support_subset_cube' (hφ_y_cd k) (hφ_y_supp k)).toLp (φ_y k))
        (fockBandSplitEquiv.symm (tmulHilbert (F_y k).1 (G_y k).1))),
    ae_all_iff.mpr ht] with x hsum hterms
  change (bandTensorState φ_y hφ_y_cd hφ_y_supp F_y G_y : Vec3 → _) x = _
  dsimp only [bandTensorState]
  rw [hsum]
  calc ∑ k : Fin N, _ = ∑ k : Fin N, φ_y k x • secondQuantUnitary (phaseShiftUnitary y) (v k) :=
        Finset.sum_congr rfl fun k _ => hterms k
    _ = (imsWindowScaled 3 n_e x : ℂ) • secondQuantUnitary (phaseShiftUnitary y) (∑ k : Fin N, u k (x + y) • v k) := by
        rw [map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => by dsimp only [φ_y]; rw [map_smul, smul_smul]

/-- Helper: norm-square and covariant-potential change-of-variables identities for any shifted
windowed `L²` Fock-valued function. -/
private lemma window_norm_and_pot_eq
    {n_e R t' F : ℝ} (hR : 0 < R) (ht' : 0 ≤ t') (hF : 0 ≤ F)
    {Ξ₀ : RealFieldL2 → ℝ} (hΞ_cont : Continuous Ξ₀) (hΞ_Icc : ∀ A, 0 ≤ Ξ₀ A ∧ Ξ₀ A ≤ 1)
    (y : Vec3)
    (Ψ_y : Lp (FockSpace (TransversePhotonSpace 3)) 2 (volume : Measure Vec3))
    (Ψ_pt : Vec3 → FockSpace (TransversePhotonSpace 3))
    (hΨ_y_pt_ae : (Ψ_y : Vec3 → FockSpace (TransversePhotonSpace 3)) =ᵐ[volume]
      fun x => (imsWindowScaled 3 n_e x : ℂ) • secondQuantUnitary (phaseShiftUnitary y) (Ψ_pt (x + y))) :
    ‖Ψ_y‖ ^ 2 = ∫ x : Vec3, (imsWindowScaled 3 n_e (x - y)) ^ 2 * ‖Ψ_pt x‖ ^ 2 ∂volume ∧
    ∫ x : Vec3, (⟪(Ψ_y : Vec3 → _) x,
        covPhysPotOp hR ht' hF hΞ_cont hΞ_Icc x ((Ψ_y : Vec3 → _) x)⟫_ℂ).re ∂volume =
      ∫ x : Vec3, (imsWindowScaled 3 n_e (x - y)) ^ 2 *
        (⟪Ψ_pt x, covPhysPotOp hR ht' hF hΞ_cont hΞ_Icc x (Ψ_pt x)⟫_ℂ).re ∂volume := by
  constructor
  · rw [DirectIntegral.norm_sq_eq_integral]
    have h1 : ∫ x : Vec3, ‖(Ψ_y : Vec3 → _) x‖ ^ 2 ∂volume =
        ∫ x : Vec3, (imsWindowScaled 3 n_e x) ^ 2 * ‖Ψ_pt (x + y)‖ ^ 2 ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [hΨ_y_pt_ae] with x hx
      rw [hx, norm_smul, (secondQuantUnitary (phaseShiftUnitary y)).norm_map,
        Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [h1, ← MeasureTheory.integral_sub_right_eq_self (μ := (volume : Measure Vec3))
      (fun x : Vec3 => (imsWindowScaled 3 n_e x) ^ 2 * ‖Ψ_pt (x + y)‖ ^ 2) y]
    refine integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [sub_add_cancel])
  · have h1 : ∫ x : Vec3, (⟪(Ψ_y : Vec3 → _) x,
          covPhysPotOp hR ht' hF hΞ_cont hΞ_Icc x ((Ψ_y : Vec3 → _) x)⟫_ℂ).re ∂volume =
        ∫ x : Vec3, (imsWindowScaled 3 n_e x) ^ 2 *
          (⟪Ψ_pt (x + y), covPhysPotOp hR ht' hF hΞ_cont hΞ_Icc (x + y) (Ψ_pt (x + y))⟫_ℂ).re ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [hΨ_y_pt_ae] with x hx
      rw [hx, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
        ← Complex.ofReal_mul, ← sq, Complex.re_ofReal_mul, covPhysPotOp_re_inner_shift]
    rw [h1, ← MeasureTheory.integral_sub_right_eq_self (μ := (volume : Measure Vec3))
      (fun x : Vec3 => (imsWindowScaled 3 n_e x) ^ 2 *
        (⟪Ψ_pt (x + y), covPhysPotOp hR ht' hF hΞ_cont hΞ_Icc (x + y) (Ψ_pt (x + y))⟫_ℂ).re) y]
    refine integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [sub_add_cancel])

/-- Helper for `fullSpace_fullForm_plus_covPhysPot_tensorCore`: pointwise-in-`y` localized
box inequality for a fixed shift `y : Vec3`. -/
private lemma bandSplitExpSum_window_step1_y
    {n_e ρ n'_e R c t' F E_box : ℝ} (hn : 0 < n_e) (hρ : 0 ≤ ρ) (hn' : 0 < n'_e) (hR : 0 < R)
    (hc : 0 < c) (ht' : 0 ≤ t') (hF : 0 ≤ F) (e : ℝ)
    (hle : n_e + 2 * ρ ≤ n'_e) (hRad : Real.sqrt 3 * (n_e / 2) + ρ ≤ R)
    {Ξ₀ : RealFieldL2 → ℝ} (hΞ_loc : DependsOnBall ρ Ξ₀) (hΞ_cont : Continuous Ξ₀)
    (hΞ_Icc : ∀ A, 0 ≤ Ξ₀ A ∧ Ξ₀ A ≤ 1)
    (hBox : ∀ {ι : Type} (b : HilbertBasis ι ℂ BallFieldSpace)
      (hb : ∀ m : ι, ballFieldConj.IsReal (b m))
      {N' : ℕ} (ψ : Fin N' → (Vec3 → ℂ))
      (hψ_cd : ∀ k : Fin N', ContDiff ℝ 1 (ψ k))
      (hψ_supp : ∀ k : Fin N', Function.support (ψ k) ⊆ closedCenteredCube n_e)
      (Fb : Fin N' → (dGamma bandFreqOp).toPMap.domain),
      E_box * ‖bandScalarTensorState ψ hψ_cd hψ_supp Fb‖ ^ 2 ≤
        ∫ q : QSpace ι,
          ((c / 2) * ∑ μ : Fin 3,
              ∫ x : Vec3, ‖bandScalarKinFiber b hb n_e hn (-e) μ ψ Fb q x‖ ^ 2 ∂volume +
            ∫ x : Vec3,
              (t' * F * (1 - Ξ₀ (cubeTranslateCLM n'_e hn' ρ x
                ((bandContField b n'_e hn' : QSpace ι → C(closedCenteredCube n'_e, Vec3)) q)))) *
                ‖bandScalarFiber b hb ψ Fb q x‖ ^ 2 ∂volume) ∂qMeasure ι +
        (⟪bandScalarTensorState ψ hψ_cd hψ_supp Fb,
          (liftConstOp 3 (dGamma bandFreqOp)).toPMap
            ⟨bandScalarTensorState ψ hψ_cd hψ_supp Fb,
              (bandScalarTensorState_mem_bandBoxDomain ψ hψ_cd hψ_supp Fb).2.1⟩⟫_ℂ).re)
    {N : ℕ} (u : Fin N → (Vec3 → ℂ))
    (hu_cd : ∀ k : Fin N, ContDiff ℝ (⊤ : ℕ∞) (u k))
    (f₁ : Fin N → BallTransverse) (f₂ : Fin N → outerTransverseFreqOp.toPMap.domain)
    (y : Vec3) :
    let v : Fin N → FockSpace (TransversePhotonSpace 3) := fun k =>
      fockBandSplitEquiv.symm (tmulHilbert (expVec (f₁ k)) (expVec (f₂ k).1))
    let hv_Hf_dom : ∀ k : Fin N, v k ∈ (Hf 3).toPMap.domain := fun k =>
      (fockBandSplitEquiv_Hf_mem_and_apply
        ⟨expVec (f₁ k), expVec_mem_dGamma ballTransverseFreqOp ⟨f₁ k, Submodule.mem_top⟩⟩
        ⟨expVec (f₂ k).1, expVec_mem_dGamma outerTransverseFreqOp (f₂ k)⟩).1
    let hv_Hf_form : ∀ k : Fin N, v k ∈ ((Hf 3).form (Hf_bddBelow 3)).domain := fun k =>
      ((Hf 3).form_hasFormCore_domain (Hf_bddBelow 3)).le_domain (hv_Hf_dom k)
    let Ψ_pt : Vec3 → FockSpace (TransversePhotonSpace 3) := fun x => ∑ k : Fin N, u k x • v k
    let K_pt : Vec3 → Fin 3 → FockSpace (TransversePhotonSpace 3) := fun x μ =>
      ∑ k : Fin N, (((-Complex.I) * fderiv ℝ (u k) x (stdBasis μ)) • v k -
        ((-e : ℝ) : ℂ) • (u k x • fieldOp (couplingVec bandCouplingData x μ)
          ⟨v k, Hf_form_domain_le_createDomain_couplingVec bandCouplingData x μ (hv_Hf_form k)⟩))
    let HΨ_pt : Vec3 → FockSpace (TransversePhotonSpace 3) := fun x =>
      ∑ k : Fin N, u k x • (Hf 3).toPMap ⟨v k, hv_Hf_dom k⟩
    E_box * (∫ x : Vec3, (imsWindowScaled 3 n_e (x - y)) ^ 2 * ‖Ψ_pt x‖ ^ 2 ∂volume) ≤
      (c / 2) * (∫ x : Vec3, ∑ μ : Fin 3,
        ‖(imsWindowScaled 3 n_e (x - y) : ℂ) • K_pt x μ +
          ((-Complex.I) * (fderiv ℝ (imsWindowScaled 3 n_e) (x - y) (stdBasis μ) : ℂ)) • Ψ_pt x‖ ^ 2 ∂volume) +
      (∫ x : Vec3, (imsWindowScaled 3 n_e (x - y)) ^ 2 * (⟪Ψ_pt x, HΨ_pt x⟫_ℂ).re ∂volume) +
      (∫ x : Vec3, (imsWindowScaled 3 n_e (x - y)) ^ 2 *
        (⟪Ψ_pt x, covPhysPotOp hR ht' hF hΞ_cont hΞ_Icc x (Ψ_pt x)⟫_ℂ).re ∂volume) := by
  intro v hv_Hf_dom hv_Hf_form Ψ_pt K_pt HΨ_pt
  have hφ_y_cd : ∀ k, ContDiff ℝ 1 (fun x : Vec3 => (imsWindowScaled 3 n_e x : ℂ) * u k (x + y)) := fun k =>
    (Complex.ofRealCLM.contDiff.comp ((contDiff_imsWindowScaled 3 n_e).of_le (by simp))).mul
      (((hu_cd k).of_le (by simp)).comp (contDiff_id.add contDiff_const))
  have hφ_y_supp : ∀ k, Function.support (fun x : Vec3 => (imsWindowScaled 3 n_e x : ℂ) * u k (x + y)) ⊆
      closedCenteredCube n_e := fun k x hx => by
    have hne : imsWindowScaled 3 n_e x ≠ 0 := by
      intro h0; apply hx; dsimp only; rw [h0, Complex.ofReal_zero, zero_mul]
    have ho := tsupport_imsWindowScaled_subset 3 hn (subset_tsupport _ hne)
    intro i
    have hi : x i ∈ Set.Ioo ((0 : Vec3) i - n_e / 2) ((0 : Vec3) i + n_e / 2) := ho i
    simp only [PiLp.zero_apply, zero_sub, zero_add, Set.mem_Ioo] at hi
    exact abs_le.2 ⟨by linarith [hi.1], by linarith [hi.2]⟩
  let F_y (k : Fin N) : (dGamma ballTransverseFreqOp).toPMap.domain :=
    ⟨expVec (ballPhaseShiftUnitary y (f₁ k)),
      expVec_mem_dGamma ballTransverseFreqOp ⟨ballPhaseShiftUnitary y (f₁ k), Submodule.mem_top⟩⟩
  let G_y (k : Fin N) : (dGamma outerTransverseFreqOp).toPMap.domain :=
    ⟨expVec (outerPhaseShiftUnitary y (f₂ k).1),
      expVec_mem_dGamma outerTransverseFreqOp ⟨outerPhaseShiftUnitary y (f₂ k).1,
        outerPhaseShiftUnitary_mem_domain y (f₂ k)⟩⟩
  let φ_y (k : Fin N) (x : Vec3) : ℂ := (imsWindowScaled 3 n_e x : ℂ) * u k (x + y)
  let Ψ_y := bandTensorState φ_y hφ_y_cd hφ_y_supp F_y G_y
  have hΨ_y_pt_ae : (Ψ_y : Vec3 → FockSpace (TransversePhotonSpace 3)) =ᵐ[volume]
      fun x => (imsWindowScaled 3 n_e x : ℂ) • secondQuantUnitary (phaseShiftUnitary y) (Ψ_pt (x + y)) :=
    bandSplitExpSum_window_pt_ae u f₁ f₂ y hφ_y_cd hφ_y_supp
  obtain ⟨hnorm_y, hpot_y⟩ := window_norm_and_pot_eq hR ht' hF hΞ_cont hΞ_Icc y Ψ_y Ψ_pt hΨ_y_pt_ae
  have hkin_y := window_kin_sum_eq_integral (n_e := n_e) (c := c) (Ψ_pt := Ψ_pt) (K_pt := K_pt) y
    (fun μ => fullKinMap bandCouplingData (-e) μ
      ⟨Ψ_y, bandTensorState_mem_fullFormDomain φ_y hφ_y_cd hφ_y_supp F_y G_y⟩)
    (fun μ => bandSplitExpSum_window_kin_ae e u hu_cd f₁ f₂ y μ hφ_y_cd hφ_y_supp)
  have hHf_y_eq : ((HfTensor 3).form (HfTensor_bddBelow 3)).eval
        ⟨Ψ_y, (bandTensorState_mem_fullFormDomain φ_y hφ_y_cd hφ_y_supp F_y G_y).2⟩ =
      ∫ x : Vec3, (imsWindowScaled 3 n_e (x - y)) ^ 2 * (⟪Ψ_pt x, HΨ_pt x⟫_ℂ).re ∂volume :=
    bandSplitExpSum_window_Hf_eq u f₁ f₂ y hφ_y_cd hφ_y_supp hΨ_y_pt_ae
  have hb := box_fullForm_plus_covPhysPot_bandTensorState hn hρ hn' hR hc ht' hF e hle hRad
    hΞ_loc hΞ_cont hΞ_Icc hBox φ_y hφ_y_cd hφ_y_supp F_y G_y
  have hL : E_box * (∫ x : Vec3, (imsWindowScaled 3 n_e (x - y)) ^ 2 * ‖Ψ_pt x‖ ^ 2 ∂volume) =
      E_box * ‖Ψ_y‖ ^ 2 := congrArg (E_box * ·) hnorm_y.symm
  have hR_eq : (fullForm bandCouplingData c (-e) 1 hc zero_lt_one).eval
        ⟨Ψ_y, ⟨bandTensorState_mem_fullFormDomain φ_y hφ_y_cd hφ_y_supp F_y G_y,
          (bandTensorState_mem_fullFormDomain φ_y hφ_y_cd hφ_y_supp F_y G_y).2⟩⟩ +
      ∫ x : Vec3, (⟪(Ψ_y : Vec3 → _) x,
        covPhysPotOp hR ht' hF hΞ_cont hΞ_Icc x ((Ψ_y : Vec3 → _) x)⟫_ℂ).re ∂volume =
      (c / 2) * (∫ x : Vec3, ∑ μ : Fin 3,
        ‖(imsWindowScaled 3 n_e (x - y) : ℂ) • K_pt x μ +
          ((-Complex.I) * (fderiv ℝ (imsWindowScaled 3 n_e) (x - y) (stdBasis μ) : ℂ)) • Ψ_pt x‖ ^ 2 ∂volume) +
      (∫ x : Vec3, (imsWindowScaled 3 n_e (x - y)) ^ 2 * (⟪Ψ_pt x, HΨ_pt x⟫_ℂ).re ∂volume) +
      (∫ x : Vec3, (imsWindowScaled 3 n_e (x - y)) ^ 2 *
        (⟪Ψ_pt x, covPhysPotOp hR ht' hF hΞ_cont hΞ_Icc x (Ψ_pt x)⟫_ℂ).re ∂volume) := by
    rw [fullForm_eval, one_pow, one_mul]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) hkin_y hHf_y_eq) hpot_y
  exact hL.le.trans (hb.trans hR_eq.le)

/-- Steps 2–3 of `eq:630P`: continuous IMS localization on `tensorCore 3 bandSplitExpCore`
with exact IMS constant `C_IMS = 3 π²`. -/
private lemma fullSpace_fullForm_plus_covPhysPot_tensorCore
    {n_e ρ n'_e R c t' F E_box : ℝ} (hn : 0 < n_e) (hρ : 0 ≤ ρ) (hn' : 0 < n'_e) (hR : 0 < R)
    (hc : 0 < c) (ht' : 0 ≤ t') (hF : 0 ≤ F) (e : ℝ)
    (hle : n_e + 2 * ρ ≤ n'_e) (hRad : Real.sqrt 3 * (n_e / 2) + ρ ≤ R)
    {Ξ₀ : RealFieldL2 → ℝ} (hΞ_loc : DependsOnBall ρ Ξ₀) (hΞ_cont : Continuous Ξ₀)
    (hΞ_Icc : ∀ A, 0 ≤ Ξ₀ A ∧ Ξ₀ A ≤ 1)
    (hBox : ∀ {ι : Type} (b : HilbertBasis ι ℂ BallFieldSpace)
      (hb : ∀ m : ι, ballFieldConj.IsReal (b m))
      {N' : ℕ} (ψ : Fin N' → (Vec3 → ℂ))
      (hψ_cd : ∀ k : Fin N', ContDiff ℝ 1 (ψ k))
      (hψ_supp : ∀ k : Fin N', Function.support (ψ k) ⊆ closedCenteredCube n_e)
      (Fb : Fin N' → (dGamma bandFreqOp).toPMap.domain),
      E_box * ‖bandScalarTensorState ψ hψ_cd hψ_supp Fb‖ ^ 2 ≤
        ∫ q : QSpace ι,
          ((c / 2) * ∑ μ : Fin 3,
              ∫ x : Vec3, ‖bandScalarKinFiber b hb n_e hn (-e) μ ψ Fb q x‖ ^ 2 ∂volume +
            ∫ x : Vec3,
              (t' * F * (1 - Ξ₀ (cubeTranslateCLM n'_e hn' ρ x
                ((bandContField b n'_e hn' : QSpace ι → C(closedCenteredCube n'_e, Vec3)) q)))) *
                ‖bandScalarFiber b hb ψ Fb q x‖ ^ 2 ∂volume) ∂qMeasure ι +
        (⟪bandScalarTensorState ψ hψ_cd hψ_supp Fb,
          (liftConstOp 3 (dGamma bandFreqOp)).toPMap
            ⟨bandScalarTensorState ψ hψ_cd hψ_supp Fb,
              (bandScalarTensorState_mem_bandBoxDomain ψ hψ_cd hψ_supp Fb).2.1⟩⟫_ℂ).re)
    (Ψ : (fullForm bandCouplingData c (-e) 1 hc zero_lt_one).domain)
    (hΨ_core : Ψ.1 ∈ tensorCore 3 bandSplitExpCore) :
    (E_box - 3 * Real.pi ^ 2 * c / n_e ^ 2) * ‖Ψ.1‖ ^ 2 ≤
      (fullForm bandCouplingData c (-e) 1 hc zero_lt_one).eval Ψ +
      ∫ x : Vec3, (⟪(Ψ.1 : Vec3 → _) x,
        covPhysPotOp hR ht' hF hΞ_cont hΞ_Icc x ((Ψ.1 : Vec3 → _) x)⟫_ℂ).re ∂volume := by
  obtain ⟨N, u, hu_cd, hu_cs, f₁, f₂, hΨ_eq⟩ := exists_bandSplitExpSum_of_mem_tensorCore hΨ_core
  let v : Fin N → FockSpace (TransversePhotonSpace 3) := fun k =>
    fockBandSplitEquiv.symm (tmulHilbert (expVec (f₁ k)) (expVec (f₂ k).1))
  have hv_Hf_dom : ∀ k : Fin N, v k ∈ (Hf 3).toPMap.domain := fun k =>
    (fockBandSplitEquiv_Hf_mem_and_apply
      ⟨expVec (f₁ k), expVec_mem_dGamma ballTransverseFreqOp ⟨f₁ k, Submodule.mem_top⟩⟩
      ⟨expVec (f₂ k).1, expVec_mem_dGamma outerTransverseFreqOp (f₂ k)⟩).1
  have hv_Hf_form : ∀ k : Fin N, v k ∈ ((Hf 3).form (Hf_bddBelow 3)).domain := fun k =>
    ((Hf 3).form_hasFormCore_domain (Hf_bddBelow 3)).le_domain (hv_Hf_dom k)
  have hu_memLp : ∀ k : Fin N, MemLp (u k) 2 (volume : Measure Vec3) := fun k =>
    (hu_cd k).continuous.memLp_of_hasCompactSupport (p := 2) (μ := (volume : Measure Vec3)) (hu_cs k)
  let uLp : Fin N → Lp ℂ 2 (volume : Measure Vec3) := fun k => (hu_memLp k).toLp (u k)
  let Ψ_pt (x : Vec3) : FockSpace (TransversePhotonSpace 3) := ∑ k : Fin N, u k x • v k
  have hΨ_pt_ae : (Ψ.1 : Vec3 → FockSpace (TransversePhotonSpace 3)) =ᵐ[volume] Ψ_pt := by
    have ht : ∀ k : Fin N, (lpSmulVec (uLp k) (v k) : Vec3 → _) =ᵐ[volume] fun x => u k x • v k := fun k => by
      filter_upwards [lpSmulVec_coeFn_ae (uLp k) (v k), (hu_memLp k).coeFn_toLp] with x h1 h2; rw [h1, h2]
    rw [hΨ_eq]
    filter_upwards [lp_coeFn_finsetSum' Finset.univ (fun k : Fin N => lpSmulVec (uLp k) (v k)),
      ae_all_iff.mpr ht] with x hsum hterms
    rw [hsum]; exact Finset.sum_congr rfl fun k _ => hterms k
  let K_pt (x : Vec3) (μ : Fin 3) : FockSpace (TransversePhotonSpace 3) :=
    ∑ k : Fin N, (((-Complex.I) * fderiv ℝ (u k) x (stdBasis μ)) • v k -
      ((-e : ℝ) : ℂ) • (u k x • fieldOp (couplingVec bandCouplingData x μ)
        ⟨v k, Hf_form_domain_le_createDomain_couplingVec bandCouplingData x μ (hv_Hf_form k)⟩))
  have hK_pt_ae : ∀ μ : Fin 3, (fullKinMap bandCouplingData (-e) μ ⟨Ψ.1, Ψ.2.1⟩ : Vec3 → _) =ᵐ[volume]
      fun x => K_pt x μ := fun μ =>
    bandSplitExpSum_kin_pt_ae u hu_cd hu_cs f₁ f₂ e ⟨Ψ.1, Ψ.2.1⟩ hΨ_eq μ
  let HΨ_pt (x : Vec3) : FockSpace (TransversePhotonSpace 3) :=
    ∑ k : Fin N, u k x • (Hf 3).toPMap ⟨v k, hv_Hf_dom k⟩
  obtain ⟨hΨ_Hf_dom, hHf_Ψ_ae⟩ := bandSplitExpSum_Hf_pt_ae u hu_cd hu_cs f₁ f₂ Ψ.1 hΨ_eq
  have hstep1_y : ∀ y : Vec3,
      E_box * (∫ x : Vec3, (imsWindowScaled 3 n_e (x - y)) ^ 2 * ‖Ψ_pt x‖ ^ 2 ∂volume) ≤
      (c / 2) * (∫ x : Vec3, ∑ μ : Fin 3,
        ‖(imsWindowScaled 3 n_e (x - y) : ℂ) • K_pt x μ +
          ((-Complex.I) * (fderiv ℝ (imsWindowScaled 3 n_e) (x - y) (stdBasis μ) : ℂ)) • Ψ_pt x‖ ^ 2 ∂volume) +
      (∫ x : Vec3, (imsWindowScaled 3 n_e (x - y)) ^ 2 * (⟪Ψ_pt x, HΨ_pt x⟫_ℂ).re ∂volume) +
      (∫ x : Vec3, (imsWindowScaled 3 n_e (x - y)) ^ 2 *
        (⟪Ψ_pt x, covPhysPotOp hR ht' hF hΞ_cont hΞ_Icc x (Ψ_pt x)⟫_ℂ).re ∂volume) := fun y =>
    bandSplitExpSum_window_step1_y hn hρ hn' hR hc ht' hF e hle hRad hΞ_loc hΞ_cont hΞ_Icc hBox
      u hu_cd f₁ f₂ y
  -- Integrate over `y : Vec3` using `ims_integrate_box_bound`!
  have hHf_int_x : Integrable (fun x : Vec3 => (⟪Ψ_pt x, HΨ_pt x⟫_ℂ).re) volume := by
    refine (Complex.reCLM.integrable_comp (L2.integrable_inner (𝕜 := ℂ) Ψ.1 ((HfTensor 3).toPMap ⟨Ψ.1, hΨ_Hf_dom⟩))).congr ?_
    filter_upwards [hΨ_pt_ae, hHf_Ψ_ae] with x h1 h2
    change (⟪(Ψ.1 : Vec3 → _) x, ((HfTensor 3).toPMap ⟨Ψ.1, hΨ_Hf_dom⟩ : Vec3 → _) x⟫_ℂ).re = _
    rw [h1, h2]
  have hpot_int_x : Integrable (fun x : Vec3 =>
      (⟪Ψ_pt x, covPhysPotOp hR ht' hF hΞ_cont hΞ_Icc x (Ψ_pt x)⟫_ℂ).re) volume := by
    refine (integrable_covPhysPotOp_re_inner hR ht' hF hΞ_cont hΞ_Icc Ψ.1).congr ?_
    filter_upwards [hΨ_pt_ae] with x hx; rw [hx]
  have hK_memLp : ∀ μ : Fin 3, MemLp (fun x : Vec3 => K_pt x μ) 2 volume := fun μ =>
    (Lp.memLp (fullKinMap bandCouplingData (-e) μ ⟨Ψ.1, Ψ.2.1⟩)).ae_eq (hK_pt_ae μ)
  have hΨ_memLp : MemLp Ψ_pt 2 volume := (Lp.memLp Ψ.1).ae_eq hΨ_pt_ae
  have htot := ims_integrate_box_bound hn hc Ψ_pt K_pt
    (fun x => (⟪Ψ_pt x, HΨ_pt x⟫_ℂ).re)
    (fun x => (⟪Ψ_pt x, covPhysPotOp hR ht' hF hΞ_cont hΞ_Icc x (Ψ_pt x)⟫_ℂ).re)
    hΨ_memLp hK_memLp hHf_int_x hpot_int_x hstep1_y
  -- Rewrite the 4 integrated quantities back in terms of `Ψ`!
  have hN_eq : ∫ x : Vec3, ‖Ψ_pt x‖ ^ 2 ∂volume = ‖Ψ.1‖ ^ 2 := by
    rw [DirectIntegral.norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hΨ_pt_ae] with x hx; rw [hx]
  have hK_eq : ∫ x : Vec3, ∑ μ : Fin 3, ‖K_pt x μ‖ ^ 2 ∂volume =
      ∑ μ : Fin 3, ‖fullKinMap bandCouplingData (-e) μ ⟨Ψ.1, Ψ.2.1⟩‖ ^ 2 := by
    rw [integral_finsetSum Finset.univ fun μ _ => (hK_memLp μ).norm.integrable_sq]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [DirectIntegral.norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hK_pt_ae μ] with x hx; rw [hx]
  have hH_eq : ∫ x : Vec3, (⟪Ψ_pt x, HΨ_pt x⟫_ℂ).re ∂volume =
      ((HfTensor 3).form (HfTensor_bddBelow 3)).eval ⟨Ψ.1, Ψ.2.2⟩ := by
    rw [(HfTensor 3).form_eval_domain (HfTensor_bddBelow 3) ⟨Ψ.1, hΨ_Hf_dom⟩, L2.inner_def]
    change _ = Complex.reCLM (∫ x : Vec3, ⟪(Ψ.1 : Vec3 → _) x, ((HfTensor 3).toPMap ⟨Ψ.1, hΨ_Hf_dom⟩ : Vec3 → _) x⟫_ℂ)
    rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) Ψ.1 ((HfTensor 3).toPMap ⟨Ψ.1, hΨ_Hf_dom⟩))]
    refine integral_congr_ae ?_
    filter_upwards [hΨ_pt_ae, hHf_Ψ_ae] with x h1 h2
    change (⟪Ψ_pt x, HΨ_pt x⟫_ℂ).re = (⟪(Ψ.1 : Vec3 → _) x, ((HfTensor 3).toPMap ⟨Ψ.1, hΨ_Hf_dom⟩ : Vec3 → _) x⟫_ℂ).re
    rw [h1, h2]
  have hP_eq : ∫ x : Vec3, (⟪Ψ_pt x, covPhysPotOp hR ht' hF hΞ_cont hΞ_Icc x (Ψ_pt x)⟫_ℂ).re ∂volume =
      ∫ x : Vec3, (⟪(Ψ.1 : Vec3 → _) x, covPhysPotOp hR ht' hF hΞ_cont hΞ_Icc x ((Ψ.1 : Vec3 → _) x)⟫_ℂ).re ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [hΨ_pt_ae] with x hx; rw [hx]
  rw [hN_eq, hK_eq, hH_eq, hP_eq] at htot
  rw [fullForm_eval, one_pow, one_mul]
  exact htot

/-- Step 4 of `eq:630P`: form-core extension from `tensorCore 3 bandSplitExpCore` to ALL
`Ψ ∈ (fullForm bandCouplingData c (-e) 1 hc one_pos).domain`. -/
private lemma fullSpace_fullForm_plus_covPhysPot_all
    {n_e ρ n'_e R c t' F E_box : ℝ} (hn : 0 < n_e) (hρ : 0 ≤ ρ) (hn' : 0 < n'_e) (hR : 0 < R)
    (hc : 0 < c) (ht' : 0 ≤ t') (hF : 0 ≤ F) (e : ℝ)
    (hle : n_e + 2 * ρ ≤ n'_e) (hRad : Real.sqrt 3 * (n_e / 2) + ρ ≤ R)
    {Ξ₀ : RealFieldL2 → ℝ} (hΞ_loc : DependsOnBall ρ Ξ₀) (hΞ_cont : Continuous Ξ₀)
    (hΞ_Icc : ∀ A, 0 ≤ Ξ₀ A ∧ Ξ₀ A ≤ 1)
    (hBox : ∀ {ι : Type} (b : HilbertBasis ι ℂ BallFieldSpace)
      (hb : ∀ m : ι, ballFieldConj.IsReal (b m))
      {N' : ℕ} (ψ : Fin N' → (Vec3 → ℂ))
      (hψ_cd : ∀ k : Fin N', ContDiff ℝ 1 (ψ k))
      (hψ_supp : ∀ k : Fin N', Function.support (ψ k) ⊆ closedCenteredCube n_e)
      (Fb : Fin N' → (dGamma bandFreqOp).toPMap.domain),
      E_box * ‖bandScalarTensorState ψ hψ_cd hψ_supp Fb‖ ^ 2 ≤
        ∫ q : QSpace ι,
          ((c / 2) * ∑ μ : Fin 3,
              ∫ x : Vec3, ‖bandScalarKinFiber b hb n_e hn (-e) μ ψ Fb q x‖ ^ 2 ∂volume +
            ∫ x : Vec3,
              (t' * F * (1 - Ξ₀ (cubeTranslateCLM n'_e hn' ρ x
                ((bandContField b n'_e hn' : QSpace ι → C(closedCenteredCube n'_e, Vec3)) q)))) *
                ‖bandScalarFiber b hb ψ Fb q x‖ ^ 2 ∂volume) ∂qMeasure ι +
        (⟪bandScalarTensorState ψ hψ_cd hψ_supp Fb,
          (liftConstOp 3 (dGamma bandFreqOp)).toPMap
            ⟨bandScalarTensorState ψ hψ_cd hψ_supp Fb,
              (bandScalarTensorState_mem_bandBoxDomain ψ hψ_cd hψ_supp Fb).2.1⟩⟫_ℂ).re)
    (Ψ : (fullForm bandCouplingData c (-e) 1 hc zero_lt_one).domain) :
    (E_box - 3 * Real.pi ^ 2 * c / n_e ^ 2) * ‖Ψ.1‖ ^ 2 ≤
      (fullForm bandCouplingData c (-e) 1 hc zero_lt_one).eval Ψ +
      ∫ x : Vec3, (⟪(Ψ.1 : Vec3 → _) x,
        covPhysPotOp hR ht' hF hΞ_cont hΞ_Icc x ((Ψ.1 : Vec3 → _) x)⟫_ℂ).re ∂volume := by
  let q := fullForm bandCouplingData c (-e) 1 hc zero_lt_one
  have hcore := fullForm_hasFormCore_bandSplitExpCore c (-e) hc
  have hγ : q.IsCoerciveShift 1 := fun Φ => by linarith [fullForm_eval_nonneg bandCouplingData c (-e) 1 hc zero_lt_one Φ]
  have hcd := (SemiboundedForm.hasFormCore_iff_of_shift hγ).mp hcore
  have hmem_cl : (⟨Ψ⟩ : SemiboundedForm.FormSpace q 1 hγ) ∈
      closure ({ u : SemiboundedForm.FormSpace q 1 hγ | u.val.1 ∈ tensorCore 3 bandSplitExpCore }) := by
    rw [hcd.2.closure_eq]; trivial
  obtain ⟨u, hu_core, hu_lim⟩ := mem_closure_iff_seq_limit.mp hmem_cl
  have h1_lim : Tendsto (fun n => (u n).val.1) atTop (𝓝 Ψ.1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (tendsto_iff_norm_sub_tendsto_zero.mp hu_lim)
    have hsq : ‖(u n).val.1 - Ψ.1‖ ^ 2 ≤ ‖u n - ⟨Ψ⟩‖ ^ 2 := by
      rw [SemiboundedForm.FormSpace.norm_sq_eq, one_mul]
      have hcoe : ((u n - ⟨Ψ⟩).val : Lp (FockSpace (TransversePhotonSpace 3)) 2 (volume : Measure Vec3)) =
          (u n).val.1 - Ψ.1 := rfl
      rw [hcoe]
      linarith [fullForm_eval_nonneg bandCouplingData c (-e) 1 hc zero_lt_one (u n - ⟨Ψ⟩).val]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  have hnorm_lim : Tendsto (fun n => ‖(u n).val.1‖ ^ 2) atTop (𝓝 (‖Ψ.1‖ ^ 2)) :=
    (h1_lim.norm).pow 2
  have hq_lim : Tendsto (fun n => q.eval (u n).val) atTop (𝓝 (q.eval Ψ)) := by
    have hf_lim : Tendsto (fun n => ‖u n‖ ^ 2) atTop (𝓝 (‖(⟨Ψ⟩ : SemiboundedForm.FormSpace q 1 hγ)‖ ^ 2)) :=
      (hu_lim.norm).pow 2
    have hsub := hf_lim.sub hnorm_lim
    have hlim_eq : ‖(⟨Ψ⟩ : SemiboundedForm.FormSpace q 1 hγ)‖ ^ 2 - ‖Ψ.1‖ ^ 2 = q.eval Ψ := by
      rw [SemiboundedForm.FormSpace.norm_sq_eq, one_mul]; ring
    rw [hlim_eq] at hsub
    refine hsub.congr fun n => ?_
    rw [SemiboundedForm.FormSpace.norm_sq_eq, one_mul]; ring
  have hpot_lim : Tendsto (fun n =>
      ∫ x : Vec3, (⟪((u n).val.1 : Vec3 → _) x,
        covPhysPotOp hR ht' hF hΞ_cont hΞ_Icc x (((u n).val.1 : Vec3 → _) x)⟫_ℂ).re ∂volume)
      atTop (𝓝 (∫ x : Vec3, (⟪(Ψ.1 : Vec3 → _) x,
        covPhysPotOp hR ht' hF hΞ_cont hΞ_Icc x ((Ψ.1 : Vec3 → _) x)⟫_ℂ).re ∂volume)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hbd_lim : Tendsto (fun n => (t' * F) * ‖(u n).val.1 - Ψ.1‖ * (‖(u n).val.1‖ + ‖Ψ.1‖)) atTop (𝓝 0) := by
      have h0 := (tendsto_const_nhds (x := t' * F)).mul (tendsto_iff_norm_sub_tendsto_zero.mp h1_lim)
      simpa using h0.mul (h1_lim.norm.add tendsto_const_nhds)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hbd_lim ε hε)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have hle := abs_sub_integral_covPhysPotOp_le hR ht' hF hΞ_cont hΞ_Icc (u n).val.1 Ψ.1
    have hNn := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hNn
    exact hle.trans_lt hNn
  exact le_of_tendsto_of_tendsto (hnorm_lim.const_mul _) (hq_lim.add hpot_lim)
    (Eventually.of_forall fun n => fullSpace_fullForm_plus_covPhysPot_tensorCore hn hρ hn' hR hc ht' hF e hle hRad
      hΞ_loc hΞ_cont hΞ_Icc hBox (u n).val (hu_core n))

/-- **Concrete Paper II `eq:630P` (`prop:MF(b)`, `appC_core.tex:33`) on `Statements.pfFiberComp c π e hc π_pos 0`**:
given any continuous `DependsOnBall ρ` functional `Ξ₀ : RealFieldL2 → [0, 1]`, box parameters
`0 < n_e`, `0 ≤ ρ`, `n_e + 2 ρ ≤ n'_e`, `√3 (n_e / 2) + ρ ≤ R`, and the continuum box lower bound
`hBox` with energy `E_box = (1 - ε₁ + t') F - c_BO`, EVERY `Φ ∈ fiberFormDomain 3` satisfies:
`∫ q, ((1 - ε₁) F + t' F Ξ₀ (physFieldA π R q) - c_BO - 3 π² c / n_e²) dP_Φ(q)`
`  ≤ (c / 2) ∑_j ‖partIIVelOp (Statements.sharpCutoffData π π_pos) (-e) j Φ‖² + ‖a_{√ω} Φ‖²`! -/
theorem paperII_prop_MF_b_fiber_eq_630P
    {n_e ρ n'_e R c t' F ε₁ c_BO : ℝ} (hn : 0 < n_e) (hρ : 0 ≤ ρ) (hn' : 0 < n'_e) (hR : 0 < R)
    (hc : 0 < c) (ht' : 0 ≤ t') (hF : 0 ≤ F) (e : ℝ)
    (hle : n_e + 2 * ρ ≤ n'_e) (hRad : Real.sqrt 3 * (n_e / 2) + ρ ≤ R)
    {Ξ₀ : RealFieldL2 → ℝ} (hΞ_loc : DependsOnBall ρ Ξ₀) (hΞ_cont : Continuous Ξ₀)
    (hΞ_Icc : ∀ A, 0 ≤ Ξ₀ A ∧ Ξ₀ A ≤ 1)
    (hBox : ∀ {ι : Type} (b : HilbertBasis ι ℂ BallFieldSpace)
      (hb : ∀ m : ι, ballFieldConj.IsReal (b m))
      {N' : ℕ} (ψ : Fin N' → (Vec3 → ℂ))
      (hψ_cd : ∀ k : Fin N', ContDiff ℝ 1 (ψ k))
      (hψ_supp : ∀ k : Fin N', Function.support (ψ k) ⊆ closedCenteredCube n_e)
      (Fb : Fin N' → (dGamma bandFreqOp).toPMap.domain),
      ((1 - ε₁ + t') * F - c_BO) * ‖bandScalarTensorState ψ hψ_cd hψ_supp Fb‖ ^ 2 ≤
        ∫ q : QSpace ι,
          ((c / 2) * ∑ μ : Fin 3,
              ∫ x : Vec3, ‖bandScalarKinFiber b hb n_e hn (-e) μ ψ Fb q x‖ ^ 2 ∂volume +
            ∫ x : Vec3,
              (t' * F * (1 - Ξ₀ (cubeTranslateCLM n'_e hn' ρ x
                ((bandContField b n'_e hn' : QSpace ι → C(closedCenteredCube n'_e, Vec3)) q)))) *
                ‖bandScalarFiber b hb ψ Fb q x‖ ^ 2 ∂volume) ∂qMeasure ι +
        (⟪bandScalarTensorState ψ hψ_cd hψ_supp Fb,
          (liftConstOp 3 (dGamma bandFreqOp)).toPMap
            ⟨bandScalarTensorState ψ hψ_cd hψ_supp Fb,
              (bandScalarTensorState_mem_bandBoxDomain ψ hψ_cd hψ_supp Fb).2.1⟩⟫_ℂ).re)
    (Φ : fiberFormDomain 3) :
    ∫ q : QSpace PhysQIdx,
      ((1 - ε₁) * F + t' * F * Ξ₀ (physFieldA Real.pi R Real.pi_pos hR q) -
        c_BO - 3 * Real.pi ^ 2 * c / n_e ^ 2)
      ∂stateMeasure (reflectionConj 3) physRealBasis physRealBasis_isReal Φ.1 ≤
    (c / 2) * (∑ j : Fin 3,
        ‖partIIVelOp (Statements.sharpCutoffData Real.pi Real.pi_pos) (-e) j ⟨Φ.1, Φ.2⟩‖ ^ 2) +
      ‖weightedAnnihilate sqrtOmegaOp
        ⟨Φ.1, weightedAnnihilate_sqrtOmega_domain_eq_Hf_form.symm ▸ Φ.2.2⟩‖ ^ 2 := by
  let E_box : ℝ := (1 - ε₁ + t') * F - c_BO
  let μ_Φ := stateMeasure (reflectionConj 3) physRealBasis physRealBasis_isReal Φ.1
  have hfin_Φ : IsFiniteMeasure μ_Φ := ⟨by
    change stateMeasure (reflectionConj 3) physRealBasis physRealBasis_isReal Φ.1 Set.univ < ⊤
    rw [stateMeasure_univ]; exact ENNReal.ofReal_lt_top⟩
  let V_Φ : ℝ := (E_box - 3 * Real.pi ^ 2 * c / n_e ^ 2) * ‖Φ.1‖ ^ 2
  let W_Φ : ℝ := ∫ q : QSpace PhysQIdx, (t' * F * (1 - Ξ₀ (physFieldA Real.pi R Real.pi_pos hR q))) ∂μ_Φ
  have hwave_red := fullHamiltonian_wavePacket_fiber_lower
    (Statements.sharpCutoffData Real.pi Real.pi_pos) c (-e) hc Φ (V_Φ := V_Φ) (W_Φ := W_Φ)
    (fun r hr hΨ_dom => by
      let ψ_r := indicatorConstLp 2 (measurableSet_ball (x := (0 : Vec3)) (ε := r))
        (measure_ball_lt_top (μ := (volume : Measure Vec3))).ne Φ.1
      let Ψ_r := (totalLLPUnitary 3).symm ψ_r
      have hform_eq : fullForm bandCouplingData c (-e) 1 hc zero_lt_one =
          fullForm (Statements.sharpCutoffData Real.pi Real.pi_pos) c (-e) 1 hc zero_lt_one := by
        rw [← pfSharpCutoffData_eq_sharpCutoffData Real.pi Real.pi_pos]
        exact fullForm_bandCouplingData_eq_partII c (-e) hc
      have hΨ_band : Ψ_r ∈ (fullForm bandCouplingData c (-e) 1 hc zero_lt_one).domain :=
        (congrArg SemiboundedForm.domain hform_eq).symm ▸ hΨ_dom
      have hfull := fullSpace_fullForm_plus_covPhysPot_all hn hρ hn' hR hc ht' hF e hle hRad
        hΞ_loc hΞ_cont hΞ_Icc hBox ⟨Ψ_r, hΨ_band⟩
      have heval_eq : (fullForm bandCouplingData c (-e) 1 hc zero_lt_one).eval ⟨Ψ_r, hΨ_band⟩ =
          (fullForm (Statements.sharpCutoffData Real.pi Real.pi_pos) c (-e) 1 hc zero_lt_one).eval
            ⟨Ψ_r, hΨ_dom⟩ := by
        have haux : ∀ (q₁ q₂ : SemiboundedForm (Lp (FockSpace (TransversePhotonSpace 3)) 2 (volume : Measure Vec3)))
            (hq : q₁ = q₂) (x₁ : q₁.domain) (x₂ : q₂.domain),
            x₁.1 = x₂.1 → q₁.eval x₁ = q₂.eval x₂ := by rintro q _ rfl ⟨x, _⟩ ⟨_, _⟩ rfl; rfl
        exact haux _ _ hform_eq ⟨Ψ_r, hΨ_band⟩ ⟨Ψ_r, hΨ_dom⟩ rfl
      -- Compute `‖Ψ_r‖² = volume.real (ball 0 r) * ‖Φ.1‖²`
      have hnorm_Ψr : ‖Ψ_r‖ ^ 2 = volume.real (Metric.ball (0 : Vec3) r) * ‖Φ.1‖ ^ 2 := by
        dsimp only [Ψ_r]
        rw [(totalLLPUnitary 3).symm.norm_map, DirectIntegral.norm_sq_eq_integral]
        have hcongr : (fun x : Vec3 => ‖(ψ_r : Vec3 → _) x‖ ^ 2) =ᵐ[volume]
            (Metric.ball (0 : Vec3) r).indicator (fun _ => ‖Φ.1‖ ^ 2) := by
          filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure Vec3))
            (hs := measurableSet_ball (x := (0 : Vec3)) (ε := r)) (hμs := measure_ball_lt_top.ne) (c := Φ.1)]
            with x hx
          rw [hx]
          by_cases hm : x ∈ Metric.ball (0 : Vec3) r
          · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
          · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, norm_zero, zero_pow two_ne_zero]
        rw [integral_congr_ae hcongr, integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul]
      -- Compute `∫ x, Re ⟪Ψ_r x, covPhysPotOp x (Ψ_r x)⟫ = volume.real (ball 0 r) * W_Φ`
      have hpot_Ψr : ∫ x : Vec3, (⟪(Ψ_r : Vec3 → _) x,
            covPhysPotOp hR ht' hF hΞ_cont hΞ_Icc x ((Ψ_r : Vec3 → _) x)⟫_ℂ).re ∂volume =
          volume.real (Metric.ball (0 : Vec3) r) * W_Φ := by
        let χ_r : Lp ℂ 2 (volume : Measure Vec3) :=
          indicatorConstLp 2 (measurableSet_ball (x := (0 : Vec3)) (ε := r))
            (measure_ball_lt_top (μ := (volume : Measure Vec3))).ne (1 : ℂ)
        let g_r : Lp ℂ 2 (volume : Measure Vec3) := (physFourierₗᵢ 3).symm χ_r
        have hψr_eq : ψ_r = lpSmulVec χ_r Φ.1 := by
          apply Lp.ext
          filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure Vec3))
              (hs := measurableSet_ball (x := (0 : Vec3)) (ε := r)) (hμs := measure_ball_lt_top.ne) (c := Φ.1),
            lpSmulVec_coeFn_ae χ_r Φ.1,
            indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure Vec3))
              (hs := measurableSet_ball (x := (0 : Vec3)) (ε := r)) (hμs := measure_ball_lt_top.ne) (c := (1 : ℂ))]
            with P h1 h2 h3
          rw [h1, h2, h3]
          by_cases hm : P ∈ Metric.ball (0 : Vec3) r
          · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, one_smul]
          · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, zero_smul]
        have hΨr_ae : (Ψ_r : Vec3 → _) =ᵐ[volume]
            fun x => (g_r : Vec3 → ℂ) x • secondQuantUnitary (phaseShiftUnitary (-x)) Φ.1 := by
          have hsymm_eq : Ψ_r = (leeLowPinesUnitary 3).symm (lpSmulVec g_r Φ.1) := by
            change (leeLowPinesUnitary 3).symm ((physFourierVecₗᵢ 3 (FockSpace (TransversePhotonSpace 3))).symm ψ_r) = _
            rw [hψr_eq, physFourierVecₗᵢ_symm_lpSmulVec]
          rw [hsymm_eq]
          filter_upwards [leeLowPinesUnitary_symm_coeFn_ae (lpSmulVec g_r Φ.1),
            lpSmulVec_coeFn_ae g_r Φ.1] with x h1 h2
          rw [h1, h2, map_smul]
        have hgr_norm : ∫ x : Vec3, ‖(g_r : Vec3 → ℂ) x‖ ^ 2 ∂volume =
            volume.real (Metric.ball (0 : Vec3) r) := by
          rw [← DirectIntegral.norm_sq_eq_integral, (physFourierₗᵢ 3).symm.norm_map,
            DirectIntegral.norm_sq_eq_integral]
          have hcongr : (fun P : Vec3 => ‖(χ_r : Vec3 → ℂ) P‖ ^ 2) =ᵐ[volume]
              (Metric.ball (0 : Vec3) r).indicator (fun _ => (1 : ℝ)) := by
            filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure Vec3))
              (hs := measurableSet_ball (x := (0 : Vec3)) (ε := r)) (hμs := measure_ball_lt_top.ne) (c := (1 : ℂ))]
              with P hP
            rw [hP]
            by_cases hm : P ∈ Metric.ball (0 : Vec3) r
            · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, norm_one, one_pow]
            · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, norm_zero, zero_pow two_ne_zero]
          rw [integral_congr_ae hcongr, integral_indicator measurableSet_ball, setIntegral_const,
            smul_eq_mul, mul_one]
        have hint_eq : ∫ x : Vec3, (⟪(Ψ_r : Vec3 → _) x,
              covPhysPotOp hR ht' hF hΞ_cont hΞ_Icc x ((Ψ_r : Vec3 → _) x)⟫_ℂ).re ∂volume =
            ∫ x : Vec3, ‖(g_r : Vec3 → ℂ) x‖ ^ 2 * W_Φ ∂volume := by
          refine integral_congr_ae ?_
          filter_upwards [hΨr_ae] with x hx
          rw [hx, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
            Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul,
            covPhysPotOp_re_inner_llp hR ht' hF hΞ_cont hΞ_Icc x Φ.1]
        rw [hint_eq, integral_mul_const, hgr_norm]
      rw [heval_eq, hnorm_Ψr, hpot_Ψr] at hfull
      dsimp only [V_Φ]; linarith)
  -- Rearrange `V_Φ - W_Φ = ∫ ((1 - ε₁) F + t' F Ξ₀ - c_BO - 3 π² c / n_e²) dμ_Φ`!
  have hΞ_int : Integrable (fun q : QSpace PhysQIdx => Ξ₀ (physFieldA Real.pi R Real.pi_pos hR q)) μ_Φ := by
    refine Integrable.of_bound
      ((hΞ_cont.comp_aestronglyMeasurable (physFieldChannel Real.pi R Real.pi_pos hR).aestronglyMeasurable_A).mono_ac
        (withDensity_absolutelyContinuous _ _))
      1 (Eventually.of_forall fun q => by
        rw [Real.norm_of_nonneg (hΞ_Icc _).1]; exact (hΞ_Icc _).2)
  have hLHS_eq : ∫ q : QSpace PhysQIdx,
        ((1 - ε₁) * F + t' * F * Ξ₀ (physFieldA Real.pi R Real.pi_pos hR q) -
          c_BO - 3 * Real.pi ^ 2 * c / n_e ^ 2) ∂μ_Φ =
      V_Φ - W_Φ := by
    have hsplit : (fun q : QSpace PhysQIdx =>
          ((1 - ε₁) * F + t' * F * Ξ₀ (physFieldA Real.pi R Real.pi_pos hR q) -
            c_BO - 3 * Real.pi ^ 2 * c / n_e ^ 2)) =
        fun q => (E_box - 3 * Real.pi ^ 2 * c / n_e ^ 2) -
          (t' * F * (1 - Ξ₀ (physFieldA Real.pi R Real.pi_pos hR q))) := by
      funext q; dsimp only [E_box]; ring
    have hW_int : Integrable (fun q : QSpace PhysQIdx =>
        t' * F * (1 - Ξ₀ (physFieldA Real.pi R Real.pi_pos hR q))) μ_Φ :=
      ((integrable_const (1 : ℝ)).sub hΞ_int).const_mul (t' * F)
    rw [hsplit, integral_sub (integrable_const _) hW_int, integral_const, smul_eq_mul]
    have hμ_real : μ_Φ.real Set.univ = ‖Φ.1‖ ^ 2 := by
      rw [Measure.real]
      change (stateMeasure (reflectionConj 3) physRealBasis physRealBasis_isReal Φ.1 Set.univ).toReal = _
      rw [stateMeasure_univ, ENNReal.toReal_ofReal (sq_nonneg _)]
    dsimp only [V_Φ, W_Φ]
    rw [hμ_real, mul_comm]
  rw [hLHS_eq]
  linarith

/-- **Periodization-Transfer Corollary of `eq:630P`** (explicitly wiring Lemma F.1 `lem:Wpm`
into `paperII_prop_MF_b_fiber_eq_630P`):
given odd-`L` torus lower bounds `((1 - ε₁ + t') F - c_BO) ≤ E_L L` (`∀ odd L ≥ L_min`)
and Paper I `thm:periodization(a)` for the shifted operator `h̃ = h' + σ` (`σ > 0`) connecting
`E_L` to the continuum scalar-fiber box energy `E_box`, deduces `eq:630P` directly on
`Statements.pfFiberComp c π e hc π_pos 0`! -/
theorem paperII_prop_MF_b_fiber_eq_630P_of_torus
    {n_e ρ n'_e R c t' F ε₁ c_BO σ E_inf : ℝ} (hn : 0 < n_e) (hρ : 0 ≤ ρ) (hn' : 0 < n'_e)
    (hR : 0 < R) (hc : 0 < c) (ht' : 0 ≤ t') (hF : 0 ≤ F) (hσ : 0 < σ) (e : ℝ)
    (hle : n_e + 2 * ρ ≤ n'_e) (hRad : Real.sqrt 3 * (n_e / 2) + ρ ≤ R)
    {Ξ₀ : RealFieldL2 → ℝ} (hΞ_loc : DependsOnBall ρ Ξ₀) (hΞ_cont : Continuous Ξ₀)
    (hΞ_Icc : ∀ A, 0 ≤ Ξ₀ A ∧ Ξ₀ A ≤ 1)
    (E_L : ℕ → ℝ) (L_min : ℕ)
    (hTorus : ∀ L : ℕ, Odd L → L_min ≤ L → (1 - ε₁ + t') * F - c_BO ≤ E_L L)
    (hPer : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
        E_inf + σ ≥ (1 - δ) / (1 + δ) * (E_L L + σ) - δ)
    (hInf_box : ∀ {ι : Type} (b : HilbertBasis ι ℂ BallFieldSpace)
      (hb : ∀ m : ι, ballFieldConj.IsReal (b m))
      {N' : ℕ} (ψ : Fin N' → (Vec3 → ℂ))
      (hψ_cd : ∀ k : Fin N', ContDiff ℝ 1 (ψ k))
      (hψ_supp : ∀ k : Fin N', Function.support (ψ k) ⊆ closedCenteredCube n_e)
      (Fb : Fin N' → (dGamma bandFreqOp).toPMap.domain),
      E_inf * ‖bandScalarTensorState ψ hψ_cd hψ_supp Fb‖ ^ 2 ≤
        ∫ q : QSpace ι,
          ((c / 2) * ∑ μ : Fin 3,
              ∫ x : Vec3, ‖bandScalarKinFiber b hb n_e hn (-e) μ ψ Fb q x‖ ^ 2 ∂volume +
            ∫ x : Vec3,
              (t' * F * (1 - Ξ₀ (cubeTranslateCLM n'_e hn' ρ x
                ((bandContField b n'_e hn' : QSpace ι → C(closedCenteredCube n'_e, Vec3)) q)))) *
                ‖bandScalarFiber b hb ψ Fb q x‖ ^ 2 ∂volume) ∂qMeasure ι +
        (⟪bandScalarTensorState ψ hψ_cd hψ_supp Fb,
          (liftConstOp 3 (dGamma bandFreqOp)).toPMap
            ⟨bandScalarTensorState ψ hψ_cd hψ_supp Fb,
              (bandScalarTensorState_mem_bandBoxDomain ψ hψ_cd hψ_supp Fb).2.1⟩⟫_ℂ).re)
    (Φ : fiberFormDomain 3) :
    ∫ q : QSpace PhysQIdx,
      ((1 - ε₁) * F + t' * F * Ξ₀ (physFieldA Real.pi R Real.pi_pos hR q) -
        c_BO - 3 * Real.pi ^ 2 * c / n_e ^ 2)
      ∂stateMeasure (reflectionConj 3) physRealBasis physRealBasis_isReal Φ.1 ≤
    (c / 2) * (∑ j : Fin 3,
        ‖partIIVelOp (Statements.sharpCutoffData Real.pi Real.pi_pos) (-e) j ⟨Φ.1, Φ.2⟩‖ ^ 2) +
      ‖weightedAnnihilate sqrtOmegaOp
        ⟨Φ.1, weightedAnnihilate_sqrtOmega_domain_eq_Hf_form.symm ▸ Φ.2.2⟩‖ ^ 2 := by
  have hE_ge : (1 - ε₁ + t') * F - c_BO ≤ E_inf :=
    paperII_lem_Wpm_periodization_limit hσ E_L L_min hTorus hPer
  exact paperII_prop_MF_b_fiber_eq_630P hn hρ hn' hR hc ht' hF e hle hRad hΞ_loc hΞ_cont hΞ_Icc
    (fun {_} b hb {_} ψ hψ_cd hψ_supp Fb =>
      (mul_le_mul_of_nonneg_right hE_ge (sq_nonneg _)).trans (hInf_box b hb ψ hψ_cd hψ_supp Fb)) Φ

end FiberEq630P

/-! ### Section 4: Concrete Mass-Cutoff `InClassC` Calculus and Proposition 11.6 (`prop:massloc`) -/

section MassCutoffInClassC

/-! #### 4.1 One-Dimensional `massCutoffStep` Calculus -/

lemma massCutoffStep_contDiff {n : ℕ∞} : ContDiff ℝ n massCutoffStep :=
  (Real.smoothTransition.contDiff (n := n)).comp (contDiff_id.sub contDiff_const)

lemma massCutoffStep_mem_Icc (t : ℝ) : 0 ≤ massCutoffStep t ∧ massCutoffStep t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma massCutoffStep_eq_zero_of_le_one {t : ℝ} (ht : t ≤ 1) : massCutoffStep t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma massCutoffStep_eq_one_of_two_le {t : ℝ} (ht : 2 ≤ t) : massCutoffStep t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma hasDerivAt_massCutoffStep (t : ℝ) :
    HasDerivAt massCutoffStep (deriv Real.smoothTransition (t - 1)) t := by
  have h1 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (t - 1)) (t - 1) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by decide) (t - 1)).hasDerivAt
  have h2 : HasDerivAt (fun x : ℝ => x - 1) 1 t := (hasDerivAt_id t).sub_const 1
  exact (h1.comp t h2).congr_deriv (mul_one _)

lemma deriv_massCutoffStep_eq (t : ℝ) :
    deriv massCutoffStep t = deriv Real.smoothTransition (t - 1) :=
  (hasDerivAt_massCutoffStep t).deriv

lemma abs_deriv_massCutoffStep_le (t : ℝ) :
    |deriv massCutoffStep t| ≤ smoothTransitionDerivBound := by
  rw [deriv_massCutoffStep_eq]
  exact abs_deriv_smoothTransition_le (t - 1)

lemma deriv_massCutoffStep_eq_zero_of_eq_one {t : ℝ} (ht : massCutoffStep t = 1) :
    deriv massCutoffStep t = 0 := by
  have hmax : IsLocalMax massCutoffStep t :=
    IsMaxOn.isLocalMax (s := Set.univ) (fun u _ => by rw [ht]; exact (massCutoffStep_mem_Icc u).2)
      Filter.univ_mem
  exact hmax.deriv_eq_zero

lemma exists_deriv_massCutoffStep_lip :
    ∃ L_st2 : ℝ, 0 ≤ L_st2 ∧ ∀ t₁ t₂ : ℝ,
      |deriv massCutoffStep t₁ - deriv massCutoffStep t₂| ≤ L_st2 * |t₁ - t₂| := by
  have hcd2 : ContDiff ℝ 2 massCutoffStep := massCutoffStep_contDiff (n := 2)
  have hfd1 : ContDiff ℝ 1 (fderiv ℝ massCutoffStep) := hcd2.fderiv_right (by decide)
  have hd_eq : deriv massCutoffStep = fun t => fderiv ℝ massCutoffStep t 1 := funext fun t =>
    (((hcd2.differentiable (by decide) t).hasFDerivAt).hasDerivAt).deriv
  have hd_c1 : ContDiff ℝ 1 (deriv massCutoffStep) := by
    rw [hd_eq]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp hfd1
  have hd_fd_cont : Continuous (fderiv ℝ (deriv massCutoffStep)) := hd_c1.continuous_fderiv (by decide)
  have hd_zero_lt : ∀ t : ℝ, t < 1 → fderiv ℝ (deriv massCutoffStep) t = 0 := fun t ht => by
    have hev : deriv massCutoffStep =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with u hu
      simp only [Set.mem_Iio] at hu
      rw [deriv_massCutoffStep_eq]
      exact deriv_smoothTransition_zero_of_lt_zero (by linarith)
    rw [hev.fderiv_eq, fderiv_const_apply (0 : ℝ)]
  have hd_zero_gt : ∀ t : ℝ, 2 < t → fderiv ℝ (deriv massCutoffStep) t = 0 := fun t ht => by
    have hev : deriv massCutoffStep =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      simp only [Set.mem_Ioi] at hu
      rw [deriv_massCutoffStep_eq]
      exact deriv_smoothTransition_zero_of_one_lt (by linarith)
    rw [hev.fderiv_eq, fderiv_const_apply (0 : ℝ)]
  obtain ⟨L₀, hL₀⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hd_fd_cont.norm.continuousOn
  refine ⟨max L₀ 0, le_max_right _ _, fun t₁ t₂ => ?_⟩
  have hbd : ∀ t : ℝ, ‖fderiv ℝ (deriv massCutoffStep) t‖ ≤ max L₀ 0 := fun t => by
    by_cases h1 : t < 1
    · rw [hd_zero_lt t h1, norm_zero]; exact le_max_right _ _
    · by_cases h2 : 2 < t
      · rw [hd_zero_gt t h2, norm_zero]; exact le_max_right _ _
      · have hmem : t ∈ Set.Icc (1 : ℝ) 2 := ⟨not_lt.1 h1, not_lt.1 h2⟩
        have hle : ‖fderiv ℝ (deriv massCutoffStep) t‖ ≤ L₀ := by
          simpa [Real.norm_of_nonneg (norm_nonneg _)] using hL₀ t hmem
        exact hle.trans (le_max_left _ _)
  have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun t _ => hd_c1.differentiable (by decide) t) (fun t _ => hbd t)
    (Set.mem_univ t₂) (Set.mem_univ t₁)
  simpa [Real.norm_eq_abs] using hmvt

private lemma abs_mul3_sub_le {a₁ a₀ b₁ b₀ c₁ c₀ B_a B_b B_c : ℝ}
    (ha : |a₁| ≤ B_a) (hb : |b₁| ≤ B_b) (hb₀ : |b₀| ≤ B_b) (hc₀ : |c₀| ≤ B_c)
    (hBa : 0 ≤ B_a) (hBb : 0 ≤ B_b) (_hBc : 0 ≤ B_c) :
    |a₁ * b₁ * c₁ - a₀ * b₀ * c₀| ≤
      |a₁ - a₀| * B_b * B_c + B_a * |b₁ - b₀| * B_c + B_a * B_b * |c₁ - c₀| := by
  have hsplit : a₁ * b₁ * c₁ - a₀ * b₀ * c₀ =
      (a₁ - a₀) * b₀ * c₀ + a₁ * (b₁ - b₀) * c₀ + a₁ * b₁ * (c₁ - c₀) := by ring
  rw [hsplit]
  have h1 : |(a₁ - a₀) * b₀ * c₀| ≤ |a₁ - a₀| * B_b * B_c := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hb₀ (abs_nonneg _)) hc₀ (abs_nonneg _)
      (mul_nonneg (abs_nonneg _) hBb)
  have h2 : |a₁ * (b₁ - b₀) * c₀| ≤ B_a * |b₁ - b₀| * B_c := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_right ha (abs_nonneg _)) hc₀ (abs_nonneg _)
      (mul_nonneg hBa (abs_nonneg _))
  have h3 : |a₁ * b₁ * (c₁ - c₀)| ≤ B_a * B_b * |c₁ - c₀| := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul ha hb (abs_nonneg _) hBa) (abs_nonneg _)
  have ht1 := abs_add_le ((a₁ - a₀) * b₀ * c₀ + a₁ * (b₁ - b₀) * c₀) (a₁ * b₁ * (c₁ - c₀))
  have ht2 := abs_add_le ((a₁ - a₀) * b₀ * c₀) (a₁ * (b₁ - b₀) * c₀)
  linarith

private lemma massCutoff_shift_deriv_lip_1d
    {W M W' M' : ℝ → ℝ} {W_star Mw_star F_max B_W' B_M' L_W' L_M' L_st2 : ℝ}
    (hWs : 0 < W_star) (hMws : 0 < Mw_star) (hFmax : 0 < F_max)
    (hBW' : 0 ≤ B_W') (hBM' : 0 ≤ B_M') (_hLW' : 0 ≤ L_W') (_hLM' : 0 ≤ L_M') (hLst2 : 0 ≤ L_st2)
    (hst2_lip : ∀ t₁ t₂ : ℝ, |deriv massCutoffStep t₁ - deriv massCutoffStep t₂| ≤ L_st2 * |t₁ - t₂|)
    (hW_d : ∀ t ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt W (W' t) t)
    (hM_d : ∀ t ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt M (M' t) t)
    (hW'_b : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |W' t| ≤ B_W')
    (hM'_b : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |M' t| ≤ B_M')
    (hW'_l : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |W' t - W' 0| ≤ L_W' * |t|)
    (hM'_l : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |M' t - M' 0| ≤ L_M' * |t|) :
    let f : ℝ → ℝ := fun t => F_max * (1 - massCutoffSigma 2 W_star Mw_star (W t) (M t))
    let f' : ℝ → ℝ := fun t =>
      -F_max * (deriv massCutoffStep (W t / (2 * W_star)) / (2 * W_star) * W' t *
          massCutoffStep (M t / (2 * Mw_star)) +
        massCutoffStep (W t / (2 * W_star)) *
          (deriv massCutoffStep (M t / (2 * Mw_star)) / (2 * Mw_star)) * M' t)
    let B_st : ℝ := smoothTransitionDerivBound
    let B_f' : ℝ := F_max * ((B_st / (2 * W_star)) * B_W' + (B_st / (2 * Mw_star)) * B_M')
    let L_f' : ℝ := F_max * (
      ((L_st2 * B_W' / (2 * W_star) ^ 2) * B_W' * 1 + (B_st / (2 * W_star)) * L_W' * 1 +
        (B_st / (2 * W_star)) * B_W' * (B_st * B_M' / (2 * Mw_star))) +
      ((B_st * B_W' / (2 * W_star)) * (B_st / (2 * Mw_star)) * B_M' +
        1 * (L_st2 * B_M' / (2 * Mw_star) ^ 2) * B_M' + 1 * (B_st / (2 * Mw_star)) * L_M'))
    (∀ t ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt f (f' t) t) ∧
    (∀ t ∈ Set.Icc (-1 : ℝ) 1, |f' t| ≤ B_f') ∧
    (∀ t ∈ Set.Icc (-1 : ℝ) 1, |f' t - f' 0| ≤ L_f' * |t|) := by
  intro f f' B_st B_f' L_f'
  have hBst_nn : 0 ≤ B_st := smoothTransitionDerivBound_pos.le
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have hd1 : HasDerivAt (fun u => massCutoffStep (W u / (2 * W_star)))
        (deriv massCutoffStep (W t / (2 * W_star)) * (W' t / (2 * W_star))) t :=
      (((massCutoffStep_contDiff (n := 1)).differentiable (by decide) _).hasDerivAt).comp t
        ((hW_d t ht).div_const (2 * W_star))
    have hd2 : HasDerivAt (fun u => massCutoffStep (M u / (2 * Mw_star)))
        (deriv massCutoffStep (M t / (2 * Mw_star)) * (M' t / (2 * Mw_star))) t :=
      (((massCutoffStep_contDiff (n := 1)).differentiable (by decide) _).hasDerivAt).comp t
        ((hM_d t ht).div_const (2 * Mw_star))
    have hmul := ((hasDerivAt_const t (1 : ℝ)).sub (hd1.mul hd2)).const_mul F_max
    exact hmul.congr_deriv (by dsimp only [f']; ring)
  · dsimp only [f']
    rw [abs_mul, abs_neg, abs_of_pos hFmax]
    have ht1 : |deriv massCutoffStep (W t / (2 * W_star)) / (2 * W_star) * W' t *
          massCutoffStep (M t / (2 * Mw_star))| ≤ (B_st / (2 * W_star)) * B_W' := by
      rw [abs_mul, abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * W_star),
        abs_of_nonneg (massCutoffStep_mem_Icc _).1]
      have h1 := div_le_div_of_nonneg_right (abs_deriv_massCutoffStep_le (W t / (2 * W_star)))
        (by positivity : 0 ≤ 2 * W_star)
      have h2 := mul_le_mul h1 (hW'_b t ht) (abs_nonneg _) (by positivity)
      exact (mul_le_mul h2 (massCutoffStep_mem_Icc _).2 (massCutoffStep_mem_Icc _).1 (by positivity)).trans_eq (mul_one _)
    have ht2 : |massCutoffStep (W t / (2 * W_star)) *
          (deriv massCutoffStep (M t / (2 * Mw_star)) / (2 * Mw_star)) * M' t| ≤
        (B_st / (2 * Mw_star)) * B_M' := by
      rw [abs_mul, abs_mul, abs_of_nonneg (massCutoffStep_mem_Icc _).1,
        abs_div, abs_of_pos (by positivity : 0 < 2 * Mw_star)]
      have h1 := div_le_div_of_nonneg_right (abs_deriv_massCutoffStep_le (M t / (2 * Mw_star)))
        (by positivity : 0 ≤ 2 * Mw_star)
      have h2 := (mul_le_mul (massCutoffStep_mem_Icc (W t / (2 * W_star))).2 h1 (by positivity) zero_le_one).trans_eq (one_mul _)
      exact mul_le_mul h2 (hM'_b t ht) (abs_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ht1 ht2)) hFmax.le
  · have hu_in : ∀ u ∈ Set.uIcc (0 : ℝ) t, u ∈ Set.Icc (-1 : ℝ) 1 := fun u hu => by
      rcases Set.mem_uIcc.1 hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hW_diff : |W t - W 0| ≤ B_W' * |t| := by
      have hmvt := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := W) (f' := W') (C := B_W')
        (fun u hu => (hW_d u (hu_in u hu)).hasDerivWithinAt)
        (fun u hu => by rw [Real.norm_eq_abs]; exact hW'_b u (hu_in u hu))
        Set.left_mem_uIcc Set.right_mem_uIcc
      simpa only [sub_zero, Real.norm_eq_abs] using hmvt
    have hM_diff : |M t - M 0| ≤ B_M' * |t| := by
      have hmvt := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := M) (f' := M') (C := B_M')
        (fun u hu => (hM_d u (hu_in u hu)).hasDerivWithinAt)
        (fun u hu => by rw [Real.norm_eq_abs]; exact hM'_b u (hu_in u hu))
        Set.left_mem_uIcc Set.right_mem_uIcc
      simpa only [sub_zero, Real.norm_eq_abs] using hmvt
    have hσ_lip : ∀ x y : ℝ, |massCutoffStep x - massCutoffStep y| ≤ B_st * |x - y| := fun x y => by
      have hmvt := convex_univ.norm_image_sub_le_of_norm_deriv_le
        (fun u _ => (massCutoffStep_contDiff (n := 1)).differentiable (by decide) u)
        (fun u _ => by rw [Real.norm_eq_abs]; exact abs_deriv_massCutoffStep_le u)
        (Set.mem_univ y) (Set.mem_univ x)
      simpa only [Real.norm_eq_abs] using hmvt
    set w1 := W t / (2 * W_star); set w0 := W 0 / (2 * W_star)
    set m1 := M t / (2 * Mw_star); set m0 := M 0 / (2 * Mw_star)
    have hw_diff : |w1 - w0| ≤ (B_W' / (2 * W_star)) * |t| := by
      dsimp only [w1, w0]; rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2 * W_star)]
      calc _ ≤ (B_W' * |t|) / (2 * W_star) := div_le_div_of_nonneg_right hW_diff (by positivity)
        _ = (B_W' / (2 * W_star)) * |t| := by ring
    have hm_diff : |m1 - m0| ≤ (B_M' / (2 * Mw_star)) * |t| := by
      dsimp only [m1, m0]; rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2 * Mw_star)]
      calc _ ≤ (B_M' * |t|) / (2 * Mw_star) := div_le_div_of_nonneg_right hM_diff (by positivity)
        _ = (B_M' / (2 * Mw_star)) * |t| := by ring
    have ht1 : |deriv massCutoffStep w1 / (2 * W_star) * W' t * massCutoffStep m1 -
          deriv massCutoffStep w0 / (2 * W_star) * W' 0 * massCutoffStep m0| ≤
        ((L_st2 * B_W' / (2 * W_star) ^ 2) * B_W' * 1 + (B_st / (2 * W_star)) * L_W' * 1 +
          (B_st / (2 * W_star)) * B_W' * (B_st * B_M' / (2 * Mw_star))) * |t| := by
      have h3 := abs_mul3_sub_le
        (a₁ := deriv massCutoffStep w1 / (2 * W_star)) (a₀ := deriv massCutoffStep w0 / (2 * W_star))
        (b₁ := W' t) (b₀ := W' 0) (c₁ := massCutoffStep m1) (c₀ := massCutoffStep m0)
        (B_a := B_st / (2 * W_star)) (B_b := B_W') (B_c := 1)
        (by rw [abs_div, abs_of_pos (by positivity : 0 < 2 * W_star)]; exact div_le_div_of_nonneg_right (abs_deriv_massCutoffStep_le _) (by positivity))
        (hW'_b t ht) (hW'_b 0 ⟨by norm_num, by norm_num⟩)
        (by rw [abs_of_nonneg (massCutoffStep_mem_Icc _).1]; exact (massCutoffStep_mem_Icc _).2)
        (by positivity) hBW' zero_le_one
      have hda : |deriv massCutoffStep w1 / (2 * W_star) - deriv massCutoffStep w0 / (2 * W_star)| ≤
          (L_st2 * B_W' / (2 * W_star) ^ 2) * |t| := by
        rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2 * W_star)]
        calc _ ≤ (L_st2 * ((B_W' / (2 * W_star)) * |t|)) / (2 * W_star) :=
              div_le_div_of_nonneg_right ((hst2_lip w1 w0).trans (mul_le_mul_of_nonneg_left hw_diff hLst2)) (by positivity)
          _ = (L_st2 * B_W' / (2 * W_star) ^ 2) * |t| := by ring
      have hdb := hW'_l t ht
      have hdc : |massCutoffStep m1 - massCutoffStep m0| ≤ (B_st * B_M' / (2 * Mw_star)) * |t| :=
        (hσ_lip m1 m0).trans ((mul_le_mul_of_nonneg_left hm_diff hBst_nn).trans_eq (by ring))
      have p1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hda hBW') zero_le_one
      have p2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdb (by positivity : 0 ≤ B_st / (2 * W_star))) zero_le_one
      have p3 := mul_le_mul_of_nonneg_left hdc (by positivity : 0 ≤ B_st / (2 * W_star) * B_W')
      linarith
    have ht2 : |massCutoffStep w1 * (deriv massCutoffStep m1 / (2 * Mw_star)) * M' t -
          massCutoffStep w0 * (deriv massCutoffStep m0 / (2 * Mw_star)) * M' 0| ≤
        ((B_st * B_W' / (2 * W_star)) * (B_st / (2 * Mw_star)) * B_M' +
          1 * (L_st2 * B_M' / (2 * Mw_star) ^ 2) * B_M' + 1 * (B_st / (2 * Mw_star)) * L_M') * |t| := by
      have h3 := abs_mul3_sub_le
        (a₁ := massCutoffStep w1) (a₀ := massCutoffStep w0)
        (b₁ := deriv massCutoffStep m1 / (2 * Mw_star)) (b₀ := deriv massCutoffStep m0 / (2 * Mw_star))
        (c₁ := M' t) (c₀ := M' 0)
        (B_a := 1) (B_b := B_st / (2 * Mw_star)) (B_c := B_M')
        (by rw [abs_of_nonneg (massCutoffStep_mem_Icc _).1]; exact (massCutoffStep_mem_Icc _).2)
        (by rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Mw_star)]; exact div_le_div_of_nonneg_right (abs_deriv_massCutoffStep_le _) (by positivity))
        (by rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Mw_star)]; exact div_le_div_of_nonneg_right (abs_deriv_massCutoffStep_le _) (by positivity))
        (hM'_b 0 ⟨by norm_num, by norm_num⟩)
        zero_le_one (by positivity) hBM'
      have hda : |massCutoffStep w1 - massCutoffStep w0| ≤ (B_st * B_W' / (2 * W_star)) * |t| :=
        (hσ_lip w1 w0).trans ((mul_le_mul_of_nonneg_left hw_diff hBst_nn).trans_eq (by ring))
      have hdb : |deriv massCutoffStep m1 / (2 * Mw_star) - deriv massCutoffStep m0 / (2 * Mw_star)| ≤
          (L_st2 * B_M' / (2 * Mw_star) ^ 2) * |t| := by
        rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2 * Mw_star)]
        calc _ ≤ (L_st2 * ((B_M' / (2 * Mw_star)) * |t|)) / (2 * Mw_star) :=
              div_le_div_of_nonneg_right ((hst2_lip m1 m0).trans (mul_le_mul_of_nonneg_left hm_diff hLst2)) (by positivity)
          _ = (L_st2 * B_M' / (2 * Mw_star) ^ 2) * |t| := by ring
      have hdc := hM'_l t ht
      have p1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hda (by positivity : 0 ≤ B_st / (2 * Mw_star))) hBM'
      have p2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdb zero_le_one) hBM'
      have p3 := mul_le_mul_of_nonneg_left hdc (by positivity : 0 ≤ 1 * (B_st / (2 * Mw_star)))
      linarith
    have hdiff_eq : f' t - f' 0 =
        (-F_max) * ((deriv massCutoffStep w1 / (2 * W_star) * W' t * massCutoffStep m1 -
            deriv massCutoffStep w0 / (2 * W_star) * W' 0 * massCutoffStep m0) +
          (massCutoffStep w1 * (deriv massCutoffStep m1 / (2 * Mw_star)) * M' t -
            massCutoffStep w0 * (deriv massCutoffStep m0 / (2 * Mw_star)) * M' 0)) := by
      dsimp only [f', w1, w0, m1, m0]; ring
    rw [hdiff_eq, abs_mul, abs_neg, abs_of_pos hFmax]
    have hsum := (abs_add_le _ _).trans (add_le_add ht1 ht2)
    have hmul := mul_le_mul_of_nonneg_left hsum hFmax.le
    refine hmul.trans_eq ?_; dsimp only [L_f']; ring

/-! #### 4.2 Polymorphic & Concrete Calculus for `coreLocatorMass` (`W_ms`) and `levelKappaMass` (`M`) -/

private lemma continuous_uncurry_left' {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X → Y → Z} (hf : Continuous (fun p : X × Y => f p.1 p.2)) (y : Y) :
    Continuous (fun x => f x y) :=
  hf.comp (continuous_id.prodMk continuous_const)

private lemma continuous_uncurry_right' {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X → Y → Z} (hf : Continuous (fun p : X × Y => f p.1 p.2)) (x : X) :
    Continuous (fun y => f x y) :=
  hf.comp (continuous_const.prodMk continuous_id)

private lemma continuous_add_uncurry_left' {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {f : Vec3 → Y → Z} (hf : Continuous (fun p : Vec3 × Y => f p.1 p.2)) (x : Vec3) (y : Y) :
    Continuous (fun Z : Vec3 => f (Z + x) y) :=
  hf.comp ((continuous_id.add continuous_const).prodMk continuous_const)

private lemma continuous_add_uncurry_right' {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {f : Vec3 → Y → Z} (hf : Continuous (fun p : Vec3 × Y => f p.1 p.2)) (Z : Vec3) :
    Continuous (fun p : Vec3 × Y => f (Z + p.1) p.2) :=
  hf.comp ((continuous_const.add continuous_fst).prodMk continuous_snd)

private lemma continuous_comp_diag_poly {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X → Y → Z} {g : Y → X}
    (hf : Continuous (fun p : X × Y => f p.1 p.2)) (hg : Continuous g) :
    Continuous (fun y : Y => f (g y) y) :=
  hf.comp (hg.prodMk continuous_id)

private lemma continuous_comp_clm_poly {E_R : Type}
    [NormedAddCommGroup E_R] [NormedSpace ℝ E_R]
    {L : E_R → (Vec3 →L[ℝ] ℝ)} {M : E_R → (E_R →L[ℝ] Vec3)}
    (hL : Continuous L) (hM : Continuous M) :
    Continuous (fun A : E_R => (L A).comp (M A)) :=
  hL.clm_comp hM

private lemma hasFDerivAt_prod_comp_diag_poly {E_R : Type}
    [NormedAddCommGroup E_R] [NormedSpace ℝ E_R]
    {M₂ : Vec3 → E_R → ℝ} {X_c : E_R → Vec3}
    {Lx : Vec3 →L[ℝ] ℝ} {LA : E_R →L[ℝ] ℝ} {A : E_R}
    (hM₂ : HasFDerivAt (fun q : Vec3 × E_R => M₂ q.1 q.2)
      (Lx.comp (ContinuousLinearMap.fst ℝ Vec3 E_R) +
        LA.comp (ContinuousLinearMap.snd ℝ Vec3 E_R)) (X_c A, A))
    (hXc : DifferentiableAt ℝ X_c A) :
    HasFDerivAt (fun B => M₂ (X_c B) B) (Lx.comp (fderiv ℝ X_c A) + LA) A := by
  have hp : HasFDerivAt (fun B : E_R => (X_c B, B))
      ((fderiv ℝ X_c A).prod (ContinuousLinearMap.id ℝ E_R)) A :=
    hXc.hasFDerivAt.prodMk (hasFDerivAt_id A)
  have hcomp : HasFDerivAt ((fun q : Vec3 × E_R => M₂ q.1 q.2) ∘ fun B => (X_c B, B))
      ((Lx.comp (ContinuousLinearMap.fst ℝ Vec3 E_R) +
        LA.comp (ContinuousLinearMap.snd ℝ Vec3 E_R)).comp
          ((fderiv ℝ X_c A).prod (ContinuousLinearMap.id ℝ E_R))) A :=
    HasFDerivAt.comp A hM₂ hp
  have heq : (Lx.comp (ContinuousLinearMap.fst ℝ Vec3 E_R) +
      LA.comp (ContinuousLinearMap.snd ℝ Vec3 E_R)).comp
        ((fderiv ℝ X_c A).prod (ContinuousLinearMap.id ℝ E_R)) =
      Lx.comp (fderiv ℝ X_c A) + LA := by
    ext v; simp
  rw [heq] at hcomp
  exact hcomp

private lemma hasFDerivAt_massCutoffStep_div_poly {E_R : Type}
    [NormedAddCommGroup E_R] [NormedSpace ℝ E_R]
    {g : E_R → ℝ} {c : ℝ} {A : E_R} (hg : DifferentiableAt ℝ g A) :
    HasFDerivAt (fun B => massCutoffStep (g B / c))
      ((deriv massCutoffStep (g A / c) / c) • fderiv ℝ g A) A := by
  have h1 : HasDerivAt massCutoffStep (deriv massCutoffStep (g A / c)) (g A / c) :=
    ((massCutoffStep_contDiff (n := 1)).differentiable (by decide) _).hasDerivAt
  have h2 : HasFDerivAt (fun B => g B / c) (c⁻¹ • fderiv ℝ g A) A := by
    have hcm := hg.hasFDerivAt.const_mul c⁻¹
    have hfn : (fun B => c⁻¹ * g B) = fun B => g B / c := funext fun B => by rw [div_eq_inv_mul]
    rwa [hfn] at hcm
  have hc := h1.comp_hasFDerivAt A h2
  have heq : deriv massCutoffStep (g A / c) • (c⁻¹ • fderiv ℝ g A) =
      (deriv massCutoffStep (g A / c) / c) • fderiv ℝ g A := by
    ext v; simp [div_eq_mul_inv]; ring
  rwa [heq] at hc

private lemma hasFDerivAt_massCutoff_combo_poly {E_R : Type}
    [NormedAddCommGroup E_R] [NormedSpace ℝ E_R]
    {W M : E_R → ℝ} {k W_star Mw_star F_max : ℝ} {A : E_R}
    (hW : DifferentiableAt ℝ W A) (hM : DifferentiableAt ℝ M A) :
    HasFDerivAt (fun B => F_max * (1 - massCutoffSigma k W_star Mw_star (W B) (M B)))
      ((-F_max) • (massCutoffStep (W A / (k * W_star)) •
          ((deriv massCutoffStep (M A / (k * Mw_star)) / (k * Mw_star)) • fderiv ℝ M A) +
        massCutoffStep (M A / (k * Mw_star)) •
          ((deriv massCutoffStep (W A / (k * W_star)) / (k * W_star)) • fderiv ℝ W A))) A := by
  have hdW := hasFDerivAt_massCutoffStep_div_poly (c := k * W_star) hW
  have hdM := hasFDerivAt_massCutoffStep_div_poly (c := k * Mw_star) hM
  have hmul := ((hasFDerivAt_const (1 : ℝ) A).sub (hdW.mul hdM)).const_mul F_max
  have heq : F_max • ((0 : E_R →L[ℝ] ℝ) -
      (massCutoffStep (W A / (k * W_star)) •
          ((deriv massCutoffStep (M A / (k * Mw_star)) / (k * Mw_star)) • fderiv ℝ M A) +
        massCutoffStep (M A / (k * Mw_star)) •
          ((deriv massCutoffStep (W A / (k * W_star)) / (k * W_star)) • fderiv ℝ W A))) =
      (-F_max) • (massCutoffStep (W A / (k * W_star)) •
          ((deriv massCutoffStep (M A / (k * Mw_star)) / (k * Mw_star)) • fderiv ℝ M A) +
        massCutoffStep (M A / (k * Mw_star)) •
          ((deriv massCutoffStep (W A / (k * W_star)) / (k * W_star)) • fderiv ℝ W A)) := by
    ext v; simp [neg_smul]; ring
  rw [heq] at hmul
  exact hmul

private lemma fderiv_massCutoff_combo_zero_poly {E_R : Type}
    [NormedAddCommGroup E_R] [NormedSpace ℝ E_R]
    {W M : E_R → ℝ} {k W_star Mw_star F_max : ℝ} {A : E_R}
    (hW : DifferentiableAt ℝ W A) (hM : DifferentiableAt ℝ M A)
    (hdW0 : deriv massCutoffStep (W A / (k * W_star)) = 0)
    (hdM0 : deriv massCutoffStep (M A / (k * Mw_star)) = 0) :
    fderiv ℝ (fun B => F_max * (1 - massCutoffSigma k W_star Mw_star (W B) (M B))) A = 0 := by
  rw [(hasFDerivAt_massCutoff_combo_poly hW hM).fderiv, hdW0, hdM0,
    zero_div, zero_div, zero_smul, zero_smul, smul_zero, smul_zero, add_zero, smul_zero]

private lemma norm_fderiv_massCutoff_combo_le_poly {E_R : Type}
    [NormedAddCommGroup E_R] [NormedSpace ℝ E_R]
    {W M : E_R → ℝ} {k W_star Mw_star F_max M_W M_M : ℝ} {A : E_R}
    (hkW : 0 < k * W_star) (hkM : 0 < k * Mw_star) (hFmax : 0 < F_max)
    (hW : DifferentiableAt ℝ W A) (hM : DifferentiableAt ℝ M A)
    (hW_bd : ‖fderiv ℝ W A‖ ≤ M_W) (hM_bd : ‖fderiv ℝ M A‖ ≤ M_M) :
    ‖fderiv ℝ (fun B => F_max * (1 - massCutoffSigma k W_star Mw_star (W B) (M B))) A‖ ≤
      F_max * ((smoothTransitionDerivBound / (k * W_star)) * M_W +
        (smoothTransitionDerivBound / (k * Mw_star)) * M_M) := by
  have hBst_nn : 0 ≤ smoothTransitionDerivBound := smoothTransitionDerivBound_pos.le
  rw [(hasFDerivAt_massCutoff_combo_poly hW hM).fderiv, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos hFmax]
  have ht1 : ‖massCutoffStep (W A / (k * W_star)) •
        ((deriv massCutoffStep (M A / (k * Mw_star)) / (k * Mw_star)) • fderiv ℝ M A)‖ ≤
      (smoothTransitionDerivBound / (k * Mw_star)) * M_M := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (massCutoffStep_mem_Icc _).1,
      Real.norm_eq_abs, abs_div, abs_of_pos hkM]
    have h1 := div_le_div_of_nonneg_right (abs_deriv_massCutoffStep_le (M A / (k * Mw_star))) hkM.le
    have h2 := mul_le_mul h1 hM_bd (norm_nonneg _) (div_nonneg hBst_nn hkM.le)
    exact (mul_le_mul (massCutoffStep_mem_Icc _).2 h2
      (mul_nonneg (div_nonneg (abs_nonneg _) hkM.le) (norm_nonneg _)) zero_le_one).trans_eq (one_mul _)
  have ht2 : ‖massCutoffStep (M A / (k * Mw_star)) •
        ((deriv massCutoffStep (W A / (k * W_star)) / (k * W_star)) • fderiv ℝ W A)‖ ≤
      (smoothTransitionDerivBound / (k * W_star)) * M_W := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (massCutoffStep_mem_Icc _).1,
      Real.norm_eq_abs, abs_div, abs_of_pos hkW]
    have h1 := div_le_div_of_nonneg_right (abs_deriv_massCutoffStep_le (W A / (k * W_star))) hkW.le
    have h2 := mul_le_mul h1 hW_bd (norm_nonneg _) (div_nonneg hBst_nn hkW.le)
    exact (mul_le_mul (massCutoffStep_mem_Icc _).2 h2
      (mul_nonneg (div_nonneg (abs_nonneg _) hkW.le) (norm_nonneg _)) zero_le_one).trans_eq (one_mul _)
  have hsum := (norm_add_le _ _).trans (add_le_add ht1 ht2)
  exact (mul_le_mul_of_nonneg_left hsum hFmax.le).trans_eq (by ring)

private lemma hasFDerivAt_weighted_integral_poly {E_R : Type}
    [NormedAddCommGroup E_R] [InnerProductSpace ℝ E_R] [CompleteSpace E_R]
    {r M_v M_w : ℝ} (hMw : 0 ≤ M_w)
    {φ : Vec3 → E_R → ℝ} {v_φ : Vec3 → E_R → E_R}
    (hφ_cont : ∀ A, Continuous (fun Y => φ Y A))
    (hφ_fd : ∀ Y A, HasFDerivAt (fun B => φ Y B) (innerSL ℝ (v_φ Y A)) A)
    (hv_cont_Y : ∀ A, Continuous (fun Y => v_φ Y A))
    (hv_bd : ∀ Y A, ‖v_φ Y A‖ ≤ M_v)
    (x : Vec3) (A : E_R)
    {w : Vec3 → ℝ} (hw_c : Continuous w)
    (hw_s : ∀ Y, Y ∉ Metric.closedBall x r → w Y = 0)
    (hw_b : ∀ Y ∈ Metric.closedBall x r, |w Y| ≤ M_w) :
    HasFDerivAt (fun B : E_R => ∫ Y : Vec3, w Y * φ Y B)
      (innerSL ℝ (∫ Y : Vec3, (w Y) • v_φ Y A)) A := by
  set Bx : Set Vec3 := Metric.closedBall x r
  have hBx_fin : volume Bx ≠ ⊤ := (measure_closedBall_lt_top (x := x) (r := r)).ne
  have h1 := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (F := fun B Y => w Y * φ Y B)
    (F' := fun B Y => (w Y) • innerSL ℝ (v_φ Y B))
    (x₀ := A) (s := Metric.ball A 1) (bound := Bx.indicator (fun _ => M_w * M_v))
    (Metric.ball_mem_nhds A zero_lt_one)
    (Eventually.of_forall fun B => (hw_c.mul (hφ_cont B)).aestronglyMeasurable)
    (by
      have hio : IntegrableOn (fun Y => w Y * φ Y A) Bx volume :=
        (hw_c.mul (hφ_cont A)).continuousOn.integrableOn_compact (isCompact_closedBall x r)
      have heq : (fun Y => w Y * φ Y A) = Bx.indicator (fun Y => w Y * φ Y A) := by
        funext Y; by_cases hY : Y ∈ Bx
        · rw [Set.indicator_of_mem hY]
        · rw [Set.indicator_of_notMem hY, hw_s Y hY, zero_mul]
      rw [heq]; exact hio.integrable_indicator measurableSet_closedBall)
    ((hw_c.smul ((InnerProductSpace.toDual ℝ E_R).continuous.comp (hv_cont_Y A))).aestronglyMeasurable)
    (ae_of_all _ fun Y B _ => by
      by_cases hY : Y ∈ Bx
      · rw [Set.indicator_of_mem hY, norm_smul, Real.norm_eq_abs,
          show ‖innerSL ℝ (v_φ Y B)‖ = ‖v_φ Y B‖ from (InnerProductSpace.toDual ℝ E_R).norm_map _]
        exact mul_le_mul (hw_b Y hY) (hv_bd Y B) (norm_nonneg _) hMw
      · rw [Set.indicator_of_notMem hY, hw_s Y hY, zero_smul, norm_zero])
    ((integrableOn_const hBx_fin).integrable_indicator measurableSet_closedBall)
    (ae_of_all _ fun Y B _ => (hφ_fd Y B).const_mul (w Y))
  have hint_v : Integrable (fun Y : Vec3 => (w Y) • v_φ Y A) volume := by
    have hio : IntegrableOn (fun Y => (w Y) • v_φ Y A) Bx volume :=
      (hw_c.smul (hv_cont_Y A)).continuousOn.integrableOn_compact (isCompact_closedBall x r)
    have heq : (fun Y => (w Y) • v_φ Y A) = Bx.indicator (fun Y => (w Y) • v_φ Y A) := by
      funext Y; by_cases hY : Y ∈ Bx
      · rw [Set.indicator_of_mem hY]
      · rw [Set.indicator_of_notMem hY, hw_s Y hY, zero_smul]
    rw [heq]; exact hio.integrable_indicator measurableSet_closedBall
  have hcomm := (innerSL ℝ : E_R →L[ℝ] (E_R →L[ℝ] ℝ)).integral_comp_comm hint_v
  have heq_f : (∫ Y : Vec3, (w Y) • innerSL ℝ (v_φ Y A)) =
      innerSL ℝ (∫ Y : Vec3, (w Y) • v_φ Y A) := by
    rw [← hcomm]
    exact integral_congr_ae (Eventually.of_forall fun Y =>
      (map_smul (innerSL ℝ : E_R →L[ℝ] (E_R →L[ℝ] ℝ)) (w Y) (v_φ Y A)).symm)
  rwa [heq_f] at h1

private lemma continuous_setIntegral_normed_poly {X F : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {B : Set Vec3} (hB_fin : volume B ≠ ⊤)
    {G : X → Vec3 → F} {C : ℝ}
    (hG_meas : ∀ a, AEStronglyMeasurable (G a) (volume.restrict B))
    (hG_bd : ∀ a, ∀ᵐ y ∂volume.restrict B, ‖G a y‖ ≤ C)
    (hG_cont : ∀ᵐ y ∂volume.restrict B, Continuous (fun a => G a y)) :
    Continuous (fun a => ∫ y in B, G a y) :=
  continuous_of_dominated hG_meas hG_bd (integrableOn_const hB_fin) hG_cont

private lemma continuous_shift_smul_integral_poly {Y F : Type*} [TopologicalSpace Y]
    [FirstCountableTopology Y] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {B : Set Vec3} (hB_fin : volume B ≠ ⊤)
    {α : Vec3 → Y → ℝ} {β : Vec3 → F} {C : ℝ}
    (hα : Continuous (fun p : Vec3 × Y => α p.1 p.2))
    (hβ : Continuous β)
    (hbd : ∀ (p : Vec3 × Y) (Z : Vec3), ‖α (Z + p.1) p.2 • β Z‖ ≤ C) :
    Continuous (fun p : Vec3 × Y => ∫ Z in B, α (Z + p.1) p.2 • β Z) :=
  continuous_setIntegral_normed_poly hB_fin (C := C)
    (fun p => ((continuous_add_uncurry_left' hα p.1 p.2).smul hβ).aestronglyMeasurable)
    (fun p => Eventually.of_forall fun Z => hbd p Z)
    (Eventually.of_forall fun Z =>
      (continuous_add_uncurry_right' hα Z).smul (continuous_const (y := β Z)))

private lemma continuous_shift_smul_right_integral_poly {Y F : Type*} [TopologicalSpace Y]
    [FirstCountableTopology Y] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {B : Set Vec3} (hB_fin : volume B ≠ ⊤)
    {β : Vec3 → ℝ} {α : Vec3 → Y → F} {C : ℝ}
    (hβ : Continuous β)
    (hα : Continuous (fun p : Vec3 × Y => α p.1 p.2))
    (hbd : ∀ (p : Vec3 × Y) (Z : Vec3), ‖β Z • α (Z + p.1) p.2‖ ≤ C) :
    Continuous (fun p : Vec3 × Y => ∫ Z in B, β Z • α (Z + p.1) p.2) :=
  continuous_setIntegral_normed_poly hB_fin (C := C)
    (fun p => (hβ.smul (continuous_add_uncurry_left' hα p.1 p.2)).aestronglyMeasurable)
    (fun p => Eventually.of_forall fun Z => hbd p Z)
    (Eventually.of_forall fun Z =>
      (continuous_const (y := β Z)).smul (continuous_add_uncurry_right' hα Z))

private lemma continuous_rieszGrad_poly' {E_R : Type}
    [NormedAddCommGroup E_R] [InnerProductSpace ℝ E_R] [CompleteSpace E_R]
    {Θ : E_R → ℝ} (hΘ : ContDiff ℝ 1 Θ) :
    Continuous (rieszGrad Θ) :=
  (InnerProductSpace.toDual ℝ E_R).symm.continuous.comp
    (hΘ.continuous_fderiv (by decide : (1 : WithTop ℕ∞) ≠ 0))

private lemma clm_eq_of_selfAdjoint_re_inner_eq' {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T₁ T₂ : H →L[ℂ] H} (h1 : T₁.adjoint = T₁) (h2 : T₂.adjoint = T₂)
    (heq : ∀ ψ : H, (⟪ψ, T₁ ψ⟫_ℂ).re = (⟪ψ, T₂ ψ⟫_ℂ).re) : T₁ = T₂ := by
  set T : H →L[ℂ] H := T₁ - T₂
  have hT_sa : T.adjoint = T := by dsimp only [T]; rw [map_sub, h1, h2]
  have hT_zero : ∀ ψ : H, ⟪ψ, T ψ⟫_ℂ = 0 := fun ψ => by
    have hre : (⟪ψ, T ψ⟫_ℂ).re = 0 := by
      dsimp only [T]; rw [sub_apply, inner_sub_right, Complex.sub_re, heq ψ, sub_self]
    have him : (⟪ψ, T ψ⟫_ℂ).im = 0 := by
      have hconj : starRingEnd ℂ ⟪ψ, T ψ⟫_ℂ = ⟪ψ, T ψ⟫_ℂ := by
        rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right, hT_sa]
      have hci := congrArg Complex.im hconj
      simp only [Complex.conj_im] at hci; linarith
    exact Complex.ext hre him
  have hT_all : ∀ u v : H, ⟪u, T v⟫_ℂ = 0 := fun u v => by
    have hpol : ⟪u + v, T (u + v)⟫_ℂ - ⟪u - v, T (u - v)⟫_ℂ -
        Complex.I * ⟪u + Complex.I • v, T (u + Complex.I • v)⟫_ℂ +
        Complex.I * ⟪u - Complex.I • v, T (u - Complex.I • v)⟫_ℂ = 4 * ⟪u, T v⟫_ℂ := by
      simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right,
        inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
      ring_nf; simp only [Complex.I_sq]; ring
    rw [hT_zero (u + v), hT_zero (u - v), hT_zero (u + Complex.I • v), hT_zero (u - Complex.I • v)] at hpol
    have h4 : (4 : ℂ) * ⟪u, T v⟫_ℂ = 0 := by linear_combination -hpol
    exact (mul_eq_zero.1 h4).resolve_left (by norm_num)
  have hT0 : T = 0 := ContinuousLinearMap.ext fun v =>
    ext_inner_left ℂ fun u => by rw [hT_all u v, zero_apply, inner_zero_right]
  exact sub_eq_zero.1 hT0

private lemma smooth_cutoff_shift_integral_deriv_and_lip'
    {g : Vec3 → ℝ} {φM : Vec3 → RealFieldL2 → ℝ}
    {r_W M₁ L₁ M_φ : ℝ}
    (hM₁ : 0 ≤ M₁) (hL₁ : 0 ≤ L₁)
    (hg_c1 : ContDiff ℝ 1 g)
    (hg_supp : ∀ Y : Vec3, r_W < ‖Y‖ → g Y = 0)
    (hg_grad_bd : ∀ Y : Vec3, ‖fderiv ℝ g Y‖ ≤ M₁)
    (hg_grad_lip : ∀ Y Y' : Vec3, ‖fderiv ℝ g Y - fderiv ℝ g Y'‖ ≤ L₁ * ‖Y - Y'‖)
    (hφ_cont : ∀ A, Continuous (fun Y => φM Y A))
    (hφ_range : ∀ Y A, 0 ≤ φM Y A ∧ φM Y A ≤ M_φ)
    (j : Fin 3) :
    let e_j : Vec3 := EuclideanSpace.single j (1 : ℝ)
    let B₁ : Set Vec3 := Metric.closedBall (0 : Vec3) (r_W + 1)
    let F : ℝ → RealFieldL2 → ℝ := fun t A => ∫ Z : Vec3, g (Z + t • e_j) * φM Z A
    let F' : ℝ → RealFieldL2 → ℝ := fun t A =>
      ∫ Z : Vec3, (fderiv ℝ g (Z + t • e_j) e_j) * φM Z A
    (∀ (A : RealFieldL2) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
      HasDerivAt (fun s => F s A) (F' t A) t) ∧
    (∀ (t : ℝ) (A : RealFieldL2), t ∈ Set.Icc (-1 : ℝ) 1 →
      |F' t A| ≤ M₁ * M_φ * volume.real B₁) ∧
    (∀ (t : ℝ) (A : RealFieldL2), t ∈ Set.Icc (-1 : ℝ) 1 →
      |F' t A - F' 0 A| ≤ (L₁ * M_φ * volume.real B₁) * |t|) := by
  intro e_j B₁ F F'
  have hej_norm : ‖e_j‖ = 1 := by simp [e_j, EuclideanSpace.single, PiLp.norm_single]
  have hB₁_meas : MeasurableSet B₁ := measurableSet_closedBall
  have hB₁_comp : IsCompact B₁ := isCompact_closedBall (0 : Vec3) (r_W + 1)
  have houtside : ∀ (t : ℝ) (Z : Vec3), |t| ≤ 1 → Z ∉ B₁ → r_W < ‖Z + t • e_j‖ := by
    intro t Z ht hZ
    have hZgt : r_W + 1 < ‖Z‖ := by simpa [B₁, Metric.mem_closedBall, dist_zero_right] using hZ
    have htri : ‖Z‖ ≤ ‖Z + t • e_j‖ + ‖t • e_j‖ := by
      have := norm_sub_le (Z + t • e_j) (t • e_j); simpa using this
    rw [norm_smul, Real.norm_eq_abs, hej_norm, mul_one] at htri; linarith
  have hdg_zero_out : ∀ (t : ℝ) (Z : Vec3), |t| ≤ 1 → Z ∉ B₁ → fderiv ℝ g (Z + t • e_j) = 0 := by
    intro t Z ht hZ
    have hev : g =ᶠ[𝓝 (Z + t • e_j)] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (houtside t Z ht hZ)] with Y hY
      exact hg_supp Y hY
    rw [hev.fderiv_eq, fderiv_const_apply]
  have hF'_eq_B₁ : ∀ (t : ℝ) (A : RealFieldL2), |t| ≤ 1 →
      F' t A = ∫ Z in B₁, (fderiv ℝ g (Z + t • e_j) e_j) * φM Z A := fun t A ht => by
    dsimp only [F']; rw [← integral_indicator hB₁_meas]
    congr 1; funext Z
    by_cases hZ : Z ∈ B₁
    · rw [Set.indicator_of_mem hZ]
    · rw [Set.indicator_of_notMem hZ, hdg_zero_out t Z ht hZ, zero_apply, zero_mul]
  have hdg_cont : Continuous (fun Y : Vec3 => fderiv ℝ g Y e_j) :=
    ((ContinuousLinearMap.apply ℝ ℝ e_j).continuous).comp
      (hg_c1.continuous_fderiv (by decide : (1 : WithTop ℕ∞) ≠ 0))
  have hderiv_all : ∀ (A : RealFieldL2) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
      HasDerivAt (fun s => F s A) (F' t A) t := fun A t ht => by
    set B₂ : Set Vec3 := Metric.closedBall (0 : Vec3) (r_W + 2)
    have hB₂_meas : MeasurableSet B₂ := measurableSet_closedBall
    have hB₂_comp : IsCompact B₂ := isCompact_closedBall (0 : Vec3) (r_W + 2)
    have hF_B₂ : ∀ s ∈ Metric.ball t 1, F s A = ∫ Z in B₂, g (Z + s • e_j) * φM Z A := fun s hs => by
      have hs_abs : |s| ≤ 2 := by
        have h1 : |s - t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
        have h2 : |t| ≤ 1 := abs_le.2 ht
        linarith [abs_sub_abs_le_abs_sub s t]
      dsimp only [F]; rw [← integral_indicator hB₂_meas]
      congr 1; funext Z
      by_cases hZ : Z ∈ B₂
      · rw [Set.indicator_of_mem hZ]
      · rw [Set.indicator_of_notMem hZ]
        have hZgt : r_W + 2 < ‖Z‖ := by simpa [B₂, Metric.mem_closedBall, dist_zero_right] using hZ
        have htri : ‖Z‖ ≤ ‖Z + s • e_j‖ + ‖s • e_j‖ := by
          have := norm_sub_le (Z + s • e_j) (s • e_j); simpa using this
        rw [norm_smul, Real.norm_eq_abs, hej_norm, mul_one] at htri
        rw [hg_supp _ (by linarith), zero_mul]
    have hF'_B₂ : F' t A = ∫ Z in B₂, (fderiv ℝ g (Z + t • e_j) e_j) * φM Z A := by
      have ht_abs : |t| ≤ 1 := abs_le.2 ht
      dsimp only [F']; rw [← integral_indicator hB₂_meas]
      congr 1; funext Z
      by_cases hZ : Z ∈ B₂
      · rw [Set.indicator_of_mem hZ]
      · rw [Set.indicator_of_notMem hZ]
        have hZnot1 : Z ∉ B₁ := fun h1 => hZ (Metric.closedBall_subset_closedBall (by linarith) h1)
        rw [hdg_zero_out t Z ht_abs hZnot1, zero_apply, zero_mul]
    have hcont_g : ∀ s : ℝ, Continuous (fun Z : Vec3 => g (Z + s • e_j) * φM Z A) := fun s =>
      (hg_c1.continuous.comp (continuous_id.add (continuous_const (y := s • e_j)))).mul (hφ_cont A)
    have hcont_dg : ∀ s : ℝ, Continuous (fun Z : Vec3 => (fderiv ℝ g (Z + s • e_j) e_j) * φM Z A) := fun s =>
      (hdg_cont.comp (continuous_id.add (continuous_const (y := s • e_j)))).mul (hφ_cont A)
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict B₂)
      (F := fun s Z => g (Z + s • e_j) * φM Z A)
      (F' := fun s Z => (fderiv ℝ g (Z + s • e_j) e_j) * φM Z A)
      (bound := fun _ => M₁ * M_φ)
      (s := Metric.ball t 1) (Metric.ball_mem_nhds t zero_lt_one)
      (Eventually.of_forall fun s => (hcont_g s).aestronglyMeasurable)
      ((hcont_g t).continuousOn.integrableOn_compact hB₂_comp)
      (hcont_dg t).aestronglyMeasurable
      (ae_of_all _ fun Z s _ => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_range Z A).1]
        have h1 : |fderiv ℝ g (Z + s • e_j) e_j| ≤ M₁ := by
          calc |fderiv ℝ g (Z + s • e_j) e_j|
              = ‖fderiv ℝ g (Z + s • e_j) e_j‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖fderiv ℝ g (Z + s • e_j)‖ * ‖e_j‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ M₁ * 1 := by rw [hej_norm]; exact mul_le_mul_of_nonneg_right (hg_grad_bd _) zero_le_one
            _ = M₁ := mul_one M₁
        exact mul_le_mul h1 (hφ_range Z A).2 (hφ_range Z A).1 hM₁)
      ((continuousOn_const (c := M₁ * M_φ)).integrableOn_compact hB₂_comp)
      (ae_of_all _ fun Z s _ => by
        have hline : HasDerivAt (fun r : ℝ => Z + r • e_j) e_j s := by
          have h1 := (hasDerivAt_const s Z).add ((hasDerivAt_id s).smul_const e_j)
          rw [zero_add, one_smul] at h1; exact h1
        exact (((hg_c1.differentiable (by decide) _).hasFDerivAt).comp_hasDerivAt s hline).mul_const (φM Z A))
    rw [hF'_B₂]
    exact hres.2.congr_of_eventuallyEq (Filter.eventually_of_mem (Metric.ball_mem_nhds t zero_lt_one) hF_B₂)
  refine ⟨hderiv_all, fun t A ht => ?_, fun t A ht => ?_⟩
  · rw [hF'_eq_B₁ t A (abs_le.2 ht)]
    have hcont_dg_t : Continuous (fun Z : Vec3 => (fderiv ℝ g (Z + t • e_j) e_j) * φM Z A) :=
      (hdg_cont.comp (continuous_id.add (continuous_const (y := t • e_j)))).mul (hφ_cont A)
    calc |∫ Z in B₁, (fderiv ℝ g (Z + t • e_j) e_j) * φM Z A|
        ≤ ∫ Z in B₁, ‖(fderiv ℝ g (Z + t • e_j) e_j) * φM Z A‖ := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ _Z in B₁, (M₁ * M_φ) := by
          refine setIntegral_mono_on (hcont_dg_t.norm.continuousOn.integrableOn_compact hB₁_comp)
            ((continuousOn_const (c := M₁ * M_φ)).integrableOn_compact hB₁_comp) hB₁_meas fun Z _ => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_range Z A).1]
          have h1 : |fderiv ℝ g (Z + t • e_j) e_j| ≤ M₁ := by
            calc |fderiv ℝ g (Z + t • e_j) e_j|
                = ‖fderiv ℝ g (Z + t • e_j) e_j‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖fderiv ℝ g (Z + t • e_j)‖ * ‖e_j‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ M₁ * 1 := by rw [hej_norm]; exact mul_le_mul_of_nonneg_right (hg_grad_bd _) zero_le_one
              _ = M₁ := mul_one M₁
          exact mul_le_mul h1 (hφ_range Z A).2 (hφ_range Z A).1 hM₁
      _ = M₁ * M_φ * volume.real B₁ := by rw [setIntegral_const, smul_eq_mul]; ring
  · rw [hF'_eq_B₁ t A (abs_le.2 ht), hF'_eq_B₁ 0 A (by norm_num)]
    have hint_t : IntegrableOn (fun Z => (fderiv ℝ g (Z + t • e_j) e_j) * φM Z A) B₁ volume :=
      ((hdg_cont.comp (continuous_id.add (continuous_const (y := t • e_j)))).mul (hφ_cont A)).continuousOn.integrableOn_compact hB₁_comp
    have hint_0 : IntegrableOn (fun Z => (fderiv ℝ g (Z + (0 : ℝ) • e_j) e_j) * φM Z A) B₁ volume :=
      ((hdg_cont.comp (continuous_id.add (continuous_const (y := (0 : ℝ) • e_j)))).mul (hφ_cont A)).continuousOn.integrableOn_compact hB₁_comp
    rw [← integral_sub hint_t hint_0]
    calc |∫ Z in B₁, ((fderiv ℝ g (Z + t • e_j) e_j) * φM Z A -
            (fderiv ℝ g (Z + (0 : ℝ) • e_j) e_j) * φM Z A)|
        ≤ ∫ Z in B₁, ‖(fderiv ℝ g (Z + t • e_j) e_j) * φM Z A -
            (fderiv ℝ g (Z + (0 : ℝ) • e_j) e_j) * φM Z A‖ := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ _Z in B₁, (L₁ * |t| * M_φ) := by
          refine setIntegral_mono_on (hint_t.sub hint_0).norm
            ((continuousOn_const (c := L₁ * |t| * M_φ)).integrableOn_compact hB₁_comp) hB₁_meas fun Z _ => ?_
          rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_range Z A).1]
          have h1 : |fderiv ℝ g (Z + t • e_j) e_j - fderiv ℝ g (Z + (0 : ℝ) • e_j) e_j| ≤ L₁ * |t| := by
            calc |fderiv ℝ g (Z + t • e_j) e_j - fderiv ℝ g (Z + (0 : ℝ) • e_j) e_j|
                = ‖(fderiv ℝ g (Z + t • e_j) - fderiv ℝ g (Z + (0 : ℝ) • e_j)) e_j‖ := by
                  rw [sub_apply, Real.norm_eq_abs]
              _ ≤ ‖fderiv ℝ g (Z + t • e_j) - fderiv ℝ g (Z + (0 : ℝ) • e_j)‖ * ‖e_j‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ (L₁ * ‖(Z + t • e_j) - (Z + (0 : ℝ) • e_j)‖) * 1 := by
                  rw [hej_norm]; exact mul_le_mul_of_nonneg_right (hg_grad_lip _ _) zero_le_one
              _ = L₁ * |t| := by
                  rw [mul_one, show (Z + t • e_j) - (Z + (0 : ℝ) • e_j) = t • e_j by simp,
                    norm_smul, Real.norm_eq_abs, hej_norm, mul_one]
          exact mul_le_mul h1 (hφ_range Z A).2 (hφ_range Z A).1 (mul_nonneg hL₁ (abs_nonneg _))
      _ = (L₁ * M_φ * volume.real B₁) * |t| := by rw [setIntegral_const, smul_eq_mul]; ring

/-- Concrete `C¹`, locality, and uniform gradient norm bound for
`W_ms A := coreLocatorMass (coreWindow r_W w) (coreWeight P τ b_θ g_s R_c M₀) A`. -/
private lemma concrete_coreLocatorMass_contDiff1_and_loc {s : ℝ} (P : BlockProj s)
    {τ b_θ g_s R_c M₀ r_W w R_loc : ℝ}
    (hτ : 0 < τ) (hbθ : 0 < b_θ) (hgs : 0 < g_s) (hRc : 0 < R_c) (hM₀ : 0 < M₀)
    (hw : 0 < w) (hw_lt : w < r_W)
    (hRloc : r_W + R_c + Real.sqrt 3 * (b_θ + s) ≤ R_loc) :
    let χ_W := coreWindow r_W w
    let φM := coreWeight P τ b_θ g_s R_c M₀
    let W_ms : RealFieldL2 → ℝ := coreLocatorMass χ_W φM
    let M_v : ℝ := Real.sqrt (2 * Real.exp 1 ^ 2 + 2 * Real.exp (4 * M₀) *
        (smoothTransitionDerivBound / M₀) ^ 2) *
      (Real.sqrt (chiDerivConst / g_s ^ 2) * Real.sqrt (2 * τ / (Real.exp 1 * b_θ ^ 3)))
    let V_rW : ℝ := volume.real (Metric.closedBall (0 : Vec3) r_W)
    ContDiff ℝ 1 W_ms ∧
    DependsOnBall R_loc W_ms ∧
    (∀ A : RealFieldL2, ‖rieszGrad W_ms A‖ ≤ M_v * V_rW) := by
  intro χ_W φM W_ms M_v V_rW
  have hχ_c0 : Continuous χ_W := (coreWindow_contDiff hw hw_lt (n := 0)).continuous
  have hφ_c : Continuous (fun p : Vec3 × RealFieldL2 => φM p.1 p.2) :=
    (phiWeight_contDiff M₀ (n := 0)).continuous.comp (continuous_coreBallMass_prod P hτ hbθ g_s R_c)
  have hφ_cont : ∀ A, Continuous (fun Y => φM Y A) := fun A => continuous_uncurry_left' hφ_c A
  have hv_c : Continuous (fun p : Vec3 × RealFieldL2 => coreWeightGrad P τ b_θ g_s R_c M₀ p.1 p.2) :=
    continuous_coreWeightGrad_prod P hτ hbθ hgs R_c M₀
  let W_grad : RealFieldL2 → RealFieldL2 := fun A =>
    ∫ Y : Vec3, (χ_W Y) • coreWeightGrad P τ b_θ g_s R_c M₀ Y A
  have hW_fd : ∀ A : RealFieldL2, HasFDerivAt W_ms (innerSL ℝ (W_grad A)) A := fun A =>
    hasFDerivAt_weighted_integral_poly (E_R := RealFieldL2) (r := r_W) (M_v := M_v) (M_w := 1)
      zero_le_one hφ_cont
      (fun Y B => hasFDerivAt_coreWeight P hτ hbθ hgs R_c M₀ Y B)
      (fun B => continuous_uncurry_left' hv_c B)
      (fun Y B => norm_coreWeightGrad_le P hτ hbθ hgs hRc hM₀ Y B)
      (0 : Vec3) A hχ_c0
      (fun Y hY => coreWindow_eq_zero hw (by
        have : r_W < ‖Y‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hY
        exact this.le))
      (fun Y _ => by rw [abs_of_nonneg (coreWindow_mem_Icc r_W w Y).1]; exact (coreWindow_mem_Icc r_W w Y).2)
  set BrW : Set Vec3 := Metric.closedBall (0 : Vec3) r_W
  have hW_grad_eq : ∀ A : RealFieldL2, W_grad A =
      ∫ Y in BrW, (χ_W Y) • coreWeightGrad P τ b_θ g_s R_c M₀ Y A := fun A => by
    dsimp only [W_grad]; rw [← integral_indicator measurableSet_closedBall]
    congr 1; funext Y
    by_cases hY : Y ∈ BrW
    · rw [Set.indicator_of_mem hY]
    · rw [Set.indicator_of_notMem hY]
      have hgt : r_W < ‖Y‖ := by simpa [BrW, Metric.mem_closedBall, dist_zero_right] using hY
      dsimp only [χ_W]; rw [coreWindow_eq_zero hw hgt.le, zero_smul]
  have hW_grad_cont : Continuous W_grad := by
    have heq : W_grad = fun A => ∫ Y in BrW, (χ_W Y) • coreWeightGrad P τ b_θ g_s R_c M₀ Y A :=
      funext hW_grad_eq
    rw [heq]
    exact continuous_setIntegral_normed_poly (measure_closedBall_lt_top (x := (0 : Vec3)) (r := r_W)).ne
      (C := M_v)
      (fun A => (hχ_c0.smul (continuous_uncurry_left' hv_c A)).aestronglyMeasurable)
      (fun A => Eventually.of_forall fun Y => by
        rw [norm_smul, Real.norm_of_nonneg (coreWindow_mem_Icc r_W w Y).1]
        exact (mul_le_mul (coreWindow_mem_Icc r_W w Y).2
          (norm_coreWeightGrad_le P hτ hbθ hgs hRc hM₀ Y A) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      (Eventually.of_forall fun Y => (continuous_const (y := χ_W Y)).smul (continuous_uncurry_right' hv_c Y))
  have hW_c1 : ContDiff ℝ 1 W_ms :=
    contDiff_one_iff_fderiv.2 ⟨fun A => (hW_fd A).differentiableAt, by
      have heq : fderiv ℝ W_ms = fun A => innerSL ℝ (W_grad A) := funext fun A => (hW_fd A).fderiv
      rw [heq]
      exact (InnerProductSpace.toDual ℝ RealFieldL2).continuous.comp hW_grad_cont⟩
  have hW_grad_bd : ∀ A : RealFieldL2, ‖rieszGrad W_ms A‖ ≤ M_v * V_rW := fun A => by
    rw [norm_rieszGrad, (hW_fd A).fderiv,
      show ‖innerSL ℝ (W_grad A)‖ = ‖W_grad A‖ from (InnerProductSpace.toDual ℝ RealFieldL2).norm_map _,
      hW_grad_eq A]
    have hcont_Y : Continuous (fun Y : Vec3 => (χ_W Y) • coreWeightGrad P τ b_θ g_s R_c M₀ Y A) :=
      hχ_c0.smul (continuous_uncurry_left' hv_c A)
    calc ‖∫ Y in BrW, (χ_W Y) • coreWeightGrad P τ b_θ g_s R_c M₀ Y A‖
        ≤ ∫ Y in BrW, ‖(χ_W Y) • coreWeightGrad P τ b_θ g_s R_c M₀ Y A‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _Y in BrW, M_v := setIntegral_mono_on
          (hcont_Y.norm.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
          (integrableOn_const (measure_closedBall_lt_top (x := (0 : Vec3)) (r := r_W)).ne)
          measurableSet_closedBall fun Y _ => by
            rw [norm_smul, Real.norm_of_nonneg (coreWindow_mem_Icc r_W w Y).1]
            exact (mul_le_mul (coreWindow_mem_Icc r_W w Y).2
              (norm_coreWeightGrad_le P hτ hbθ hgs hRc hM₀ Y A) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = M_v * V_rW := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hW_loc : DependsOnBall R_loc W_ms := fun A B hAB => by
    have hpt : ∀ Y : Vec3, χ_W Y * φM Y A = χ_W Y * φM Y B := fun Y => by
      by_cases hY : ‖Y‖ ≤ r_W
      · congr 1
        unfold φM coreWeight coreBallMass
        congr 2
        refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
        have hy_le : ‖y‖ ≤ r_W + R_c := by
          have hdist : ‖y - Y‖ < R_c := by simpa [Metric.mem_ball, dist_eq_norm] using hy
          calc ‖y‖ = ‖Y + (y - Y)‖ := by abel_nf
            _ ≤ ‖Y‖ + ‖y - Y‖ := norm_add_le _ _
            _ ≤ r_W + R_c := by linarith
        have hR1 : ‖y‖ + Real.sqrt 3 * (b_θ + s) ≤ R_loc := by linarith
        unfold depInd; congr 1
        exact (dependsOnBall_mono hR1 (P.dependsOnBall_localFieldLevel τ hbθ.le y)) A B hAB
      · dsimp only [χ_W]; rw [coreWindow_eq_zero hw (not_le.1 hY).le, zero_mul, zero_mul]
    unfold W_ms coreLocatorMass; simp_rw [hpt]
  exact ⟨hW_c1, hW_loc, hW_grad_bd⟩

/-- Concrete `C^{1,1}` translation-shift calculus and vanishing off `Γ'_R` for
`W_ms A := coreLocatorMass (coreWindow r_W w) (coreWeight P τ b_θ g_s R_c M₀) A`. -/
private lemma concrete_coreLocatorMass_shift_calculus {s : ℝ} (P : BlockProj s)
    (g_s : ℝ) {τ b_θ R_c M₀ r_W w : ℝ}
    (hτ : 0 < τ) (hbθ : 0 < b_θ) (hRc : 0 < R_c) (hM₀ : 0 < M₀)
    (hw : 0 < w) (hw_lt : w < r_W) :
    let χ_W := coreWindow r_W w
    let φM := coreWeight P τ b_θ g_s R_c M₀
    let W_ms : RealFieldL2 → ℝ := coreLocatorMass χ_W φM
    let e_v : Fin 3 → Vec3 := fun j => EuclideanSpace.single j (1 : ℝ)
    let W'_t : Fin 3 → ℝ → RealFieldL2 → ℝ := fun j t A =>
      ∫ Z : Vec3, (fderiv ℝ χ_W (Z + t • e_v j) (e_v j)) * φM Z A
    let V_rW1 : ℝ := volume.real (Metric.closedBall (0 : Vec3) (r_W + 1))
    let B_W' : ℝ := (smoothTransitionDerivBound / w) * Real.exp 1 * V_rW1
    let Γ'_R : Set RealFieldL2 := {A | ∃ y : Vec3,
      r_W - w - R_c ≤ ‖y‖ ∧ ‖y‖ ≤ r_W + R_c ∧ 0 < depInd P τ b_θ g_s y A}
    (∀ (j : Fin 3) (A : RealFieldL2) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
      HasDerivAt (fun u => W_ms (fieldTranslate (u • e_v j) A)) (W'_t j t A) t) ∧
    (∀ (j : Fin 3) (t : ℝ) (A : RealFieldL2), t ∈ Set.Icc (-1 : ℝ) 1 →
      |W'_t j t A| ≤ B_W') ∧
    (∃ L_W' : ℝ, 0 ≤ L_W' ∧ ∀ (j : Fin 3) (A : RealFieldL2) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
      |W'_t j t A - W'_t j 0 A| ≤ L_W' * |t|) ∧
    (∀ A ∉ Γ'_R, ∀ j : Fin 3, W'_t j 0 A = 0) := by
  intro χ_W φM W_ms e_v W'_t V_rW1 B_W' Γ'_R
  have hrW : 0 < r_W := hw.trans hw_lt
  have hφ_c : Continuous (fun p : Vec3 × RealFieldL2 => φM p.1 p.2) :=
    (phiWeight_contDiff M₀ (n := 0)).continuous.comp (continuous_coreBallMass_prod P hτ hbθ g_s R_c)
  have hφ_cont : ∀ A, Continuous (fun Y => φM Y A) := fun A => continuous_uncurry_left' hφ_c A
  obtain ⟨_, L_χ1, _, hLχ1, _, hχ_lip⟩ := exists_fderiv_bound_and_lip_of_contDiff2_compactSupport hrW
    (coreWindow_contDiff hw hw_lt (n := 2)) (fun Y hY => coreWindow_eq_zero hw hY.le)
  have hshift_eq : ∀ (j : Fin 3) (u : ℝ) (A : RealFieldL2),
      W_ms (fieldTranslate (u • e_v j) A) = ∫ Z : Vec3, χ_W (Z + u • e_v j) * φM Z A := fun j u A => by
    unfold W_ms coreLocatorMass
    have htr : (fun Y : Vec3 => χ_W Y * φM Y (fieldTranslate (u • e_v j) A)) =
        fun Y => χ_W Y * φM (Y - u • e_v j) A := funext fun Y => by
      dsimp only [φM]; rw [coreWeight_translate P τ b_θ g_s R_c M₀ Y (u • e_v j) A]
    rw [htr, ← MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure Vec3))
      (fun Y : Vec3 => χ_W Y * φM (Y - u • e_v j) A) (u • e_v j)]
    exact integral_congr_ae (Eventually.of_forall fun Z => by dsimp only; rw [add_sub_cancel_right])
  have hsc : ∀ j : Fin 3,
      (∀ (A : RealFieldL2) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
        HasDerivAt (fun u => ∫ Z : Vec3, χ_W (Z + u • e_v j) * φM Z A) (W'_t j t A) t) ∧
      (∀ (t : ℝ) (A : RealFieldL2), t ∈ Set.Icc (-1 : ℝ) 1 → |W'_t j t A| ≤ B_W') ∧
      (∀ (t : ℝ) (A : RealFieldL2), t ∈ Set.Icc (-1 : ℝ) 1 →
        |W'_t j t A - W'_t j 0 A| ≤ (L_χ1 * Real.exp 1 * V_rW1) * |t|) := fun j =>
    smooth_cutoff_shift_integral_deriv_and_lip'
      (div_nonneg smoothTransitionDerivBound_pos.le hw.le) hLχ1
      (coreWindow_contDiff hw hw_lt (n := 1))
      (fun Y hY => coreWindow_eq_zero hw hY.le)
      (fun Y => coreWindow_fderiv_bound hw hw_lt Y)
      hχ_lip hφ_cont (fun Y A => coreWeight_range P hτ hbθ hRc Y A) j
  have hW'_zero : ∀ A ∉ Γ'_R, ∀ j : Fin 3, W'_t j 0 A = 0 := fun A hnotGR j => by
    dsimp only [W'_t]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun Z => ?_)
    change (fderiv ℝ χ_W (Z + (0 : ℝ) • e_v j) (e_v j)) * φM Z A = 0
    rw [zero_smul, add_zero]
    by_cases hlt : ‖Z‖ < r_W - w
    · have hev : χ_W =ᶠ[𝓝 Z] fun _ => (1 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with Y hY
        exact coreWindow_eq_one hw hY.le
      rw [hev.fderiv_eq, fderiv_const_apply (1 : ℝ), zero_apply, zero_mul]
    · by_cases hgt : r_W < ‖Z‖
      · have hev : χ_W =ᶠ[𝓝 Z] fun _ => (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with Y hY
          exact coreWindow_eq_zero hw hY.le
        rw [hev.fderiv_eq, fderiv_const_apply (0 : ℝ), zero_apply, zero_mul]
      · push Not at hlt hgt
        have hM0 : coreBallMass P τ b_θ g_s R_c Z A = 0 := by
          unfold coreBallMass
          suffices h0 : ∫ y in Metric.ball Z R_c, depInd P τ b_θ g_s y A = 0 by rw [h0, mul_zero]
          refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
          have hdist : ‖y - Z‖ < R_c := by simpa [Metric.mem_ball, dist_eq_norm] using hy
          have hlo : r_W - w - R_c ≤ ‖y‖ := by
            have htri : ‖Z‖ ≤ ‖y‖ + ‖y - Z‖ := by
              have := norm_sub_le y (y - Z); simpa [sub_sub_cancel] using this
            linarith
          have hhi : ‖y‖ ≤ r_W + R_c := by
            have htri : ‖y‖ ≤ ‖Z‖ + ‖y - Z‖ := by
              have := norm_add_le Z (y - Z); simpa [add_sub_cancel] using this
            linarith
          have hnn : 0 ≤ depInd P τ b_θ g_s y A := (depInd_mem_Icc P τ b_θ g_s y A).1
          have hnp : ¬ (0 < depInd P τ b_θ g_s y A) := fun hpos => hnotGR ⟨y, hlo, hhi, hpos⟩
          linarith
        have hφ0 : φM Z A = 0 := by
          unfold φM coreWeight
          rw [hM0, phiWeight_eq_zero hM₀ hM₀.le]
        rw [hφ0, mul_zero]
  refine ⟨fun j A t ht => by
      have hfn : (fun u => W_ms (fieldTranslate (u • e_v j) A)) =
          fun u => ∫ Z : Vec3, χ_W (Z + u • e_v j) * φM Z A := funext fun u => hshift_eq j u A
      rw [hfn]; exact (hsc j).1 A t ht,
    fun j t A ht => (hsc j).2.1 t A ht,
    ⟨L_χ1 * Real.exp 1 * V_rW1, by have : 0 ≤ V_rW1 := ENNReal.toReal_nonneg; positivity,
      fun j A t ht => (hsc j).2.2 t A ht⟩,
    hW'_zero⟩

/-- Joint `C¹` partial derivatives and uniform operator-norm bounds for
`M₂ (x, A) := levelKappaMass (windowProfile ρ) (depInd P τ_w b g_w) b x A`. -/
private lemma concrete_levelKappaMass_partials {s : ℝ} (P : BlockProj s)
    {τ_w b g_w ρ : ℝ}
    (hτw : 0 < τ_w) (hb : 0 < b) (hgw : 0 < g_w) (hρ : 0 < ρ) :
    let d_w := depInd P τ_w b g_w
    let M₂ : Vec3 → RealFieldL2 → ℝ := fun x A => levelKappaMass (windowProfile ρ) d_w b x A
    let M_gradA : Vec3 → RealFieldL2 → RealFieldL2 := fun x A =>
      (b ^ 3)⁻¹ • ∫ Y : Vec3, (windowCutoffVec ρ (Y - x)) • depIndGrad P τ_w b g_w Y A
    let V_ρ : ℝ := volume.real (Metric.closedBall (0 : Vec3) ρ)
    let M_vd : ℝ := Real.sqrt (chiDerivConst / g_w ^ 2) *
      Real.sqrt (2 * τ_w / (Real.exp 1 * b ^ 3))
    let C_Mx : ℝ := (b ^ 3)⁻¹ * (2 * smoothTransitionDerivBound / ρ) * V_ρ
    (∀ x A, HasFDerivAt (fun z => M₂ z A) (levelKappaMassDerivX ρ d_w b x A) x) ∧
    (∀ x A, HasFDerivAt (fun B => M₂ x B) (innerSL ℝ (M_gradA x A)) A) ∧
    Continuous (fun p : Vec3 × RealFieldL2 => levelKappaMassDerivX ρ d_w b p.1 p.2) ∧
    (∀ x A, ‖levelKappaMassDerivX ρ d_w b x A‖ ≤ C_Mx) ∧
    Continuous (fun p : Vec3 × RealFieldL2 => M_gradA p.1 p.2) ∧
    (∀ x A, ‖M_gradA x A‖ ≤ (b ^ 3)⁻¹ * M_vd * V_ρ) := by
  intro d_w M₂ M_gradA V_ρ M_vd C_Mx
  have hdw_c := continuous_depInd_prod P hτw hb g_w
  have hvdw_c := continuous_depIndGrad_prod P hτw hb g_w
  have hW_c0 : Continuous (windowCutoffVec ρ) := (windowCutoffVec_contDiff hρ (n := 0)).continuous
  have hW_c1 : ContDiff ℝ 1 (windowCutoffVec ρ) := windowCutoffVec_contDiff hρ (n := 1)
  have hW_supp : ∀ v : Vec3, ρ < ‖v‖ → windowCutoffVec ρ v = 0 := fun v hv =>
    windowProfile_eq_zero hρ hv.le
  set Bρ : Set Vec3 := Metric.closedBall (0 : Vec3) ρ
  have hBρ_fin : volume Bρ ≠ ⊤ := (measure_closedBall_lt_top (x := (0 : Vec3)) (r := ρ)).ne
  have hM₂_fd_x : ∀ x A, HasFDerivAt (fun z => M₂ z A) (levelKappaMassDerivX ρ d_w b x A) x :=
    fun x A => (hasFDerivAt_levelKappaRelDisp_x hρ hb zero_lt_one
      (fun Y B => depInd_mem_Icc P τ_w b g_w Y B)
      (fun B => continuous_uncurry_left' hdw_c B) x A).1
  have hM₂_fd_A : ∀ x A, HasFDerivAt (fun B => M₂ x B) (innerSL ℝ (M_gradA x A)) A := fun x A => by
    have hbase := hasFDerivAt_weighted_integral_poly (E_R := RealFieldL2) (r := ρ) (M_v := M_vd) (M_w := 1)
      zero_le_one
      (fun B => continuous_uncurry_left' hdw_c B)
      (fun Y B => hasFDerivAt_depInd P hτw hb g_w Y B)
      (fun B => continuous_uncurry_left' hvdw_c B)
      (fun Y B => norm_depIndGrad_le P hτw hb hgw Y B)
      x A (hW_c0.comp (continuous_id.sub continuous_const))
      (fun Y hY => hW_supp _ (by simpa [Metric.mem_closedBall, dist_eq_norm] using hY))
      (fun Y _ => by
        change |windowProfile ρ ‖Y - x‖| ≤ 1
        rw [abs_of_nonneg (windowProfile_mem_Icc ρ _).1]; exact (windowProfile_mem_Icc ρ _).2)
    have hmul := hbase.const_mul (b ^ 3)⁻¹
    have hL : innerSL ℝ (M_gradA x A) = (b ^ 3)⁻¹ • innerSL ℝ (∫ Y : Vec3, (windowCutoffVec ρ (Y - x)) • depIndGrad P τ_w b g_w Y A) := by
      ext u; simp [M_gradA]
    rw [hL]; exact hmul
  have hMx_eq_Bρ : ∀ x A, levelKappaMassDerivX ρ d_w b x A =
      (-(b ^ 3)⁻¹) • ∫ Z in Bρ, (d_w (Z + x) A) • fderiv ℝ (windowCutoffVec ρ) Z := fun x A => by
    unfold levelKappaMassDerivX; congr 1
    rw [← MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure Vec3))
      (fun Y : Vec3 => (d_w Y A) • fderiv ℝ (windowCutoffVec ρ) (Y - x)) x]
    have hsub : (fun Z : Vec3 => (d_w (Z + x) A) • fderiv ℝ (windowCutoffVec ρ) (Z + x - x)) =
        fun Z => (d_w (Z + x) A) • fderiv ℝ (windowCutoffVec ρ) Z := funext fun Z => by
      rw [add_sub_cancel_right]
    rw [hsub, ← integral_indicator measurableSet_closedBall]
    congr 1; funext Z
    by_cases hZ : Z ∈ Bρ
    · rw [Set.indicator_of_mem hZ]
    · rw [Set.indicator_of_notMem hZ]
      have hgt : ρ < ‖Z‖ := by simpa [Bρ, Metric.mem_closedBall, dist_zero_right] using hZ
      have hev : windowCutoffVec ρ =ᶠ[𝓝 Z] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with w hw
        exact hW_supp w hw
      rw [hev.fderiv_eq, fderiv_const_apply (0 : ℝ), smul_zero]
  have hMx_cont : Continuous (fun p : Vec3 × RealFieldL2 => levelKappaMassDerivX ρ d_w b p.1 p.2) := by
    have heq : (fun p : Vec3 × RealFieldL2 => levelKappaMassDerivX ρ d_w b p.1 p.2) =
        fun p => (-(b ^ 3)⁻¹) • ∫ Z in Bρ, (d_w (Z + p.1) p.2) • fderiv ℝ (windowCutoffVec ρ) Z :=
      funext fun p => hMx_eq_Bρ p.1 p.2
    rw [heq]
    refine (continuous_const (y := -(b ^ 3)⁻¹)).smul
      (continuous_shift_smul_integral_poly (Y := RealFieldL2) (F := Vec3 →L[ℝ] ℝ) hBρ_fin
        (C := 2 * smoothTransitionDerivBound / ρ) hdw_c (hW_c1.continuous_fderiv (by decide))
        fun p Z => by
          rw [norm_smul, Real.norm_of_nonneg (depInd_mem_Icc P τ_w b g_w _ _).1]
          exact (mul_le_mul (depInd_mem_Icc P τ_w b g_w _ _).2 (windowCutoffVec_fderiv_bound hρ Z)
            (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hMx_bd : ∀ x A, ‖levelKappaMassDerivX ρ d_w b x A‖ ≤ C_Mx := fun x A => by
    rw [hMx_eq_Bρ x A, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.2 (pow_pos hb 3))]
    have hcont_Z : Continuous (fun Z : Vec3 => (d_w (Z + x) A) • fderiv ℝ (windowCutoffVec ρ) Z) :=
      (continuous_add_uncurry_left' hdw_c x A).smul (hW_c1.continuous_fderiv (by decide))
    have hi : ‖∫ Z in Bρ, (d_w (Z + x) A) • fderiv ℝ (windowCutoffVec ρ) Z‖ ≤
        (2 * smoothTransitionDerivBound / ρ) * V_ρ := by
      calc ‖∫ Z in Bρ, (d_w (Z + x) A) • fderiv ℝ (windowCutoffVec ρ) Z‖
          ≤ ∫ Z in Bρ, ‖(d_w (Z + x) A) • fderiv ℝ (windowCutoffVec ρ) Z‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _Z in Bρ, (2 * smoothTransitionDerivBound / ρ) := setIntegral_mono_on
            (hcont_Z.norm.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
            (integrableOn_const hBρ_fin) measurableSet_closedBall fun Z _ => by
              rw [norm_smul, Real.norm_of_nonneg (depInd_mem_Icc P τ_w b g_w _ _).1]
              exact (mul_le_mul (depInd_mem_Icc P τ_w b g_w _ _).2 (windowCutoffVec_fderiv_bound hρ Z)
                (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        _ = (2 * smoothTransitionDerivBound / ρ) * V_ρ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    calc (b ^ 3)⁻¹ * ‖∫ Z in Bρ, (d_w (Z + x) A) • fderiv ℝ (windowCutoffVec ρ) Z‖
        ≤ (b ^ 3)⁻¹ * ((2 * smoothTransitionDerivBound / ρ) * V_ρ) :=
          mul_le_mul_of_nonneg_left hi (inv_nonneg.2 (pow_nonneg hb.le 3))
      _ = C_Mx := by dsimp only [C_Mx]; ring
  have hMa_eq_Bρ : ∀ x A, M_gradA x A =
      (b ^ 3)⁻¹ • ∫ Z in Bρ, (windowCutoffVec ρ Z) • depIndGrad P τ_w b g_w (Z + x) A := fun x A => by
    dsimp only [M_gradA]; congr 1
    rw [← MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure Vec3))
      (fun Y : Vec3 => (windowCutoffVec ρ (Y - x)) • depIndGrad P τ_w b g_w Y A) x]
    have hsub : (fun Z : Vec3 => (windowCutoffVec ρ (Z + x - x)) • depIndGrad P τ_w b g_w (Z + x) A) =
        fun Z => (windowCutoffVec ρ Z) • depIndGrad P τ_w b g_w (Z + x) A := funext fun Z => by
      rw [add_sub_cancel_right]
    rw [hsub, ← integral_indicator measurableSet_closedBall]
    congr 1; funext Z
    by_cases hZ : Z ∈ Bρ
    · rw [Set.indicator_of_mem hZ]
    · rw [Set.indicator_of_notMem hZ,
        hW_supp Z (by simpa [Bρ, Metric.mem_closedBall, dist_zero_right] using hZ), zero_smul]
  have hMa_cont : Continuous (fun p : Vec3 × RealFieldL2 => M_gradA p.1 p.2) := by
    have heq : (fun p : Vec3 × RealFieldL2 => M_gradA p.1 p.2) =
        fun p => (b ^ 3)⁻¹ • ∫ Z in Bρ, (windowCutoffVec ρ Z) • depIndGrad P τ_w b g_w (Z + p.1) p.2 :=
      funext fun p => hMa_eq_Bρ p.1 p.2
    rw [heq]
    refine (continuous_const (y := (b ^ 3)⁻¹)).smul
      (continuous_shift_smul_right_integral_poly (Y := RealFieldL2) (F := RealFieldL2) hBρ_fin
        (C := M_vd) hW_c0 hvdw_c fun p Z => by
          rw [norm_smul]
          change ‖windowProfile ρ ‖Z‖‖ * ‖depIndGrad P τ_w b g_w (Z + p.1) p.2‖ ≤ M_vd
          rw [Real.norm_of_nonneg (windowProfile_mem_Icc ρ _).1]
          exact (mul_le_mul (windowProfile_mem_Icc ρ _).2 (norm_depIndGrad_le P hτw hb hgw _ _)
            (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hMa_bd : ∀ x A, ‖M_gradA x A‖ ≤ (b ^ 3)⁻¹ * M_vd * V_ρ := fun x A => by
    rw [hMa_eq_Bρ x A, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg hb.le 3))]
    have hcont_Z : Continuous (fun Z : Vec3 => (windowCutoffVec ρ Z) • depIndGrad P τ_w b g_w (Z + x) A) :=
      hW_c0.smul (continuous_add_uncurry_left' hvdw_c x A)
    have hi : ‖∫ Z in Bρ, (windowCutoffVec ρ Z) • depIndGrad P τ_w b g_w (Z + x) A‖ ≤ M_vd * V_ρ := by
      calc ‖∫ Z in Bρ, (windowCutoffVec ρ Z) • depIndGrad P τ_w b g_w (Z + x) A‖
          ≤ ∫ Z in Bρ, ‖(windowCutoffVec ρ Z) • depIndGrad P τ_w b g_w (Z + x) A‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _Z in Bρ, M_vd := setIntegral_mono_on
            (hcont_Z.norm.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
            (integrableOn_const hBρ_fin) measurableSet_closedBall fun Z _ => by
              rw [norm_smul]
              change ‖windowProfile ρ ‖Z‖‖ * ‖depIndGrad P τ_w b g_w (Z + x) A‖ ≤ M_vd
              rw [Real.norm_of_nonneg (windowProfile_mem_Icc ρ _).1]
              exact (mul_le_mul (windowProfile_mem_Icc ρ _).2 (norm_depIndGrad_le P hτw hb hgw _ _)
                (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        _ = M_vd * V_ρ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    calc (b ^ 3)⁻¹ * ‖∫ Z in Bρ, (windowCutoffVec ρ Z) • depIndGrad P τ_w b g_w (Z + x) A‖
        ≤ (b ^ 3)⁻¹ * (M_vd * V_ρ) := mul_le_mul_of_nonneg_left hi (inv_nonneg.2 (pow_nonneg hb.le 3))
      _ = (b ^ 3)⁻¹ * M_vd * V_ρ := by ring
  exact ⟨hM₂_fd_x, hM₂_fd_A, hMx_cont, hMx_bd, hMa_cont, hMa_bd⟩

/-- Concrete `C¹`, locality, and uniform gradient norm bound for
`M A := levelKappaMass (windowProfile ρ) (depInd P τ_w b g_w) b (X_c A) A`. -/
private lemma concrete_levelKappaMass_contDiff1_and_loc {s : ℝ} (P : BlockProj s)
    {τ b_θ g_s R_c M₀ r_W w a_c τ_w b g_w ρ R_loc : ℝ}
    (hτ : 0 < τ) (hbθ : 0 < b_θ) (hgs : 0 < g_s) (hRc : 0 < R_c) (hM₀ : 0 < M₀)
    (hw : 0 < w) (hw_lt : w < r_W) (hac : 0 < a_c)
    (hτw : 0 < τ_w) (hb : 0 < b) (hgw : 0 < g_w) (hρ : 0 < ρ)
    (hRloc1 : r_W + R_c + Real.sqrt 3 * (b_θ + s) ≤ R_loc)
    (hRloc2 : r_W + ρ + Real.sqrt 3 * (b + s) ≤ R_loc) :
    let χ_W := coreWindow r_W w
    let φM := coreWeight P τ b_θ g_s R_c M₀
    let X_c : RealFieldL2 → Vec3 := coreLocator χ_W φM a_c
    let d_w := depInd P τ_w b g_w
    let M_fn : RealFieldL2 → ℝ := fun A => levelKappaMass (windowProfile ρ) d_w b (X_c A) A
    let V_ρ : ℝ := volume.real (Metric.closedBall (0 : Vec3) ρ)
    let V_rW : ℝ := volume.real (Metric.closedBall (0 : Vec3) r_W)
    let M_v : ℝ := Real.sqrt (2 * Real.exp 1 ^ 2 + 2 * Real.exp (4 * M₀) *
        (smoothTransitionDerivBound / M₀) ^ 2) *
      (Real.sqrt (chiDerivConst / g_s ^ 2) * Real.sqrt (2 * τ / (Real.exp 1 * b_θ ^ 3)))
    let M_vd : ℝ := Real.sqrt (chiDerivConst / g_w ^ 2) *
      Real.sqrt (2 * τ_w / (Real.exp 1 * b ^ 3))
    let M_Xc : ℝ := (2 * r_W * 1 * M_v * V_rW) / a_c
    let C_Mx : ℝ := (b ^ 3)⁻¹ * (2 * smoothTransitionDerivBound / ρ) * V_ρ
    let M_M_grad : ℝ := (b ^ 3)⁻¹ * M_vd * V_ρ + 3 * C_Mx * M_Xc
    ContDiff ℝ 1 M_fn ∧
    DependsOnBall R_loc M_fn ∧
    (∀ A : RealFieldL2, ‖rieszGrad M_fn A‖ ≤ M_M_grad) := by
  intro χ_W φM X_c d_w M_fn V_ρ V_rW M_v M_vd M_Xc C_Mx M_M_grad
  have hrW : 0 < r_W := hw.trans hw_lt
  have hMv_nn : 0 ≤ M_v := by dsimp only [M_v]; positivity
  have hVρ_nn : 0 ≤ V_ρ := ENNReal.toReal_nonneg
  have hVrW_nn : 0 ≤ V_rW := ENNReal.toReal_nonneg
  have hMXc_nn : 0 ≤ M_Xc := by dsimp only [M_Xc]; positivity
  have hCMx_nn : 0 ≤ C_Mx := by
    have := smoothTransitionDerivBound_pos.le; dsimp only [C_Mx]; positivity
  have hφ_c : Continuous (fun p : Vec3 × RealFieldL2 => φM p.1 p.2) :=
    (phiWeight_contDiff M₀ (n := 0)).continuous.comp (continuous_coreBallMass_prod P hτ hbθ g_s R_c)
  have hφ_cont : ∀ A, Continuous (fun Y => φM Y A) := fun A => continuous_uncurry_left' hφ_c A
  have hvφ_c := continuous_coreWeightGrad_prod P hτ hbθ hgs R_c M₀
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
      (fun A => continuous_uncurry_left' hvφ_c A)
      (fun Y => continuous_uncurry_right' hvφ_c Y)
      (fun Y A => norm_coreWeightGrad_le P hτ hbθ hgs hRc hM₀ Y A)
      ν
    exact ⟨h1, h2, fun A => by rw [norm_rieszGrad]; exact h4 A⟩
  have hXc_c1_vec : ContDiff ℝ 1 X_c :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp
      (contDiff_pi.2 fun ν => (hXc_coord_info ν).1)
  have hXc_cont : Continuous X_c := hXc_c1_vec.continuous
  have hXc_bd : ∀ A : RealFieldL2, ‖X_c A‖ ≤ r_W := fun A =>
    norm_coreLocator_le hrW hac (coreWindow_contDiff hw hw_lt (n := 0)).continuous
      (fun Y => (coreWindow_mem_Icc r_W w Y).1) (fun Y hY => coreWindow_eq_zero hw hY.le)
      (fun Y B => (coreWeight_range P hτ hbθ hRc Y B).1) hφ_cont A
  obtain ⟨hM₂_fd_x, hM₂_fd_A, hMx_cont, hMx_bd, hMa_cont, hMa_bd⟩ :=
    concrete_levelKappaMass_partials P hτw hb hgw hρ
  let M₂ : Vec3 → RealFieldL2 → ℝ := fun x A => levelKappaMass (windowProfile ρ) d_w b x A
  let M_gradA : Vec3 → RealFieldL2 → RealFieldL2 := fun x A =>
    (b ^ 3)⁻¹ • ∫ Y : Vec3, (windowCutoffVec ρ (Y - x)) • depIndGrad P τ_w b g_w Y A
  have hM₂_fd : ∀ p : Vec3 × RealFieldL2,
      HasFDerivAt (fun q : Vec3 × RealFieldL2 => M₂ q.1 q.2)
        ((levelKappaMassDerivX ρ d_w b p.1 p.2).comp (ContinuousLinearMap.fst ℝ Vec3 RealFieldL2) +
         (innerSL ℝ (M_gradA p.1 p.2)).comp (ContinuousLinearMap.snd ℝ Vec3 RealFieldL2)) p :=
    fun ⟨x, A⟩ => hasFDerivAt_prod_of_partials
      (F := fun q : Vec3 × RealFieldL2 => M₂ q.1 q.2)
      (D₁ := fun q : Vec3 × RealFieldL2 => levelKappaMassDerivX ρ d_w b q.1 q.2)
      (D₂ := fun q : Vec3 × RealFieldL2 => innerSL ℝ (M_gradA q.1 q.2))
      (x₀ := x) (y₀ := A)
      (fun q => hM₂_fd_x q.1 q.2) (hM₂_fd_A x A) hMx_cont.continuousAt
  have hM_fd : ∀ A : RealFieldL2,
      HasFDerivAt M_fn
        ((levelKappaMassDerivX ρ d_w b (X_c A) A).comp (fderiv ℝ X_c A) +
          innerSL ℝ (M_gradA (X_c A) A)) A := fun A =>
    hasFDerivAt_prod_comp_diag_poly (E_R := RealFieldL2) (hM₂_fd (X_c A, A))
      (hXc_c1_vec.differentiable (by decide) A)
  have hM_c1 : ContDiff ℝ 1 M_fn :=
    contDiff_one_iff_fderiv.2 ⟨fun A => (hM_fd A).differentiableAt, by
      have heq : fderiv ℝ M_fn = fun A =>
          (levelKappaMassDerivX ρ d_w b (X_c A) A).comp (fderiv ℝ X_c A) +
            innerSL ℝ (M_gradA (X_c A) A) := funext fun A => (hM_fd A).fderiv
      rw [heq]
      have h1 : Continuous (fun A => (levelKappaMassDerivX ρ d_w b (X_c A) A).comp (fderiv ℝ X_c A)) :=
        continuous_comp_clm_poly (continuous_comp_diag_poly hMx_cont hXc_cont)
          (hXc_c1_vec.continuous_fderiv (by decide))
      have h2 : Continuous (fun A => innerSL ℝ (M_gradA (X_c A) A)) :=
        (InnerProductSpace.toDual ℝ RealFieldL2).continuous.comp
          (continuous_comp_diag_poly hMa_cont hXc_cont)
      exact h1.add h2⟩
  let e_v : Fin 3 → Vec3 := fun j => EuclideanSpace.single j (1 : ℝ)
  have hM_grad_bd : ∀ A : RealFieldL2, ‖rieszGrad M_fn A‖ ≤ M_M_grad := fun A => by
    rw [norm_rieszGrad, (hM_fd A).fderiv]
    have hXc_fderiv_le : ‖fderiv ℝ X_c A‖ ≤ 3 * M_Xc := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      have hcoord : ∀ ν : Fin 3, (fderiv ℝ X_c A v).ofLp ν =
          fderiv ℝ (fun B => (X_c B).ofLp ν) A v := fun ν => by
        have h1 := ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) ν).hasFDerivAt.comp A
          ((hXc_c1_vec.differentiable (by decide) A).hasFDerivAt)).fderiv
        exact (congrArg (fun L : RealFieldL2 →L[ℝ] ℝ => L v) h1).symm
      calc ‖fderiv ℝ X_c A v‖
          = ‖∑ ν : Fin 3, ((fderiv ℝ X_c A v).ofLp ν) • e_v ν‖ := by
            congr 1; ext ν; simp [e_v, Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
        _ ≤ ∑ ν : Fin 3, ‖((fderiv ℝ X_c A v).ofLp ν) • e_v ν‖ := norm_sum_le _ _
        _ ≤ ∑ _ν : Fin 3, (M_Xc * ‖v‖) := Finset.sum_le_sum fun ν _ => by
            rw [norm_smul, Real.norm_eq_abs, hcoord ν,
              show ‖e_v ν‖ = 1 by simp [e_v, PiLp.norm_single], mul_one]
            calc |fderiv ℝ (fun B => (X_c B).ofLp ν) A v|
                = ‖fderiv ℝ (fun B => (X_c B).ofLp ν) A v‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖fderiv ℝ (fun B => (X_c B).ofLp ν) A‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ M_Xc * ‖v‖ := mul_le_mul_of_nonneg_right
                  (by rw [← norm_rieszGrad]; exact (hXc_coord_info ν).2.2 A) (norm_nonneg _)
        _ = 3 * M_Xc * ‖v‖ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have h1 : ‖(levelKappaMassDerivX ρ d_w b (X_c A) A).comp (fderiv ℝ X_c A)‖ ≤ 3 * C_Mx * M_Xc := by
      calc ‖(levelKappaMassDerivX ρ d_w b (X_c A) A).comp (fderiv ℝ X_c A)‖
          ≤ ‖levelKappaMassDerivX ρ d_w b (X_c A) A‖ * ‖fderiv ℝ X_c A‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ C_Mx * (3 * M_Xc) := mul_le_mul (hMx_bd (X_c A) A) hXc_fderiv_le (norm_nonneg _) hCMx_nn
        _ = 3 * C_Mx * M_Xc := by ring
    have h2 : ‖innerSL ℝ (M_gradA (X_c A) A)‖ ≤ (b ^ 3)⁻¹ * M_vd * V_ρ := by
      rw [show ‖innerSL ℝ (M_gradA (X_c A) A)‖ = ‖M_gradA (X_c A) A‖ from
        (InnerProductSpace.toDual ℝ RealFieldL2).norm_map _]
      exact hMa_bd (X_c A) A
    exact (norm_add_le _ _).trans (by dsimp only [M_M_grad]; linarith)
  have hM_loc : DependsOnBall R_loc M_fn := fun A B hAB => by
    have hXc_eq : X_c A = X_c B := by
      have hφ_loc : ∀ Y : Vec3, χ_W Y * φM Y A = χ_W Y * φM Y B := fun Y => by
        by_cases hY : ‖Y‖ ≤ r_W
        · congr 1; unfold φM coreWeight coreBallMass; congr 2
          refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
          have hdist : ‖y - Y‖ < R_c := by simpa [Metric.mem_ball, dist_eq_norm] using hy
          have hy_le : ‖y‖ ≤ r_W + R_c := by
            calc ‖y‖ = ‖Y + (y - Y)‖ := by abel_nf
              _ ≤ ‖Y‖ + ‖y - Y‖ := norm_add_le _ _
              _ ≤ r_W + R_c := by linarith
          unfold depInd; congr 1
          exact (dependsOnBall_mono (by linarith) (P.dependsOnBall_localFieldLevel τ hbθ.le y)) A B hAB
        · dsimp only [χ_W]; rw [coreWindow_eq_zero hw (not_le.1 hY).le, zero_mul, zero_mul]
      dsimp only [X_c]; unfold coreLocator coreLocatorMass; simp_rw [hφ_loc]
    dsimp only [M_fn]; rw [hXc_eq]; unfold levelKappaMass; congr 1
    refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
    dsimp only
    by_cases hY : ‖Y - X_c B‖ ≤ ρ
    · congr 1
      have hYn : ‖Y‖ ≤ r_W + ρ := by
        calc ‖Y‖ = ‖X_c B + (Y - X_c B)‖ := by abel_nf
          _ ≤ ‖X_c B‖ + ‖Y - X_c B‖ := norm_add_le _ _
          _ ≤ r_W + ρ := add_le_add (hXc_bd B) hY
      unfold d_w depInd; congr 1
      exact (dependsOnBall_mono (by linarith) (P.dependsOnBall_localFieldLevel τ_w hb.le Y)) A B hAB
    · rw [windowProfile_eq_zero hρ (not_le.1 hY).le, zero_mul, zero_mul]
  exact ⟨hM_c1, hM_loc, hM_grad_bd⟩

/-- Vector-valued `C^{1,1}` translation-shift calculus for the concrete core locator `X_c`. -/
private lemma concrete_coreLocator_vec_shift_calculus {s : ℝ} (P : BlockProj s)
    (g_s : ℝ) {τ b_θ R_c M₀ r_W w a_c : ℝ}
    (hτ : 0 < τ) (hbθ : 0 < b_θ) (hRc : 0 < R_c) (hw : 0 < w) (hw_lt : w < r_W) (hac : 0 < a_c) :
    let χ_W := coreWindow r_W w
    let φM := coreWeight P τ b_θ g_s R_c M₀
    let X_c : RealFieldL2 → Vec3 := coreLocator χ_W φM a_c
    let e_v : Fin 3 → Vec3 := fun j => EuclideanSpace.single j (1 : ℝ)
    let V_rW1 : ℝ := volume.real (Metric.closedBall (0 : Vec3) (r_W + 1))
    let M_χ1 : ℝ := smoothTransitionDerivBound / w
    let B_Xc_coord : ℝ := a_c⁻¹ * ((r_W * M_χ1 + 1) * Real.exp 1 * V_rW1 +
      M_χ1 * Real.exp 1 * V_rW1 * r_W)
    let B_Xc' : ℝ := Real.sqrt 3 * B_Xc_coord
    ∃ (Xc'_t : Fin 3 → ℝ → RealFieldL2 → Vec3) (L_Xc' : ℝ),
      0 ≤ B_Xc' ∧ 0 ≤ L_Xc' ∧
      (∀ (j : Fin 3) (A : RealFieldL2) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
        HasDerivAt (fun u => X_c (fieldTranslate (u • e_v j) A)) (Xc'_t j t A) t) ∧
      (∀ (j : Fin 3) (t : ℝ) (A : RealFieldL2), t ∈ Set.Icc (-1 : ℝ) 1 →
        ‖Xc'_t j t A‖ ≤ B_Xc') ∧
      (∀ (j : Fin 3) (A : RealFieldL2) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
        ‖Xc'_t j t A - Xc'_t j 0 A‖ ≤ L_Xc' * |t|) := by
  intro χ_W φM X_c e_v V_rW1 M_χ1 B_Xc_coord B_Xc'
  have hrW : 0 < r_W := hw.trans hw_lt
  have hMχ1_nn : 0 ≤ M_χ1 := div_nonneg smoothTransitionDerivBound_pos.le hw.le
  have hφ_c : Continuous (fun p : Vec3 × RealFieldL2 => φM p.1 p.2) :=
    (phiWeight_contDiff M₀ (n := 0)).continuous.comp (continuous_coreBallMass_prod P hτ hbθ g_s R_c)
  have hφ_cont : ∀ A, Continuous (fun Y => φM Y A) := fun A => continuous_uncurry_left' hφ_c A
  have hXc_bd : ∀ A : RealFieldL2, ‖X_c A‖ ≤ r_W := fun A =>
    norm_coreLocator_le hrW hac (coreWindow_contDiff hw hw_lt (n := 0)).continuous
      (fun Y => (coreWindow_mem_Icc r_W w Y).1) (fun Y hY => coreWindow_eq_zero hw hY.le)
      (fun Y B => (coreWeight_range P hτ hbθ hRc Y B).1) hφ_cont A
  have hXc_coord_bd : ∀ (ν : Fin 3) (A : RealFieldL2), |(X_c A).ofLp ν| ≤ r_W := fun ν A =>
    ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (X_c A) ν)).trans (hXc_bd A)
  obtain ⟨_, L_χ1, _, hLχ1, _, hχ_lip⟩ := exists_fderiv_bound_and_lip_of_contDiff2_compactSupport hrW
    (coreWindow_contDiff hw hw_lt (n := 2)) (fun Y hY => coreWindow_eq_zero hw hY.le)
  have hshift_all : ∀ ν : Fin 3, ∃ (Xc'_ν : Fin 3 → ℝ → RealFieldL2 → ℝ) (M₂_ν : ℝ),
      0 ≤ B_Xc_coord ∧ 0 ≤ M₂_ν ∧
      (∀ (j : Fin 3) (A : RealFieldL2) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
        HasDerivAt (fun u => (X_c (fieldTranslate (u • e_v j) A)).ofLp ν) (Xc'_ν j t A) t) ∧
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
      hφ_cont ν (hXc_coord_bd ν)
  choose Xc'_ν M₂_ν hBXc_nn hM₂ν_nn hXc'_deriv hXc'_bd hXc'_lip using hshift_all
  let Xc'_t : Fin 3 → ℝ → RealFieldL2 → Vec3 := fun j t A =>
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun ν => Xc'_ν ν j t A)
  set L_Xc' : ℝ := Real.sqrt 3 * (M₂_ν 0 + M₂_ν 1 + M₂_ν 2)
  have hBXc'_nn : 0 ≤ B_Xc' := mul_nonneg (Real.sqrt_nonneg 3) (hBXc_nn 0)
  have hLXc'_nn : 0 ≤ L_Xc' :=
    mul_nonneg (Real.sqrt_nonneg 3) (add_nonneg (add_nonneg (hM₂ν_nn 0) (hM₂ν_nn 1)) (hM₂ν_nn 2))
  refine ⟨Xc'_t, L_Xc', hBXc'_nn, hLXc'_nn,
    fun j A t ht => (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pi.2 fun ν => hXc'_deriv ν j A t ht),
    fun j t A ht => ?_, fun j A t ht => ?_⟩
  · have hsq : ‖Xc'_t j t A‖ ^ 2 ≤ B_Xc' ^ 2 := by
      rw [norm_sq_vec]
      have h3 : B_Xc' ^ 2 = 3 * B_Xc_coord ^ 2 := by
        dsimp only [B_Xc']; rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      rw [h3]
      calc ∑ ν : Fin 3, (Xc'_ν ν j t A) ^ 2
          ≤ ∑ _ν : Fin 3, B_Xc_coord ^ 2 := Finset.sum_le_sum fun ν _ => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hXc'_bd ν j t A ht) 2
        _ = 3 * B_Xc_coord ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    exact (sq_le_sq₀ (norm_nonneg _) hBXc'_nn).1 hsq
  · set L_sum : ℝ := M₂_ν 0 + M₂_ν 1 + M₂_ν 2
    have hLsum_ge : ∀ ν : Fin 3, M₂_ν ν ≤ L_sum := fun ν => by
      have h0n := hM₂ν_nn 0; have h1n := hM₂ν_nn 1; have h2n := hM₂ν_nn 2
      fin_cases ν
      · change M₂_ν 0 ≤ M₂_ν 0 + M₂_ν 1 + M₂_ν 2; linarith
      · change M₂_ν 1 ≤ M₂_ν 0 + M₂_ν 1 + M₂_ν 2; linarith
      · change M₂_ν 2 ≤ M₂_ν 0 + M₂_ν 1 + M₂_ν 2; linarith
    have hsq : ‖Xc'_t j t A - Xc'_t j 0 A‖ ^ 2 ≤ (L_Xc' * |t|) ^ 2 := by
      rw [norm_sq_vec]
      have h3 : (L_Xc' * |t|) ^ 2 = 3 * (L_sum * |t|) ^ 2 := by
        dsimp only [L_Xc', L_sum]; rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
      rw [h3]
      calc ∑ ν : Fin 3, (Xc'_ν ν j t A - Xc'_ν ν j 0 A) ^ 2
          ≤ ∑ _ν : Fin 3, (L_sum * |t|) ^ 2 := Finset.sum_le_sum fun ν _ => by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              ((hXc'_lip ν j A t ht).trans (mul_le_mul_of_nonneg_right (hLsum_ge ν) (abs_nonneg t))) 2
        _ = 3 * (L_sum * |t|) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hLXc'_nn (abs_nonneg t))).1 hsq

/-- Lipschitz bound for `x ↦ levelKappaMassDerivX ρ (depInd P τ_w b g_w) b x A` on a step
`‖x_t - x_0‖ ≤ R_step`. -/
private lemma norm_levelKappaMassDerivX_sub_le {s : ℝ} (P : BlockProj s)
    (g_w : ℝ) {τ_w b ρ R_step L_W1 : ℝ}
    (hτw : 0 < τ_w) (hb : 0 < b) (hρ : 0 < ρ) (hRstep : 0 ≤ R_step)
    (hW_lip : ∀ v v' : Vec3, ‖fderiv ℝ (windowCutoffVec ρ) v - fderiv ℝ (windowCutoffVec ρ) v'‖ ≤
      L_W1 * ‖v - v'‖)
    (x_t x_0 : Vec3) (A : RealFieldL2) (hdist : ‖x_t - x_0‖ ≤ R_step) :
    ‖levelKappaMassDerivX ρ (depInd P τ_w b g_w) b x_t A -
      levelKappaMassDerivX ρ (depInd P τ_w b g_w) b x_0 A‖ ≤
      (b ^ 3)⁻¹ * L_W1 * volume.real (Metric.closedBall (0 : Vec3) (ρ + R_step)) * ‖x_t - x_0‖ := by
  let d_w := depInd P τ_w b g_w
  have hdw_c := continuous_depInd_prod P hτw hb g_w
  have hW_c1 : ContDiff ℝ 1 (windowCutoffVec ρ) := windowCutoffVec_contDiff hρ (n := 1)
  have hW_supp : ∀ v : Vec3, ρ < ‖v‖ → windowCutoffVec ρ v = 0 := fun v hv =>
    windowProfile_eq_zero hρ hv.le
  set V_big : ℝ := volume.real (Metric.closedBall (0 : Vec3) (ρ + R_step))
  set B_x0 : Set Vec3 := Metric.closedBall x_0 (ρ + R_step)
  have hBx0_vol : volume.real B_x0 = V_big := by
    dsimp only [B_x0, V_big, Measure.real]; rw [Measure.addHaar_closedBall_center]
  have hBx0_fin : volume B_x0 ≠ ⊤ := (measure_closedBall_lt_top (x := x_0) (r := ρ + R_step)).ne
  have hzero_out : ∀ Y ∉ B_x0, fderiv ℝ (windowCutoffVec ρ) (Y - x_t) = 0 ∧
      fderiv ℝ (windowCutoffVec ρ) (Y - x_0) = 0 := fun Y hY => by
    have hY0 : ρ + R_step < ‖Y - x_0‖ := by simpa [B_x0, Metric.mem_closedBall, dist_eq_norm] using hY
    have hYt : ρ < ‖Y - x_t‖ := by
      have htri : ‖Y - x_0‖ ≤ ‖Y - x_t‖ + ‖x_t - x_0‖ := by
        have := norm_add_le (Y - x_t) (x_t - x_0); simpa [sub_add_sub_cancel] using this
      linarith
    have h0_zero : ∀ z : Vec3, ρ < ‖z‖ → fderiv ℝ (windowCutoffVec ρ) z = 0 := fun z hz => by
      have hev : windowCutoffVec ρ =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
        exact hW_supp w hw
      rw [hev.fderiv_eq, fderiv_const_apply (0 : ℝ)]
    exact ⟨h0_zero _ hYt, h0_zero _ (by linarith)⟩
  have hint_sub : ∀ z : Vec3, (∀ Y ∉ B_x0, fderiv ℝ (windowCutoffVec ρ) (Y - z) = 0) →
      ∫ Y : Vec3, (d_w Y A) • fderiv ℝ (windowCutoffVec ρ) (Y - z) =
      ∫ Y in B_x0, (d_w Y A) • fderiv ℝ (windowCutoffVec ρ) (Y - z) := fun z hz => by
    rw [← integral_indicator measurableSet_closedBall]; congr 1; funext Y
    by_cases hY : Y ∈ B_x0
    · rw [Set.indicator_of_mem hY]
    · rw [Set.indicator_of_notMem hY, hz Y hY, smul_zero]
  have hcont_t : Continuous (fun Y : Vec3 => (d_w Y A) • fderiv ℝ (windowCutoffVec ρ) (Y - x_t)) :=
    (continuous_uncurry_left' hdw_c A).smul
      ((hW_c1.continuous_fderiv (by decide)).comp (continuous_id.sub continuous_const))
  have hcont_0 : Continuous (fun Y : Vec3 => (d_w Y A) • fderiv ℝ (windowCutoffVec ρ) (Y - x_0)) :=
    (continuous_uncurry_left' hdw_c A).smul
      ((hW_c1.continuous_fderiv (by decide)).comp (continuous_id.sub continuous_const))
  have hsm : ∀ (u v : Vec3 →L[ℝ] ℝ), (-(b ^ 3)⁻¹) • u - (-(b ^ 3)⁻¹) • v = (-(b ^ 3)⁻¹) • (u - v) :=
    fun u v => by ext w; simp; ring
  unfold levelKappaMassDerivX
  rw [hint_sub x_t (fun Y hY => (hzero_out Y hY).1), hint_sub x_0 (fun Y hY => (hzero_out Y hY).2),
    hsm, ← integral_sub (hcont_t.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
      (hcont_0.continuousOn.integrableOn_compact (isCompact_closedBall _ _)),
    norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.2 (pow_pos hb 3))]
  have hi : ‖∫ Y in B_x0, ((d_w Y A) • fderiv ℝ (windowCutoffVec ρ) (Y - x_t) -
        (d_w Y A) • fderiv ℝ (windowCutoffVec ρ) (Y - x_0))‖ ≤ L_W1 * ‖x_t - x_0‖ * V_big := by
    calc _ ≤ ∫ Y in B_x0, ‖(d_w Y A) • fderiv ℝ (windowCutoffVec ρ) (Y - x_t) -
          (d_w Y A) • fderiv ℝ (windowCutoffVec ρ) (Y - x_0)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _Y in B_x0, (L_W1 * ‖x_t - x_0‖) := setIntegral_mono_on
          ((hcont_t.sub hcont_0).norm.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
          (integrableOn_const hBx0_fin) measurableSet_closedBall fun Y _ => by
            rw [← smul_sub, norm_smul, Real.norm_of_nonneg (depInd_mem_Icc P τ_w b g_w Y A).1]
            have hlip := hW_lip (Y - x_t) (Y - x_0)
            have hsub_eq : (Y - x_t) - (Y - x_0) = -(x_t - x_0) := by abel
            rw [hsub_eq, norm_neg] at hlip
            exact (mul_le_mul (depInd_mem_Icc P τ_w b g_w Y A).2 hlip (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = L_W1 * ‖x_t - x_0‖ * V_big := by rw [setIntegral_const, smul_eq_mul, hBx0_vol, mul_comm]
  calc (b ^ 3)⁻¹ * ‖∫ Y in B_x0, _‖
      ≤ (b ^ 3)⁻¹ * (L_W1 * ‖x_t - x_0‖ * V_big) :=
        mul_le_mul_of_nonneg_left hi (inv_nonneg.2 (pow_nonneg hb.le 3))
    _ = (b ^ 3)⁻¹ * L_W1 * V_big * ‖x_t - x_0‖ := by ring

/-- Concrete `C^{1,1}` translation-shift calculus and vanishing off `Γ'_R` (when `2 a_c ≤ W_ms A`)
for `M A := levelKappaMass (windowProfile ρ) (depInd P τ_w b g_w) b (X_c A) A`. -/
private lemma concrete_levelKappaMass_shift_calculus {s : ℝ} (P : BlockProj s)
    {τ b_θ g_s R_c M₀ r_W w a_c r_near τ_w b g_w ρ : ℝ}
    (hτ : 0 < τ) (hbθ : 0 < b_θ) (hgs : 0 < g_s) (hRc : 0 < R_c) (hM₀ : 0 < M₀)
    (hw : 0 < w) (hw_lt : w < r_W) (hac : 0 < a_c) (hrnear : 0 ≤ r_near)
    (hdesign : r_near ≤ r_W - w - R_c)
    (hτw : 0 < τ_w) (hb : 0 < b) (hgw : 0 < g_w) (hρ : 0 < ρ) :
    let χ_W := coreWindow r_W w
    let φM := coreWeight P τ b_θ g_s R_c M₀
    let X_c : RealFieldL2 → Vec3 := coreLocator χ_W φM a_c
    let d_w := depInd P τ_w b g_w
    let M_fn : RealFieldL2 → ℝ := fun A => levelKappaMass (windowProfile ρ) d_w b (X_c A) A
    let e_v : Fin 3 → Vec3 := fun j => EuclideanSpace.single j (1 : ℝ)
    let V_ρ : ℝ := volume.real (Metric.closedBall (0 : Vec3) ρ)
    let V_rW1 : ℝ := volume.real (Metric.closedBall (0 : Vec3) (r_W + 1))
    let M_χ1 : ℝ := smoothTransitionDerivBound / w
    let B_Xc_coord : ℝ := a_c⁻¹ * ((r_W * M_χ1 + 1) * Real.exp 1 * V_rW1 +
      M_χ1 * Real.exp 1 * V_rW1 * r_W)
    let B_Xc' : ℝ := Real.sqrt 3 * B_Xc_coord
    let C_Mx : ℝ := (b ^ 3)⁻¹ * (2 * smoothTransitionDerivBound / ρ) * V_ρ
    let B_M' : ℝ := C_Mx * (B_Xc' + 1)
    let Γ'_R : Set RealFieldL2 := {A | ∃ y : Vec3,
      r_W - w - R_c ≤ ‖y‖ ∧ ‖y‖ ≤ r_W + R_c ∧ 0 < depInd P τ b_θ g_s y A}
    ∃ (M'_t : Fin 3 → ℝ → RealFieldL2 → ℝ) (L_M' : ℝ),
      0 ≤ L_M' ∧
      (∀ (j : Fin 3) (A : RealFieldL2) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
        HasDerivAt (fun u => M_fn (fieldTranslate (u • e_v j) A)) (M'_t j t A) t) ∧
      (∀ (j : Fin 3) (t : ℝ) (A : RealFieldL2), t ∈ Set.Icc (-1 : ℝ) 1 →
        |M'_t j t A| ≤ B_M') ∧
      (∀ (j : Fin 3) (A : RealFieldL2) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
        |M'_t j t A - M'_t j 0 A| ≤ L_M' * |t|) ∧
      (∀ A ∉ Γ'_R, 2 * a_c ≤ coreLocatorMass χ_W φM A → ∀ j : Fin 3, M'_t j 0 A = 0) := by
  intro χ_W φM X_c d_w M_fn e_v V_ρ V_rW1 M_χ1 B_Xc_coord B_Xc' C_Mx B_M' Γ'_R
  have hVρ_nn : 0 ≤ V_ρ := ENNReal.toReal_nonneg
  have hCMx_nn : 0 ≤ C_Mx := by
    have := smoothTransitionDerivBound_pos.le; dsimp only [C_Mx]; positivity
  obtain ⟨hM₂_fd_x, _, _, hMx_bd, _, _⟩ := concrete_levelKappaMass_partials P hτw hb hgw hρ
  obtain ⟨Xc'_t, L_Xc', hBXc'_nn, hLXc'_nn, hXc_vec_deriv, hXc_vec_bd, hXc_vec_lip⟩ :=
    concrete_coreLocator_vec_shift_calculus P g_s hτ hbθ hRc hw hw_lt hac
  let M₂ : Vec3 → RealFieldL2 → ℝ := fun x A => levelKappaMass (windowProfile ρ) d_w b x A
  have hM_shift_eq : ∀ (j : Fin 3) (u : ℝ) (A : RealFieldL2),
      M_fn (fieldTranslate (u • e_v j) A) = M₂ (X_c (fieldTranslate (u • e_v j) A) - u • e_v j) A := by
    intro j u A
    dsimp only [M_fn, M₂]; unfold levelKappaMass; congr 1
    have htr : (fun Y : Vec3 => windowProfile ρ ‖Y - X_c (fieldTranslate (u • e_v j) A)‖ *
          d_w Y (fieldTranslate (u • e_v j) A)) =
        fun Y => windowProfile ρ ‖Y - X_c (fieldTranslate (u • e_v j) A)‖ * d_w (Y - u • e_v j) A :=
      funext fun Y => by dsimp only [d_w]; rw [depInd_translate P τ_w b g_w Y (u • e_v j) A]
    rw [htr, ← MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure Vec3))
      (fun Y : Vec3 => windowProfile ρ ‖Y - X_c (fieldTranslate (u • e_v j) A)‖ * d_w (Y - u • e_v j) A)
      (u • e_v j)]
    refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
    dsimp only
    rw [add_sub_cancel_right, show Z + u • e_v j - X_c (fieldTranslate (u • e_v j) A) =
      Z - (X_c (fieldTranslate (u • e_v j) A) - u • e_v j) by abel]
  let M'_t : Fin 3 → ℝ → RealFieldL2 → ℝ := fun j t A =>
    levelKappaMassDerivX ρ d_w b (X_c (fieldTranslate (t • e_v j) A) - t • e_v j) A (Xc'_t j t A - e_v j)
  have hM_shift_deriv : ∀ (j : Fin 3) (A : RealFieldL2) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
      HasDerivAt (fun u => M_fn (fieldTranslate (u • e_v j) A)) (M'_t j t A) t := fun j A t ht => by
    have hfn : (fun u => M_fn (fieldTranslate (u • e_v j) A)) =
        fun u => M₂ (X_c (fieldTranslate (u • e_v j) A) - u • e_v j) A := funext fun u => hM_shift_eq j u A
    rw [hfn]
    have hγ : HasDerivAt (fun u : ℝ => X_c (fieldTranslate (u • e_v j) A) - u • e_v j)
        (Xc'_t j t A - e_v j) t := by
      have hlin : HasDerivAt (fun u : ℝ => u • e_v j) (e_v j) t := by
        simpa using (hasDerivAt_id t).smul_const (e_v j)
      exact (hXc_vec_deriv j A t ht).sub hlin
    exact (hM₂_fd_x (X_c (fieldTranslate (t • e_v j) A) - t • e_v j) A).comp_hasDerivAt t hγ
  have hev_norm : ∀ j : Fin 3, ‖e_v j‖ = 1 := fun j => by simp [e_v, PiLp.norm_single]
  have hM'_bd : ∀ (j : Fin 3) (t : ℝ) (A : RealFieldL2), t ∈ Set.Icc (-1 : ℝ) 1 →
      |M'_t j t A| ≤ B_M' := fun j t A ht => by
    dsimp only [M'_t, B_M']
    calc |levelKappaMassDerivX ρ d_w b _ A (Xc'_t j t A - e_v j)|
        = ‖levelKappaMassDerivX ρ d_w b _ A (Xc'_t j t A - e_v j)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖levelKappaMassDerivX ρ d_w b _ A‖ * ‖Xc'_t j t A - e_v j‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C_Mx * (B_Xc' + 1) := mul_le_mul (hMx_bd _ A)
          ((norm_sub_le _ _).trans (add_le_add (hXc_vec_bd j t A ht) (by rw [hev_norm j])))
          (norm_nonneg _) hCMx_nn
  obtain ⟨_, L_W1, _, hLW1, _, hW_lip⟩ := exists_fderiv_bound_and_lip_of_contDiff2_compactSupport hρ
    (windowCutoffVec_contDiff hρ (n := 2)) (fun v hv => windowProfile_eq_zero hρ hv.le)
  let V_big : ℝ := volume.real (Metric.closedBall (0 : Vec3) (ρ + (B_Xc' + 1)))
  have hVbig_nn : 0 ≤ V_big := ENNReal.toReal_nonneg
  let L_M' : ℝ := C_Mx * L_Xc' + (b ^ 3)⁻¹ * L_W1 * V_big * (B_Xc' + 1) ^ 2
  have hLM'_nn : 0 ≤ L_M' := by dsimp only [L_M']; positivity
  have hM'_lip : ∀ (j : Fin 3) (A : RealFieldL2) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
      |M'_t j t A - M'_t j 0 A| ≤ L_M' * |t| := fun j A t ht => by
    let x_t : Vec3 := X_c (fieldTranslate (t • e_v j) A) - t • e_v j
    let x_0 : Vec3 := X_c (fieldTranslate ((0 : ℝ) • e_v j) A) - (0 : ℝ) • e_v j
    let v_t : Vec3 := Xc'_t j t A - e_v j
    let v_0 : Vec3 := Xc'_t j 0 A - e_v j
    have hγ_diff : ‖x_t - x_0‖ ≤ (B_Xc' + 1) * |t| := by
      have hu_in : ∀ u ∈ Set.uIcc (0 : ℝ) t, u ∈ Set.Icc (-1 : ℝ) 1 := fun u hu => by
        rcases Set.mem_uIcc.1 hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hmvt := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun u : ℝ => X_c (fieldTranslate (u • e_v j) A) - u • e_v j)
        (f' := fun u : ℝ => Xc'_t j u A - e_v j) (C := B_Xc' + 1)
        (fun u hu => ((hXc_vec_deriv j A u (hu_in u hu)).sub
          (by simpa using (hasDerivAt_id u).smul_const (e_v j))).hasDerivWithinAt)
        (fun u hu => (norm_sub_le _ _).trans (add_le_add (hXc_vec_bd j u A (hu_in u hu)) (by rw [hev_norm j])))
        Set.left_mem_uIcc Set.right_mem_uIcc
      simpa only [x_t, x_0, sub_zero, Real.norm_eq_abs] using hmvt
    have hMx_diff := norm_levelKappaMassDerivX_sub_le P g_w hτw hb hρ (by positivity : 0 ≤ B_Xc' + 1)
      hW_lip x_t x_0 A (hγ_diff.trans (by nlinarith [abs_le.2 ht]))
    have hsplit : M'_t j t A - M'_t j 0 A =
        levelKappaMassDerivX ρ d_w b x_t A (v_t - v_0) +
          (levelKappaMassDerivX ρ d_w b x_t A - levelKappaMassDerivX ρ d_w b x_0 A) v_0 := by
      rw [map_sub (levelKappaMassDerivX ρ d_w b x_t A) v_t v_0, sub_apply]
      change levelKappaMassDerivX ρ d_w b x_t A v_t - levelKappaMassDerivX ρ d_w b x_0 A v_0 = _
      ring
    rw [hsplit]
    have ht1 : |levelKappaMassDerivX ρ d_w b x_t A (v_t - v_0)| ≤ C_Mx * L_Xc' * |t| := by
      calc |levelKappaMassDerivX ρ d_w b x_t A (v_t - v_0)|
          = ‖levelKappaMassDerivX ρ d_w b x_t A (v_t - v_0)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖levelKappaMassDerivX ρ d_w b x_t A‖ * ‖v_t - v_0‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ C_Mx * (L_Xc' * |t|) := mul_le_mul (hMx_bd x_t A)
            (by simpa only [v_t, v_0, sub_sub_sub_cancel_right] using hXc_vec_lip j A t ht)
            (norm_nonneg _) hCMx_nn
        _ = C_Mx * L_Xc' * |t| := by ring
    have ht2 : |(levelKappaMassDerivX ρ d_w b x_t A - levelKappaMassDerivX ρ d_w b x_0 A) v_0| ≤
        (b ^ 3)⁻¹ * L_W1 * V_big * (B_Xc' + 1) ^ 2 * |t| := by
      have hv0_le : ‖v_0‖ ≤ B_Xc' + 1 :=
        (norm_sub_le _ _).trans (add_le_add (hXc_vec_bd j 0 A ⟨by norm_num, by norm_num⟩) (by rw [hev_norm j]))
      calc |(levelKappaMassDerivX ρ d_w b x_t A - levelKappaMassDerivX ρ d_w b x_0 A) v_0|
          = ‖(levelKappaMassDerivX ρ d_w b x_t A - levelKappaMassDerivX ρ d_w b x_0 A) v_0‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖levelKappaMassDerivX ρ d_w b x_t A - levelKappaMassDerivX ρ d_w b x_0 A‖ * ‖v_0‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ((b ^ 3)⁻¹ * L_W1 * V_big * ((B_Xc' + 1) * |t|)) * (B_Xc' + 1) :=
            mul_le_mul (hMx_diff.trans (mul_le_mul_of_nonneg_left hγ_diff (by positivity)))
              hv0_le (norm_nonneg _) (by positivity)
        _ = (b ^ 3)⁻¹ * L_W1 * V_big * (B_Xc' + 1) ^ 2 * |t| := by ring
    exact (abs_add_le _ _).trans (by dsimp only [L_M']; linarith)
  have hM'_zero : ∀ A ∉ Γ'_R, 2 * a_c ≤ coreLocatorMass χ_W φM A → ∀ j : Fin 3, M'_t j 0 A = 0 := by
    intro A hnotGR hW_ge j
    have hcore := concrete_coreLocator_outside_Btheta P hτ hbθ hgs hRc hM₀ hw hw_lt hac hrnear hdesign
    have hfd0 := hcore.2.2 A hnotGR hW_ge
    have hlin : HasDerivAt (fun u : ℝ => u • e_v j) (e_v j) (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (e_v j)
    have hfd0' : HasFDerivAt (fun a : Vec3 => X_c (fieldTranslate a A))
        (ContinuousLinearMap.id ℝ Vec3) ((0 : ℝ) • e_v j) := by
      simpa only [zero_smul] using hfd0
    have hcomp : HasDerivAt (fun u : ℝ => X_c (fieldTranslate (u • e_v j) A)) (e_v j) (0 : ℝ) := by
      simpa only [Function.comp_def, ContinuousLinearMap.id_apply] using
        hfd0'.comp_hasDerivAt (0 : ℝ) hlin
    have huniq : Xc'_t j 0 A = e_v j :=
      (hXc_vec_deriv j A 0 ⟨by norm_num, by norm_num⟩).unique hcomp
    dsimp only [M'_t]
    rw [huniq, sub_self, map_zero]
  exact ⟨M'_t, L_M', hLM'_nn, hM_shift_deriv, hM'_bd, hM'_lip, hM'_zero⟩

/-! #### 4.3 Concrete Mass-Cutoff Functions `Ξ₀ = 1 - Σ₄` and `f = F_max (1 - Σ₂)` & `InClassC` -/

/-- Concrete smooth mass-localization indicator `Ξ₀(A) = 1 - Σ₄(W_ms(A), M(A))`
(`sec8_constructive.tex:96`). -/
def concreteMassIndicatorXi0 {s : ℝ} (P : BlockProj s)
    (τ b_θ g_s R_c M₀ r_W w a_c τ_w b g_w ρ W_star Mw_star : ℝ)
    (A : RealFieldL2) : ℝ :=
  let χ_W := coreWindow r_W w
  let φM := coreWeight P τ b_θ g_s R_c M₀
  let X_c := coreLocator χ_W φM a_c
  1 - massCutoffSigma 4 W_star Mw_star
    (coreLocatorMass χ_W φM A)
    (levelKappaMass (windowProfile ρ) (depInd P τ_w b g_w) b (X_c A) A)

/-- Concrete smooth Agmon mass-cutoff profile `f(A) = F_max * (1 - Σ₂(W_ms(A), M(A)))`
(`sec8_constructive.tex:96`). -/
def concreteMassCutoffFun {s : ℝ} (P : BlockProj s)
    (τ b_θ g_s R_c M₀ r_W w a_c τ_w b g_w ρ W_star Mw_star F_max : ℝ)
    (A : RealFieldL2) : ℝ :=
  let χ_W := coreWindow r_W w
  let φM := coreWeight P τ b_θ g_s R_c M₀
  let X_c := coreLocator χ_W φM a_c
  F_max * (1 - massCutoffSigma 2 W_star Mw_star
    (coreLocatorMass χ_W φM A)
    (levelKappaMass (windowProfile ρ) (depInd P τ_w b g_w) b (X_c A) A))

/-- Explicit closed-form global `RealFieldL2`-Lipschitz constant `L_Ξ` for
`concreteMassIndicatorXi0` (`Ξ₀ = 1 - Σ₄`). -/
def concreteMassXi0LipConst (τ b_θ g_s M₀ r_W a_c τ_w b g_w ρ W_star Mw_star : ℝ) : ℝ :=
  let V_rW : ℝ := volume.real (Metric.closedBall (0 : Vec3) r_W)
  let V_ρ : ℝ := volume.real (Metric.closedBall (0 : Vec3) ρ)
  let M_v : ℝ := Real.sqrt (2 * Real.exp 1 ^ 2 + 2 * Real.exp (4 * M₀) *
      (smoothTransitionDerivBound / M₀) ^ 2) *
    (Real.sqrt (chiDerivConst / g_s ^ 2) * Real.sqrt (2 * τ / (Real.exp 1 * b_θ ^ 3)))
  let M_vd : ℝ := Real.sqrt (chiDerivConst / g_w ^ 2) *
    Real.sqrt (2 * τ_w / (Real.exp 1 * b ^ 3))
  let M_Xc : ℝ := (2 * r_W * 1 * M_v * V_rW) / a_c
  let C_Mx : ℝ := (b ^ 3)⁻¹ * (2 * smoothTransitionDerivBound / ρ) * V_ρ
  let M_W_grad : ℝ := M_v * V_rW
  let M_M_grad : ℝ := (b ^ 3)⁻¹ * M_vd * V_ρ + 3 * C_Mx * M_Xc
  (smoothTransitionDerivBound / (4 * W_star)) * M_W_grad +
    (smoothTransitionDerivBound / (4 * Mw_star)) * M_M_grad

/-- Explicit closed-form uniform gradient norm bound `M_f_grad` for `concreteMassCutoffFun`
(`f = F_max (1 - Σ₂)`), giving `γ_f ≤ M_f_grad ^ 2`. -/
def concreteMassCutoffGradBound (τ b_θ g_s M₀ r_W a_c τ_w b g_w ρ W_star Mw_star F_max : ℝ) : ℝ :=
  let V_rW : ℝ := volume.real (Metric.closedBall (0 : Vec3) r_W)
  let V_ρ : ℝ := volume.real (Metric.closedBall (0 : Vec3) ρ)
  let M_v : ℝ := Real.sqrt (2 * Real.exp 1 ^ 2 + 2 * Real.exp (4 * M₀) *
      (smoothTransitionDerivBound / M₀) ^ 2) *
    (Real.sqrt (chiDerivConst / g_s ^ 2) * Real.sqrt (2 * τ / (Real.exp 1 * b_θ ^ 3)))
  let M_vd : ℝ := Real.sqrt (chiDerivConst / g_w ^ 2) *
    Real.sqrt (2 * τ_w / (Real.exp 1 * b ^ 3))
  let M_Xc : ℝ := (2 * r_W * 1 * M_v * V_rW) / a_c
  let C_Mx : ℝ := (b ^ 3)⁻¹ * (2 * smoothTransitionDerivBound / ρ) * V_ρ
  let M_W_grad : ℝ := M_v * V_rW
  let M_M_grad : ℝ := (b ^ 3)⁻¹ * M_vd * V_ρ + 3 * C_Mx * M_Xc
  F_max * ((smoothTransitionDerivBound / (2 * W_star)) * M_W_grad +
    (smoothTransitionDerivBound / (2 * Mw_star)) * M_M_grad)

/-- Explicit closed-form global translation-derivative deficit bound
`L_bad = (3/2) c B_f' ^ 2` for `concreteMassCutoffFun` (`(1/2) c ∑_j (d_f j)² ≤ L_bad`). -/
def concreteMassCutoffLBad (c r_W w a_c b ρ W_star Mw_star F_max : ℝ) : ℝ :=
  let V_ρ : ℝ := volume.real (Metric.closedBall (0 : Vec3) ρ)
  let V_rW1 : ℝ := volume.real (Metric.closedBall (0 : Vec3) (r_W + 1))
  let M_χ1 : ℝ := smoothTransitionDerivBound / w
  let B_W' : ℝ := M_χ1 * Real.exp 1 * V_rW1
  let B_Xc_coord : ℝ := a_c⁻¹ * ((r_W * M_χ1 + 1) * Real.exp 1 * V_rW1 +
    M_χ1 * Real.exp 1 * V_rW1 * r_W)
  let B_Xc' : ℝ := Real.sqrt 3 * B_Xc_coord
  let C_Mx : ℝ := (b ^ 3)⁻¹ * (2 * smoothTransitionDerivBound / ρ) * V_ρ
  let B_M' : ℝ := C_Mx * (B_Xc' + 1)
  let B_f' : ℝ := F_max * ((smoothTransitionDerivBound / (2 * W_star)) * B_W' +
    (smoothTransitionDerivBound / (2 * Mw_star)) * B_M')
  (3 / 2) * c * B_f' ^ 2

/-- Openness of the core window-edge annulus event `Γ'_R` in `RealFieldL2`. -/
lemma isOpen_coreWindowEdgeAnnulus {s : ℝ} (P : BlockProj s) {τ b_θ g_s r_W w R_c : ℝ}
    (hτ : 0 < τ) (hbθ : 0 < b_θ) :
    IsOpen {A : RealFieldL2 | ∃ y : Vec3,
      r_W - w - R_c ≤ ‖y‖ ∧ ‖y‖ ≤ r_W + R_c ∧ 0 < depInd P τ b_θ g_s y A} := by
  let Ann : Set Vec3 := {y : Vec3 | r_W - w - R_c ≤ ‖y‖ ∧ ‖y‖ ≤ r_W + R_c}
  have heq : {A : RealFieldL2 | ∃ y : Vec3,
      r_W - w - R_c ≤ ‖y‖ ∧ ‖y‖ ≤ r_W + R_c ∧ 0 < depInd P τ b_θ g_s y A} =
      ⋃ y : Ann, {A : RealFieldL2 | 0 < depInd P τ b_θ g_s y.1 A} := by
    ext A; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists, Ann, exists_prop, and_assoc]
  rw [heq]
  exact isOpen_iUnion fun y =>
    isOpen_lt continuous_const (continuous_uncurry_right' (continuous_depInd_prod P hτ hbθ g_s) y.1)

/-- **Regularity, Locality, and Global `RealFieldL2`-Lipschitz Bound for `Ξ₀ = 1 - Σ₄`**
(directly supplies `hΞ_loc`, `hΞ_cont`, `hΞ_Icc`, and `hΞ_lip` to Lemma F.1 `lem:Wpm` and `eq:630P`). -/
theorem paperII_massIndicatorXi0_props {s : ℝ} (P : BlockProj s)
    {τ b_θ g_s R_c M₀ r_W w a_c τ_w b g_w ρ W_star Mw_star R_loc : ℝ}
    (hτ : 0 < τ) (hbθ : 0 < b_θ) (hgs : 0 < g_s) (hRc : 0 < R_c) (hM₀ : 0 < M₀)
    (hw : 0 < w) (hw_lt : w < r_W) (hac : 0 < a_c)
    (hτw : 0 < τ_w) (hb : 0 < b) (hgw : 0 < g_w) (hρ : 0 < ρ)
    (hWs : 0 < W_star) (hMws : 0 < Mw_star)
    (hRloc1 : r_W + R_c + Real.sqrt 3 * (b_θ + s) ≤ R_loc)
    (hRloc2 : r_W + ρ + Real.sqrt 3 * (b + s) ≤ R_loc) :
    let Ξ₀ := concreteMassIndicatorXi0 P τ b_θ g_s R_c M₀ r_W w a_c τ_w b g_w ρ W_star Mw_star
    let L_Ξ := concreteMassXi0LipConst τ b_θ g_s M₀ r_W a_c τ_w b g_w ρ W_star Mw_star
    (∀ A : RealFieldL2, 0 ≤ Ξ₀ A ∧ Ξ₀ A ≤ 1) ∧
    ContDiff ℝ 1 Ξ₀ ∧
    DependsOnBall R_loc Ξ₀ ∧
    0 ≤ L_Ξ ∧
    (∀ A B : RealFieldL2, |Ξ₀ A - Ξ₀ B| ≤ L_Ξ * ‖A - B‖) := by
  intro Ξ₀ L_Ξ
  have hW := concrete_coreLocatorMass_contDiff1_and_loc P hτ hbθ hgs hRc hM₀ hw hw_lt hRloc1
  have hM := concrete_levelKappaMass_contDiff1_and_loc P hτ hbθ hgs hRc hM₀ hw hw_lt hac
    hτw hb hgw hρ hRloc1 hRloc2
  let χ_W := coreWindow r_W w
  let φM := coreWeight P τ b_θ g_s R_c M₀
  let X_c := coreLocator χ_W φM a_c
  let W_ms : RealFieldL2 → ℝ := coreLocatorMass χ_W φM
  let M_fn : RealFieldL2 → ℝ := fun A => levelKappaMass (windowProfile ρ) (depInd P τ_w b g_w) b (X_c A) A
  have hIcc : ∀ A : RealFieldL2, 0 ≤ Ξ₀ A ∧ Ξ₀ A ≤ 1 := fun A => by
    have h4 := (prop_SM_step1_cutoffs (W_ms := W_ms A) (M := M_fn A) hWs hMws).2.1
    dsimp only [Ξ₀, concreteMassIndicatorXi0]
    exact ⟨by linarith [h4.2], by linarith [h4.1]⟩
  have hσW_c1 : ContDiff ℝ 1 (fun A => massCutoffStep (W_ms A / (4 * W_star))) :=
    (massCutoffStep_contDiff (n := 1)).comp (hW.1.div_const (4 * W_star))
  have hσM_c1 : ContDiff ℝ 1 (fun A => massCutoffStep (M_fn A / (4 * Mw_star))) :=
    (massCutoffStep_contDiff (n := 1)).comp (hM.1.div_const (4 * Mw_star))
  have hΞ_c1 : ContDiff ℝ 1 Ξ₀ := contDiff_const.sub (hσW_c1.mul hσM_c1)
  have hΞ_loc : DependsOnBall R_loc Ξ₀ := fun A B hAB => by
    dsimp only [Ξ₀, concreteMassIndicatorXi0]
    congr 2
    · exact hW.2.1 A B hAB
    · exact hM.2.1 A B hAB
  have hLΞ_nn : 0 ≤ L_Ξ := by
    have hrW : 0 < r_W := hw.trans hw_lt
    have : 0 ≤ volume.real (Metric.closedBall (0 : Vec3) r_W) := ENNReal.toReal_nonneg
    have : 0 ≤ volume.real (Metric.closedBall (0 : Vec3) ρ) := ENNReal.toReal_nonneg
    have := smoothTransitionDerivBound_pos.le
    dsimp only [L_Ξ, concreteMassXi0LipConst]; positivity
  have hΞ_fderiv_bd : ∀ A : RealFieldL2, ‖fderiv ℝ Ξ₀ A‖ ≤ L_Ξ := fun A => by
    have hdW := hasFDerivAt_massCutoffStep_div_poly (E_R := RealFieldL2) (c := 4 * W_star)
      (hW.1.differentiable (by decide) A)
    have hdM := hasFDerivAt_massCutoffStep_div_poly (E_R := RealFieldL2) (c := 4 * Mw_star)
      (hM.1.differentiable (by decide) A)
    have hdΞ := (hasFDerivAt_const (1 : ℝ) A).sub (hdW.mul hdM)
    rw [show Ξ₀ = (fun _ : RealFieldL2 => (1 : ℝ)) -
        ((fun B => massCutoffStep (W_ms B / (4 * W_star))) *
         (fun B => massCutoffStep (M_fn B / (4 * Mw_star)))) from rfl,
      hdΞ.fderiv, zero_sub, norm_neg]
    have ht1 : ‖massCutoffStep (W_ms A / (4 * W_star)) •
          ((deriv massCutoffStep (M_fn A / (4 * Mw_star)) / (4 * Mw_star)) • fderiv ℝ M_fn A)‖ ≤
        (smoothTransitionDerivBound / (4 * Mw_star)) *
          ((b ^ 3)⁻¹ * (Real.sqrt (chiDerivConst / g_w ^ 2) * Real.sqrt (2 * τ_w / (Real.exp 1 * b ^ 3))) *
            volume.real (Metric.closedBall (0 : Vec3) ρ) +
          3 * ((b ^ 3)⁻¹ * (2 * smoothTransitionDerivBound / ρ) * volume.real (Metric.closedBall (0 : Vec3) ρ)) *
            ((2 * r_W * 1 * (Real.sqrt (2 * Real.exp 1 ^ 2 + 2 * Real.exp (4 * M₀) *
                (smoothTransitionDerivBound / M₀) ^ 2) *
              (Real.sqrt (chiDerivConst / g_s ^ 2) * Real.sqrt (2 * τ / (Real.exp 1 * b_θ ^ 3)))) *
              volume.real (Metric.closedBall (0 : Vec3) r_W)) / a_c)) := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (massCutoffStep_mem_Icc _).1,
        Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 4 * Mw_star), ← norm_rieszGrad]
      have h1 : |deriv massCutoffStep (M_fn A / (4 * Mw_star))| / (4 * Mw_star) ≤
          smoothTransitionDerivBound / (4 * Mw_star) :=
        div_le_div_of_nonneg_right (abs_deriv_massCutoffStep_le _) (by positivity)
      have h2 := mul_le_mul h1 (hM.2.2 A) (norm_nonneg _) (by have := smoothTransitionDerivBound_pos.le; positivity)
      exact (mul_le_mul (massCutoffStep_mem_Icc _).2 h2 (by positivity) zero_le_one).trans_eq (one_mul _)
    have ht2 : ‖massCutoffStep (M_fn A / (4 * Mw_star)) •
          ((deriv massCutoffStep (W_ms A / (4 * W_star)) / (4 * W_star)) • fderiv ℝ W_ms A)‖ ≤
        (smoothTransitionDerivBound / (4 * W_star)) *
          ((Real.sqrt (2 * Real.exp 1 ^ 2 + 2 * Real.exp (4 * M₀) *
              (smoothTransitionDerivBound / M₀) ^ 2) *
            (Real.sqrt (chiDerivConst / g_s ^ 2) * Real.sqrt (2 * τ / (Real.exp 1 * b_θ ^ 3)))) *
            volume.real (Metric.closedBall (0 : Vec3) r_W)) := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (massCutoffStep_mem_Icc _).1,
        Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 4 * W_star), ← norm_rieszGrad]
      have h1 : |deriv massCutoffStep (W_ms A / (4 * W_star))| / (4 * W_star) ≤
          smoothTransitionDerivBound / (4 * W_star) :=
        div_le_div_of_nonneg_right (abs_deriv_massCutoffStep_le _) (by positivity)
      have h2 := mul_le_mul h1 (hW.2.2 A) (norm_nonneg _) (by have := smoothTransitionDerivBound_pos.le; positivity)
      exact (mul_le_mul (massCutoffStep_mem_Icc _).2 h2 (by positivity) zero_le_one).trans_eq (one_mul _)
    exact (norm_add_le _ _).trans (by dsimp only [L_Ξ, concreteMassXi0LipConst]; linarith)
  have hΞ_lip : ∀ A B : RealFieldL2, |Ξ₀ A - Ξ₀ B| ≤ L_Ξ * ‖A - B‖ := fun A B => by
    have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun u _ => hΞ_c1.differentiable (by decide) u) (fun u _ => hΞ_fderiv_bd u)
      (Set.mem_univ B) (Set.mem_univ A)
    simpa [Real.norm_eq_abs] using hmvt
  exact ⟨hIcc, hΞ_c1, hΞ_loc, hLΞ_nn, hΞ_lip⟩

/-- Concrete `C¹`, locality, range, gradient bound, and `C^{1,1}` translation-shift calculus
(plus vanishing of `f'_t j 0` off `Γ'_R` and at `Σ₂ = 1`) for `f_A = concreteMassCutoffFun ...`
purely on `RealFieldL2`. -/
private lemma concrete_massCutoffFun_calculus {s : ℝ} (P : BlockProj s)
    {τ b_θ g_s R_c M₀ r_W w a_c r_near τ_w b g_w ρ W_star Mw_star F_max R_loc : ℝ}
    (hτ : 0 < τ) (hbθ : 0 < b_θ) (hgs : 0 < g_s) (hRc : 0 < R_c) (hM₀ : 0 < M₀)
    (hw : 0 < w) (hw_lt : w < r_W) (hac : 0 < a_c) (hrnear : 0 ≤ r_near)
    (hdesign : r_near ≤ r_W - w - R_c)
    (hτw : 0 < τ_w) (hb : 0 < b) (hgw : 0 < g_w) (hρ : 0 < ρ)
    (hWs : 0 < W_star) (hMws : 0 < Mw_star) (hac_le_Ws : a_c ≤ W_star) (hFmax : 0 < F_max)
    (hRloc1 : r_W + R_c + Real.sqrt 3 * (b_θ + s) ≤ R_loc)
    (hRloc2 : r_W + ρ + Real.sqrt 3 * (b + s) ≤ R_loc) :
    let f_A := concreteMassCutoffFun P τ b_θ g_s R_c M₀ r_W w a_c τ_w b g_w ρ W_star Mw_star F_max
    let χ_W := coreWindow r_W w
    let φM := coreWeight P τ b_θ g_s R_c M₀
    let X_c := coreLocator χ_W φM a_c
    let W_ms : RealFieldL2 → ℝ := coreLocatorMass χ_W φM
    let M_fn : RealFieldL2 → ℝ := fun A => levelKappaMass (windowProfile ρ) (depInd P τ_w b g_w) b (X_c A) A
    let e_v : Fin 3 → Vec3 := fun j => EuclideanSpace.single j (1 : ℝ)
    let Γ'_R : Set RealFieldL2 := {A | ∃ y : Vec3,
      r_W - w - R_c ≤ ‖y‖ ∧ ‖y‖ ≤ r_W + R_c ∧ 0 < depInd P τ b_θ g_s y A}
    let M_f_grad := concreteMassCutoffGradBound τ b_θ g_s M₀ r_W a_c τ_w b g_w ρ W_star Mw_star F_max
    let V_rW1 : ℝ := volume.real (Metric.closedBall (0 : Vec3) (r_W + 1))
    let V_ρ : ℝ := volume.real (Metric.closedBall (0 : Vec3) ρ)
    let M_χ1 : ℝ := smoothTransitionDerivBound / w
    let B_W' : ℝ := M_χ1 * Real.exp 1 * V_rW1
    let B_Xc_coord : ℝ := a_c⁻¹ * ((r_W * M_χ1 + 1) * Real.exp 1 * V_rW1 + M_χ1 * Real.exp 1 * V_rW1 * r_W)
    let B_Xc' : ℝ := Real.sqrt 3 * B_Xc_coord
    let C_Mx : ℝ := (b ^ 3)⁻¹ * (2 * smoothTransitionDerivBound / ρ) * V_ρ
    let B_M' : ℝ := C_Mx * (B_Xc' + 1)
    let B_f' : ℝ := F_max * ((smoothTransitionDerivBound / (2 * W_star)) * B_W' +
      (smoothTransitionDerivBound / (2 * Mw_star)) * B_M')
    ContDiff ℝ 1 f_A ∧
    DependsOnBall R_loc f_A ∧
    (∀ A : RealFieldL2, 0 ≤ f_A A ∧ f_A A ≤ F_max) ∧
    0 ≤ M_f_grad ∧
    (∀ A : RealFieldL2, ‖fderiv ℝ f_A A‖ ≤ M_f_grad) ∧
    (∀ A : RealFieldL2, massCutoffSigma 2 W_star Mw_star (W_ms A) (M_fn A) = 1 → fderiv ℝ f_A A = 0) ∧
    ∃ (f'_t : Fin 3 → ℝ → RealFieldL2 → ℝ) (L_f' : ℝ),
      0 ≤ L_f' ∧
      (∀ (j : Fin 3) (A : RealFieldL2) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
        HasDerivAt (fun u => f_A (fieldTranslate (u • e_v j) A)) (f'_t j t A) t) ∧
      (∀ (j : Fin 3) (t : ℝ) (A : RealFieldL2), t ∈ Set.Icc (-1 : ℝ) 1 →
        |f'_t j t A| ≤ B_f') ∧
      (∀ (j : Fin 3) (A : RealFieldL2) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
        |f'_t j t A - f'_t j 0 A| ≤ L_f' * |t|) ∧
      (∀ A ∉ Γ'_R, ∀ j : Fin 3, f'_t j 0 A = 0) ∧
      (∀ A : RealFieldL2, massCutoffSigma 2 W_star Mw_star (W_ms A) (M_fn A) = 1 →
        ∀ j : Fin 3, f'_t j 0 A = 0) := by
  intro f_A χ_W φM X_c W_ms M_fn e_v Γ'_R M_f_grad V_rW1 V_ρ M_χ1 B_W' B_Xc_coord B_Xc' C_Mx B_M' B_f'
  have hrW : 0 < r_W := hw.trans hw_lt
  obtain ⟨hW_c1, hW_loc, hW_grad_bd⟩ :=
    concrete_coreLocatorMass_contDiff1_and_loc P hτ hbθ hgs hRc hM₀ hw hw_lt hRloc1
  obtain ⟨hW_sderiv, hW'_bd, ⟨L_W', hLW'_nn, hW'_lip⟩, hW'_zero⟩ :=
    concrete_coreLocatorMass_shift_calculus P g_s hτ hbθ hRc hM₀ hw hw_lt
  obtain ⟨hM_c1, hM_loc, hM_grad_bd⟩ :=
    concrete_levelKappaMass_contDiff1_and_loc P hτ hbθ hgs hRc hM₀ hw hw_lt hac
      hτw hb hgw hρ hRloc1 hRloc2
  obtain ⟨M'_t, L_M', hLM'_nn, hM_sderiv, hM'_bd, hM'_lip, hM'_zero⟩ :=
    concrete_levelKappaMass_shift_calculus P hτ hbθ hgs hRc hM₀ hw hw_lt hac hrnear hdesign
      hτw hb hgw hρ
  let W'_t : Fin 3 → ℝ → RealFieldL2 → ℝ := fun j t A =>
    ∫ Z : Vec3, (fderiv ℝ χ_W (Z + t • e_v j) (e_v j)) * φM Z A
  have hf_Icc : ∀ A : RealFieldL2, 0 ≤ f_A A ∧ f_A A ≤ F_max := fun A => by
    have h2 := (prop_SM_step1_cutoffs (W_ms := W_ms A) (M := M_fn A) hWs hMws).1
    dsimp only [f_A, concreteMassCutoffFun]
    exact ⟨mul_nonneg hFmax.le (sub_nonneg.2 h2.2),
      (mul_le_mul_of_nonneg_left (sub_le_self 1 h2.1) hFmax.le).trans_eq (mul_one F_max)⟩
  have hσW_c1 : ContDiff ℝ 1 (fun A => massCutoffStep (W_ms A / (2 * W_star))) :=
    (massCutoffStep_contDiff (n := 1)).comp (hW_c1.div_const (2 * W_star))
  have hσM_c1 : ContDiff ℝ 1 (fun A => massCutoffStep (M_fn A / (2 * Mw_star))) :=
    (massCutoffStep_contDiff (n := 1)).comp (hM_c1.div_const (2 * Mw_star))
  have hf_c1 : ContDiff ℝ 1 f_A := contDiff_const.mul (contDiff_const.sub (hσW_c1.mul hσM_c1))
  have hf_loc : DependsOnBall R_loc f_A := fun A B hAB => by
    dsimp only [f_A, concreteMassCutoffFun]
    congr 3
    · exact hW_loc A B hAB
    · exact hM_loc A B hAB
  have h2Ws_pos : 0 < 2 * W_star := mul_pos zero_lt_two hWs
  have h2Mws_pos : 0 < 2 * Mw_star := mul_pos zero_lt_two hMws
  have hBst_nn : 0 ≤ smoothTransitionDerivBound := smoothTransitionDerivBound_pos.le
  have hVrW_nn : 0 ≤ volume.real (Metric.closedBall (0 : Vec3) r_W) := ENNReal.toReal_nonneg
  have hVρ_nn : 0 ≤ V_ρ := ENNReal.toReal_nonneg
  have hVrW1_nn : 0 ≤ V_rW1 := ENNReal.toReal_nonneg
  have hMfg_nn : 0 ≤ M_f_grad := by
    have hMv_nn : 0 ≤ Real.sqrt (2 * Real.exp 1 ^ 2 + 2 * Real.exp (4 * M₀) * (smoothTransitionDerivBound / M₀) ^ 2) *
        (Real.sqrt (chiDerivConst / g_s ^ 2) * Real.sqrt (2 * τ / (Real.exp 1 * b_θ ^ 3))) :=
      mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hMvd_nn : 0 ≤ Real.sqrt (chiDerivConst / g_w ^ 2) * Real.sqrt (2 * τ_w / (Real.exp 1 * b ^ 3)) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hCMx_nn : 0 ≤ C_Mx :=
      mul_nonneg (mul_nonneg (inv_nonneg.2 (pow_nonneg hb.le 3)) (div_nonneg (mul_nonneg zero_le_two hBst_nn) hρ.le)) hVρ_nn
    have hMXc_nn : 0 ≤ (2 * r_W * 1 * (Real.sqrt (2 * Real.exp 1 ^ 2 + 2 * Real.exp (4 * M₀) * (smoothTransitionDerivBound / M₀) ^ 2) *
        (Real.sqrt (chiDerivConst / g_s ^ 2) * Real.sqrt (2 * τ / (Real.exp 1 * b_θ ^ 3)))) *
        volume.real (Metric.closedBall (0 : Vec3) r_W)) / a_c :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hrW.le) zero_le_one) hMv_nn) hVrW_nn) hac.le
    have hMW_nn : 0 ≤ (Real.sqrt (2 * Real.exp 1 ^ 2 + 2 * Real.exp (4 * M₀) * (smoothTransitionDerivBound / M₀) ^ 2) *
        (Real.sqrt (chiDerivConst / g_s ^ 2) * Real.sqrt (2 * τ / (Real.exp 1 * b_θ ^ 3)))) *
        volume.real (Metric.closedBall (0 : Vec3) r_W) := mul_nonneg hMv_nn hVrW_nn
    have hMM_nn : 0 ≤ (b ^ 3)⁻¹ * (Real.sqrt (chiDerivConst / g_w ^ 2) * Real.sqrt (2 * τ_w / (Real.exp 1 * b ^ 3))) *
        V_ρ + 3 * C_Mx * ((2 * r_W * 1 * (Real.sqrt (2 * Real.exp 1 ^ 2 + 2 * Real.exp (4 * M₀) * (smoothTransitionDerivBound / M₀) ^ 2) *
            (Real.sqrt (chiDerivConst / g_s ^ 2) * Real.sqrt (2 * τ / (Real.exp 1 * b_θ ^ 3)))) *
            volume.real (Metric.closedBall (0 : Vec3) r_W)) / a_c) :=
      add_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.2 (pow_nonneg hb.le 3)) hMvd_nn) hVρ_nn)
        (mul_nonneg (mul_nonneg (by norm_num) hCMx_nn) hMXc_nn)
    exact mul_nonneg hFmax.le (add_nonneg (mul_nonneg (div_nonneg hBst_nn h2Ws_pos.le) hMW_nn)
      (mul_nonneg (div_nonneg hBst_nn h2Mws_pos.le) hMM_nn))
  have hf_grad_bd : ∀ A : RealFieldL2, ‖fderiv ℝ f_A A‖ ≤ M_f_grad := fun A =>
    norm_fderiv_massCutoff_combo_le_poly (E_R := RealFieldL2) (k := 2) h2Ws_pos h2Mws_pos hFmax
      (hW_c1.differentiable (by decide) A) (hM_c1.differentiable (by decide) A)
      (by rw [← norm_rieszGrad]; exact hW_grad_bd A)
      (by rw [← norm_rieszGrad]; exact hM_grad_bd A)
  have hSig1_factors : ∀ A : RealFieldL2, massCutoffSigma 2 W_star Mw_star (W_ms A) (M_fn A) = 1 →
      deriv massCutoffStep (W_ms A / (2 * W_star)) = 0 ∧
      deriv massCutoffStep (M_fn A / (2 * Mw_star)) = 0 := fun A hSig1 => by
    have h1 := massCutoffStep_mem_Icc (W_ms A / (2 * W_star))
    have h2 := massCutoffStep_mem_Icc (M_fn A / (2 * Mw_star))
    have hσW1 : massCutoffStep (W_ms A / (2 * W_star)) = 1 := le_antisymm h1.2 <| by
      calc (1 : ℝ) = massCutoffStep (W_ms A / (2 * W_star)) * massCutoffStep (M_fn A / (2 * Mw_star)) := hSig1.symm
        _ ≤ massCutoffStep (W_ms A / (2 * W_star)) * 1 := mul_le_mul_of_nonneg_left h2.2 h1.1
        _ = massCutoffStep (W_ms A / (2 * W_star)) := mul_one _
    have hσM1 : massCutoffStep (M_fn A / (2 * Mw_star)) = 1 := le_antisymm h2.2 <| by
      calc (1 : ℝ) = massCutoffStep (W_ms A / (2 * W_star)) * massCutoffStep (M_fn A / (2 * Mw_star)) := hSig1.symm
        _ ≤ 1 * massCutoffStep (M_fn A / (2 * Mw_star)) := mul_le_mul_of_nonneg_right h1.2 h2.1
        _ = massCutoffStep (M_fn A / (2 * Mw_star)) := one_mul _
    exact ⟨deriv_massCutoffStep_eq_zero_of_eq_one hσW1, deriv_massCutoffStep_eq_zero_of_eq_one hσM1⟩
  have hf_fderiv_zero : ∀ A : RealFieldL2, massCutoffSigma 2 W_star Mw_star (W_ms A) (M_fn A) = 1 →
      fderiv ℝ f_A A = 0 := fun A hSig1 => by
    obtain ⟨hdW0, hdM0⟩ := hSig1_factors A hSig1
    exact fderiv_massCutoff_combo_zero_poly (E_R := RealFieldL2) (k := 2) (F_max := F_max)
      (hW_c1.differentiable (by decide) A) (hM_c1.differentiable (by decide) A) hdW0 hdM0
  let f'_t : Fin 3 → ℝ → RealFieldL2 → ℝ := fun j t A =>
    -F_max * (deriv massCutoffStep (W_ms (fieldTranslate (t • e_v j) A) / (2 * W_star)) / (2 * W_star) *
        W'_t j t A * massCutoffStep (M_fn (fieldTranslate (t • e_v j) A) / (2 * Mw_star)) +
      massCutoffStep (W_ms (fieldTranslate (t • e_v j) A) / (2 * W_star)) *
        (deriv massCutoffStep (M_fn (fieldTranslate (t • e_v j) A) / (2 * Mw_star)) / (2 * Mw_star)) *
        M'_t j t A)
  obtain ⟨L_st2, hLst2_nn, hst2_lip⟩ := exists_deriv_massCutoffStep_lip
  let B_st : ℝ := smoothTransitionDerivBound
  let L_f' : ℝ := F_max * (
    ((L_st2 * B_W' / (2 * W_star) ^ 2) * B_W' * 1 + (B_st / (2 * W_star)) * L_W' * 1 +
      (B_st / (2 * W_star)) * B_W' * (B_st * B_M' / (2 * Mw_star))) +
    ((B_st * B_W' / (2 * W_star)) * (B_st / (2 * Mw_star)) * B_M' +
      1 * (L_st2 * B_M' / (2 * Mw_star) ^ 2) * B_M' + 1 * (B_st / (2 * Mw_star)) * L_M'))
  have hMχ1_nn : 0 ≤ M_χ1 := div_nonneg hBst_nn hw.le
  have hBW'_nn : 0 ≤ B_W' := mul_nonneg (mul_nonneg hMχ1_nn (Real.exp_pos 1).le) hVrW1_nn
  have hBXc_nn : 0 ≤ B_Xc' := mul_nonneg (Real.sqrt_nonneg 3) (mul_nonneg (inv_nonneg.2 hac.le)
    (add_nonneg (mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg hrW.le hMχ1_nn) zero_le_one) (Real.exp_pos 1).le) hVrW1_nn)
      (mul_nonneg hBW'_nn hrW.le)))
  have hCMx_nn : 0 ≤ C_Mx :=
    mul_nonneg (mul_nonneg (inv_nonneg.2 (pow_nonneg hb.le 3)) (div_nonneg (mul_nonneg zero_le_two hBst_nn) hρ.le)) hVρ_nn
  have hBM'_nn : 0 ≤ B_M' := mul_nonneg hCMx_nn (add_nonneg hBXc_nn zero_le_one)
  have hLf'_nn : 0 ≤ L_f' := by
    have h1 : 0 ≤ (L_st2 * B_W' / (2 * W_star) ^ 2) * B_W' * 1 :=
      mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hLst2_nn hBW'_nn) (sq_nonneg _)) hBW'_nn) zero_le_one
    have h2 : 0 ≤ (B_st / (2 * W_star)) * L_W' * 1 :=
      mul_nonneg (mul_nonneg (div_nonneg hBst_nn h2Ws_pos.le) hLW'_nn) zero_le_one
    have h3 : 0 ≤ (B_st / (2 * W_star)) * B_W' * (B_st * B_M' / (2 * Mw_star)) :=
      mul_nonneg (mul_nonneg (div_nonneg hBst_nn h2Ws_pos.le) hBW'_nn) (div_nonneg (mul_nonneg hBst_nn hBM'_nn) h2Mws_pos.le)
    have h4 : 0 ≤ (B_st * B_W' / (2 * W_star)) * (B_st / (2 * Mw_star)) * B_M' :=
      mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hBst_nn hBW'_nn) h2Ws_pos.le) (div_nonneg hBst_nn h2Mws_pos.le)) hBM'_nn
    have h5 : 0 ≤ 1 * (L_st2 * B_M' / (2 * Mw_star) ^ 2) * B_M' :=
      mul_nonneg (mul_nonneg zero_le_one (div_nonneg (mul_nonneg hLst2_nn hBM'_nn) (sq_nonneg _))) hBM'_nn
    have h6 : 0 ≤ 1 * (B_st / (2 * Mw_star)) * L_M' :=
      mul_nonneg (mul_nonneg zero_le_one (div_nonneg hBst_nn h2Mws_pos.le)) hLM'_nn
    exact mul_nonneg hFmax.le (add_nonneg (add_nonneg (add_nonneg h1 h2) h3) (add_nonneg (add_nonneg h4 h5) h6))
  have h1d : ∀ (j : Fin 3) (A : RealFieldL2),
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt (fun u => f_A (fieldTranslate (u • e_v j) A)) (f'_t j t A) t) ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, |f'_t j t A| ≤ B_f') ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, |f'_t j t A - f'_t j 0 A| ≤ L_f' * |t|) := fun j A =>
    massCutoff_shift_deriv_lip_1d hWs hMws hFmax hBW'_nn hBM'_nn hLW'_nn hLM'_nn hLst2_nn hst2_lip
      (fun t ht => hW_sderiv j A t ht) (fun t ht => hM_sderiv j A t ht)
      (fun t ht => hW'_bd j t A ht) (fun t ht => hM'_bd j t A ht)
      (fun t ht => hW'_lip j A t ht) (fun t ht => hM'_lip j A t ht)
  have hf'_off : ∀ A ∉ Γ'_R, ∀ j : Fin 3, f'_t j 0 A = 0 := fun A hnotGR j => by
    have hW0 : W'_t j 0 A = 0 := hW'_zero A hnotGR j
    dsimp only [f'_t]
    rw [zero_smul, fieldTranslate_zero, hW0, mul_zero, zero_mul, zero_add]
    by_cases hW_lt : W_ms A < 2 * W_star
    · have hle1 : W_ms A / (2 * W_star) ≤ 1 := (div_le_one h2Ws_pos).2 hW_lt.le
      rw [massCutoffStep_eq_zero_of_le_one hle1, zero_mul, zero_mul, mul_zero]
    · push Not at hW_lt
      have hW_2ac : 2 * a_c ≤ W_ms A := (mul_le_mul_of_nonneg_left hac_le_Ws zero_le_two).trans hW_lt
      rw [hM'_zero A hnotGR hW_2ac j, mul_zero, mul_zero]
  have hf'_sig1 : ∀ A : RealFieldL2, massCutoffSigma 2 W_star Mw_star (W_ms A) (M_fn A) = 1 →
      ∀ j : Fin 3, f'_t j 0 A = 0 := fun A hSig1 j => by
    obtain ⟨hdW0, hdM0⟩ := hSig1_factors A hSig1
    dsimp only [f'_t]
    rw [zero_smul, fieldTranslate_zero, hdW0, hdM0, zero_div, zero_div, zero_mul, zero_mul,
      mul_zero, zero_mul, add_zero, mul_zero]
  exact ⟨hf_c1, hf_loc, hf_Icc, hMfg_nn, hf_grad_bd, hf_fderiv_zero,
    f'_t, L_f', hLf'_nn, fun j A t ht => (h1d j A).1 t ht, fun j t A ht => (h1d j A).2.1 t ht,
    fun j A t ht => (h1d j A).2.2 t ht, hf'_off, hf'_sig1⟩

/-- **Complete `InClassC` Realization and Pointwise Agmon Support Calculus for the Concrete
Mass Cutoff `f = F_max (1 - Σ₂)` on `physFieldChannel π R`** (`sec8_constructive.tex:96-106`):
produces the exact `InClassC` operators `G_f, D_f`, measurable pointwise translation derivatives
`d_f j` vanishing identically off `Γ'_R_q`, explicit carré du champ `γ_f ≤ M_f_grad²`,
exact `L_bad` bound `(1/2) c ∑_j (d_f j)² ≤ L_bad`, and exact non-gap support implication
`0 < f ∨ 0 < (c ∑_j (d_f j)² + γ_f) → Ξ₀ = 1`! -/
theorem paperII_massCutoff_inClassC {s : ℝ} (P : BlockProj s)
    {c τ b_θ g_s R_c M₀ r_W w a_c r_near τ_w b g_w ρ W_star Mw_star F_max R_loc R : ℝ}
    (hc : 0 ≤ c) (hτ : 0 < τ) (hbθ : 0 < b_θ) (hgs : 0 < g_s) (hRc : 0 < R_c) (hM₀ : 0 < M₀)
    (hw : 0 < w) (hw_lt : w < r_W) (hac : 0 < a_c) (hrnear : 0 ≤ r_near)
    (hdesign : r_near ≤ r_W - w - R_c)
    (hτw : 0 < τ_w) (hb : 0 < b) (hgw : 0 < g_w) (hρ : 0 < ρ)
    (hWs : 0 < W_star) (hMws : 0 < Mw_star) (hac_le_Ws : a_c ≤ W_star) (hFmax : 0 < F_max)
    (hRloc1 : r_W + R_c + Real.sqrt 3 * (b_θ + s) ≤ R_loc)
    (hRloc2 : r_W + ρ + Real.sqrt 3 * (b + s) ≤ R_loc)
    (hR : 0 < R) (hR_compat : R_loc + 1 ≤ R) :
    let Aq := physFieldA Real.pi R Real.pi_pos hR
    let f_A := concreteMassCutoffFun P τ b_θ g_s R_c M₀ r_W w a_c τ_w b g_w ρ W_star Mw_star F_max
    let Ξ₀ := concreteMassIndicatorXi0 P τ b_θ g_s R_c M₀ r_W w a_c τ_w b g_w ρ W_star Mw_star
    let f_q : QSpace PhysQIdx → ℝ := fun q => f_A (Aq q)
    let χ_W := coreWindow r_W w
    let φM := coreWeight P τ b_θ g_s R_c M₀
    let X_c := coreLocator χ_W φM a_c
    let Γ'_R_q : Set (QSpace PhysQIdx) := {q | ∃ y : Vec3,
      r_W - w - R_c ≤ ‖y‖ ∧ ‖y‖ ≤ r_W + R_c ∧ 0 < depInd P τ b_θ g_s y (Aq q)}
    let M_f_grad := concreteMassCutoffGradBound τ b_θ g_s M₀ r_W a_c τ_w b g_w ρ W_star Mw_star F_max
    let L_bad := concreteMassCutoffLBad c r_W w a_c b ρ W_star Mw_star F_max
    MeasurableSet Γ'_R_q ∧
    ∃ (hf : MemLp (fun q => (f_q q : ℂ)) ⊤ (qMeasure PhysQIdx))
      (G_f : FockSpace (TransversePhotonSpace 3) →L[ℂ]
        HilbertTensor (TransversePhotonSpace 3) (FockSpace (TransversePhotonSpace 3)))
      (D_f : Fin 3 → FockSpace (TransversePhotonSpace 3) →L[ℂ] FockSpace (TransversePhotonSpace 3))
      (d_f : Fin 3 → QSpace PhysQIdx → ℝ)
      (hd : ∀ j, MemLp (fun q => (d_f j q : ℂ)) ⊤ (qMeasure PhysQIdx))
      (γ_f : QSpace PhysQIdx → ℝ)
      (hγ : MemLp (fun q => (γ_f q : ℂ)) ⊤ (qMeasure PhysQIdx)),
      InClassC (reflectionConj 3) physRealBasis physRealBasis_isReal sqrtOmegaOp physShiftGroup
        (fockMulOp (reflectionConj 3) physRealBasis physRealBasis_isReal (fun q => (f_q q : ℂ)) hf) G_f D_f ∧
      (∀ j, D_f j = fockMulOp (reflectionConj 3) physRealBasis physRealBasis_isReal (fun q => (d_f j q : ℂ)) (hd j)) ∧
      carreDuChamp G_f = fockMulOp (reflectionConj 3) physRealBasis physRealBasis_isReal (fun q => (γ_f q : ℂ)) hγ ∧
      Measurable f_q ∧ (∀ j, Measurable (d_f j)) ∧ Measurable γ_f ∧
      (∀ q, 0 ≤ f_q q ∧ f_q q ≤ F_max) ∧
      (∀ q, 0 ≤ γ_f q ∧ γ_f q ≤ M_f_grad ^ 2) ∧
      (∀ q, q ∉ Γ'_R_q → ∀ j : Fin 3, d_f j q = 0) ∧
      (∀ q, (1 / 2) * (c * ∑ j : Fin 3, (d_f j q) ^ 2) ≤ L_bad) ∧
      (∀ q, coreLocatorMass χ_W φM (Aq q) < 2 * W_star ∨
            levelKappaMass (windowProfile ρ) (depInd P τ_w b g_w) b (X_c (Aq q)) (Aq q) < 2 * Mw_star →
            F_max ≤ f_q q) ∧
      (∀ q, 0 < f_q q ∨ 0 < (c * (∑ j : Fin 3, (d_f j q) ^ 2) + γ_f q) → Ξ₀ (Aq q) = 1) := by
  intro Aq f_A Ξ₀ f_q χ_W φM X_c Γ'_R_q M_f_grad L_bad
  have hGR_m : MeasurableSet Γ'_R_q :=
    measurableSet_preimage_physFieldA_of_isOpen Real.pi R Real.pi_pos hR
      (isOpen_coreWindowEdgeAnnulus P hτ hbθ)
  refine ⟨hGR_m, ?_⟩
  let ch := physFieldChannel Real.pi R Real.pi_pos hR
  have hU_shift := physFieldChannel_localShiftCompat Real.pi_pos hR hR_compat
  have hA_meas := physFieldChannel_hA_meas Real.pi R Real.pi_pos hR
  have hι_contr := physFieldChannel_hι_contr Real.pi R Real.pi_pos hR
  let W_ms : RealFieldL2 → ℝ := coreLocatorMass χ_W φM
  let M_fn : RealFieldL2 → ℝ := fun A => levelKappaMass (windowProfile ρ) (depInd P τ_w b g_w) b (X_c A) A
  let e_v : Fin 3 → Vec3 := fun j => EuclideanSpace.single j (1 : ℝ)
  obtain ⟨hf_c1, hf_loc, hf_Icc, hMfg_nn, hf_grad_bd, hf_fderiv_zero,
      f'_t, L_f', hLf'_nn, hf_sderiv, hf'_bd, hf'_lip, hf'_off, hf'_sig1⟩ :=
    concrete_massCutoffFun_calculus P hτ hbθ hgs hRc hM₀ hw hw_lt hac hrnear hdesign
      hτw hb hgw hρ hWs hMws hac_le_Ws hFmax hRloc1 hRloc2
  let f_t : Fin 3 → ℝ → RealFieldL2 → ℝ := fun j t A => f_A (fieldTranslate (t • e_v j) A)
  let V_rW1 : ℝ := volume.real (Metric.closedBall (0 : Vec3) (r_W + 1))
  let V_ρ : ℝ := volume.real (Metric.closedBall (0 : Vec3) ρ)
  let M_χ1 : ℝ := smoothTransitionDerivBound / w
  let B_W' : ℝ := M_χ1 * Real.exp 1 * V_rW1
  let B_Xc_coord : ℝ := a_c⁻¹ * ((r_W * M_χ1 + 1) * Real.exp 1 * V_rW1 + M_χ1 * Real.exp 1 * V_rW1 * r_W)
  let B_Xc' : ℝ := Real.sqrt 3 * B_Xc_coord
  let C_Mx : ℝ := (b ^ 3)⁻¹ * (2 * smoothTransitionDerivBound / ρ) * V_ρ
  let B_M' : ℝ := C_Mx * (B_Xc' + 1)
  let B_f' : ℝ := F_max * ((smoothTransitionDerivBound / (2 * W_star)) * B_W' +
    (smoothTransitionDerivBound / (2 * Mw_star)) * B_M')
  -- Measurability of `f_t`, `f'_t j 0`, and `γ_f`
  have hft_meas_r : ∀ j t, Measurable (fun q => f_t j t (ch.A q)) := fun j t =>
    hA_meas (f_t j t) (hf_c1.continuous.comp (fieldTranslate (t • e_v j)).continuous)
  have hf'0_meas_r : ∀ j, Measurable (fun q => f'_t j 0 (ch.A q)) := fun j => by
    have hlim : ∀ q : QSpace PhysQIdx,
        Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (f_t j (((n : ℝ) + 1)⁻¹) (ch.A q) - f_t j 0 (ch.A q)))
          atTop (𝓝 (f'_t j 0 (ch.A q))) := fun q => by
      have hd := (hf_sderiv j (ch.A q) 0 ⟨by norm_num, by norm_num⟩).tendsto_slope_zero_right
      have hseq : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
          (Eventually.of_forall fun n : ℕ =>
            show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ from inv_pos.2 (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one))
      exact (hd.comp hseq).congr fun n => by simp [f_t, f_A, e_v, smul_eq_mul, inv_inv]
    exact measurable_of_tendsto_metrizable
      (fun n => measurable_const.mul ((hft_meas_r j (((n : ℝ) + 1)⁻¹)).sub (hft_meas_r j 0)))
      (tendsto_pi_nhds.2 hlim)
  -- Wire into `FieldChannel.inClassC_of_contDiff1_trans_local`
  obtain ⟨hf_mem, G_f, hd_mem, hInC_f, hΓ_f⟩ := ch.inClassC_of_contDiff1_trans_local hf_c1 hFmax.le hMfg_nn
    (fun A => by rw [abs_of_nonneg (hf_Icc A).1]; exact (hf_Icc A).2)
    hf_grad_bd f_t f'_t
    (fun j A => by dsimp only [f_t]; rw [zero_smul, fieldTranslate_zero])
    (fun j t => (Complex.continuous_ofReal.measurable.comp (hft_meas_r j t)).aestronglyMeasurable)
    (fun j t => ⟨F_max, fun A => by dsimp only [f_t]; rw [abs_of_nonneg (hf_Icc _).1]; exact (hf_Icc _).2⟩)
    (fun j => (Complex.continuous_ofReal.measurable.comp (hf'0_meas_r j)).aestronglyMeasurable)
    (fun j => ⟨B_f', fun A => hf'_bd j 0 A ⟨by norm_num, by norm_num⟩⟩)
    zero_lt_one hLf'_nn hU_shift.trans_alg
    (fun j t htIcc h0 ht => by
      have h0_eq : fockMulOp (reflectionConj 3) physRealBasis physRealBasis_isReal
            (fun q => (f_t j 0 (ch.A q) : ℂ)) h0 =
          fockMulOp (reflectionConj 3) physRealBasis physRealBasis_isReal
            (fun q => (f_A (ch.A q) : ℂ))
            (h0.ae_eq (Eventually.of_forall fun q => by dsimp only [f_t]; rw [zero_smul, fieldTranslate_zero])) :=
        fockMulOp_congr_ae (reflectionConj 3) physRealBasis physRealBasis_isReal _ _
          (Eventually.of_forall fun q => by dsimp only [f_t]; rw [zero_smul, fieldTranslate_zero])
      rw [h0_eq]
      exact hU_shift.shift_eq j t htIcc f_A hf_loc hf_c1.continuous
        ⟨F_max, fun A => by rw [abs_of_nonneg (hf_Icc A).1]; exact (hf_Icc A).2⟩ _ ht)
    hf_sderiv hf'_lip
  -- Explicit carré du champ `γ_f` and operator identity
  have hrc : Continuous (rieszGrad f_A) := continuous_rieszGrad_poly' hf_c1
  let d_f : Fin 3 → QSpace PhysQIdx → ℝ := fun j q => f'_t j 0 (ch.A q)
  let γ_f : QSpace PhysQIdx → ℝ := fun q => 2 * ‖ch.ι_S (rieszGrad f_A (ch.A q))‖ ^ 2
  have hγ_meas : Measurable γ_f :=
    hA_meas (fun A => 2 * ‖ch.ι_S (rieszGrad f_A A)‖ ^ 2)
      (((ch.ι_S.continuous.comp hrc).norm.pow 2).const_mul 2)
  have hγ_bd : ∀ q, γ_f q ≤ M_f_grad ^ 2 := fun q => by
    dsimp only [γ_f]
    have h1 := hι_contr (rieszGrad f_A (ch.A q))
    have h2 : ‖rieszGrad f_A (ch.A q)‖ ≤ M_f_grad := by rw [norm_rieszGrad]; exact hf_grad_bd (ch.A q)
    exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) h2 2)
  have hγ_mem : MemLp (fun q => (γ_f q : ℂ)) ⊤ (qMeasure PhysQIdx) := by
    refine memLp_top_of_bound (C := M_f_grad ^ 2)
      (Complex.continuous_ofReal.measurable.comp hγ_meas).aestronglyMeasurable
      (Eventually.of_forall fun q => ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg zero_le_two (sq_nonneg _))]
    exact hγ_bd q
  have hΓ_eq : carreDuChamp G_f =
      fockMulOp (reflectionConj 3) physRealBasis physRealBasis_isReal (fun q => (γ_f q : ℂ)) hγ_mem := by
    refine clm_eq_of_selfAdjoint_re_inner_eq' (carreDuChamp_isSelfAdjoint G_f)
      (fockMulOp_isSelfAdjoint_of_real (reflectionConj 3) physRealBasis physRealBasis_isReal _
        (Eventually.of_forall fun _ => Complex.ofReal_im _)) fun ψ => ?_
    rw [hΓ_f ψ, re_inner_fockMulOp_eq_integral_stateMeasure (reflectionConj 3) physRealBasis physRealBasis_isReal ψ hγ_mem]
  have hd_off : ∀ q, q ∉ Γ'_R_q → ∀ j : Fin 3, d_f j q = 0 := fun q hnotGR j =>
    hf'_off (ch.A q) hnotGR j
  have hd_on : ∀ q, (1 / 2) * (c * ∑ j : Fin 3, (d_f j q) ^ 2) ≤ L_bad := fun q => by
    have hsum : ∑ j : Fin 3, (d_f j q) ^ 2 ≤ 3 * B_f' ^ 2 := by
      calc ∑ j : Fin 3, (d_f j q) ^ 2
          ≤ ∑ _j : Fin 3, B_f' ^ 2 := Finset.sum_le_sum fun j _ => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf'_bd j 0 (ch.A q) ⟨by norm_num, by norm_num⟩) 2
        _ = 3 * B_f' ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hc) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    refine h1.trans_eq ?_; dsimp only [L_bad, concreteMassCutoffLBad, B_f', B_M', C_Mx, B_Xc', B_Xc_coord, B_W', M_χ1, V_ρ, V_rW1]; ring
  have hSM_sub : ∀ q, W_ms (Aq q) < 2 * W_star ∨ M_fn (Aq q) < 2 * Mw_star → F_max ≤ f_q q := fun q hbad => by
    have h0 := (prop_SM_step1_cutoffs (W_ms := W_ms (Aq q)) (M := M_fn (Aq q)) hWs hMws).2.2.2.2 hbad
    dsimp only [f_q, f_A, concreteMassCutoffFun]
    rw [h0, sub_zero, mul_one]
  have hsupp : ∀ q, 0 < f_q q ∨ 0 < (c * (∑ j : Fin 3, (d_f j q) ^ 2) + γ_f q) → Ξ₀ (Aq q) = 1 := by
    intro q hZ
    have hstep := prop_SM_step1_cutoffs (W_ms := W_ms (Aq q)) (M := M_fn (Aq q)) hWs hMws
    suffices hlt : massCutoffSigma 2 W_star Mw_star (W_ms (Aq q)) (M_fn (Aq q)) < 1 from
      (hstep.2.2.2.1 hlt).2
    by_contra hge; push Not at hge
    have hSig1 : massCutoffSigma 2 W_star Mw_star (W_ms (Aq q)) (M_fn (Aq q)) = 1 :=
      le_antisymm hstep.1.2 hge
    have hf0 : f_q q = 0 := by dsimp only [f_q, f_A, concreteMassCutoffFun]; rw [hSig1, sub_self, mul_zero]
    have hd0 : ∀ j : Fin 3, d_f j q = 0 := fun j => hf'_sig1 (Aq q) hSig1 j
    have hγ0 : γ_f q = 0 := by
      dsimp only [γ_f]
      have hrg0 : rieszGrad f_A (Aq q) = 0 := by
        unfold rieszGrad; change (InnerProductSpace.toDual ℝ RealFieldL2).symm (fderiv ℝ f_A (Aq q)) = 0
        rw [hf_fderiv_zero (Aq q) hSig1, map_zero]
      change 2 * ‖ch.ι_S (rieszGrad f_A (Aq q))‖ ^ 2 = 0
      rw [hrg0, map_zero, norm_zero, zero_pow two_ne_zero, mul_zero]
    rcases hZ with hpos | hpos
    · rw [hf0] at hpos; exact lt_irrefl 0 hpos
    · have hsum0 : ∑ j : Fin 3, (d_f j q) ^ 2 = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hd0 j, zero_pow two_ne_zero]
      rw [hsum0, mul_zero, hγ0, add_zero] at hpos; exact lt_irrefl 0 hpos
  exact ⟨hf_mem, G_f, fun j => fockMulOp (reflectionConj 3) physRealBasis physRealBasis_isReal
      (fun q => (d_f j q : ℂ)) (hd_mem j),
    d_f, hd_mem, γ_f, hγ_mem, hInC_f, fun _ => rfl, hΓ_eq,
    hA_meas f_A hf_c1.continuous, hf'0_meas_r, hγ_meas,
    fun q => hf_Icc (Aq q),
    fun q => ⟨mul_nonneg zero_le_two (sq_nonneg _), hγ_bd q⟩,
    hd_off, hd_on, hSM_sub, hsupp⟩

/-! #### 4.4 Concrete Proposition 11.6 (`prop:massloc`) Wiring to `Ξ₀ = 0` -/

/-- **Paper II, Proposition 11.6 (`prop:massloc`, `sec8_constructive.tex:30-90`) — Concrete Assembly**:
on any configuration `A : RealFieldL2` satisfying the Step 4–5 core & level-`κ` depression volume
bounds (`∫_{C''} d ≥ V_♭`, `∫_{C''} d_w ≥ V^w_♭`, `∫_{B(0, D_C/2)ᶜ} d ≤ V_♭ / 8` so that
`M(Y) ≤ M₀ / 2 < M₀` outside `B(0, R_c + D_C/2)`), with `R_c = D_C`, `M₀ = V_♭ / (4 |B_{R_c}|)`,
`W_* = (1/8) exp(4 M₀) |B_{R_c/2}|`, `M^w_* = b⁻³ V^w_♭ / 8`, `R_c / 2 ≤ r_W - w`, `a_c = W_*`,
and `R_c + D_C ≤ ρ / 2`:
1. `8 * W_* ≤ coreLocatorMass χ_W φM A`,
2. `‖coreLocator χ_W φM W_* A‖ ≤ R_c + D_C / 2`,
3. `8 * M^w_* ≤ levelKappaMass (windowProfile ρ) d_w b (X_c A) A`,
4. **`concreteMassIndicatorXi0 ... A = 0`** (`Ξ₀(A) = 0`)! -/
theorem paperII_prop_massloc_concrete {s : ℝ} (P : BlockProj s)
    {τ b_θ g_s R_c D_C r_W w τ_w b g_w ρ V_flat V_w_flat : ℝ}
    (hτ : 0 < τ) (hbθ : 0 < b_θ) (hRc : 0 < R_c) (hRc_eq : R_c = D_C)
    (hw : 0 < w) (hw_lt : w < r_W) (hχ_in : R_c / 2 ≤ r_W - w)
    (hτw : 0 < τ_w) (hb : 0 < b) (hρ : 0 < ρ) (hρ_ge : R_c + D_C ≤ ρ / 2)
    (hVf : 0 < V_flat) (hVwf : 0 < V_w_flat)
    {C_box : Set Vec3} (hC_m : MeasurableSet C_box)
    (hC_sub : C_box ⊆ Metric.ball (0 : Vec3) (D_C / 2))
    (A : RealFieldL2)
    (hd_int : Integrable (fun y => depInd P τ b_θ g_s y A) volume)
    (hC_mass : V_flat ≤ ∫ y in C_box, depInd P τ b_θ g_s y A)
    (hFar_mass : ∫ y in (Metric.ball (0 : Vec3) (D_C / 2))ᶜ, depInd P τ b_θ g_s y A ≤ V_flat / 8)
    (hCw_mass : V_w_flat ≤ ∫ y in C_box, depInd P τ_w b g_w y A) :
    let volRc := volume.real (Metric.ball (0 : Vec3) R_c)
    let M₀ := V_flat / (4 * volRc)
    let W_star := (1 / 8) * Real.exp (4 * M₀) * volume.real (Metric.ball (0 : Vec3) (R_c / 2))
    let Mw_star := (1 / b) ^ 3 * V_w_flat / 8
    let χ_W := coreWindow r_W w
    let φM := coreWeight P τ b_θ g_s R_c M₀
    let X_c := coreLocator χ_W φM W_star
    8 * W_star ≤ coreLocatorMass χ_W φM A ∧
    ‖X_c A‖ ≤ R_c + D_C / 2 ∧
    8 * Mw_star ≤ levelKappaMass (windowProfile ρ) (depInd P τ_w b g_w) b (X_c A) A ∧
    concreteMassIndicatorXi0 P τ b_θ g_s R_c M₀ r_W w W_star τ_w b g_w ρ W_star Mw_star A = 0 := by
  intro volRc M₀ W_star Mw_star χ_W φM X_c
  have hrW : 0 < r_W := hw.trans hw_lt
  have hvolRc_pos : 0 < volRc :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Vec3) hRc).ne'
      (measure_ball_lt_top (x := (0 : Vec3)) (r := R_c)).ne
  have hvolHalf_pos : 0 < volume.real (Metric.ball (0 : Vec3) (R_c / 2)) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Vec3) (by positivity)).ne'
      (measure_ball_lt_top (x := (0 : Vec3)) (r := R_c / 2)).ne
  have hM₀_pos : 0 < M₀ := div_pos hVf (by positivity)
  have hWs_pos : 0 < W_star := by dsimp only [W_star]; positivity
  have hMws_pos : 0 < Mw_star := by dsimp only [Mw_star]; positivity
  have hφ_cont : Continuous (fun Y => φM Y A) :=
    (phiWeight_contDiff M₀ (n := 0)).continuous.comp
      (continuous_uncurry_left' (continuous_coreBallMass_prod P hτ hbθ g_s R_c) A)
  have hW_int : Integrable (fun Y : Vec3 => χ_W Y * φM Y A) volume := by
    set B := Metric.closedBall (0 : Vec3) r_W
    have hio : IntegrableOn (fun Y => χ_W Y * φM Y A) B volume :=
      ((coreWindow_contDiff hw hw_lt (n := 0)).continuous.mul hφ_cont).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)
    have heq : (fun Y => χ_W Y * φM Y A) = B.indicator (fun Y => χ_W Y * φM Y A) := by
      funext Y; by_cases hY : Y ∈ B
      · rw [Set.indicator_of_mem hY]
      · rw [Set.indicator_of_notMem hY]
        have hgt : r_W < ‖Y‖ := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hY
        dsimp only [χ_W]; rw [coreWindow_eq_zero hw hgt.le, zero_mul]
    rw [heq]; exact hio.integrable_indicator measurableSet_closedBall
  have hYw_int : Integrable (fun Y : Vec3 => (χ_W Y * φM Y A) • Y) volume := by
    set B := Metric.closedBall (0 : Vec3) r_W
    have hio : IntegrableOn (fun Y => (χ_W Y * φM Y A) • Y) B volume :=
      (((coreWindow_contDiff hw hw_lt (n := 0)).continuous.mul hφ_cont).smul continuous_id).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)
    have heq : (fun Y => (χ_W Y * φM Y A) • Y) = B.indicator (fun Y => (χ_W Y * φM Y A) • Y) := by
      funext Y; by_cases hY : Y ∈ B
      · rw [Set.indicator_of_mem hY]
      · rw [Set.indicator_of_notMem hY]
        have hgt : r_W < ‖Y‖ := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hY
        dsimp only [χ_W]; rw [coreWindow_eq_zero hw hgt.le, zero_mul, zero_smul]
    rw [heq]; exact hio.integrable_indicator measurableSet_closedBall
  -- Step 6(a): `8 W_* ≤ W_ms A`
  have h6a : 8 * W_star ≤ coreLocatorMass χ_W φM A :=
    prop_massloc_step6a hRc hRc_eq hVf hC_m hC_sub
      (fun y => (depInd_mem_Icc P τ b_θ g_s y A).1) hd_int hC_mass
      (fun Y => (coreWindow_mem_Icc r_W w Y).1)
      (fun Y hY => coreWindow_eq_one hw (by
        have hlt : ‖Y‖ < R_c / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hY
        linarith))
      hW_int
  -- Step 6(b): `‖X_c A‖ ≤ R_c + D_C / 2`
  have hw_supp : ∀ Y : Vec3, R_c + D_C / 2 < ‖Y‖ → χ_W Y * φM Y A = 0 := fun Y hY => by
    have hdisj : Metric.ball Y R_c ⊆ (Metric.ball (0 : Vec3) (D_C / 2))ᶜ := fun y hy hyB => by
      have h1 : ‖y - Y‖ < R_c := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have h2 : ‖y‖ < D_C / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hyB
      have htri : ‖Y‖ ≤ ‖y‖ + ‖y - Y‖ := by
        have := norm_sub_le y (y - Y); simpa [sub_sub_cancel] using this
      linarith
    have hint_le : ∫ y in Metric.ball Y R_c, depInd P τ b_θ g_s y A ≤ V_flat / 8 :=
      (setIntegral_mono_set hd_int.integrableOn
        (ae_of_all _ fun y => (depInd_mem_Icc P τ b_θ g_s y A).1)
        (Eventually.of_forall hdisj)).trans hFar_mass
    have hM_le : coreBallMass P τ b_θ g_s R_c Y A ≤ M₀ := by
      unfold coreBallMass
      calc volRc⁻¹ * ∫ y in Metric.ball Y R_c, depInd P τ b_θ g_s y A
          ≤ volRc⁻¹ * (V_flat / 8) := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.2 hvolRc_pos.le)
        _ ≤ V_flat / (4 * volRc) := by
            rw [inv_mul_eq_div, div_div]; exact div_le_div_of_nonneg_left hVf.le (by positivity) (by linarith)
    have hφ0 : φM Y A = 0 := phiWeight_eq_zero hM₀_pos hM_le
    rw [hφ0, mul_zero]
  have h6b : ‖X_c A‖ ≤ R_c + D_C / 2 :=
    prop_massloc_step6b (by linarith) hWs_pos
      (fun Y => mul_nonneg (coreWindow_mem_Icc r_W w Y).1 (coreWeight_range P hτ hbθ hRc Y A).1)
      hW_int hYw_int hw_supp h6a
  -- Step 6(c): `8 M^w_* ≤ M A`
  have hM_int : Integrable (fun Y : Vec3 => windowProfile ρ ‖Y - X_c A‖ * depInd P τ_w b g_w Y A) volume := by
    set Bx := Metric.closedBall (X_c A) ρ
    have hcont : Continuous (fun Y : Vec3 => windowProfile ρ ‖Y - X_c A‖ * depInd P τ_w b g_w Y A) :=
      ((windowCutoffVec_contDiff hρ (n := 0)).continuous.comp (continuous_id.sub continuous_const)).mul
        (continuous_uncurry_left' (continuous_depInd_prod P hτw hb g_w) A)
    have heq : (fun Y : Vec3 => windowProfile ρ ‖Y - X_c A‖ * depInd P τ_w b g_w Y A) =
        Bx.indicator (fun Y => windowProfile ρ ‖Y - X_c A‖ * depInd P τ_w b g_w Y A) := by
      funext Y; by_cases hY : Y ∈ Bx
      · rw [Set.indicator_of_mem hY]
      · rw [Set.indicator_of_notMem hY]
        have hgt : ρ < ‖Y - X_c A‖ := by simpa [Bx, Metric.mem_closedBall, dist_eq_norm] using hY
        rw [windowProfile_eq_zero hρ hgt.le, zero_mul]
    rw [heq]
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).integrable_indicator
      measurableSet_closedBall
  have h6c : 8 * Mw_star ≤ levelKappaMass (windowProfile ρ) (depInd P τ_w b g_w) b (X_c A) A := by
    have h := prop_massloc_step6c (R_star := 1) zero_lt_one hb hρ hC_m hC_sub h6b hρ_ge
      (fun Y => (depInd_mem_Icc P τ_w b g_w Y A).1) hM_int hCw_mass
    simpa only [Mw_star, levelKappaMass, one_div, inv_pow] using h
  -- Conclude `Ξ₀ A = 0` from `prop_SM_step1_cutoffs`
  have hXi0 : concreteMassIndicatorXi0 P τ b_θ g_s R_c M₀ r_W w W_star τ_w b g_w ρ W_star Mw_star A = 0 := by
    have h4 := (prop_SM_step1_cutoffs hWs_pos hMws_pos).2.2.1 h6a h6c
    dsimp only [concreteMassIndicatorXi0]; rw [h4, sub_self]
  exact ⟨h6a, h6b, h6c, hXi0⟩

end MassCutoffInClassC

/-! ### Section 5: Concrete Paper II Proposition 7.5 / 11.7 (`prop:SM` / `prop:SMexpl`) -/

section PropositionSMConcrete

private lemma integral_stateMeasure_fockMulOp_exp {ι ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (J : Conjugation ℌ) (b_onb : HilbertBasis ι ℂ ℌ)
    (hb_onb : ∀ i, J.toEquiv (b_onb i) = b_onb i)
    {f : QSpace ι → ℝ} (hf : MemLp (fun q => (f q : ℂ)) ⊤ (qMeasure ι))
    (ψ : FockSpace ℌ) (V : QSpace ι → ℝ) :
    let X_exp := fockMulOp J b_onb hb_onb (fun q => (Real.exp (f q) : ℂ))
      (memLp_top_comp_real hf Real.continuous_exp)
    ∫ q, Real.exp (2 * f q) * V q ∂stateMeasure J b_onb hb_onb ψ =
      ∫ q, V q ∂stateMeasure J b_onb hb_onb (X_exp ψ) := by
  intro X_exp
  rw [integral_stateMeasure_eq J b_onb hb_onb ψ, integral_stateMeasure_eq J b_onb hb_onb (X_exp ψ)]
  refine integral_congr_ae ?_
  have hmul_ae : (wisEquiv J b_onb hb_onb (X_exp ψ) : QSpace ι → ℂ) =ᵐ[qMeasure ι]
      fun q => (Real.exp (f q) : ℂ) * (wisEquiv J b_onb hb_onb ψ : QSpace ι → ℂ) q := by
    rw [wisEquiv_fockMulOp]
    exact qMulOp_coeFn (fun q => (Real.exp (f q) : ℂ)) (memLp_top_comp_real hf Real.continuous_exp)
      (wisEquiv J b_onb hb_onb ψ)
  filter_upwards [hmul_ae] with q hq
  rw [hq, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    ← Real.exp_nat_mul, Nat.cast_ofNat]
  ring

private lemma fiberHamiltonian_zero_eig_hH_res_of_eq (data : CouplingData 3) (c e : ℝ) (hc : 0 < c)
    (H₁ : SelfAdjointOperator (FockSpace (TransversePhotonSpace 3)))
    (heq : H₁ = fiberHamiltonian data c e 1 hc zero_lt_one 0)
    (ψ : H₁.toPMap.domain)
    (heig : H₁.toPMap ψ =
      (infSpectrum H₁.toPMap : ℂ) • (ψ : FockSpace (TransversePhotonSpace 3))) :
    ∃ (hψ_S : (ψ : FockSpace (TransversePhotonSpace 3)) ∈ (weightedAnnihilate sqrtOmegaOp).domain)
      (hψ_V : ∀ j : Fin 3, (ψ : FockSpace (TransversePhotonSpace 3)) ∈ (partIIVelOp data e j).domain),
      ∀ φ : fiberFormDomain 3,
        (c / 2) * ∑ j : Fin 3,
            (⟪partIIVelOp data e j ⟨φ.1, φ.2⟩, partIIVelOp data e j ⟨ψ.1, hψ_V j⟩⟫_ℂ).re +
          (⟪weightedAnnihilate sqrtOmegaOp ⟨φ.1, weightedAnnihilate_sqrtOmega_domain_eq_Hf_form.symm ▸ φ.2.2⟩,
            weightedAnnihilate sqrtOmegaOp ⟨ψ.1, hψ_S⟩⟫_ℂ).re =
        (⟪φ.1, (infSpectrum H₁.toPMap : ℂ) • ψ.1 + (0 : FockSpace (TransversePhotonSpace 3))⟫_ℂ).re := by
  subst heq
  let hψ_f : ψ.1 ∈ fiberFormDomain 3 := ψ.2.1
  let hψ_S : ψ.1 ∈ (weightedAnnihilate sqrtOmegaOp).domain :=
    weightedAnnihilate_sqrtOmega_domain_eq_Hf_form.symm ▸ hψ_f.2
  let hψ_V : ∀ j : Fin 3, ψ.1 ∈ (partIIVelOp data e j).domain := fun _ => hψ_f
  refine ⟨hψ_S, hψ_V, fun φ => ?_⟩
  have hres := fiberHamiltonian_zero_hH_res data c e hc ψ
    (infSpectrum (fiberHamiltonian data c e 1 hc zero_lt_one 0).toPMap) φ
  dsimp only at hres
  have hres0 : (fiberHamiltonian data c e 1 hc zero_lt_one 0).toPMap ψ -
      (infSpectrum (fiberHamiltonian data c e 1 hc zero_lt_one 0).toPMap : ℂ) • ψ.1 = 0 :=
    sub_eq_zero.2 heig
  rwa [hres0] at hres

/-- Zero-residual quadratic-form ground-state identity for `pfCompGroundState`
on `Statements.sharpCutoffData Real.pi Real.pi_pos` (`res = 0`). -/
theorem pfCompGroundState_zero_hH_res (c e : ℝ) (hc : 0 < c) :
    let ψ₀ : FockSpace (TransversePhotonSpace 3) :=
      (pfCompGroundState c Real.pi e hc Real.pi_pos : FockSpace (TransversePhotonSpace 3))
    let data := Statements.sharpCutoffData Real.pi Real.pi_pos
    let E₀ := infSpectrum (Statements.pfFiberComp c Real.pi e hc Real.pi_pos 0).toPMap
    ∃ (hψ_S : ψ₀ ∈ (weightedAnnihilate sqrtOmegaOp).domain)
      (hψ_V : ∀ j : Fin 3, ψ₀ ∈ (partIIVelOp data (-e) j).domain),
      ‖ψ₀‖ = 1 ∧
      ∀ φ : fiberFormDomain 3,
        (c / 2) * ∑ j : Fin 3,
            (⟪partIIVelOp data (-e) j ⟨φ.1, φ.2⟩, partIIVelOp data (-e) j ⟨ψ₀, hψ_V j⟩⟫_ℂ).re +
          (⟪weightedAnnihilate sqrtOmegaOp ⟨φ.1, weightedAnnihilate_sqrtOmega_domain_eq_Hf_form.symm ▸ φ.2.2⟩,
            weightedAnnihilate sqrtOmegaOp ⟨ψ₀, hψ_S⟩⟫_ℂ).re =
        (⟪φ.1, (E₀ : ℂ) • ψ₀ + (0 : FockSpace (TransversePhotonSpace 3))⟫_ℂ).re := by
  intro ψ₀ data E₀
  have hH_eq : Statements.pfFiberComp c Real.pi e hc Real.pi_pos 0 =
      fiberHamiltonian data c (-e) 1 hc zero_lt_one 0 := by
    rw [pfFiberComp_eq_partIIFiberHamiltonian c e hc 0]
    unfold partIIFiberHamiltonian
    rw [pfSharpCutoffData_eq_sharpCutoffData Real.pi Real.pi_pos]
  obtain ⟨hψ_S, hψ_V, hres⟩ := fiberHamiltonian_zero_eig_hH_res_of_eq data c (-e) hc
    (Statements.pfFiberComp c Real.pi e hc Real.pi_pos 0) hH_eq
    (pfCompGroundState c Real.pi e hc Real.pi_pos)
    (pfCompGroundState_eig c Real.pi e hc Real.pi_pos)
  exact ⟨hψ_S, hψ_V, pfCompGroundState_norm c Real.pi e hc Real.pi_pos, hres⟩

lemma concreteMassCutoffLBad_nonneg {c r_W w a_c b ρ W_star Mw_star F_max : ℝ} (hc : 0 ≤ c) :
    0 ≤ concreteMassCutoffLBad c r_W w a_c b ρ W_star Mw_star F_max := by
  unfold concreteMassCutoffLBad
  exact mul_nonneg (mul_nonneg (by norm_num) hc) (sq_nonneg _)

/-- **Paper II, Proposition 7.5 / 11.7 (`prop:SM` / `prop:SMexpl`, `sec8_constructive.tex:92-107`) —
Concrete Finite-`λ` Mass-Event Agmon Bound on `pfCompGroundState`**:
wires `paperII_massIndicatorXi0_props` (`Ξ₀ = 1 - Σ₄`), `paperII_massCutoff_inClassC`
(`f = F_max (1 - Σ₂)`), `paperII_prop_MF_b_fiber_eq_630P` (`eq:630P`),
`pfCompGroundState_zero_hH_res` (`res = 0`), `partIIVelOp_comm_exp_inClassC`,
`concrete_coreLocator_outside_Btheta` (`Γ'_R ⊆ ℬ_θ`), and `ShellAndEdgeAssembly.prop_SM_concrete_QSpace`
to bound the concrete mass-deficit event `S_M = {W_ms < 2 W_* ∨ M < 2 M^w_*}` under the canonical
ground-state measure `μ = stateMeasure (reflectionConj 3) physRealBasis physRealBasis_isReal ψ₀`! -/
theorem paperII_prop_SM_concrete {s : ℝ} (P : BlockProj s)
    {c e τ b_θ g_s R_c M₀ r_W w a_c r_near τ_w b g_w ρ W_star Mw_star F_max R_loc n_e n'_e R F_en t_star ε₁ c_BO : ℝ}
    (hc : 0 < c) (hτ : 0 < τ) (hbθ : 0 < b_θ) (hgs : 0 < g_s) (hRc : 0 < R_c) (hM₀ : 0 < M₀)
    (hw : 0 < w) (hw_lt : w < r_W) (hac : 0 < a_c) (hrnear : 0 ≤ r_near)
    (hdesign : r_near ≤ r_W - w - R_c)
    (hτw : 0 < τ_w) (hb : 0 < b) (hgw : 0 < g_w) (hρ : 0 < ρ)
    (hWs : 0 < W_star) (hMws : 0 < Mw_star) (hac_le_Ws : a_c ≤ W_star) (hFmax : 0 < F_max)
    (hRloc_nn : 0 ≤ R_loc)
    (hRloc1 : r_W + R_c + Real.sqrt 3 * (b_θ + s) ≤ R_loc)
    (hRloc2 : r_W + ρ + Real.sqrt 3 * (b + s) ≤ R_loc)
    (hn : 0 < n_e) (hn' : 0 < n'_e) (hle : n_e + 2 * R_loc ≤ n'_e)
    (hR : 0 < R) (hR_compat : R_loc + 1 ≤ R) (hRad : Real.sqrt 3 * (n_e / 2) + R_loc ≤ R)
    (hFen : 0 < F_en) (ht : 0 < t_star)
    (hBox : ∀ {ι : Type} (b_fb : HilbertBasis ι ℂ BallFieldSpace)
      (hb_fb : ∀ m : ι, ballFieldConj.IsReal (b_fb m))
      {N' : ℕ} (ψ : Fin N' → (Vec3 → ℂ))
      (hψ_cd : ∀ k : Fin N', ContDiff ℝ 1 (ψ k))
      (hψ_supp : ∀ k : Fin N', Function.support (ψ k) ⊆ closedCenteredCube n_e)
      (Fb : Fin N' → (dGamma bandFreqOp).toPMap.domain),
      ((1 - ε₁ + t_star / 2) * F_en - c_BO) * ‖bandScalarTensorState ψ hψ_cd hψ_supp Fb‖ ^ 2 ≤
        ∫ q : QSpace ι,
          ((c / 2) * ∑ μ : Fin 3,
              ∫ x : Vec3, ‖bandScalarKinFiber b_fb hb_fb n_e hn (-e) μ ψ Fb q x‖ ^ 2 ∂volume +
            ∫ x : Vec3,
              ((t_star / 2) * F_en * (1 - concreteMassIndicatorXi0 P τ b_θ g_s R_c M₀ r_W w a_c τ_w b g_w ρ W_star Mw_star
                (cubeTranslateCLM n'_e hn' R_loc x
                  ((bandContField b_fb n'_e hn' : QSpace ι → C(closedCenteredCube n'_e, Vec3)) q)))) *
                ‖bandScalarFiber b_fb hb_fb ψ Fb q x‖ ^ 2 ∂volume) ∂qMeasure ι +
        (⟪bandScalarTensorState ψ hψ_cd hψ_supp Fb,
          (liftConstOp 3 (dGamma bandFreqOp)).toPMap
            ⟨bandScalarTensorState ψ hψ_cd hψ_supp Fb,
              (bandScalarTensorState_mem_bandBoxDomain ψ hψ_cd hψ_supp Fb).2.1⟩⟫_ℂ).re)
    (hE_upper : infSpectrum (Statements.pfFiberComp c Real.pi e hc Real.pi_pos 0).toPMap ≤
      (1 - ε₁ + t_star / 4) * F_en - c_BO - 3 * Real.pi ^ 2 * c / n_e ^ 2)
    (hγ_small : (1 / 2) *
      (concreteMassCutoffGradBound τ b_θ g_s M₀ r_W a_c τ_w b g_w ρ W_star Mw_star F_max) ^ 2 ≤
      (t_star / 8) * F_en) :
    let ψ₀ : FockSpace (TransversePhotonSpace 3) :=
      (pfCompGroundState c Real.pi e hc Real.pi_pos : FockSpace (TransversePhotonSpace 3))
    let μ := stateMeasure (reflectionConj 3) physRealBasis physRealBasis_isReal ψ₀
    let E₀ := infSpectrum (Statements.pfFiberComp c Real.pi e hc Real.pi_pos 0).toPMap
    let Aq := physFieldA Real.pi R Real.pi_pos hR
    let χ_W := coreWindow r_W w
    let φM := coreWeight P τ b_θ g_s R_c M₀
    let X_c := coreLocator χ_W φM a_c
    let S_M_q : Set (QSpace PhysQIdx) := {q | coreLocatorMass χ_W φM (Aq q) < 2 * W_star ∨
      levelKappaMass (windowProfile ρ) (depInd P τ_w b g_w) b (X_c (Aq q)) (Aq q) < 2 * Mw_star}
    let Γ'_R_q : Set (QSpace PhysQIdx) := {q | ∃ y : Vec3,
      r_W - w - R_c ≤ ‖y‖ ∧ ‖y‖ ≤ r_W + R_c ∧ 0 < depInd P τ b_θ g_s y (Aq q)}
    let ℬ_θ_q : Set (QSpace PhysQIdx) := {q | ∃ y : Vec3,
      r_near ≤ ‖y‖ ∧ ‖y‖ ≤ r_W + R_c ∧ P.localFieldLevel τ b_θ y (Aq q) ≤ g_s}
    let m_Ag : ℝ := t_star * F_en / 8
    let L_bad : ℝ := concreteMassCutoffLBad c r_W w a_c b ρ W_star Mw_star F_max
    let prefac : ℝ := max (E₀ - ((1 - ε₁) * F_en - c_BO - 3 * Real.pi ^ 2 * c / n_e ^ 2)) 0 / m_Ag
    prefac ≤ 2 ∧
    μ.real S_M_q ≤ Real.exp (-(2 * F_max)) * prefac + (L_bad / m_Ag) * μ.real Γ'_R_q ∧
    μ.real S_M_q ≤ Real.exp (-(2 * F_max)) * prefac + (L_bad / m_Ag) * μ.real ℬ_θ_q := by
  intro ψ₀ μ E₀ Aq χ_W φM X_c S_M_q Γ'_R_q ℬ_θ_q m_Ag L_bad prefac
  let Ξ₀ := concreteMassIndicatorXi0 P τ b_θ g_s R_c M₀ r_W w a_c τ_w b g_w ρ W_star Mw_star
  let f_A := concreteMassCutoffFun P τ b_θ g_s R_c M₀ r_W w a_c τ_w b g_w ρ W_star Mw_star F_max
  let f_q : QSpace PhysQIdx → ℝ := fun q => f_A (Aq q)
  have hm_pos : 0 < m_Ag := div_pos (mul_pos ht hFen) (by norm_num)
  have hLbad_nn : 0 ≤ L_bad := concreteMassCutoffLBad_nonneg hc.le
  have hXi0_props := paperII_massIndicatorXi0_props P hτ hbθ hgs hRc hM₀ hw hw_lt hac
    hτw hb hgw hρ hWs hMws hRloc1 hRloc2
  obtain ⟨hGR_m, hf_mem, G_f, D_f, d_f, hd_mem, γ_f, hγ_mem, hInC_f, hD_eq, hΓ_eq,
      hf_m, hd_m, hγ_m, hf_Icc, hγ_Icc, hd_off, hd_on, hSM_sub, hsupp⟩ :=
    paperII_massCutoff_inClassC P hc.le hτ hbθ hgs hRc hM₀ hw hw_lt hac hrnear hdesign
      hτw hb hgw hρ hWs hMws hac_le_Ws hFmax hRloc1 hRloc2 hR hR_compat
  obtain ⟨hψ_S, hψ_V, hψ_norm, hH_res_all⟩ := pfCompGroundState_zero_hH_res c e hc
  have hprob : IsProbabilityMeasure μ :=
    stateMeasure_isProbabilityMeasure (reflectionConj 3) physRealBasis physRealBasis_isReal hψ_norm
  have hV_comm := partIIVelOp_comm_exp_inClassC (Statements.sharpCutoffData Real.pi Real.pi_pos)
    (-e) hf_mem hInC_f
  let V_floor : ℝ := (1 - ε₁) * F_en - c_BO - 3 * Real.pi ^ 2 * c / n_e ^ 2
  let V_sym : QSpace PhysQIdx → ℝ := fun q =>
    (1 - ε₁) * F_en + (t_star / 2) * F_en * Ξ₀ (Aq q) - c_BO - 3 * Real.pi ^ 2 * c / n_e ^ 2
  have hXi_m : Measurable (fun q => Ξ₀ (Aq q)) :=
    physFieldChannel_hA_meas Real.pi R Real.pi_pos hR Ξ₀ hXi0_props.2.1.continuous
  have hV_m : Measurable V_sym :=
    (((measurable_const.add (measurable_const.mul hXi_m)).sub measurable_const).sub measurable_const)
  have hV_ge_floor : ∀ q, V_floor ≤ V_sym q := fun q => by
    have h1 : 0 ≤ (t_star / 2) * F_en * Ξ₀ (Aq q) :=
      mul_nonneg (mul_nonneg (div_nonneg ht.le zero_le_two) hFen.le) (hXi0_props.1 (Aq q)).1
    have hrew : V_sym q = V_floor + (t_star / 2) * F_en * Ξ₀ (Aq q) := by
      dsimp only [V_sym, V_floor]; ring
    rw [hrew]; exact le_add_of_nonneg_right h1
  have hV_abs_le : ∀ q, |V_sym q| ≤ |V_floor| + (t_star / 2) * F_en := fun q => by
    have hrew : V_sym q = V_floor + (t_star / 2) * F_en * Ξ₀ (Aq q) := by
      dsimp only [V_sym, V_floor]; ring
    have h2 : |(t_star / 2) * F_en * Ξ₀ (Aq q)| ≤ (t_star / 2) * F_en := by
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (div_nonneg ht.le zero_le_two) hFen.le) (hXi0_props.1 (Aq q)).1)]
      exact (mul_le_mul_of_nonneg_left (hXi0_props.1 (Aq q)).2
        (mul_nonneg (div_nonneg ht.le zero_le_two) hFen.le)).trans_eq (mul_one _)
    rw [hrew]
    exact (abs_add_le _ _).trans (add_le_add le_rfl h2)
  have hInt_V : Integrable (fun q => Real.exp (2 * f_q q) * V_sym q) μ := by
    refine Integrable.of_bound
      ((Real.continuous_exp.measurable.comp (measurable_const.mul hf_m)).mul hV_m).aestronglyMeasurable
      (Real.exp (2 * F_max) * (|V_floor| + (t_star / 2) * F_en)) (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hf_Icc q).2 zero_le_two))
      (hV_abs_le q) (abs_nonneg _) (Real.exp_pos _).le
  have hInt_pos : Integrable (fun q => max (E₀ - V_sym q) 0) μ := by
    refine Integrable.of_bound
      ((measurable_const.sub hV_m).max measurable_const).aestronglyMeasurable
      (max (E₀ - V_floor) 0) (Eventually.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le_max_right 0 (sub_le_sub_left (hV_ge_floor q) E₀)
  have hV_lower :
      let X_exp := fockMulOp (reflectionConj 3) physRealBasis physRealBasis_isReal
        (fun q => (Real.exp (f_q q) : ℂ)) (memLp_top_comp_real hf_mem Real.continuous_exp)
      let hX_exp := exp_mem_inClassC (reflectionConj 3) physRealBasis physRealBasis_isReal hf_mem hInC_f
      let h1_S := (hX_exp.malliavin.weightedAnnihilate_apply (reflectionConj 3) physRealBasis physRealBasis_isReal ⟨ψ₀, hψ_S⟩).1
      let h1_V := fun j => (hV_comm j ⟨ψ₀, hψ_V j⟩).1
      ∫ q, Real.exp (2 * f_q q) * V_sym q ∂μ ≤
        (c / 2) * ∑ j : Fin 3,
            ‖partIIVelOp (Statements.sharpCutoffData Real.pi Real.pi_pos) (-e) j ⟨X_exp ψ₀, h1_V j⟩‖ ^ 2 +
          ‖weightedAnnihilate sqrtOmegaOp ⟨X_exp ψ₀, h1_S⟩‖ ^ 2 := by
    intro X_exp hX_exp h1_S h1_V
    rw [integral_stateMeasure_fockMulOp_exp (reflectionConj 3) physRealBasis physRealBasis_isReal hf_mem ψ₀ V_sym]
    exact paperII_prop_MF_b_fiber_eq_630P hn hRloc_nn hn' hR hc
      (div_nonneg ht.le zero_le_two) hFen.le e hle hRad
      hXi0_props.2.2.1 hXi0_props.2.1.continuous hXi0_props.1 hBox ⟨X_exp ψ₀, h1_V 0⟩
  have hSM_qspace := prop_SM_concrete_QSpace (reflectionConj 3) physRealBasis physRealBasis_isReal
    (S := sqrtOmegaOp) (U := physShiftGroup)
    (V_op := partIIVelOp (Statements.sharpCutoffData Real.pi Real.pi_pos) (-e))
    hf_mem hInC_f hV_comm hd_mem hD_eq hγ_mem hΓ_eq
    (c := c) (E := E₀) (t_star := t_star) (F_en := F_en) (F_max := F_max) (L_bad := L_bad)
    hc.le ht hFen hFmax hLbad_nn
    (fun q => (hf_Icc q).1) (fun q => (hf_Icc q).2) (fun q => (hγ_Icc q).1)
    hf_m hd_m hγ_m (V_sym := V_sym) (res := 0)
    hψ_norm hψ_S hψ_V
    (by
      dsimp only
      let X_exp := fockMulOp (reflectionConj 3) physRealBasis physRealBasis_isReal
        (fun q => (Real.exp (f_q q) : ℂ)) (memLp_top_comp_real hf_mem Real.continuous_exp)
      let h1_V := fun j => (hV_comm j ⟨ψ₀, hψ_V j⟩).1
      let h2_V := fun j => (hV_comm j ⟨X_exp ψ₀, h1_V j⟩).1
      exact hH_res_all ⟨(X_exp.comp X_exp) ψ₀, h2_V 0⟩)
    hInt_V hV_lower hInt_pos hGR_m
    (fun q hq => hSM_sub q hq)
    (fun q hZ => by
      have h1 : Ξ₀ (Aq q) = 1 := hsupp q hZ
      have hV_eq : V_sym q = (1 - ε₁ + t_star / 2) * F_en - c_BO - 3 * Real.pi ^ 2 * c / n_e ^ 2 := by
        dsimp only [V_sym]; rw [h1, mul_one]; ring
      rw [hV_eq]
      have hsub := sub_le_sub_left hE_upper ((1 - ε₁ + t_star / 2) * F_en - c_BO - 3 * Real.pi ^ 2 * c / n_e ^ 2)
      have hdiff : ((1 - ε₁ + t_star / 2) * F_en - c_BO - 3 * Real.pi ^ 2 * c / n_e ^ 2) -
          ((1 - ε₁ + t_star / 4) * F_en - c_BO - 3 * Real.pi ^ 2 * c / n_e ^ 2) = (t_star / 4) * F_en := by ring
      rwa [hdiff] at hsub)
    (fun q => (mul_le_mul_of_nonneg_left (hγ_Icc q).2 (by norm_num)).trans hγ_small)
    hd_off (fun q _ => hd_on q)
  have hint_pos_le : ∫ q, max (E₀ - V_sym q) 0 ∂μ ≤ max (E₀ - V_floor) 0 := by
    have hle_i := integral_mono hInt_pos (integrable_const (max (E₀ - V_floor) 0))
      (fun q => max_le_max_right 0 (sub_le_sub_left (hV_ge_floor q) E₀))
    rw [integral_const, probReal_univ, one_smul] at hle_i
    exact hle_i
  have hpre_le2 : prefac ≤ 2 := by
    dsimp only [prefac]
    rw [div_le_iff₀ hm_pos]
    have hdiff_le : E₀ - V_floor ≤ 2 * m_Ag := by
      have hrew : 2 * m_Ag = ((1 - ε₁ + t_star / 4) * F_en - c_BO - 3 * Real.pi ^ 2 * c / n_e ^ 2) - V_floor := by
        dsimp only [m_Ag, V_floor]; ring
      rw [hrew]; exact sub_le_sub_right hE_upper V_floor
    exact max_le hdiff_le (mul_nonneg zero_le_two hm_pos.le)
  have hSM_GR : μ.real S_M_q ≤ Real.exp (-(2 * F_max)) * prefac + (L_bad / m_Ag) * μ.real Γ'_R_q := by
    dsimp only at hSM_qspace
    rw [norm_zero, zero_div, add_zero] at hSM_qspace
    have h1 : Real.exp (-(2 * F_max)) * ((∫ q, max (E₀ - V_sym q) 0 ∂μ) / m_Ag) ≤
        Real.exp (-(2 * F_max)) * prefac :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hint_pos_le hm_pos.le) (Real.exp_pos _).le
    exact hSM_qspace.trans (add_le_add h1 le_rfl)
  have hGR_sub_B : Γ'_R_q ⊆ ℬ_θ_q := fun q hq =>
    (concrete_coreLocator_outside_Btheta P hτ hbθ hgs hRc hM₀ hw hw_lt hac hrnear hdesign).1 hq
  have hGR_le_B : μ.real Γ'_R_q ≤ μ.real ℬ_θ_q := measureReal_mono hGR_sub_B (measure_ne_top μ _)
  have hSM_B : μ.real S_M_q ≤ Real.exp (-(2 * F_max)) * prefac + (L_bad / m_Ag) * μ.real ℬ_θ_q :=
    hSM_GR.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hGR_le_B (div_nonneg hLbad_nn hm_pos.le)))
  exact ⟨hpre_le2, hSM_GR, hSM_B⟩

/-- **Periodization-Transfer Corollary of Concrete Proposition 7.5 / 11.7 (`prop:SM`)**:
transfers odd-`L` torus lower bounds `(1 - ε₁ + t_star / 2) * F_en - c_BO ≤ E_L L` via Paper I
`thm:periodization(a)` (`paperII_lem_Wpm_periodization_limit`) directly into the concrete
`S_M` bound on `pfCompGroundState`! -/
theorem paperII_prop_SM_concrete_of_torus {s : ℝ} (P : BlockProj s)
    {c e τ b_θ g_s R_c M₀ r_W w a_c r_near τ_w b g_w ρ W_star Mw_star F_max R_loc n_e n'_e R F_en t_star ε₁ c_BO σ E_inf : ℝ}
    (hc : 0 < c) (hτ : 0 < τ) (hbθ : 0 < b_θ) (hgs : 0 < g_s) (hRc : 0 < R_c) (hM₀ : 0 < M₀)
    (hw : 0 < w) (hw_lt : w < r_W) (hac : 0 < a_c) (hrnear : 0 ≤ r_near)
    (hdesign : r_near ≤ r_W - w - R_c)
    (hτw : 0 < τ_w) (hb : 0 < b) (hgw : 0 < g_w) (hρ : 0 < ρ)
    (hWs : 0 < W_star) (hMws : 0 < Mw_star) (hac_le_Ws : a_c ≤ W_star) (hFmax : 0 < F_max)
    (hRloc_nn : 0 ≤ R_loc)
    (hRloc1 : r_W + R_c + Real.sqrt 3 * (b_θ + s) ≤ R_loc)
    (hRloc2 : r_W + ρ + Real.sqrt 3 * (b + s) ≤ R_loc)
    (hn : 0 < n_e) (hn' : 0 < n'_e) (hle : n_e + 2 * R_loc ≤ n'_e)
    (hR : 0 < R) (hR_compat : R_loc + 1 ≤ R) (hRad : Real.sqrt 3 * (n_e / 2) + R_loc ≤ R)
    (hFen : 0 < F_en) (ht : 0 < t_star) (hσ : 0 < σ)
    (E_L : ℕ → ℝ) (L_min : ℕ)
    (hTorus : ∀ L : ℕ, Odd L → L_min ≤ L → (1 - ε₁ + t_star / 2) * F_en - c_BO ≤ E_L L)
    (hPer : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
        E_inf + σ ≥ (1 - δ) / (1 + δ) * (E_L L + σ) - δ)
    (hInf_box : ∀ {ι : Type} (b_fb : HilbertBasis ι ℂ BallFieldSpace)
      (hb_fb : ∀ m : ι, ballFieldConj.IsReal (b_fb m))
      {N' : ℕ} (ψ : Fin N' → (Vec3 → ℂ))
      (hψ_cd : ∀ k : Fin N', ContDiff ℝ 1 (ψ k))
      (hψ_supp : ∀ k : Fin N', Function.support (ψ k) ⊆ closedCenteredCube n_e)
      (Fb : Fin N' → (dGamma bandFreqOp).toPMap.domain),
      E_inf * ‖bandScalarTensorState ψ hψ_cd hψ_supp Fb‖ ^ 2 ≤
        ∫ q : QSpace ι,
          ((c / 2) * ∑ μ : Fin 3,
              ∫ x : Vec3, ‖bandScalarKinFiber b_fb hb_fb n_e hn (-e) μ ψ Fb q x‖ ^ 2 ∂volume +
            ∫ x : Vec3,
              ((t_star / 2) * F_en * (1 - concreteMassIndicatorXi0 P τ b_θ g_s R_c M₀ r_W w a_c τ_w b g_w ρ W_star Mw_star
                (cubeTranslateCLM n'_e hn' R_loc x
                  ((bandContField b_fb n'_e hn' : QSpace ι → C(closedCenteredCube n'_e, Vec3)) q)))) *
                ‖bandScalarFiber b_fb hb_fb ψ Fb q x‖ ^ 2 ∂volume) ∂qMeasure ι +
        (⟪bandScalarTensorState ψ hψ_cd hψ_supp Fb,
          (liftConstOp 3 (dGamma bandFreqOp)).toPMap
            ⟨bandScalarTensorState ψ hψ_cd hψ_supp Fb,
              (bandScalarTensorState_mem_bandBoxDomain ψ hψ_cd hψ_supp Fb).2.1⟩⟫_ℂ).re)
    (hE_upper : infSpectrum (Statements.pfFiberComp c Real.pi e hc Real.pi_pos 0).toPMap ≤
      (1 - ε₁ + t_star / 4) * F_en - c_BO - 3 * Real.pi ^ 2 * c / n_e ^ 2)
    (hγ_small : (1 / 2) *
      (concreteMassCutoffGradBound τ b_θ g_s M₀ r_W a_c τ_w b g_w ρ W_star Mw_star F_max) ^ 2 ≤
      (t_star / 8) * F_en) :
    let ψ₀ : FockSpace (TransversePhotonSpace 3) :=
      (pfCompGroundState c Real.pi e hc Real.pi_pos : FockSpace (TransversePhotonSpace 3))
    let μ := stateMeasure (reflectionConj 3) physRealBasis physRealBasis_isReal ψ₀
    let E₀ := infSpectrum (Statements.pfFiberComp c Real.pi e hc Real.pi_pos 0).toPMap
    let Aq := physFieldA Real.pi R Real.pi_pos hR
    let χ_W := coreWindow r_W w
    let φM := coreWeight P τ b_θ g_s R_c M₀
    let X_c := coreLocator χ_W φM a_c
    let S_M_q : Set (QSpace PhysQIdx) := {q | coreLocatorMass χ_W φM (Aq q) < 2 * W_star ∨
      levelKappaMass (windowProfile ρ) (depInd P τ_w b g_w) b (X_c (Aq q)) (Aq q) < 2 * Mw_star}
    let Γ'_R_q : Set (QSpace PhysQIdx) := {q | ∃ y : Vec3,
      r_W - w - R_c ≤ ‖y‖ ∧ ‖y‖ ≤ r_W + R_c ∧ 0 < depInd P τ b_θ g_s y (Aq q)}
    let ℬ_θ_q : Set (QSpace PhysQIdx) := {q | ∃ y : Vec3,
      r_near ≤ ‖y‖ ∧ ‖y‖ ≤ r_W + R_c ∧ P.localFieldLevel τ b_θ y (Aq q) ≤ g_s}
    let m_Ag : ℝ := t_star * F_en / 8
    let L_bad : ℝ := concreteMassCutoffLBad c r_W w a_c b ρ W_star Mw_star F_max
    let prefac : ℝ := max (E₀ - ((1 - ε₁) * F_en - c_BO - 3 * Real.pi ^ 2 * c / n_e ^ 2)) 0 / m_Ag
    prefac ≤ 2 ∧
    μ.real S_M_q ≤ Real.exp (-(2 * F_max)) * prefac + (L_bad / m_Ag) * μ.real Γ'_R_q ∧
    μ.real S_M_q ≤ Real.exp (-(2 * F_max)) * prefac + (L_bad / m_Ag) * μ.real ℬ_θ_q := by
  have hE_ge : (1 - ε₁ + t_star / 2) * F_en - c_BO ≤ E_inf :=
    paperII_lem_Wpm_periodization_limit hσ E_L L_min hTorus hPer
  exact paperII_prop_SM_concrete P hc hτ hbθ hgs hRc hM₀ hw hw_lt hac hrnear hdesign
    hτw hb hgw hρ hWs hMws hac_le_Ws hFmax hRloc_nn hRloc1 hRloc2 hn hn' hle hR hR_compat hRad
    hFen ht
    (fun {_} b_fb hb_fb {_} ψ hψ_cd hψ_supp Fb =>
      (mul_le_mul_of_nonneg_right hE_ge (sq_nonneg _)).trans (hInf_box b_fb hb_fb ψ hψ_cd hψ_supp Fb))
    hE_upper hγ_small

/-- **Paper II, Proposition 7.5 / 11.7 (`prop:SM`) — Asymptotic Rare Mass Event `μ.real S_M ≤ ℓ^{-κ_p}`**:
for ANY `α > 0`, `κ_p > 0` (including `κ_p = 13` matching `ConcreteBoostEst.paperII_theorem_B_and_C_of_rare_events`),
choosing Agmon height `F_max(λ) = ((κ_p + 1) / 2) log ℓ(λ)` and bad-set power
`p_GR = κ_p + max 0 D_SM + 1`, combines `paperII_prop_SM_concrete` with `ShellAndEdgeAssembly.prop_SM_asymptotic`
to yield `μ.real S_M_q ≤ locLen α lam ^ (-κ_p)` for all sufficiently large `λ`! -/
theorem paperII_prop_SM_asymptotic {α C_SM D_SM κ_p : ℝ}
    (hα : 0 < α) (hCSM : 0 ≤ C_SM) (hκp : 0 < κ_p)
    {s c e τ b_θ g_s R_c M₀ r_W w a_c r_near τ_w b g_w ρ W_star Mw_star R_loc n_e n'_e R F_en t_star ε₁ c_BO : ℝ → ℝ}
    (P : ∀ lam : ℝ, 0 < s lam → BlockProj (s lam))
    (hev_finite : ∀ᶠ lam in atTop,
      ∃ (hs : 0 < s lam) (hc : 0 < c lam) (hn : 0 < n_e lam) (hn' : 0 < n'_e lam) (hR : 0 < R lam),
        0 < τ lam ∧ 0 < b_θ lam ∧ 0 < g_s lam ∧ 0 < R_c lam ∧ 0 < M₀ lam ∧
        0 < w lam ∧ w lam < r_W lam ∧ 0 < a_c lam ∧ 0 ≤ r_near lam ∧
        r_near lam ≤ r_W lam - w lam - R_c lam ∧
        0 < τ_w lam ∧ 0 < b lam ∧ 0 < g_w lam ∧ 0 < ρ lam ∧
        0 < W_star lam ∧ 0 < Mw_star lam ∧ a_c lam ≤ W_star lam ∧
        0 ≤ R_loc lam ∧
        r_W lam + R_c lam + Real.sqrt 3 * (b_θ lam + s lam) ≤ R_loc lam ∧
        r_W lam + ρ lam + Real.sqrt 3 * (b lam + s lam) ≤ R_loc lam ∧
        n_e lam + 2 * R_loc lam ≤ n'_e lam ∧
        R_loc lam + 1 ≤ R lam ∧
        Real.sqrt 3 * (n_e lam / 2) + R_loc lam ≤ R lam ∧
        0 < F_en lam ∧ 0 < t_star lam ∧
        (∀ {ι : Type} (b_fb : HilbertBasis ι ℂ BallFieldSpace)
          (hb_fb : ∀ m : ι, ballFieldConj.IsReal (b_fb m))
          {N' : ℕ} (ψ : Fin N' → (Vec3 → ℂ))
          (hψ_cd : ∀ k : Fin N', ContDiff ℝ 1 (ψ k))
          (hψ_supp : ∀ k : Fin N', Function.support (ψ k) ⊆ closedCenteredCube (n_e lam))
          (Fb : Fin N' → (dGamma bandFreqOp).toPMap.domain),
          ((1 - ε₁ lam + t_star lam / 2) * F_en lam - c_BO lam) * ‖bandScalarTensorState ψ hψ_cd hψ_supp Fb‖ ^ 2 ≤
            ∫ q : QSpace ι,
              ((c lam / 2) * ∑ μ : Fin 3,
                  ∫ x : Vec3, ‖bandScalarKinFiber b_fb hb_fb (n_e lam) hn (-e lam) μ ψ Fb q x‖ ^ 2 ∂volume +
                ∫ x : Vec3,
                  ((t_star lam / 2) * F_en lam * (1 - concreteMassIndicatorXi0 (P lam hs)
                    (τ lam) (b_θ lam) (g_s lam) (R_c lam) (M₀ lam) (r_W lam) (w lam) (a_c lam)
                    (τ_w lam) (b lam) (g_w lam) (ρ lam) (W_star lam) (Mw_star lam)
                    (cubeTranslateCLM (n'_e lam) hn' (R_loc lam) x
                      ((bandContField b_fb (n'_e lam) hn' : QSpace ι → C(closedCenteredCube (n'_e lam), Vec3)) q)))) *
                    ‖bandScalarFiber b_fb hb_fb ψ Fb q x‖ ^ 2 ∂volume) ∂qMeasure ι +
            (⟪bandScalarTensorState ψ hψ_cd hψ_supp Fb,
              (liftConstOp 3 (dGamma bandFreqOp)).toPMap
                ⟨bandScalarTensorState ψ hψ_cd hψ_supp Fb,
                  (bandScalarTensorState_mem_bandBoxDomain ψ hψ_cd hψ_supp Fb).2.1⟩⟫_ℂ).re) ∧
        infSpectrum (Statements.pfFiberComp (c lam) Real.pi (e lam) hc Real.pi_pos 0).toPMap ≤
          (1 - ε₁ lam + t_star lam / 4) * F_en lam - c_BO lam - 3 * Real.pi ^ 2 * c lam / (n_e lam) ^ 2 ∧
        (1 / 2) * (concreteMassCutoffGradBound (τ lam) (b_θ lam) (g_s lam) (M₀ lam) (r_W lam) (a_c lam)
          (τ_w lam) (b lam) (g_w lam) (ρ lam) (W_star lam) (Mw_star lam)
          (((κ_p + 1) / 2) * Real.log (locLen α lam))) ^ 2 ≤ (t_star lam / 8) * F_en lam ∧
        concreteMassCutoffLBad (c lam) (r_W lam) (w lam) (a_c lam) (b lam) (ρ lam) (W_star lam) (Mw_star lam)
          (((κ_p + 1) / 2) * Real.log (locLen α lam)) / (t_star lam * F_en lam / 8) ≤
          C_SM * locLen α lam ^ D_SM ∧
        (stateMeasure (reflectionConj 3) physRealBasis physRealBasis_isReal
          (pfCompGroundState (c lam) Real.pi (e lam) hc Real.pi_pos :
            FockSpace (TransversePhotonSpace 3))).real
          {q | ∃ y : Vec3, r_near lam ≤ ‖y‖ ∧ ‖y‖ ≤ r_W lam + R_c lam ∧
            (P lam hs).localFieldLevel (τ lam) (b_θ lam) y (physFieldA Real.pi (R lam) Real.pi_pos hR q) ≤ g_s lam} ≤
          locLen α lam ^ (-(κ_p + max 0 D_SM + 1))) :
    ∀ᶠ lam in atTop, ∀ (hc : 0 < c lam) (hs : 0 < s lam) (hR : 0 < R lam),
      let ψ₀ : FockSpace (TransversePhotonSpace 3) :=
        (pfCompGroundState (c lam) Real.pi (e lam) hc Real.pi_pos :
          FockSpace (TransversePhotonSpace 3))
      let μ := stateMeasure (reflectionConj 3) physRealBasis physRealBasis_isReal ψ₀
      let Aq := physFieldA Real.pi (R lam) Real.pi_pos hR
      let χ_W := coreWindow (r_W lam) (w lam)
      let φM := coreWeight (P lam hs) (τ lam) (b_θ lam) (g_s lam) (R_c lam) (M₀ lam)
      let X_c := coreLocator χ_W φM (a_c lam)
      μ.real {q | coreLocatorMass χ_W φM (Aq q) < 2 * W_star lam ∨
        levelKappaMass (windowProfile (ρ lam)) (depInd (P lam hs) (τ_w lam) (b lam) (g_w lam))
          (b lam) (X_c (Aq q)) (Aq q) < 2 * Mw_star lam} ≤ locLen α lam ^ (-κ_p) := by
  let κ'_p : ℝ := (κ_p + 1) / 2
  let p_GR : ℝ := κ_p + max 0 D_SM + 1
  have hκ'p_pos : 0 < κ'_p := div_pos (by linarith) zero_lt_two
  let prob : ℝ → ℝ := fun lam =>
    if h : 0 < c lam ∧ 0 < s lam ∧ 0 < R lam then
      let ψ₀ : FockSpace (TransversePhotonSpace 3) :=
        (pfCompGroundState (c lam) Real.pi (e lam) h.1 Real.pi_pos :
          FockSpace (TransversePhotonSpace 3))
      let Aq := physFieldA Real.pi (R lam) Real.pi_pos h.2.2
      let χ_W := coreWindow (r_W lam) (w lam)
      let φM := coreWeight (P lam h.2.1) (τ lam) (b_θ lam) (g_s lam) (R_c lam) (M₀ lam)
      let X_c := coreLocator χ_W φM (a_c lam)
      (stateMeasure (reflectionConj 3) physRealBasis physRealBasis_isReal ψ₀).real
        {q | coreLocatorMass χ_W φM (Aq q) < 2 * W_star lam ∨
          levelKappaMass (windowProfile (ρ lam)) (depInd (P lam h.2.1) (τ_w lam) (b lam) (g_w lam))
            (b lam) (X_c (Aq q)) (Aq q) < 2 * Mw_star lam}
    else 0
  let p_GR_fn : ℝ → ℝ := fun lam =>
    if h : 0 < c lam ∧ 0 < s lam ∧ 0 < R lam then
      let ψ₀ : FockSpace (TransversePhotonSpace 3) :=
        (pfCompGroundState (c lam) Real.pi (e lam) h.1 Real.pi_pos :
          FockSpace (TransversePhotonSpace 3))
      let Aq := physFieldA Real.pi (R lam) Real.pi_pos h.2.2
      (stateMeasure (reflectionConj 3) physRealBasis physRealBasis_isReal ψ₀).real
        {q | ∃ y : Vec3, r_near lam ≤ ‖y‖ ∧ ‖y‖ ≤ r_W lam + R_c lam ∧
          (P lam h.2.1).localFieldLevel (τ lam) (b_θ lam) y (Aq q) ≤ g_s lam}
    else 0
  let bad_fac : ℝ → ℝ := fun lam =>
    concreteMassCutoffLBad (c lam) (r_W lam) (w lam) (a_c lam) (b lam) (ρ lam) (W_star lam) (Mw_star lam)
      (κ'_p * Real.log (locLen α lam)) / (t_star lam * F_en lam / 8)
  have hev_log : ∀ᶠ lam in atTop, 1 < locLen α lam :=
    (tendsto_locLen_atTop hα).eventually (eventually_gt_atTop (1 : ℝ))
  have hprob_ev : ∀ᶠ lam in atTop,
      prob lam ≤ Real.exp (-(2 * (κ'_p * Real.log (locLen α lam)))) * 2 + bad_fac lam * p_GR_fn lam + 0 := by
    filter_upwards [hev_finite, hev_log] with lam hfin hℓ1
    rcases hfin with ⟨hs, hc, hn, hn', hR, hτ, hbθ, hgs, hRc, hM₀, hw, hw_lt, hac, hrnear, hdesign,
      hτw, hb, hgw, hρ, hWs, hMws, hac_le_Ws, hRloc_nn, hRloc1, hRloc2, hle,
      hR_compat, hRad, hFen, ht, hBox, hE_up, hγ_sm, _, _⟩
    have hFmax_pos : 0 < κ'_p * Real.log (locLen α lam) := mul_pos hκ'p_pos (Real.log_pos hℓ1)
    have hsm := paperII_prop_SM_concrete (P lam hs) hc hτ hbθ hgs hRc hM₀ hw hw_lt hac hrnear hdesign
      hτw hb hgw hρ hWs hMws hac_le_Ws hFmax_pos hRloc_nn hRloc1 hRloc2 hn hn' hle hR hR_compat hRad
      hFen ht hBox hE_up hγ_sm
    have hcond : 0 < c lam ∧ 0 < s lam ∧ 0 < R lam := ⟨hc, hs, hR⟩
    simp only [prob, p_GR_fn, dite_eq_left hcond, add_zero]
    have h1 := mul_le_mul_of_nonneg_left hsm.1 (Real.exp_pos (-(2 * (κ'_p * Real.log (locLen α lam))))).le
    exact hsm.2.2.trans (add_le_add h1 le_rfl)
  have hbad_ev : ∀ᶠ lam in atTop, bad_fac lam ≤ C_SM * locLen α lam ^ D_SM := by
    filter_upwards [hev_finite] with lam hfin
    rcases hfin with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, hbad, _⟩
    exact hbad
  have hGR_ev : ∀ᶠ lam in atTop, p_GR_fn lam ≤ locLen α lam ^ (-p_GR) := by
    filter_upwards [hev_finite] with lam hfin
    rcases hfin with ⟨hs, hc, _, _, hR, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, hB⟩
    have hcond : 0 < c lam ∧ 0 < s lam ∧ 0 < R lam := ⟨hc, hs, hR⟩
    simp only [p_GR_fn, dite_eq_left hcond]
    exact hB
  have hasym := (prop_SM_asymptotic hα hCSM le_rfl hκp).2.2 prob p_GR_fn (fun _ => 2) bad_fac (fun _ => 0)
    (fun lam => by dsimp only [p_GR_fn]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
    (Eventually.of_forall fun _ => le_rfl) hbad_ev hGR_ev
    (Eventually.of_forall fun _ => by rw [zero_mul]) hprob_ev
  filter_upwards [hasym] with lam hlam hc hs hR
  have hcond : 0 < c lam ∧ 0 < s lam ∧ 0 < R lam := ⟨hc, hs, hR⟩
  simpa only [prob, dite_eq_left hcond] using hlam

end PropositionSMConcrete

end PauliFierzUV.PaperII.PartII
