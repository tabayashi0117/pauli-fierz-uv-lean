import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import PauliFierzUV.Foundations.Operators.DirectIntegral
import PauliFierzUV.Foundations.Analysis.IMS.Localization
import PauliFierzUV.PaperII.PartII.EstimatorClassC

/-!
# Paper II, Part II: Full-Space Reduction (Setting 6.5), Collective-Coordinate IMS (Lemma 6.9),
and Concrete `InClassC` Realization of `coreLocator` (`X_c`)

This module formalizes three core analytic bridges of Paper II (`arXiv:2610.34125`, Sections 6–7
and Appendix F):

1. **Setting 6.5 (`set:full`) — Direct-Integral Wave-Packet Lifting & 3D Periodic Lattice Averaging**:
   - `nonneg_at_zero_of_ball_integral_nonneg` and `directIntegral_form_lower_bound_at_zero`:
     lifts a full-space form lower bound on the direct integral `∫^⊕ A(P) dP` tested on ball
     wave packets `1_{B(0, r)} ⊗ Φ` directly to the fiber inequality at `P = 0`,
     `V_Φ ≤ q_{A(0)}[Φ] + W_Φ`, using `DirectIntegral.directIntegralOp_form_eval_eq_integral`.
   - `periodCube`, `latticeAverage`, `integral_periodCube_add_eq`,
     `periodic_lattice_average_invariant`, `periodic_lattice_average_relative_reduction`, and
     `periodic_lattice_average_form_lower_bound`: exact 3D periodic translation averaging over
     `(0, n]³` producing joint-translation-invariant potentials depending only on relative
     coordinates `τ_{-x} A`.
2. **Lemma 6.9 (`lem:ims`) — Collective-Coordinate IMS Partition**:
   - Partition of unity `∑_j φ_j² + φ_∞² = 1` for `φ_j = χ_j(X_abs) η₀(|X_rel|)` and
     `φ_∞ = η₁(|X_rel|)`.
   - Support localization: `φ_j(x, ω) ≠ 0` implies `X_abs ∈ supp χ_j`, `‖X_rel‖ ≤ 2 r_rel`,
     and `x ∈ supp χ_j + closedBall 0 (2 r_rel)`.
   - Exact joint-translation covariance `(t, x, ω) ↦ (t + a, x + a, τ_a ω)`.
   - Electron gradient chain rule (`fderiv_x X_abs = R_m`, `fderiv_x X_rel = -D_m`) wired into
     `DeterministicEstimator.lem_ims_pointwise_kinetic`, yielding the exact pointwise kinetic error
     bound `(c C_χ / n_b²) ‖R_m‖² 1_{≤ 2 r_rel} + (2 c C_η / r_rel²) ‖D_m‖² 1_{[r_rel, 2 r_rel]}`.
   - Field carré du champ bound `∑_j Γ_{φ_j} + Γ_{φ_∞} ≤ (2 C_χ / n_b² + 3 C_η / r_rel²) Γ_{X_hat}`
     (and sharp interior bound `≤ (C_χ / n_b²) Γ_{X_hat}` on `{‖X_rel‖ < r_rel}`).
   - Pointwise full-space electronic IMS form identity via `IMS.ims_pointwise_finite`.
3. **Concrete `InClassC` Realization of `coreLocator` (`X_c`, Definition 7.1 / Proposition 7.3)**:
   - Uniform Lipschitz derivative bound for `(liftedDenom a)⁻¹` on `[0, ∞)` and uniform `C¹`-Lipschitz
     translation expansion of `t ↦ (coreLocator χ_W φM a_c (τ_{t e_j} A)) μ` for `χ_W ∈ C_c²`.
   - `coreLocator_coord_inClassC`: packages `EstimatorClassC.contDiff1_coreLocator_coord` and the
     translation expansion into `FieldChannel.inClassC_of_contDiff1_trans`, establishing concrete
     `InClassC` membership on `QSpace ι` for every coordinate of `X_c`.
-/

noncomputable section

open MeasureTheory Set Finset Filter Topology Real
open scoped InnerProductSpace BigOperators ENNReal ContDiff Classical

namespace PauliFierzUV.PaperII.PartII

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Analysis.IMS
open PauliFierzUV.Foundations.Operators
open PauliFierzUV.Foundations.Fock
open PauliFierzUV.Foundations.Gaussian
open PauliFierzUV.PaperII

/-! ### 1. Paper II Setting 6.5 (`set:full`): Wave-Packet Fiber Lifting & 3D Lattice Averaging -/

section SettingFullSpace

/-- If `f : Vec3 → ℝ` is continuous at `0`, integrable on `Metric.ball 0 r`, and has nonnegative
integral on every small ball `Metric.ball 0 r` (`r > 0`), then `0 ≤ f 0`. -/
theorem nonneg_at_zero_of_ball_integral_nonneg {f : Vec3 → ℝ}
    (hcont : ContinuousAt f 0)
    (hint : ∀ r : ℝ, 0 < r → IntegrableOn f (Metric.ball (0 : Vec3) r) volume)
    (hnonneg : ∀ r : ℝ, 0 < r → 0 ≤ ∫ P in Metric.ball (0 : Vec3) r, f P) :
    0 ≤ f 0 := by
  by_contra hlt
  push Not at hlt
  have hmem : {P : Vec3 | f P ≤ f 0 / 2} ∈ 𝓝 (0 : Vec3) := by
    have hlt2 : f 0 < f 0 / 2 := by linarith
    have hopen : {P : Vec3 | f P < f 0 / 2} ∈ 𝓝 (0 : Vec3) :=
      hcont.preimage_mem_nhds (Iio_mem_nhds hlt2)
    exact Filter.mem_of_superset hopen fun P hP => show f P ≤ f 0 / 2 from le_of_lt hP
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hmem
  have hB_meas : MeasurableSet (Metric.ball (0 : Vec3) r) := measurableSet_ball
  have hB_lt : volume (Metric.ball (0 : Vec3) r) < ⊤ := measure_ball_lt_top
  have hB_pos : 0 < volume.real (Metric.ball (0 : Vec3) r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Vec3) hr).ne' hB_lt.ne
  have hconst_int : IntegrableOn (fun _ : Vec3 => f 0 / 2) (Metric.ball (0 : Vec3) r) volume :=
    integrableOn_const (hs := hB_lt.ne)
  have hmono : ∫ P in Metric.ball (0 : Vec3) r, f P ≤
      ∫ _P in Metric.ball (0 : Vec3) r, (f 0 / 2) :=
    setIntegral_mono_on (hint r hr) hconst_int hB_meas fun P hP => hsub hP
  rw [setIntegral_const, smul_eq_mul] at hmono
  have hneg : volume.real (Metric.ball (0 : Vec3) r) * (f 0 / 2) < 0 :=
    mul_neg_of_pos_of_neg hB_pos (by linarith)
  linarith [hnonneg r hr]

/-- If `f : Vec3 → ℝ` is continuous and has nonnegative integral on every open ball `Metric.ball P₀ r`,
then `0 ≤ f P₀` for all `P₀ : Vec3`. -/
theorem nonneg_everywhere_of_ball_integral_nonneg {f : Vec3 → ℝ}
    (hcont : Continuous f)
    (hnonneg : ∀ (P₀ : Vec3) (r : ℝ), 0 < r → 0 ≤ ∫ P in Metric.ball P₀ r, f P) :
    ∀ P₀ : Vec3, 0 ≤ f P₀ := fun P₀ => by
  let g : Vec3 → ℝ := fun P => f (P + P₀)
  have hg_cont : ContinuousAt g 0 :=
    (hcont.comp (continuous_id.add continuous_const)).continuousAt
  have hg_int : ∀ r : ℝ, 0 < r → IntegrableOn g (Metric.ball (0 : Vec3) r) volume := fun r _ =>
    (hcont.comp (continuous_id.add continuous_const)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 r) |>.mono_set Metric.ball_subset_closedBall
  have hg_nn : ∀ r : ℝ, 0 < r → 0 ≤ ∫ P in Metric.ball (0 : Vec3) r, g P := fun r hr => by
    have hmp := MeasureTheory.measurePreserving_add_right (volume : Measure Vec3) P₀
    have hemb : MeasurableEmbedding (fun P : Vec3 => P + P₀) :=
      (Homeomorph.addRight P₀).measurableEmbedding
    have hpre : (fun P : Vec3 => P + P₀) ⁻¹' Metric.ball P₀ r = Metric.ball (0 : Vec3) r := by
      ext P; simp [Metric.mem_ball, dist_eq_norm]
    have hEq := hmp.setIntegral_preimage_emb hemb f (Metric.ball P₀ r)
    rw [hpre] at hEq
    change 0 ≤ ∫ P in Metric.ball (0 : Vec3) r, f (P + P₀)
    rw [hEq]
    exact hnonneg P₀ r hr
  have h0 := nonneg_at_zero_of_ball_integral_nonneg hg_cont hg_int hg_nn
  simpa [g] using h0

/-- **Direct-integral wave-packet form evaluation (Paper II, Setting 6.5)**:
for any nonnegative measurable operator family `A : X → SelfAdjointOperator K`, any measurable set
`B` of finite measure, and any fixed fiber vector `Φ : K` lying in `Q(A x)` for all `x ∈ B`,
whenever the indicator wave packet `ψ_B = indicatorConstLp 2 hB hB_lt Φ` belongs to `Q(∫^⊕ A)`,
its quadratic form equals `∫ x in B, q_{A x}[Φ] ∂μ`. -/
theorem wavePacket_directIntegral_form_eval {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : X → SelfAdjointOperator K) (hA : IsMeasurableOperatorFamily μ A)
    (h0 : ∀ x, (A x).toPMap.IsSemiboundedBelow 0)
    {B : Set X} (hB : MeasurableSet B) (hB_lt : μ B ≠ ⊤) (Φ : K)
    (_hΦ_dom : ∀ x ∈ B, Φ ∈ ((A x).form (⟨0, h0 x⟩ : (A x).toPMap.BddBelow)).domain)
    (hψ_dom : indicatorConstLp 2 hB hB_lt Φ ∈
      ((directIntegralOp μ A hA).form
        (⟨0, directIntegralOp_isSemiboundedBelow A hA (Eventually.of_forall h0)⟩ :
          (directIntegralOp μ A hA).toPMap.BddBelow)).domain) :
    ((directIntegralOp μ A hA).form
      (⟨0, directIntegralOp_isSemiboundedBelow A hA (Eventually.of_forall h0)⟩ :
        (directIntegralOp μ A hA).toPMap.BddBelow)).eval
        ⟨indicatorConstLp 2 hB hB_lt Φ, hψ_dom⟩ =
      ∫ x in B, (if h : Φ ∈ ((A x).form (⟨0, h0 x⟩ : (A x).toPMap.BddBelow)).domain
        then ((A x).form (⟨0, h0 x⟩ : (A x).toPMap.BddBelow)).eval ⟨Φ, h⟩
        else 0) ∂μ := by
  have heval := (directIntegralOp_form_eval_eq_integral A hA h0
    ⟨indicatorConstLp 2 hB hB_lt Φ, hψ_dom⟩).2
  rw [heval, ← integral_indicator hB]
  refine integral_congr_ae ?_
  filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hB) (hμs := hB_lt) (c := Φ)] with x hx
  change (if h : ((indicatorConstLp 2 hB hB_lt Φ : DirectIntegral μ K) x) ∈ _ then _ else 0) = _
  rw [hx]
  by_cases hxB : x ∈ B
  · rw [Set.indicator_of_mem hxB, Set.indicator_of_mem hxB]
  · rw [Set.indicator_of_notMem hxB, Set.indicator_of_notMem hxB]
    have hzero : (0 : K) ∈ ((A x).form (⟨0, h0 x⟩ : (A x).toPMap.BddBelow)).domain :=
      ((A x).form (⟨0, h0 x⟩ : (A x).toPMap.BddBelow)).domain.zero_mem
    simp only [hzero, ↓reduceDIte]
    have h0eval := ((A x).form (⟨0, h0 x⟩ : (A x).toPMap.BddBelow)).eval_smul 0 ⟨0, hzero⟩
    have h0sub : ((0 : ℂ) • (⟨0, hzero⟩ : ((A x).form (⟨0, h0 x⟩ : (A x).toPMap.BddBelow)).domain)) =
        ⟨0, hzero⟩ := Subtype.ext (zero_smul ℂ (0 : K))
    rw [h0sub, norm_zero, zero_pow two_ne_zero, zero_mul] at h0eval
    exact h0eval

/-- **Paper II, Setting 6.5 (`set:full`), wave-packet reduction to the `P = 0` fiber**:
for a nonnegative measurable fiber Hamiltonian family `A : Vec3 → SelfAdjointOperator K`,
a fixed fiber vector `Φ` in the common form domain `∀ P, Φ ∈ Q(A P)` whose form value
`P ↦ q_{A P}[Φ]` is continuous at `0` and integrable on small balls around `0`, if every ball
wave packet `ψ_r = indicatorConstLp 2 ... Φ` (`r > 0`) lies in `Q(∫^⊕ A)` and satisfies
`volume.real (ball 0 r) * V_Φ ≤ q_{∫^⊕ A}[ψ_r] + volume.real (ball 0 r) * W_Φ`,
then `V_Φ ≤ q_{A 0}[Φ] + W_Φ`. -/
theorem directIntegral_form_lower_bound_at_zero
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : Vec3 → SelfAdjointOperator K) (hA : IsMeasurableOperatorFamily volume A)
    (h0 : ∀ P, (A P).toPMap.IsSemiboundedBelow 0)
    (Φ : K)
    (hΦ_dom : ∀ P, Φ ∈ ((A P).form (⟨0, h0 P⟩ : (A P).toPMap.BddBelow)).domain)
    (hq_cont : ContinuousAt
      (fun P => ((A P).form (⟨0, h0 P⟩ : (A P).toPMap.BddBelow)).eval ⟨Φ, hΦ_dom P⟩) 0)
    (hq_int : ∀ r : ℝ, 0 < r → IntegrableOn
      (fun P => ((A P).form (⟨0, h0 P⟩ : (A P).toPMap.BddBelow)).eval ⟨Φ, hΦ_dom P⟩)
      (Metric.ball (0 : Vec3) r) volume)
    {V_Φ W_Φ : ℝ}
    (hwave : ∀ r : ℝ, 0 < r →
      ∃ hψ_dom : indicatorConstLp 2 (measurableSet_ball (x := (0 : Vec3)) (ε := r))
          measure_ball_lt_top.ne Φ ∈
        ((directIntegralOp volume A hA).form
          (⟨0, directIntegralOp_isSemiboundedBelow A hA (Eventually.of_forall h0)⟩ :
            (directIntegralOp volume A hA).toPMap.BddBelow)).domain,
        volume.real (Metric.ball (0 : Vec3) r) * V_Φ ≤
          ((directIntegralOp volume A hA).form
            (⟨0, directIntegralOp_isSemiboundedBelow A hA (Eventually.of_forall h0)⟩ :
              (directIntegralOp volume A hA).toPMap.BddBelow)).eval
              ⟨indicatorConstLp 2 measurableSet_ball measure_ball_lt_top.ne Φ, hψ_dom⟩ +
          volume.real (Metric.ball (0 : Vec3) r) * W_Φ) :
    V_Φ ≤ ((A 0).form (⟨0, h0 0⟩ : (A 0).toPMap.BddBelow)).eval ⟨Φ, hΦ_dom 0⟩ + W_Φ := by
  let q_fn : Vec3 → ℝ := fun P =>
    ((A P).form (⟨0, h0 P⟩ : (A P).toPMap.BddBelow)).eval ⟨Φ, hΦ_dom P⟩
  let f : Vec3 → ℝ := fun P => q_fn P + W_Φ - V_Φ
  have hf_cont : ContinuousAt f 0 := (hq_cont.add continuousAt_const).sub continuousAt_const
  have hf_int : ∀ r : ℝ, 0 < r → IntegrableOn f (Metric.ball (0 : Vec3) r) volume := fun r hr =>
    ((hq_int r hr).add (integrableOn_const (hs := measure_ball_lt_top.ne))).sub
      (integrableOn_const (hs := measure_ball_lt_top.ne))
  have hf_nn : ∀ r : ℝ, 0 < r → 0 ≤ ∫ P in Metric.ball (0 : Vec3) r, f P := fun r hr => by
    obtain ⟨hψ_dom, hbound⟩ := hwave r hr
    have heval := wavePacket_directIntegral_form_eval A hA h0
      measurableSet_ball measure_ball_lt_top.ne Φ (fun P _ => hΦ_dom P) hψ_dom
    have hq_eq : ∫ P in Metric.ball (0 : Vec3) r,
        (if h : Φ ∈ ((A P).form (⟨0, h0 P⟩ : (A P).toPMap.BddBelow)).domain
          then ((A P).form (⟨0, h0 P⟩ : (A P).toPMap.BddBelow)).eval ⟨Φ, h⟩ else 0) =
        ∫ P in Metric.ball (0 : Vec3) r, q_fn P := by
      refine setIntegral_congr_fun measurableSet_ball fun P _ => ?_
      simp only [hΦ_dom P, ↓reduceDIte, q_fn]
    rw [heval, hq_eq] at hbound
    have hsplit : ∫ P in Metric.ball (0 : Vec3) r, f P =
        (∫ P in Metric.ball (0 : Vec3) r, q_fn P) +
        volume.real (Metric.ball (0 : Vec3) r) * W_Φ -
        volume.real (Metric.ball (0 : Vec3) r) * V_Φ := by
      let g1 : Vec3 → ℝ := fun P => q_fn P + W_Φ
      have hg1 : IntegrableOn g1 (Metric.ball (0 : Vec3) r) volume :=
        (hq_int r hr).add (integrableOn_const (hs := measure_ball_lt_top.ne) (C := W_Φ))
      have h1 : ∫ P in Metric.ball (0 : Vec3) r, (g1 P - V_Φ) =
          (∫ P in Metric.ball (0 : Vec3) r, g1 P) -
          ∫ _P in Metric.ball (0 : Vec3) r, V_Φ :=
        integral_sub hg1 (integrableOn_const (hs := measure_ball_lt_top.ne) (C := V_Φ))
      have h2 : ∫ P in Metric.ball (0 : Vec3) r, g1 P =
          (∫ P in Metric.ball (0 : Vec3) r, q_fn P) +
          ∫ _P in Metric.ball (0 : Vec3) r, W_Φ :=
        integral_add (hq_int r hr) (integrableOn_const (hs := measure_ball_lt_top.ne) (C := W_Φ))
      change ∫ P in Metric.ball (0 : Vec3) r, (g1 P - V_Φ) = _
      rw [h1, h2, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
    linarith
  have h0_nn := nonneg_at_zero_of_ball_integral_nonneg hf_cont hf_int hf_nn
  dsimp only [f, q_fn] at h0_nn
  linarith

/-! #### 1b. Periodic 3D Lattice Translation Averaging (`set:full`) -/

/-- Half-open 3D fundamental period cube `(0, n]³ ⊂ ℝ³`. -/
def periodCube (n : ℝ) : Set Vec3 :=
  {t : Vec3 | ∀ i : Fin 3, t.ofLp i ∈ Set.Ioc 0 n}

/-- Half-open 2D fundamental period square `(0, n]² ⊂ ℝ²`. -/
def periodSquare (n : ℝ) : Set Vec2 :=
  {y : Vec2 | ∀ i : Fin 2, y.ofLp i ∈ Set.Ioc 0 n}

lemma measurableSet_periodCube (n : ℝ) : MeasurableSet (periodCube n) := by
  have heq : periodCube n = ⋂ i : Fin 3, (fun t : Vec3 => t.ofLp i) ⁻¹' Set.Ioc 0 n := by
    ext t; simp [periodCube]
  rw [heq]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Ioc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).measurable

lemma measurableSet_periodSquare (n : ℝ) : MeasurableSet (periodSquare n) := by
  have heq : periodSquare n = ⋂ i : Fin 2, (fun y : Vec2 => y.ofLp i) ⁻¹' Set.Ioc 0 n := by
    ext y; simp [periodSquare]
  rw [heq]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Ioc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).measurable

lemma volume_periodCube {n : ℝ} (hn : 0 ≤ n) :
    volume (periodCube n) = ENNReal.ofReal (n ^ 3) := by
  have hmp := PiLp.volume_preserving_toLp (Fin 3)
  have hpre : (WithLp.toLp 2 : (Fin 3 → ℝ) → Vec3) ⁻¹' periodCube n =
      Set.univ.pi (fun _ : Fin 3 => Set.Ioc 0 n) := by
    ext f; simp [periodCube]
  rw [← hmp.measure_preimage (measurableSet_periodCube n).nullMeasurableSet, hpre,
    show (volume : Measure (Fin 3 → ℝ)) = Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) from rfl,
    Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [Real.volume_Ioc, sub_zero, ENNReal.ofReal_pow hn]

lemma volume_real_periodCube {n : ℝ} (hn : 0 ≤ n) :
    volume.real (periodCube n) = n ^ 3 := by
  rw [Measure.real, volume_periodCube hn, ENNReal.toReal_ofReal (by positivity)]

/-- Normalized 3D lattice translation average `V^av = n⁻³ ∫_{(0, n]³} V(t) dt`. -/
def latticeAverage (n : ℝ) (F : Vec3 → ℝ) : ℝ :=
  (n ^ 3)⁻¹ * ∫ t in periodCube n, F t

/-- Single-axis shift invariance of the integral of an `n`-periodic function over `periodCube n`. -/
lemma integral_periodCube_add_single {n : ℝ} (hn : 0 < n) (j : Fin 3) (s : ℝ) {F : Vec3 → ℝ}
    (hper : ∀ t : Vec3, F (t + n • EuclideanSpace.single j (1 : ℝ)) = F t)
    (hint : IntegrableOn F (periodCube n) volume)
    (hint_shift : IntegrableOn (fun t => F (t + s • EuclideanSpace.single j (1 : ℝ))) (periodCube n) volume) :
    ∫ t in periodCube n, F (t + s • EuclideanSpace.single j (1 : ℝ)) =
      ∫ t in periodCube n, F t := by
  have hpre : insertCoord j ⁻¹' periodCube n = Set.Ioc 0 n ×ˢ periodSquare n := by
    ext ⟨r, y⟩
    simp only [Set.mem_preimage, periodCube, Set.mem_ofPred_eq, Set.mem_prod, periodSquare]
    constructor
    · intro h
      refine ⟨?_, fun k => ?_⟩
      · simpa [insertCoord] using h j
      · simpa [insertCoord] using h (j.succAbove k)
    · rintro ⟨hr, hy⟩ i
      by_cases hi : i = j
      · subst hi; simpa [insertCoord] using hr
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
        simpa [insertCoord] using hy k
  have hemb : MeasurableEmbedding (insertCoord j) := (splitCoordMeasEquiv j).symm.measurableEmbedding
  have hmp : MeasurePreserving (insertCoord j) volume volume := volume_preserving_insertCoord j
  have hEq_shift : ∫ t in periodCube n, F (t + s • EuclideanSpace.single j (1 : ℝ)) =
      ∫ y in periodSquare n, ∫ r in Set.Ioc 0 n, F (insertCoord j (r + s, y)) := by
    have h1 := (hmp.setIntegral_preimage_emb hemb
      (fun t => F (t + s • EuclideanSpace.single j (1 : ℝ))) (periodCube n)).symm
    rw [hpre] at h1
    have hint_prod : IntegrableOn
        (fun p : ℝ × Vec2 => F (insertCoord j p + s • EuclideanSpace.single j (1 : ℝ)))
        (Set.Ioc 0 n ×ˢ periodSquare n) volume := by
      rw [← hpre]
      exact (hmp.integrableOn_comp_preimage hemb).2 hint_shift
    have h2 : ∫ p in Set.Ioc 0 n ×ˢ periodSquare n,
        F (insertCoord j p + s • EuclideanSpace.single j (1 : ℝ)) =
        ∫ y in periodSquare n, ∫ r in Set.Ioc 0 n,
          F (insertCoord j (r, y) + s • EuclideanSpace.single j (1 : ℝ)) := by
      unfold IntegrableOn at hint_prod
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hint_prod ⊢
      exact MeasureTheory.integral_prod_symm _ hint_prod
    rw [h1, h2]
    refine setIntegral_congr_fun (measurableSet_periodSquare n) fun y _ =>
      setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
    have hadd : insertCoord j (r, y) + s • EuclideanSpace.single j (1 : ℝ) =
        insertCoord j (r + s, y) := by
      have h := insertCoord_sub_single j r (-s) y
      simpa [sub_neg_eq_add] using h
    rw [hadd]
  have hEq_base : ∫ t in periodCube n, F t =
      ∫ y in periodSquare n, ∫ r in Set.Ioc 0 n, F (insertCoord j (r, y)) := by
    have h1 := (hmp.setIntegral_preimage_emb hemb F (periodCube n)).symm
    rw [hpre] at h1
    have hint_prod : IntegrableOn (fun p : ℝ × Vec2 => F (insertCoord j p))
        (Set.Ioc 0 n ×ˢ periodSquare n) volume := by
      rw [← hpre]
      exact (hmp.integrableOn_comp_preimage hemb).2 hint
    rw [h1]
    unfold IntegrableOn at hint_prod
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hint_prod ⊢
    exact MeasureTheory.integral_prod_symm _ hint_prod
  rw [hEq_shift, hEq_base]
  refine setIntegral_congr_fun (measurableSet_periodSquare n) fun y _ => ?_
  let g : ℝ → ℝ := fun r => F (insertCoord j (r, y))
  have hg_per : Function.Periodic g n := fun r => by
    dsimp only [g]
    have hadd : insertCoord j (r + n, y) =
        insertCoord j (r, y) + n • EuclideanSpace.single j (1 : ℝ) := by
      have h := insertCoord_sub_single j r (-n) y
      simpa [sub_neg_eq_add] using h.symm
    rw [hadd, hper]
  rw [← intervalIntegral.integral_of_le hn.le, ← intervalIntegral.integral_of_le hn.le]
  change ∫ r in (0 : ℝ)..n, g (r + s) = ∫ r in (0 : ℝ)..n, g r
  rw [intervalIntegral.integral_comp_add_right g s, zero_add, add_comm n s]
  simpa only [zero_add] using hg_per.intervalIntegral_add_eq s 0

/-- **3D periodic cube translation invariance**:
if `F : Vec3 → ℝ` is `n`-periodic along all three coordinate axes (`n > 0`) and integrable on
every translate of `periodCube n`, then `∫ t in periodCube n, F (t + a) = ∫ t in periodCube n, F t`
for every `a : Vec3`. -/
theorem integral_periodCube_add_eq {n : ℝ} (hn : 0 < n) (a : Vec3) {F : Vec3 → ℝ}
    (hper : ∀ (j : Fin 3) (t : Vec3), F (t + n • EuclideanSpace.single j (1 : ℝ)) = F t)
    (hint : ∀ b : Vec3, IntegrableOn (fun t => F (t + b)) (periodCube n) volume) :
    ∫ t in periodCube n, F (t + a) = ∫ t in periodCube n, F t := by
  let e : Fin 3 → Vec3 := fun j => EuclideanSpace.single j (1 : ℝ)
  have ha : a = a.ofLp 0 • e 0 + a.ofLp 1 • e 1 + a.ofLp 2 • e 2 := by
    apply PiLp.ext; intro i
    fin_cases i <;> simp [e, EuclideanSpace.single]
  have hint0 : IntegrableOn F (periodCube n) volume := by
    simpa [add_zero] using hint 0
  let F₁ : Vec3 → ℝ := fun t => F (t + a.ofLp 0 • e 0)
  let F₂ : Vec3 → ℝ := fun t => F (t + (a.ofLp 0 • e 0 + a.ofLp 1 • e 1))
  have h1 : ∫ t in periodCube n, F₁ t = ∫ t in periodCube n, F t :=
    integral_periodCube_add_single hn 0 (a.ofLp 0) (hper 0) hint0 (hint (a.ofLp 0 • e 0))
  have h2 : ∫ t in periodCube n, F₂ t = ∫ t in periodCube n, F₁ t := by
    have hper1 : ∀ t, F₁ (t + n • e 1) = F₁ t := fun t => by
      dsimp only [F₁]
      rw [show t + n • e 1 + a.ofLp 0 • e 0 = (t + a.ofLp 0 • e 0) + n • e 1 by abel, hper 1]
    have hshift : (fun t => F₁ (t + a.ofLp 1 • e 1)) = F₂ := by
      ext t; dsimp only [F₁, F₂]
      rw [show t + a.ofLp 1 • e 1 + a.ofLp 0 • e 0 = t + (a.ofLp 0 • e 0 + a.ofLp 1 • e 1) by abel]
    rw [← hshift]
    exact integral_periodCube_add_single hn 1 (a.ofLp 1) hper1 (hint (a.ofLp 0 • e 0))
      (by rw [hshift]; exact hint (a.ofLp 0 • e 0 + a.ofLp 1 • e 1))
  have h3 : ∫ t in periodCube n, F (t + a) = ∫ t in periodCube n, F₂ t := by
    have hper2 : ∀ t, F₂ (t + n • e 2) = F₂ t := fun t => by
      dsimp only [F₂]
      rw [show t + n • e 2 + (a.ofLp 0 • e 0 + a.ofLp 1 • e 1) =
        (t + (a.ofLp 0 • e 0 + a.ofLp 1 • e 1)) + n • e 2 by abel, hper 2]
    have hshift : (fun t => F₂ (t + a.ofLp 2 • e 2)) = fun t => F (t + a) := by
      ext t; dsimp only [F₂]
      congr 1
      calc t + a.ofLp 2 • e 2 + (a.ofLp 0 • e 0 + a.ofLp 1 • e 1)
          = t + (a.ofLp 0 • e 0 + a.ofLp 1 • e 1 + a.ofLp 2 • e 2) := by abel
        _ = t + a := by rw [← ha]
    rw [← hshift]
    exact integral_periodCube_add_single hn 2 (a.ofLp 2) hper2
      (hint (a.ofLp 0 • e 0 + a.ofLp 1 • e 1)) (by rw [hshift]; exact hint a)
  exact h3.trans (h2.trans h1)

/-- **Paper II, Setting 6.5 (`set:full`), invariance of periodic lattice averaging**:
if `V(t, x, cfg)` satisfies rigid joint-translation covariance `V (t + a) (x + a) (τ a cfg) = V t x cfg`
and `n`-periodicity in `t` along all 3 axes, then its lattice average
`V_av(x, cfg) = n⁻³ ∫_{(0, n]³} V(t, x, cfg) dt` is invariant under ALL joint translations:
`V_av (x + a) (τ a cfg) = V_av x cfg`. -/
theorem periodic_lattice_average_invariant {Ω : Type*} (τ : Vec3 → Ω → Ω)
    {n : ℝ} (hn : 0 < n) (V : Vec3 → Vec3 → Ω → ℝ)
    (hcov : ∀ (t a x : Vec3) (cfg : Ω), V (t + a) (x + a) (τ a cfg) = V t x cfg)
    (hper : ∀ (j : Fin 3) (t x : Vec3) (cfg : Ω),
      V (t + n • EuclideanSpace.single j (1 : ℝ)) x cfg = V t x cfg)
    (hint : ∀ (b x : Vec3) (cfg : Ω), IntegrableOn (fun t => V (t + b) x cfg) (periodCube n) volume)
    (a x : Vec3) (cfg : Ω) :
    latticeAverage n (fun t => V t (x + a) (τ a cfg)) =
      latticeAverage n (fun t => V t x cfg) := by
  unfold latticeAverage
  congr 1
  have hrewrite : (fun t : Vec3 => V t (x + a) (τ a cfg)) = fun t => V (t + (-a)) x cfg := by
    ext t
    have h := hcov (t + (-a)) a x cfg
    simpa [add_assoc] using h
  rw [hrewrite]
  exact integral_periodCube_add_eq (F := fun t => V t x cfg) hn (-a)
    (fun j t => hper j t x cfg) (fun b => hint b x cfg)

/-- **Relative-coordinate reduction (`set:full`)**:
any joint-translation-invariant potential `W (x + a) (τ a cfg) = W x cfg` depends ONLY on the relative
field configuration `τ (-x) cfg`: `W x cfg = W 0 (τ (-x) cfg)`. -/
theorem relative_coord_reduction_of_joint_invariant {Ω : Type*} (τ : Vec3 → Ω → Ω)
    (W : Vec3 → Ω → ℝ)
    (hinv : ∀ (a x : Vec3) (cfg : Ω), W (x + a) (τ a cfg) = W x cfg)
    (x : Vec3) (cfg : Ω) :
    W x cfg = W 0 (τ (-x) cfg) := by
  have h := hinv (-x) x cfg
  simpa [add_neg_cancel] using h.symm

/-- **Form-bound preservation under periodic lattice averaging (`set:full`)**:
if `L t ≤ Q_val` for every `t ∈ periodCube n` and `L` is integrable on `periodCube n`, then
`latticeAverage n L ≤ Q_val`. -/
theorem periodic_lattice_average_le_const {n : ℝ} (hn : 0 < n) {L : Vec3 → ℝ} {Q_val : ℝ}
    (hint : IntegrableOn L (periodCube n) volume)
    (hle : ∀ t ∈ periodCube n, L t ≤ Q_val) :
    latticeAverage n L ≤ Q_val := by
  unfold latticeAverage
  have hfin : volume (periodCube n) ≠ ⊤ := by
    rw [volume_periodCube hn.le]; exact ENNReal.ofReal_ne_top
  have hmono : ∫ t in periodCube n, L t ≤ ∫ _t in periodCube n, Q_val :=
    setIntegral_mono_on hint (integrableOn_const (hs := hfin)) (measurableSet_periodCube n) hle
  rw [setIntegral_const, smul_eq_mul, volume_real_periodCube hn.le] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.2 (by positivity : (0 : ℝ) ≤ n ^ 3))
  have hne : n ^ 3 ≠ 0 := by positivity
  calc (n ^ 3)⁻¹ * ∫ t in periodCube n, L t
      ≤ (n ^ 3)⁻¹ * (n ^ 3 * Q_val) := hmul
    _ = Q_val := by field_simp [hne]

end SettingFullSpace

/-! ### 2. Paper II Lemma 6.9 (`lem:ims`): Collective-Coordinate IMS Partition -/

section CollectiveCoordinateIMS

/-- Absolute bubble coordinate `X_abs(x, cfg) = x + X_hat(τ (-x) cfg)` (Setting 6.5). -/
def collectiveAbs {Ω : Type*} (X_hat : Ω → Vec3) (τ : Vec3 → Ω → Ω) (x : Vec3) (cfg : Ω) : Vec3 :=
  x + X_hat (τ (-x) cfg)

/-- Relative bubble coordinate `X_rel(x, cfg) = X_hat(τ (-x) cfg)` (Setting 6.5). -/
def collectiveRel {Ω : Type*} (X_hat : Ω → Vec3) (τ : Vec3 → Ω → Ω) (x : Vec3) (cfg : Ω) : Vec3 :=
  X_hat (τ (-x) cfg)

/-- Collective-coordinate cell localization function `φ_j(x, cfg) = χ_j(X_abs(x, cfg)) η₀(‖X_rel(x, cfg)‖)`
(Paper II, Lemma 6.9 `lem:ims`). -/
def collectiveImsCell {Ω κ : Type*} (χ : κ → Vec3 → ℝ) (η₀ : ℝ → ℝ)
    (X_hat : Ω → Vec3) (τ : Vec3 → Ω → Ω) (j : κ) (x : Vec3) (cfg : Ω) : ℝ :=
  χ j (collectiveAbs X_hat τ x cfg) * η₀ ‖collectiveRel X_hat τ x cfg‖

/-- Collective-coordinate far-field localization function `φ_∞(x, cfg) = η₁(‖X_rel(x, cfg)‖)`
(Paper II, Lemma 6.9 `lem:ims`). -/
def collectiveImsInf {Ω : Type*} (η₁ : ℝ → ℝ)
    (X_hat : Ω → Vec3) (τ : Vec3 → Ω → Ω) (x : Vec3) (cfg : Ω) : ℝ :=
  η₁ ‖collectiveRel X_hat τ x cfg‖

/-- **Exact partition of unity (`lem:ims`)**: `(∑_{j ∈ s} φ_j²) + φ_∞² = 1`. -/
theorem collective_ims_partition_sq_sum {Ω κ : Type*} (s : Finset κ)
    (χ : κ → Vec3 → ℝ) (η₀ η₁ : ℝ → ℝ) (X_hat : Ω → Vec3) (τ : Vec3 → Ω → Ω)
    (hχ : ∀ y : Vec3, ∑ j ∈ s, χ j y ^ 2 = 1)
    (hη : ∀ r : ℝ, η₀ r ^ 2 + η₁ r ^ 2 = 1)
    (x : Vec3) (cfg : Ω) :
    (∑ j ∈ s, collectiveImsCell χ η₀ X_hat τ j x cfg ^ 2) +
      collectiveImsInf η₁ X_hat τ x cfg ^ 2 = 1 := by
  unfold collectiveImsCell collectiveImsInf
  have h1 : ∑ j ∈ s, (χ j (collectiveAbs X_hat τ x cfg) * η₀ ‖collectiveRel X_hat τ x cfg‖) ^ 2 =
      (∑ j ∈ s, χ j (collectiveAbs X_hat τ x cfg) ^ 2) * η₀ ‖collectiveRel X_hat τ x cfg‖ ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, hχ, one_mul, hη]

/-- **Support localization (`lem:ims`, `sec3_prelim.tex:176`)**:
if `φ_j(x, cfg) ≠ 0`, then `X_abs(x, cfg) ∈ supp χ_j`, `‖X_rel(x, cfg)‖ ≤ 2 r_rel`, and
`‖x - X_abs(x, cfg)‖ ≤ 2 r_rel` (i.e., `x` lies in the `2 r_rel`-neighborhood of `supp χ_j`). -/
theorem collective_ims_support_localization {Ω κ : Type*}
    {χ : κ → Vec3 → ℝ} {η₀ : ℝ → ℝ} {r_rel : ℝ}
    (hη₀_supp : ∀ r : ℝ, 2 * r_rel < r → η₀ r = 0)
    (X_hat : Ω → Vec3) (τ : Vec3 → Ω → Ω) {j : κ} {x : Vec3} {cfg : Ω}
    (hne : collectiveImsCell χ η₀ X_hat τ j x cfg ≠ 0) :
    collectiveAbs X_hat τ x cfg ∈ Function.support (χ j) ∧
    ‖collectiveRel X_hat τ x cfg‖ ≤ 2 * r_rel ∧
    ‖x - collectiveAbs X_hat τ x cfg‖ ≤ 2 * r_rel := by
  unfold collectiveImsCell at hne
  have hχ_ne : χ j (collectiveAbs X_hat τ x cfg) ≠ 0 := left_ne_zero_of_mul hne
  have hη_ne : η₀ ‖collectiveRel X_hat τ x cfg‖ ≠ 0 := right_ne_zero_of_mul hne
  have hrel_le : ‖collectiveRel X_hat τ x cfg‖ ≤ 2 * r_rel := by
    by_contra hgt
    exact hη_ne (hη₀_supp _ (not_le.1 hgt))
  refine ⟨hχ_ne, hrel_le, ?_⟩
  have hdiff : x - collectiveAbs X_hat τ x cfg = -collectiveRel X_hat τ x cfg := by
    unfold collectiveAbs collectiveRel; abel
  rw [hdiff, norm_neg]
  exact hrel_le

/-- **Exact joint-translation covariance (`lem:ims` & `set:full`)**:
if `τ` is a translation action (`τ (-(x + a)) (τ a cfg) = τ (-x) cfg`), then under rigid lattice shift
`χ_j^{(t)}(y) := χ_j(y - t)` and joint translation `(t, x, cfg) ↦ (t + a, x + a, τ a cfg)`,
`X_rel` and `φ_∞` are invariant, `X_abs` shifts by `+a`, and `φ_j^{(t+a)}(x+a, τ_a cfg) = φ_j^{(t)}(x, cfg)`. -/
theorem collective_ims_joint_translation_covariant {Ω κ : Type*}
    (X_hat : Ω → Vec3) (τ : Vec3 → Ω → Ω)
    (hτ : ∀ (a b : Vec3) (cfg : Ω), τ a (τ b cfg) = τ (a + b) cfg)
    (χ : κ → Vec3 → ℝ) (η₀ η₁ : ℝ → ℝ) (j : κ) (t a x : Vec3) (cfg : Ω) :
    collectiveRel X_hat τ (x + a) (τ a cfg) = collectiveRel X_hat τ x cfg ∧
    collectiveAbs X_hat τ (x + a) (τ a cfg) = collectiveAbs X_hat τ x cfg + a ∧
    collectiveImsInf η₁ X_hat τ (x + a) (τ a cfg) = collectiveImsInf η₁ X_hat τ x cfg ∧
    collectiveImsCell (fun k y => χ k (y - (t + a))) η₀ X_hat τ j (x + a) (τ a cfg) =
      collectiveImsCell (fun k y => χ k (y - t)) η₀ X_hat τ j x cfg := by
  have hrel : collectiveRel X_hat τ (x + a) (τ a cfg) = collectiveRel X_hat τ x cfg := by
    unfold collectiveRel
    rw [hτ, show -(x + a) + a = -x by abel]
  have habs : collectiveAbs X_hat τ (x + a) (τ a cfg) = collectiveAbs X_hat τ x cfg + a := by
    unfold collectiveAbs
    have : X_hat (τ (-(x + a)) (τ a cfg)) = X_hat (τ (-x) cfg) := hrel
    rw [this]; abel
  refine ⟨hrel, habs, ?_, ?_⟩
  · unfold collectiveImsInf; rw [hrel]
  · unfold collectiveImsCell
    rw [hrel, habs]
    dsimp only
    rw [show collectiveAbs X_hat τ x cfg + a - (t + a) =
      collectiveAbs X_hat τ x cfg - t by abel]

/-- **Chain rule for `x ↦ φ_j(x, cfg)` and `x ↦ φ_∞(x, cfg)` wired into `lem_ims_pointwise_kinetic`**:
given `D_m = ∂_a X_hat(τ_a (τ_{-x} cfg))|_{a=0}`, `R_m = I - D_m`, and `C¹` cutoffs `χ_j, η₀, η₁`
with `∑ χ_j² = 1`, `∑ ‖∇χ_j‖² ≤ C_χ / n_b²`, `η₀² ≤ 1`, `η₀ = 0` on `(2 r_rel, ∞)`, and
`η₀', η₁'` supported in `[r_rel, 2 r_rel]` with `|η_i'|² ≤ C_η / r_rel²`, we compute the exact
Fréchet derivatives `fderiv_x φ_j`, `fderiv_x φ_∞` and deduce Paper II Lemma 6.9 (`lem:ims`)
pointwise kinetic error bound. -/
theorem collective_ims_electron_kinetic_bound {Ω κ : Type*} (s : Finset κ)
    {χ : κ → Vec3 → ℝ} {η₀ η₁ : ℝ → ℝ}
    (X_hat : Ω → Vec3) (τ : Vec3 → Ω → Ω) (x : Vec3) (cfg : Ω)
    {c n_b r_rel C_χ C_η : ℝ}
    (hc : 0 ≤ c) (hnb : 0 < n_b) (hrrel : 0 < r_rel) (hCχ : 0 ≤ C_χ) (hCη : 0 ≤ C_η)
    {D_m : Vec3 →L[ℝ] Vec3}
    (hXrel_fd : HasFDerivAt (fun y : Vec3 => collectiveRel X_hat τ y cfg) (-D_m) x)
    (hχ_fd : ∀ j ∈ s, DifferentiableAt ℝ (χ j) (collectiveAbs X_hat τ x cfg))
    (hη₀_d : DifferentiableAt ℝ η₀ ‖collectiveRel X_hat τ x cfg‖)
    (hη₁_d : DifferentiableAt ℝ η₁ ‖collectiveRel X_hat τ x cfg‖)
    (hχ_sum : ∑ j ∈ s, χ j (collectiveAbs X_hat τ x cfg) ^ 2 = 1)
    (hgradχ_sum : ∑ j ∈ s, ‖fderiv ℝ (χ j) (collectiveAbs X_hat τ x cfg)‖ ^ 2 ≤ C_χ / n_b ^ 2)
    (hη₀_le : η₀ ‖collectiveRel X_hat τ x cfg‖ ^ 2 ≤ 1)
    (hη₀_supp : ∀ r : ℝ, 2 * r_rel < r → η₀ r = 0)
    (hη₀'_bd : |deriv η₀ ‖collectiveRel X_hat τ x cfg‖| ^ 2 ≤ C_η / r_rel ^ 2)
    (hη₁'_bd : |deriv η₁ ‖collectiveRel X_hat τ x cfg‖| ^ 2 ≤ C_η / r_rel ^ 2)
    (hη₀'_supp : ∀ r : ℝ, r < r_rel ∨ 2 * r_rel < r → deriv η₀ r = 0)
    (hη₁'_supp : ∀ r : ℝ, r < r_rel ∨ 2 * r_rel < r → deriv η₁ r = 0) :
    let R_m : Vec3 →L[ℝ] Vec3 := ContinuousLinearMap.id ℝ Vec3 - D_m
    let dφ_j : κ → Vec3 →L[ℝ] ℝ := fun j => fderiv ℝ (fun y => collectiveImsCell χ η₀ X_hat τ j y cfg) x
    let dφ_inf : Vec3 →L[ℝ] ℝ := fderiv ℝ (fun y => collectiveImsInf η₁ X_hat τ y cfg) x
    (∀ j ∈ s, DifferentiableAt ℝ (fun y => collectiveImsCell χ η₀ X_hat τ j y cfg) x) ∧
    DifferentiableAt ℝ (fun y => collectiveImsInf η₁ X_hat τ y cfg) x ∧
    (c / 2) * ((∑ j ∈ s, ‖dφ_j j‖ ^ 2) + ‖dφ_inf‖ ^ 2) ≤
      (c * C_χ / n_b ^ 2) * ‖R_m‖ ^ 2 *
        (if ‖collectiveRel X_hat τ x cfg‖ ≤ 2 * r_rel then 1 else 0) +
      (2 * c * C_η / r_rel ^ 2) * ‖D_m‖ ^ 2 *
        (if r_rel ≤ ‖collectiveRel X_hat τ x cfg‖ ∧ ‖collectiveRel X_hat τ x cfg‖ ≤ 2 * r_rel then 1 else 0) := by
  intro R_m dφ_j dφ_inf
  set X_rel0 : Vec3 := collectiveRel X_hat τ x cfg
  set X_abs0 : Vec3 := collectiveAbs X_hat τ x cfg
  have hXabs_fd : HasFDerivAt (fun y : Vec3 => collectiveAbs X_hat τ y cfg) R_m x := by
    have h1 : HasFDerivAt (fun y : Vec3 => y + collectiveRel X_hat τ y cfg)
        (ContinuousLinearMap.id ℝ Vec3 + -D_m) x :=
      (hasFDerivAt_id (𝕜 := ℝ) x).add hXrel_fd
    have hL : ContinuousLinearMap.id ℝ Vec3 + -D_m = R_m := by
      ext v; simp [R_m, sub_eq_add_neg]
    rwa [hL] at h1
  -- Auxiliary helper: chain rule for `y ↦ η (‖collectiveRel X_hat τ y cfg‖)`
  have hradial : ∀ (η : ℝ → ℝ), DifferentiableAt ℝ η ‖X_rel0‖ →
      (∀ r : ℝ, r < r_rel ∨ 2 * r_rel < r → deriv η r = 0) →
      ∃ L : Vec3 →L[ℝ] ℝ,
        HasFDerivAt (fun y : Vec3 => η ‖collectiveRel X_hat τ y cfg‖) L x ∧
        ‖L‖ ≤ |deriv η ‖X_rel0‖| * ‖D_m‖ := by
    intro η hη_d hη_supp
    by_cases hzero : X_rel0 = 0
    · have hnorm0 : ‖X_rel0‖ = 0 := by rw [hzero, norm_zero]
      have hderiv0 : deriv η ‖X_rel0‖ = 0 := hη_supp ‖X_rel0‖ (Or.inl (by rw [hnorm0]; exact hrrel))
      have hd0 : HasDerivAt η 0 0 := by
        have h := hη_d.hasDerivAt
        rwa [hderiv0, hnorm0] at h
      refine ⟨0, ?_, by simp [norm_zero, mul_nonneg (abs_nonneg _) (norm_nonneg _)]⟩
      rw [hasFDerivAt_iff_isLittleO]
      have h_o_η : (fun r : ℝ => η r - η 0) =o[𝓝 (0 : ℝ)] (fun r => r) := by
        have h1 := hd0.hasFDerivAt.isLittleO
        simpa [sub_zero] using h1
      have h_O_X : (fun y : Vec3 => ‖collectiveRel X_hat τ y cfg‖) =O[𝓝 x] (fun y => y - x) := by
        have h1 : (fun y : Vec3 => collectiveRel X_hat τ y cfg) =O[𝓝 x] (fun y => y - x) := by
          simpa [X_rel0, hzero, sub_zero] using hXrel_fd.isBigO_sub
        exact h1.norm_left
      have htend : Tendsto (fun y : Vec3 => ‖collectiveRel X_hat τ y cfg‖) (𝓝 x) (𝓝 (0 : ℝ)) := by
        simpa [X_rel0, hnorm0] using hXrel_fd.continuousAt.norm.tendsto
      have hcomp : (fun y : Vec3 => η ‖collectiveRel X_hat τ y cfg‖ - η 0) =o[𝓝 x] (fun y => y - x) :=
        (h_o_η.comp_tendsto htend).trans_isBigO h_O_X
      simpa only [X_rel0, hnorm0, zero_apply, sub_zero] using hcomp
    · have hnorm_fd : HasFDerivAt (fun v : Vec3 => ‖v‖) ((‖X_rel0‖⁻¹) • innerSL ℝ X_rel0) X_rel0 := by
        have hsq : HasFDerivAt (fun v : Vec3 => ⟪v, v⟫_ℝ) ((2 : ℝ) • innerSL ℝ X_rel0) X_rel0 := by
          have h1 : HasFDerivAt (fun v : Vec3 => ⟪v, v⟫_ℝ) _ X_rel0 :=
            (hasFDerivAt_id (𝕜 := ℝ) X_rel0).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) X_rel0)
          convert h1 using 1
          ext v
          change (2 : ℝ) * ⟪X_rel0, v⟫_ℝ = ⟪X_rel0, v⟫_ℝ + ⟪v, X_rel0⟫_ℝ
          rw [real_inner_comm X_rel0 v]; ring
        have hpos : ⟪X_rel0, X_rel0⟫_ℝ ≠ 0 := by
          rw [real_inner_self_eq_norm_sq]
          exact pow_ne_zero 2 (norm_ne_zero_iff.2 hzero)
        have hsqrt : HasFDerivAt (fun v : Vec3 => Real.sqrt ⟪v, v⟫_ℝ) _ X_rel0 :=
          (Real.hasDerivAt_sqrt hpos).comp_hasFDerivAt (f := fun v : Vec3 => ⟪v, v⟫_ℝ) X_rel0 hsq
        have hfn : (fun v : Vec3 => Real.sqrt ⟪v, v⟫_ℝ) = fun v => ‖v‖ := by
          ext v; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg v)]
        rw [hfn] at hsqrt
        convert hsqrt using 1
        ext v
        rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg X_rel0)]
        change ‖X_rel0‖⁻¹ * ⟪X_rel0, v⟫_ℝ = (1 / (2 * ‖X_rel0‖)) * ((2 : ℝ) * ⟪X_rel0, v⟫_ℝ)
        field_simp [norm_ne_zero_iff.2 hzero]
      have hcomp1 := hnorm_fd.comp x hXrel_fd
      have hcomp2 := hη_d.hasDerivAt.comp_hasFDerivAt x hcomp1
      refine ⟨deriv η ‖X_rel0‖ • (((‖X_rel0‖⁻¹) • innerSL ℝ X_rel0).comp (-D_m)), hcomp2, ?_⟩
      have hnorm_inner : ‖innerSL ℝ X_rel0‖ ≤ ‖X_rel0‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg X_rel0) fun v => ?_
        simpa [innerSL_apply_apply] using abs_real_inner_le_norm X_rel0 v
      have hnorm_unit : ‖(‖X_rel0‖⁻¹) • innerSL ℝ X_rel0‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
        calc ‖X_rel0‖⁻¹ * ‖innerSL ℝ X_rel0‖
            ≤ ‖X_rel0‖⁻¹ * ‖X_rel0‖ := mul_le_mul_of_nonneg_left hnorm_inner (inv_nonneg.2 (norm_nonneg _))
          _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.2 hzero)
      calc ‖deriv η ‖X_rel0‖ • (((‖X_rel0‖⁻¹) • innerSL ℝ X_rel0).comp (-D_m))‖
          = |deriv η ‖X_rel0‖| * ‖((‖X_rel0‖⁻¹) • innerSL ℝ X_rel0).comp (-D_m)‖ := by
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ |deriv η ‖X_rel0‖| * (‖(‖X_rel0‖⁻¹) • innerSL ℝ X_rel0‖ * ‖-D_m‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (abs_nonneg _)
        _ ≤ |deriv η ‖X_rel0‖| * (1 * ‖-D_m‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnorm_unit (norm_nonneg _)) (abs_nonneg _)
        _ = |deriv η ‖X_rel0‖| * ‖D_m‖ := by rw [one_mul, norm_neg]
  obtain ⟨L₀, hL₀_fd, hL₀_norm⟩ := hradial η₀ hη₀_d hη₀'_supp
  obtain ⟨L₁, hL₁_fd, hL₁_norm⟩ := hradial η₁ hη₁_d hη₁'_supp
  have hφ_j_fd : ∀ j ∈ s,
      HasFDerivAt (fun y => collectiveImsCell χ η₀ X_hat τ j y cfg)
        (η₀ ‖X_rel0‖ • ((fderiv ℝ (χ j) X_abs0).comp R_m) + χ j X_abs0 • L₀) x := fun j hj => by
    have h1 := ((hχ_fd j hj).hasFDerivAt.comp x hXabs_fd).mul hL₀_fd
    change HasFDerivAt (fun y => collectiveImsCell χ η₀ X_hat τ j y cfg)
      (χ j X_abs0 • L₀ + η₀ ‖X_rel0‖ • ((fderiv ℝ (χ j) X_abs0).comp R_m)) x at h1
    rwa [add_comm] at h1
  have hchain_j : ∀ j ∈ s,
      ‖dφ_j j‖ ^ 2 ≤
        2 * (η₀ ‖X_rel0‖ ^ 2 * (‖R_m‖ * ‖fderiv ℝ (χ j) X_abs0‖) ^ 2 +
          χ j X_abs0 ^ 2 * (|deriv η₀ ‖X_rel0‖| * ‖D_m‖) ^ 2) := fun j hj => by
    have hfd_eq : dφ_j j = η₀ ‖X_rel0‖ • ((fderiv ℝ (χ j) X_abs0).comp R_m) + χ j X_abs0 • L₀ :=
      (hφ_j_fd j hj).fderiv
    rw [hfd_eq]
    have htri : ‖η₀ ‖X_rel0‖ • ((fderiv ℝ (χ j) X_abs0).comp R_m) + χ j X_abs0 • L₀‖ ≤
        |η₀ ‖X_rel0‖| * (‖fderiv ℝ (χ j) X_abs0‖ * ‖R_m‖) + |χ j X_abs0| * (|deriv η₀ ‖X_rel0‖| * ‖D_m‖) := by
      calc ‖η₀ ‖X_rel0‖ • ((fderiv ℝ (χ j) X_abs0).comp R_m) + χ j X_abs0 • L₀‖
          ≤ ‖η₀ ‖X_rel0‖ • ((fderiv ℝ (χ j) X_abs0).comp R_m)‖ + ‖χ j X_abs0 • L₀‖ := norm_add_le _ _
        _ = |η₀ ‖X_rel0‖| * ‖(fderiv ℝ (χ j) X_abs0).comp R_m‖ + |χ j X_abs0| * ‖L₀‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ |η₀ ‖X_rel0‖| * (‖fderiv ℝ (χ j) X_abs0‖ * ‖R_m‖) +
            |χ j X_abs0| * (|deriv η₀ ‖X_rel0‖| * ‖D_m‖) :=
            add_le_add
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hL₀_norm (abs_nonneg _))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h2ab : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := fun a b => by nlinarith [sq_nonneg (a - b)]
    have hcomb := hsq.trans (h2ab _ _)
    refine hcomb.trans (le_of_eq ?_)
    simp only [mul_pow, sq_abs]; ring
  have hdφ_inf_sq : ‖dφ_inf‖ ^ 2 ≤ (|deriv η₁ ‖X_rel0‖| * ‖D_m‖) ^ 2 := by
    have hfd_eq : dφ_inf = L₁ := hL₁_fd.fderiv
    rw [hfd_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) hL₁_norm 2
  refine ⟨fun j hj => (hφ_j_fd j hj).differentiableAt, hL₁_fd.differentiableAt, ?_⟩
  have hmain := lem_ims_pointwise_kinetic s (c := c) (n_b := n_b) (r_rel := r_rel)
    (C_χ := C_χ) (C_η := C_η) (normRm := ‖R_m‖) (normDm := ‖D_m‖)
    (X_rel_norm := ‖X_rel0‖) (η₀ := η₀ ‖X_rel0‖)
    (η₀' := deriv η₀ ‖X_rel0‖) (η₁' := deriv η₁ ‖X_rel0‖)
    (χ := fun j => χ j X_abs0)
    (gradχ_norm := fun j => ‖fderiv ℝ (χ j) X_abs0‖)
    (gradφ_norm := fun j => ‖dφ_j j‖)
    hc hnb hrrel hCχ hCη (norm_nonneg _) (norm_nonneg _)
    hχ_sum hgradχ_sum hη₀_le (hη₀_supp ‖X_rel0‖) hη₀'_bd hη₁'_bd
    (hη₀'_supp ‖X_rel0‖) (hη₁'_supp ‖X_rel0‖) hchain_j
  have hstep : (c / 2) * ((∑ j ∈ s, ‖dφ_j j‖ ^ 2) + ‖dφ_inf‖ ^ 2) ≤
      (c / 2) * ((∑ j ∈ s, ‖dφ_j j‖ ^ 2) + (|deriv η₁ ‖X_rel0‖| * ‖D_m‖) ^ 2) :=
    mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hdφ_inf_sq) (by positivity)
  exact hstep.trans hmain

/-- **Field carré du champ bound for the collective-coordinate IMS partition (`lem:ims` & `prop:shell` Step 1)**:
given real Hilbert-space gradients `v_μ = ∇_A X_{hat, μ}` (`μ : Fin 3`) with total field carré du champ
`Γ_X := ∑_μ ‖v_μ‖²`, if `w_j = ∑_μ (∂_μ χ_j) η₀ v_μ + χ_j η₀' ∑_μ u_μ v_μ` and
`w_∞ = η₁' ∑_μ u_μ v_μ` (with `‖u‖ ≤ 1`), then
`∑_{j ∈ s} ‖w_j‖² + ‖w_∞‖² ≤ (2 C_χ / n_b² + 3 C_η / r_rel²) Γ_X`,
and on the interior `{‖X_rel‖ < r_rel}` where `η₀' = η₁' = 0` it tightens to `(C_χ / n_b²) Γ_X`. -/
theorem collective_ims_field_carre_bound {H : Type*} {κ : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (s : Finset κ) {n_b r_rel C_χ C_η η₀ η₀' η₁' : ℝ}
    {χ : κ → ℝ} {dχ : κ → Fin 3 → ℝ} {u : Fin 3 → ℝ} {v : Fin 3 → H}
    (hχ_sum : ∑ j ∈ s, χ j ^ 2 = 1)
    (hdχ_sum : ∑ j ∈ s, ∑ μ : Fin 3, dχ j μ ^ 2 ≤ C_χ / n_b ^ 2)
    (hη₀_le : η₀ ^ 2 ≤ 1)
    (hη₀'_bd : η₀' ^ 2 ≤ C_η / r_rel ^ 2)
    (hη₁'_bd : η₁' ^ 2 ≤ C_η / r_rel ^ 2)
    (hu_le : ∑ μ : Fin 3, u μ ^ 2 ≤ 1) :
    let Γ_X : ℝ := ∑ μ : Fin 3, ‖v μ‖ ^ 2
    let w_j : κ → H := fun j =>
      (∑ μ : Fin 3, (η₀ * dχ j μ) • v μ) + (∑ μ : Fin 3, (χ j * η₀' * u μ) • v μ)
    let w_inf : H := ∑ μ : Fin 3, (η₁' * u μ) • v μ
    (∑ j ∈ s, ‖w_j j‖ ^ 2) + ‖w_inf‖ ^ 2 ≤
      (2 * C_χ / n_b ^ 2 + 3 * C_η / r_rel ^ 2) * Γ_X ∧
    (η₀' = 0 → η₁' = 0 → (∑ j ∈ s, ‖w_j j‖ ^ 2) + ‖w_inf‖ ^ 2 ≤ (C_χ / n_b ^ 2) * Γ_X) := by
  intro Γ_X w_j w_inf
  have hΓ_nn : 0 ≤ Γ_X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hCS : ∀ (c : Fin 3 → ℝ), ‖∑ μ : Fin 3, c μ • v μ‖ ^ 2 ≤ (∑ μ : Fin 3, c μ ^ 2) * Γ_X := fun c => by
    have htri : ‖∑ μ : Fin 3, c μ • v μ‖ ≤ ∑ μ : Fin 3, |c μ| * ‖v μ‖ := by
      calc ‖∑ μ : Fin 3, c μ • v μ‖
          ≤ ∑ μ : Fin 3, ‖c μ • v μ‖ := norm_sum_le _ _
        _ = ∑ μ : Fin 3, |c μ| * ‖v μ‖ := Finset.sum_congr rfl fun μ _ => by
            rw [norm_smul, Real.norm_eq_abs]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun μ : Fin 3 => |c μ|) (fun μ : Fin 3 => ‖v μ‖)
    refine hsq.trans (hcs.trans (le_of_eq ?_))
    congr 1
    exact Finset.sum_congr rfl fun μ _ => sq_abs (c μ)
  have hA_j : ∀ j : κ, ‖∑ μ : Fin 3, (η₀ * dχ j μ) • v μ‖ ^ 2 ≤
      η₀ ^ 2 * (∑ μ : Fin 3, dχ j μ ^ 2) * Γ_X := fun j => by
    have h1 := hCS (fun μ => η₀ * dχ j μ)
    refine h1.trans (le_of_eq ?_)
    have hsum : ∑ μ : Fin 3, (η₀ * dχ j μ) ^ 2 = η₀ ^ 2 * ∑ μ : Fin 3, dχ j μ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun μ _ => by ring
    rw [hsum]
  have hB_j : ∀ j : κ, ‖∑ μ : Fin 3, (χ j * η₀' * u μ) • v μ‖ ^ 2 ≤
      χ j ^ 2 * η₀' ^ 2 * Γ_X := fun j => by
    have h1 := hCS (fun μ => χ j * η₀' * u μ)
    have hsum : ∑ μ : Fin 3, (χ j * η₀' * u μ) ^ 2 =
        χ j ^ 2 * η₀' ^ 2 * ∑ μ : Fin 3, u μ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun μ _ => by ring
    rw [hsum] at h1
    have hle : χ j ^ 2 * η₀' ^ 2 * (∑ μ : Fin 3, u μ ^ 2) ≤ χ j ^ 2 * η₀' ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hu_le (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have h2 := mul_le_mul_of_nonneg_right hle hΓ_nn
    linarith
  have hInf : ‖w_inf‖ ^ 2 ≤ η₁' ^ 2 * Γ_X := by
    have h1 := hCS (fun μ => η₁' * u μ)
    have hsum : ∑ μ : Fin 3, (η₁' * u μ) ^ 2 = η₁' ^ 2 * ∑ μ : Fin 3, u μ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun μ _ => by ring
    rw [hsum] at h1
    have hle : η₁' ^ 2 * (∑ μ : Fin 3, u μ ^ 2) ≤ η₁' ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hu_le (sq_nonneg _)
    have h2 := mul_le_mul_of_nonneg_right hle hΓ_nn
    linarith
  constructor
  · have hpair : ∀ j : κ, ‖w_j j‖ ^ 2 ≤
        2 * (η₀ ^ 2 * (∑ μ : Fin 3, dχ j μ ^ 2) * Γ_X) + 2 * (χ j ^ 2 * η₀' ^ 2 * Γ_X) := fun j => by
      have htri : ‖w_j j‖ ≤ ‖∑ μ : Fin 3, (η₀ * dχ j μ) • v μ‖ +
          ‖∑ μ : Fin 3, (χ j * η₀' * u μ) • v μ‖ := norm_add_le _ _
      have hsq : ‖w_j j‖ ^ 2 ≤
          2 * ‖∑ μ : Fin 3, (η₀ * dχ j μ) • v μ‖ ^ 2 +
          2 * ‖∑ μ : Fin 3, (χ j * η₀' * u μ) • v μ‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖∑ μ : Fin 3, (η₀ * dχ j μ) • v μ‖ -
          ‖∑ μ : Fin 3, (χ j * η₀' * u μ) • v μ‖)]
      linarith [hA_j j, hB_j j]
    have hsum_j : ∑ j ∈ s, ‖w_j j‖ ^ 2 ≤
        2 * η₀ ^ 2 * (C_χ / n_b ^ 2) * Γ_X + 2 * η₀' ^ 2 * Γ_X := by
      have hfactor1 : ∀ G : ℝ, ∑ j ∈ s, 2 * ((η₀ ^ 2 * ∑ μ : Fin 3, dχ j μ ^ 2) * G) =
          (2 * η₀ ^ 2 * ∑ j ∈ s, ∑ μ : Fin 3, dχ j μ ^ 2) * G := fun G => by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hfactor2 : ∀ G : ℝ, ∑ j ∈ s, 2 * (χ j ^ 2 * η₀' ^ 2 * G) =
          (2 * ∑ j ∈ s, χ j ^ 2) * η₀' ^ 2 * G := fun G => by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      calc ∑ j ∈ s, ‖w_j j‖ ^ 2
          ≤ ∑ j ∈ s, (2 * (η₀ ^ 2 * (∑ μ : Fin 3, dχ j μ ^ 2) * Γ_X) +
              2 * (χ j ^ 2 * η₀' ^ 2 * Γ_X)) := Finset.sum_le_sum fun j _ => hpair j
        _ = (2 * η₀ ^ 2 * ∑ j ∈ s, ∑ μ : Fin 3, dχ j μ ^ 2) * Γ_X +
            (2 * ∑ j ∈ s, χ j ^ 2) * η₀' ^ 2 * Γ_X := by
              rw [Finset.sum_add_distrib, hfactor1 Γ_X, hfactor2 Γ_X]
        _ ≤ 2 * η₀ ^ 2 * (C_χ / n_b ^ 2) * Γ_X + 2 * 1 * η₀' ^ 2 * Γ_X := by
              rw [hχ_sum]
              gcongr
        _ = 2 * η₀ ^ 2 * (C_χ / n_b ^ 2) * Γ_X + 2 * η₀' ^ 2 * Γ_X := by ring
    have h1 : 2 * η₀ ^ 2 * (C_χ / n_b ^ 2) ≤ 2 * (C_χ / n_b ^ 2) := by
      have hC_nn : 0 ≤ C_χ / n_b ^ 2 := le_trans (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _) hdχ_sum
      nlinarith
    have h2 : 2 * η₀' ^ 2 + η₁' ^ 2 ≤ 3 * (C_η / r_rel ^ 2) := by linarith
    have h3 : (2 * η₀ ^ 2 * (C_χ / n_b ^ 2) + (2 * η₀' ^ 2 + η₁' ^ 2)) * Γ_X ≤
        (2 * C_χ / n_b ^ 2 + 3 * C_η / r_rel ^ 2) * Γ_X := by
      refine mul_le_mul_of_nonneg_right ?_ hΓ_nn
      linarith [show 2 * (C_χ / n_b ^ 2) = 2 * C_χ / n_b ^ 2 by ring,
        show 3 * (C_η / r_rel ^ 2) = 3 * C_η / r_rel ^ 2 by ring]
    linarith
  · intro h0 h1
    have hw_inf0 : w_inf = 0 := by simp [w_inf, h1]
    have hw_j0 : ∀ j, w_j j = ∑ μ : Fin 3, (η₀ * dχ j μ) • v μ := fun j => by
      simp [w_j, h0]
    rw [hw_inf0, norm_zero, zero_pow two_ne_zero, add_zero]
    have hfactor : ∀ G : ℝ, ∑ j ∈ s, η₀ ^ 2 * (∑ μ : Fin 3, dχ j μ ^ 2) * G =
        η₀ ^ 2 * (∑ j ∈ s, ∑ μ : Fin 3, dχ j μ ^ 2) * G := fun G => by
      rw [Finset.mul_sum, Finset.sum_mul]
    calc ∑ j ∈ s, ‖w_j j‖ ^ 2
        ≤ ∑ j ∈ s, η₀ ^ 2 * (∑ μ : Fin 3, dχ j μ ^ 2) * Γ_X :=
          Finset.sum_le_sum fun j _ => by rw [hw_j0 j]; exact hA_j j
      _ = η₀ ^ 2 * (∑ j ∈ s, ∑ μ : Fin 3, dχ j μ ^ 2) * Γ_X := hfactor Γ_X
      _ ≤ 1 * (C_χ / n_b ^ 2) * Γ_X := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hη₀_le hdχ_sum (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
              zero_le_one) hΓ_nn
      _ = (C_χ / n_b ^ 2) * Γ_X := by ring

/-- **Pointwise full-space electronic IMS localization identity (`lem:ims`)**:
for any finite cell index set `s : Finset κ` augmented with `∞` (`none : Option κ`), real partition
`φ : Option κ → ℝ` with `∑_k φ_k² = 1` and `∑_k φ_k ∂_μ φ_k = 0` (`μ : Fin 3`), and any Hilbert-space
vector `u : ℋ` and covariant momentum vector `p_μ : Fin 3 → ℋ`:
`(c/2) ∑_k ∑_μ ‖φ_k p_μ + (-i ∂_μ φ_k) u‖² = (c/2) ∑_μ ‖p_μ‖² + (c/2) (∑_k ∑_μ (∂_μ φ_k)²) ‖u‖²`. -/
theorem collective_ims_pointwise_electron_form {κ ℋ : Type*} [DecidableEq κ]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (s : Finset κ) (c : ℝ)
    (φ : Option κ → ℝ) (dφ : Option κ → Fin 3 → ℝ)
    (hsum : (∑ j ∈ s, φ (some j) ^ 2) + φ none ^ 2 = 1)
    (horth : ∀ μ : Fin 3, (∑ j ∈ s, φ (some j) * dφ (some j) μ) + φ none * dφ none μ = 0)
    (p : Fin 3 → ℋ) (u : ℋ) :
    let sOpt : Finset (Option κ) := insert none (s.image some)
    (c / 2) * ∑ k ∈ sOpt, ∑ μ : Fin 3,
        ‖(φ k : ℂ) • p μ + ((-Complex.I) * (dφ k μ : ℂ)) • u‖ ^ 2 =
      (c / 2) * (∑ μ : Fin 3, ‖p μ‖ ^ 2) +
      (c / 2) * (∑ k ∈ sOpt, ∑ μ : Fin 3, dφ k μ ^ 2) * ‖u‖ ^ 2 := by
  intro sOpt
  have hnone : (none : Option κ) ∉ s.image some := by simp
  have hsum_opt : ∑ k ∈ sOpt, φ k ^ 2 = 1 := by
    rw [Finset.sum_insert hnone, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h), add_comm]
    exact hsum
  have horth_opt : ∀ μ : Fin 3, ∑ k ∈ sOpt, φ k * dφ k μ = 0 := fun μ => by
    rw [Finset.sum_insert hnone, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h), add_comm]
    exact horth μ
  have hcoord : ∀ μ : Fin 3,
      ∑ k ∈ sOpt, ‖(φ k : ℂ) • p μ + ((-Complex.I) * (dφ k μ : ℂ)) • u‖ ^ 2 =
        ‖p μ‖ ^ 2 + (∑ k ∈ sOpt, dφ k μ ^ 2) * ‖u‖ ^ 2 := fun μ => by
    have h1 := ims_pointwise_finite sOpt φ (fun k => dφ k μ) hsum_opt (horth_opt μ)
      (p μ) ((-Complex.I) • u)
    have hsm : ∀ k, (φ k : ℂ) • p μ + (dφ k μ : ℂ) • ((-Complex.I) • u) =
        (φ k : ℂ) • p μ + ((-Complex.I) * (dφ k μ : ℂ)) • u := fun k => by
      rw [smul_smul, mul_comm]
    simp_rw [hsm] at h1
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul] at h1
    exact h1
  rw [Finset.sum_comm]
  simp_rw [hcoord, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_comm (s := Finset.univ) (t := sOpt)]
  ring

end CollectiveCoordinateIMS

/-! ### 3. Concrete `InClassC` Realization of `coreLocator` (`X_c`, Definition 7.1 / Proposition 7.3) -/

section ConcreteCoreLocatorInClassC

/-- Uniform Lipschitz bound for `deriv (liftedDenom a)` on `ℝ`:
`|deriv (liftedDenom a) u - deriv (liftedDenom a) v| ≤ (smoothTransitionDerivBound / a) * |u - v|`. -/
lemma deriv_liftedDenom_lip {a : ℝ} (ha : 0 < a) (u v : ℝ) :
    |deriv (liftedDenom a) u - deriv (liftedDenom a) v| ≤
      (smoothTransitionDerivBound / a) * |u - v| := by
  have hderiv_eq : deriv (liftedDenom a) = fun t => liftedSlope (t / a) :=
    funext (deriv_liftedDenom_eq ha)
  rw [hderiv_eq]
  have hd : ∀ t : ℝ, HasDerivAt (fun x : ℝ => liftedSlope (x / a))
      (deriv Real.smoothTransition (t / a - 1 / 2) * a⁻¹) t := fun t => by
    have h1 : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition (t / a - 1 / 2)) (t / a - 1 / 2) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by decide) _).hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ => x / a - 1 / 2) a⁻¹ t := by
      simpa using ((hasDerivAt_id t).div_const a).sub_const (1 / 2)
    have hc := h1.comp t h2
    exact hc
  have hmvt := (convex_uIcc v u).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := smoothTransitionDerivBound / a)
    (fun t _ => (hd t).hasDerivWithinAt)
    (fun t _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 ha), div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (abs_deriv_smoothTransition_le _) (inv_nonneg.2 ha.le))
    Set.right_mem_uIcc Set.left_mem_uIcc
  simpa [Real.norm_eq_abs, abs_sub_comm] using hmvt

/-- Smooth 1D coordinate shift differentiation under the integral sign on `closedBall 0 (r_W + 1)`:
if `g : Vec3 → ℝ` is `C¹` with `g Y = 0` for `‖Y‖ > r_W`, `|g| ≤ M₀`, `‖fderiv g‖ ≤ M₁`, and
`fderiv g` is `L₁`-Lipschitz, and `0 ≤ φM Y A ≤ M_φ` is continuous in `Y`, then
`t ↦ ∫ Z, g (Z + t • e_j) * φM Z A` has derivative `t ↦ ∫ Z, (fderiv g (Z + t • e_j) e_j) * φM Z A`
on `[-1, 1]`, uniformly bounded and uniformly Lipschitz in `t` with constants independent of `A`. -/
private lemma smooth_cutoff_shift_integral_deriv_and_lip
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
  have hej_norm : ‖e_j‖ = 1 := by
    simp [e_j, EuclideanSpace.single, PiLp.norm_single]
  have hB₁_meas : MeasurableSet B₁ := measurableSet_closedBall
  have hB₁_comp : IsCompact B₁ := isCompact_closedBall (0 : Vec3) (r_W + 1)
  have houtside : ∀ (t : ℝ) (Z : Vec3), |t| ≤ 1 → Z ∉ B₁ → r_W < ‖Z + t • e_j‖ := by
    intro t Z ht hZ
    have hZgt : r_W + 1 < ‖Z‖ := by
      simpa [B₁, Metric.mem_closedBall, dist_zero_right] using hZ
    have htri : ‖Z‖ ≤ ‖Z + t • e_j‖ + ‖t • e_j‖ := by
      have := norm_sub_le (Z + t • e_j) (t • e_j)
      simpa using this
    rw [norm_smul, Real.norm_eq_abs, hej_norm, mul_one] at htri
    linarith
  have hg_zero_out : ∀ (t : ℝ) (Z : Vec3), |t| ≤ 1 → Z ∉ B₁ → g (Z + t • e_j) = 0 :=
    fun t Z ht hZ => hg_supp _ (houtside t Z ht hZ)
  have hdg_zero_out : ∀ (t : ℝ) (Z : Vec3), |t| ≤ 1 → Z ∉ B₁ → fderiv ℝ g (Z + t • e_j) = 0 := by
    intro t Z ht hZ
    have hgt := houtside t Z ht hZ
    have hev : g =ᶠ[𝓝 (Z + t • e_j)] fun _ => (0 : ℝ) := by
      have hopen : {Y : Vec3 | r_W < ‖Y‖} ∈ 𝓝 (Z + t • e_j) :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds hgt
      filter_upwards [hopen] with Y hY
      exact hg_supp Y hY
    rw [hev.fderiv_eq, fderiv_const_apply]
  have hF_eq_B₁ : ∀ (t : ℝ) (A : RealFieldL2), |t| ≤ 1 →
      F t A = ∫ Z in B₁, g (Z + t • e_j) * φM Z A := fun t A ht => by
    dsimp only [F]
    rw [← integral_indicator hB₁_meas]
    congr 1; funext Z
    by_cases hZ : Z ∈ B₁
    · rw [Set.indicator_of_mem hZ]
    · rw [Set.indicator_of_notMem hZ, hg_zero_out t Z ht hZ, zero_mul]
  have hF'_eq_B₁ : ∀ (t : ℝ) (A : RealFieldL2), |t| ≤ 1 →
      F' t A = ∫ Z in B₁, (fderiv ℝ g (Z + t • e_j) e_j) * φM Z A := fun t A ht => by
    dsimp only [F']
    rw [← integral_indicator hB₁_meas]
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
      dsimp only [F]
      rw [← integral_indicator hB₂_meas]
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
      dsimp only [F']
      rw [← integral_indicator hB₂_meas]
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
          rw [zero_add, one_smul] at h1
          exact h1
        have hdg := ((hg_c1.differentiable (by decide) _).hasFDerivAt).comp_hasDerivAt s hline
        exact hdg.mul_const (φM Z A))
    rw [hF'_B₂]
    exact hres.2.congr_of_eventuallyEq (Filter.eventually_of_mem (Metric.ball_mem_nhds t zero_lt_one) hF_B₂)
  refine ⟨hderiv_all, fun t A ht => ?_, fun t A ht => ?_⟩
  · have ht_abs : |t| ≤ 1 := abs_le.2 ht
    rw [hF'_eq_B₁ t A ht_abs]
    have hcont_dg_t : Continuous (fun Z : Vec3 => (fderiv ℝ g (Z + t • e_j) e_j) * φM Z A) :=
      (hdg_cont.comp (continuous_id.add (continuous_const (y := t • e_j)))).mul (hφ_cont A)
    calc |∫ Z in B₁, (fderiv ℝ g (Z + t • e_j) e_j) * φM Z A|
        ≤ ∫ Z in B₁, ‖(fderiv ℝ g (Z + t • e_j) e_j) * φM Z A‖ := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ _Z in B₁, (M₁ * M_φ) := by
          refine setIntegral_mono_on
            (hcont_dg_t.norm.continuousOn.integrableOn_compact hB₁_comp)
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
  · have ht_abs : |t| ≤ 1 := abs_le.2 ht
    rw [hF'_eq_B₁ t A ht_abs, hF'_eq_B₁ 0 A (by norm_num)]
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

/-- Pure shift-calculus bounds for the `μ`-th coordinate of `coreLocator χ_W φM a_c`:
extracts uniform `C^{1,1}` derivative bounds along coordinate translations `t ↦ Xc_μ(τ_{t e_j} A)`
on `[-1, 1]` without any Fock-space or Gaussian-space parameters in context. -/
theorem coreLocator_coord_shift_calculus
    {χ_W : Vec3 → ℝ} {φM : Vec3 → RealFieldL2 → ℝ}
    {r_W a_c M_χ M_χ1 L_χ1 M_φ : ℝ}
    (hrW : 0 < r_W) (hac : 0 < a_c) (hMχ : 0 ≤ M_χ) (hMχ1 : 0 ≤ M_χ1)
    (hLχ1 : 0 ≤ L_χ1) (hMφ : 0 ≤ M_φ)
    (hχ_c1 : ContDiff ℝ 1 χ_W) (hχ_nn : ∀ Y, 0 ≤ χ_W Y) (hχ_le : ∀ Y, χ_W Y ≤ M_χ)
    (hχ_supp : ∀ Y, r_W < ‖Y‖ → χ_W Y = 0)
    (hχ_grad_bd : ∀ Y, ‖fderiv ℝ χ_W Y‖ ≤ M_χ1)
    (hχ_grad_lip : ∀ Y Y', ‖fderiv ℝ χ_W Y - fderiv ℝ χ_W Y'‖ ≤ L_χ1 * ‖Y - Y'‖)
    (hφ_cov : ∀ Y a A, φM Y (fieldTranslate a A) = φM (Y - a) A)
    (hφ_range : ∀ Y A, 0 ≤ φM Y A ∧ φM Y A ≤ M_φ)
    (hφ_cont : ∀ A, Continuous (fun Y => φM Y A))
    (μ : Fin 3)
    (hXc_bd : ∀ A, |(coreLocator χ_W φM a_c A).ofLp μ| ≤ r_W) :
    let Xc_μ : RealFieldL2 → ℝ := fun A => (coreLocator χ_W φM a_c A).ofLp μ
    let e_v : Fin 3 → Vec3 := fun j => EuclideanSpace.single j (1 : ℝ)
    let X_t : Fin 3 → ℝ → RealFieldL2 → ℝ := fun j t A => Xc_μ (fieldTranslate (t • e_v j) A)
    let B_X' : ℝ := a_c⁻¹ * ((r_W * M_χ1 + M_χ) * M_φ * volume.real (Metric.closedBall (0 : Vec3) (r_W + 1)) +
      M_χ1 * M_φ * volume.real (Metric.closedBall (0 : Vec3) (r_W + 1)) * r_W)
    ∃ (X'_t : Fin 3 → ℝ → RealFieldL2 → ℝ) (M₂ : ℝ),
      0 ≤ B_X' ∧ 0 ≤ M₂ ∧
      (∀ (j : Fin 3) (A : RealFieldL2) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
        HasDerivAt (fun s => X_t j s A) (X'_t j t A) t) ∧
      (∀ (j : Fin 3) (t : ℝ) (A : RealFieldL2), t ∈ Set.Icc (-1 : ℝ) 1 →
        |X'_t j t A| ≤ B_X') ∧
      (∀ (j : Fin 3) (A : RealFieldL2) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
        |X'_t j t A - X'_t j 0 A| ≤ M₂ * |t|) := by
  intro Xc_μ e_v X_t B_X'_out
  let projμ : Vec3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) μ
  let g_N : Vec3 → ℝ := fun Y => χ_W Y * projμ Y
  have hgN_c1 : ContDiff ℝ 1 g_N := hχ_c1.mul projμ.contDiff
  have hgN_supp : ∀ Y, r_W < ‖Y‖ → g_N Y = 0 := fun Y hY => by simp [g_N, hχ_supp Y hY]
  have hcoord_le : ∀ Y : Vec3, ‖Y‖ ≤ r_W → |Y.ofLp μ| ≤ r_W := fun Y hY =>
    le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le Y μ) hY
  have hproj_norm : ‖projμ‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    simpa [projμ, one_mul, Real.norm_eq_abs] using PiLp.norm_apply_le v μ
  have hgN_fderiv : ∀ Y : Vec3,
      fderiv ℝ g_N Y = Y.ofLp μ • fderiv ℝ χ_W Y + χ_W Y • projμ := fun Y => by
    have h1 := ((hχ_c1.differentiable (by decide) Y).hasFDerivAt).mul projμ.hasFDerivAt
    change HasFDerivAt g_N (χ_W Y • projμ + projμ Y • fderiv ℝ χ_W Y) Y at h1
    rw [h1.fderiv, add_comm]; rfl
  have hgN_grad_bd : ∀ Y : Vec3, ‖fderiv ℝ g_N Y‖ ≤ r_W * M_χ1 + M_χ := fun Y => by
    by_cases hY : ‖Y‖ ≤ r_W
    · rw [hgN_fderiv Y]
      calc ‖Y.ofLp μ • fderiv ℝ χ_W Y + χ_W Y • projμ‖
          ≤ ‖Y.ofLp μ • fderiv ℝ χ_W Y‖ + ‖χ_W Y • projμ‖ := norm_add_le _ _
        _ = |Y.ofLp μ| * ‖fderiv ℝ χ_W Y‖ + |χ_W Y| * ‖projμ‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ r_W * M_χ1 + M_χ * 1 := add_le_add
            (mul_le_mul (hcoord_le Y hY) (hχ_grad_bd Y) (norm_nonneg _) hrW.le)
            (mul_le_mul (by rw [abs_of_nonneg (hχ_nn Y)]; exact hχ_le Y) hproj_norm (norm_nonneg _) hMχ)
        _ = r_W * M_χ1 + M_χ := by ring
    · have hgt : r_W < ‖Y‖ := not_le.1 hY
      have hev : g_N =ᶠ[𝓝 Y] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with Z hZ
        exact hgN_supp Z hZ
      rw [hev.fderiv_eq, fderiv_const_apply (0 : ℝ), norm_zero]
      positivity
  let L_N : ℝ := r_W * L_χ1 + 2 * M_χ1
  have hLN_nn : 0 ≤ L_N := by dsimp only [L_N]; positivity
  have hgN_grad_lip : ∀ Y Y' : Vec3, ‖fderiv ℝ g_N Y - fderiv ℝ g_N Y'‖ ≤ L_N * ‖Y - Y'‖ := by
    have hχ_lip : ∀ Y Y' : Vec3, |χ_W Y - χ_W Y'| ≤ M_χ1 * ‖Y - Y'‖ := fun Y Y' => by
      have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun Z _ => hχ_c1.differentiable (by decide) Z) (fun Z _ => hχ_grad_bd Z)
        (Set.mem_univ Y') (Set.mem_univ Y)
      simpa [Real.norm_eq_abs] using hmvt
    have haux : ∀ Y Y' : Vec3, ‖Y‖ ≤ r_W → ‖fderiv ℝ g_N Y - fderiv ℝ g_N Y'‖ ≤ L_N * ‖Y - Y'‖ := by
      intro Y Y' hY
      rw [hgN_fderiv Y, hgN_fderiv Y']
      have hsplit : (Y.ofLp μ • fderiv ℝ χ_W Y + χ_W Y • projμ) -
          (Y'.ofLp μ • fderiv ℝ χ_W Y' + χ_W Y' • projμ) =
          Y.ofLp μ • (fderiv ℝ χ_W Y - fderiv ℝ χ_W Y') +
          (Y.ofLp μ - Y'.ofLp μ) • fderiv ℝ χ_W Y' +
          (χ_W Y - χ_W Y') • projμ := by
        ext v; simp; ring
      rw [hsplit]
      have hcoord_diff : |Y.ofLp μ - Y'.ofLp μ| ≤ ‖Y - Y'‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Y - Y') μ
      calc ‖Y.ofLp μ • (fderiv ℝ χ_W Y - fderiv ℝ χ_W Y') +
            (Y.ofLp μ - Y'.ofLp μ) • fderiv ℝ χ_W Y' +
            (χ_W Y - χ_W Y') • projμ‖
          ≤ ‖Y.ofLp μ • (fderiv ℝ χ_W Y - fderiv ℝ χ_W Y')‖ +
            ‖(Y.ofLp μ - Y'.ofLp μ) • fderiv ℝ χ_W Y'‖ +
            ‖(χ_W Y - χ_W Y') • projμ‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
        _ = |Y.ofLp μ| * ‖fderiv ℝ χ_W Y - fderiv ℝ χ_W Y'‖ +
            |Y.ofLp μ - Y'.ofLp μ| * ‖fderiv ℝ χ_W Y'‖ +
            |χ_W Y - χ_W Y'| * ‖projμ‖ := by
            rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ r_W * (L_χ1 * ‖Y - Y'‖) + ‖Y - Y'‖ * M_χ1 + (M_χ1 * ‖Y - Y'‖) * 1 := by
            refine add_le_add (add_le_add ?_ ?_) ?_
            · exact mul_le_mul (hcoord_le Y hY) (hχ_grad_lip Y Y') (norm_nonneg _) hrW.le
            · exact mul_le_mul hcoord_diff (hχ_grad_bd Y') (norm_nonneg _) (norm_nonneg _)
            · exact mul_le_mul (hχ_lip Y Y') hproj_norm (norm_nonneg _) (mul_nonneg hMχ1 (norm_nonneg _))
        _ = L_N * ‖Y - Y'‖ := by dsimp only [L_N]; ring
    intro Y Y'
    by_cases hY : ‖Y‖ ≤ r_W
    · exact haux Y Y' hY
    · by_cases hY' : ‖Y'‖ ≤ r_W
      · rw [norm_sub_rev, norm_sub_rev Y Y']
        exact haux Y' Y hY'
      · have h0Y : fderiv ℝ g_N Y = 0 := by
          have hev : g_N =ᶠ[𝓝 Y] fun _ => (0 : ℝ) := by
            filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.1 hY)] with Z hZ
            exact hgN_supp Z hZ
          rw [hev.fderiv_eq, fderiv_const_apply (0 : ℝ)]
        have h0Y' : fderiv ℝ g_N Y' = 0 := by
          have hev : g_N =ᶠ[𝓝 Y'] fun _ => (0 : ℝ) := by
            filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.1 hY')] with Z hZ
            exact hgN_supp Z hZ
          rw [hev.fderiv_eq, fderiv_const_apply (0 : ℝ)]
        rw [h0Y, h0Y', sub_self, norm_zero]
        exact mul_nonneg hLN_nn (norm_nonneg _)
  let W_t : Fin 3 → ℝ → RealFieldL2 → ℝ := fun j t A =>
    ∫ Z : Vec3, χ_W (Z + t • e_v j) * φM Z A
  let W'_t : Fin 3 → ℝ → RealFieldL2 → ℝ := fun j t A =>
    ∫ Z : Vec3, (fderiv ℝ χ_W (Z + t • e_v j) (e_v j)) * φM Z A
  let N_t : Fin 3 → ℝ → RealFieldL2 → ℝ := fun j t A =>
    ∫ Z : Vec3, g_N (Z + t • e_v j) * φM Z A
  let N'_t : Fin 3 → ℝ → RealFieldL2 → ℝ := fun j t A =>
    ∫ Z : Vec3, (fderiv ℝ g_N (Z + t • e_v j) (e_v j)) * φM Z A
  have hX_t_eq : ∀ j t A, X_t j t A = (liftedDenom a_c (W_t j t A))⁻¹ * N_t j t A := by
    intro j t A
    dsimp only [X_t, Xc_μ, W_t, N_t, g_N]
    have htr := (coreLocator_translate χ_W hφ_cov a_c (t • e_v j) A).2
    rw [htr, PiLp.smul_apply, smul_eq_mul]
    congr 1
    set B_t : Set Vec3 := Metric.closedBall (-(t • e_v j)) r_W
    have hint_vec : Integrable (fun Z : Vec3 => (χ_W (Z + t • e_v j) * φM Z A) • (Z + t • e_v j)) volume := by
      have h1 : IntegrableOn (fun Z : Vec3 => (χ_W (Z + t • e_v j) * φM Z A) • (Z + t • e_v j)) B_t volume :=
        (((hχ_c1.continuous.comp (continuous_id.add continuous_const)).mul (hφ_cont A)).smul
          (continuous_id.add continuous_const)).continuousOn.integrableOn_compact
            (isCompact_closedBall _ r_W)
      have heq : (fun Z : Vec3 => (χ_W (Z + t • e_v j) * φM Z A) • (Z + t • e_v j)) =
          B_t.indicator (fun Z => (χ_W (Z + t • e_v j) * φM Z A) • (Z + t • e_v j)) := by
        funext Z; by_cases hZ : Z ∈ B_t
        · rw [Set.indicator_of_mem hZ]
        · rw [Set.indicator_of_notMem hZ]
          have hgt : r_W < ‖Z + t • e_v j‖ := by
            have : r_W < dist Z (-(t • e_v j)) := by simpa [B_t, Metric.mem_closedBall] using hZ
            simpa [dist_eq_norm, sub_neg_eq_add] using this
          rw [hχ_supp _ hgt, zero_mul, zero_smul]
      rw [heq]; exact h1.integrable_indicator measurableSet_closedBall
    have hcomm := projμ.integral_comp_comm hint_vec
    change projμ (∫ Z : Vec3, (χ_W (Z + t • e_v j) * φM Z A) • (Z + t • e_v j)) = _
    rw [← hcomm]
    refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
    simp [projμ, PiLp.smul_apply, smul_eq_mul]; ring
  have hW_nn : ∀ j t A, 0 ≤ W_t j t A := fun j t A =>
    integral_nonneg fun Z => mul_nonneg (hχ_nn _) (hφ_range Z A).1
  set vol₁ : ℝ := volume.real (Metric.closedBall (0 : Vec3) (r_W + 1))
  have hvol₁_nn : 0 ≤ vol₁ := ENNReal.toReal_nonneg
  have hW_info : ∀ j : Fin 3,
      (∀ (A : RealFieldL2) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 → HasDerivAt (fun s => W_t j s A) (W'_t j t A) t) ∧
      (∀ (t : ℝ) (A : RealFieldL2), t ∈ Set.Icc (-1 : ℝ) 1 → |W'_t j t A| ≤ M_χ1 * M_φ * vol₁) ∧
      (∀ (t : ℝ) (A : RealFieldL2), t ∈ Set.Icc (-1 : ℝ) 1 → |W'_t j t A - W'_t j 0 A| ≤ (L_χ1 * M_φ * vol₁) * |t|) :=
    fun j => smooth_cutoff_shift_integral_deriv_and_lip hMχ1 hLχ1
      hχ_c1 hχ_supp hχ_grad_bd hχ_grad_lip hφ_cont hφ_range j
  have hN_info : ∀ j : Fin 3,
      (∀ (A : RealFieldL2) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 → HasDerivAt (fun s => N_t j s A) (N'_t j t A) t) ∧
      (∀ (t : ℝ) (A : RealFieldL2), t ∈ Set.Icc (-1 : ℝ) 1 → |N'_t j t A| ≤ (r_W * M_χ1 + M_χ) * M_φ * vol₁) ∧
      (∀ (t : ℝ) (A : RealFieldL2), t ∈ Set.Icc (-1 : ℝ) 1 → |N'_t j t A - N'_t j 0 A| ≤ (L_N * M_φ * vol₁) * |t|) :=
    fun j => smooth_cutoff_shift_integral_deriv_and_lip (by positivity) hLN_nn
      hgN_c1 hgN_supp hgN_grad_bd hgN_grad_lip hφ_cont hφ_range j
  let X'_t : Fin 3 → ℝ → RealFieldL2 → ℝ := fun j t A =>
    (liftedDenom a_c (W_t j t A))⁻¹ *
      (N'_t j t A - deriv (liftedDenom a_c) (W_t j t A) * W'_t j t A * X_t j t A)
  have hX_t_deriv : ∀ (j : Fin 3) (A : RealFieldL2) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
      HasDerivAt (fun s => X_t j s A) (X'_t j t A) t := fun j A t ht => by
    have hr_pos : 0 < liftedDenom a_c (W_t j t A) := liftedDenom_pos hac (hW_nn j t A)
    have hinv_d : HasDerivAt (fun s => (liftedDenom a_c (W_t j s A))⁻¹)
        (-(deriv (liftedDenom a_c) (W_t j t A) * W'_t j t A) / (liftedDenom a_c (W_t j t A)) ^ 2) t := by
      have hcomp := (hasDerivAt_liftedDenom hac (W_t j t A)).comp t ((hW_info j).1 A t ht)
      have h1 := hcomp.inv (show (liftedDenom a_c ∘ fun s => W_t j s A) t ≠ 0 from hr_pos.ne')
      rwa [deriv_liftedDenom_eq hac (W_t j t A)]
    have hprod := hinv_d.mul ((hN_info j).1 A t ht)
    have hfn : (fun s => X_t j s A) = fun s => (liftedDenom a_c (W_t j s A))⁻¹ * N_t j s A :=
      funext fun s => hX_t_eq j s A
    rw [hfn]
    convert hprod using 1
    dsimp only [X'_t]
    rw [hX_t_eq j t A]
    field_simp [hr_pos.ne']; ring
  set B_W' : ℝ := M_χ1 * M_φ * vol₁
  set B_N' : ℝ := (r_W * M_χ1 + M_χ) * M_φ * vol₁
  set L_W' : ℝ := L_χ1 * M_φ * vol₁
  set L_N' : ℝ := L_N * M_φ * vol₁
  have hBW'_nn : 0 ≤ B_W' := by dsimp only [B_W']; positivity
  have hBN'_nn : 0 ≤ B_N' := by dsimp only [B_N']; positivity
  have hLW'_nn : 0 ≤ L_W' := by dsimp only [L_W']; positivity
  have hLN'_nn : 0 ≤ L_N' := by dsimp only [L_N']; positivity
  set B_X' : ℝ := a_c⁻¹ * (B_N' + B_W' * r_W)
  have hBX'_nn : 0 ≤ B_X' := by dsimp only [B_X']; positivity
  have hX'_bd : ∀ (j : Fin 3) (t : ℝ) (A : RealFieldL2), t ∈ Set.Icc (-1 : ℝ) 1 →
      |X'_t j t A| ≤ B_X' := fun j t A ht => by
    dsimp only [X'_t, B_X']
    have hr_ge : a_c ≤ liftedDenom a_c (W_t j t A) := a_le_liftedDenom hac (hW_nn j t A)
    have hr_pos : 0 < liftedDenom a_c (W_t j t A) := liftedDenom_pos hac (hW_nn j t A)
    have hr'_01 := deriv_liftedDenom_mem_Icc hac (W_t j t A)
    rw [abs_mul, abs_of_pos (inv_pos.2 hr_pos)]
    have hnum : |N'_t j t A - deriv (liftedDenom a_c) (W_t j t A) * W'_t j t A * X_t j t A| ≤
        B_N' + B_W' * r_W := by
      calc |N'_t j t A - deriv (liftedDenom a_c) (W_t j t A) * W'_t j t A * X_t j t A|
          ≤ |N'_t j t A| + |deriv (liftedDenom a_c) (W_t j t A) * W'_t j t A * X_t j t A| := abs_sub _ _
        _ = |N'_t j t A| + deriv (liftedDenom a_c) (W_t j t A) * |W'_t j t A| * |X_t j t A| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hr'_01.1]
        _ ≤ B_N' + 1 * B_W' * r_W := by
            refine add_le_add ((hN_info j).2.1 t A ht) ?_
            have h1 := mul_le_mul hr'_01.2 ((hW_info j).2.1 t A ht) (abs_nonneg _) zero_le_one
            exact mul_le_mul h1 (hXc_bd _) (abs_nonneg _) (by positivity)
        _ = B_N' + B_W' * r_W := by ring
    exact mul_le_mul (inv_anti₀ hac hr_ge) hnum (abs_nonneg _) (inv_nonneg.2 hac.le)
  let M₂ : ℝ := a_c⁻¹ ^ 2 * B_W' * (B_N' + B_W' * r_W) +
    a_c⁻¹ * (L_N' + (smoothTransitionDerivBound / a_c) * B_W' ^ 2 * r_W +
      L_W' * r_W + B_W' * B_X')
  have hM₂_nn : 0 ≤ M₂ := by
    dsimp only [M₂]
    have := smoothTransitionDerivBound_pos.le
    positivity
  have hX'_lip : ∀ (j : Fin 3) (A : RealFieldL2) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
      |X'_t j t A - X'_t j 0 A| ≤ M₂ * |t| := fun j A t ht => by
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hsub_uIcc : Set.uIcc 0 t ⊆ Set.Icc (-1 : ℝ) 1 :=
      Set.uIcc_subset_Icc h0_mem ht
    have hstb : 0 ≤ smoothTransitionDerivBound := smoothTransitionDerivBound_pos.le
    have hW_diff : |W_t j t A - W_t j 0 A| ≤ B_W' * |t| := by
      have hmvt := (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le (C := B_W')
        (fun s hs => ((hW_info j).1 A s (hsub_uIcc hs)).hasDerivWithinAt)
        (fun s hs => by rw [Real.norm_eq_abs]; exact (hW_info j).2.1 s A (hsub_uIcc hs))
        Set.left_mem_uIcc Set.right_mem_uIcc
      simpa [Real.norm_eq_abs] using hmvt
    have hX_diff : |X_t j t A - X_t j 0 A| ≤ B_X' * |t| := by
      have hmvt := (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le (C := B_X')
        (fun s hs => (hX_t_deriv j A s (hsub_uIcc hs)).hasDerivWithinAt)
        (fun s hs => by rw [Real.norm_eq_abs]; exact hX'_bd j s A (hsub_uIcc hs))
        Set.left_mem_uIcc Set.right_mem_uIcc
      simpa [Real.norm_eq_abs] using hmvt
    set r_t := liftedDenom a_c (W_t j t A)
    set r_0 := liftedDenom a_c (W_t j 0 A)
    set r'_t := deriv (liftedDenom a_c) (W_t j t A)
    set r'_0 := deriv (liftedDenom a_c) (W_t j 0 A)
    have hrt_ge : a_c ≤ r_t := a_le_liftedDenom hac (hW_nn j t A)
    have hr0_ge : a_c ≤ r_0 := a_le_liftedDenom hac (hW_nn j 0 A)
    have hrt_pos : 0 < r_t := lt_of_lt_of_le hac hrt_ge
    have hr0_pos : 0 < r_0 := lt_of_lt_of_le hac hr0_ge
    have hr_diff : |r_t - r_0| ≤ B_W' * |t| := by
      have hmvt := (convex_uIcc (W_t j 0 A) (W_t j t A)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (C := 1) (fun u _ => (hasDerivAt_liftedDenom hac u).hasDerivWithinAt)
        (fun u _ => by
          rw [Real.norm_eq_abs, ← deriv_liftedDenom_eq hac u]
          have h01 := deriv_liftedDenom_mem_Icc hac u
          rw [abs_of_nonneg h01.1]; exact h01.2)
        Set.left_mem_uIcc Set.right_mem_uIcc
      have h1 : |r_t - r_0| ≤ |W_t j t A - W_t j 0 A| := by
        simpa [Real.norm_eq_abs, one_mul] using hmvt
      exact h1.trans hW_diff
    have hinv_diff : |r_t⁻¹ - r_0⁻¹| ≤ a_c⁻¹ ^ 2 * B_W' * |t| := by
      have heq : r_t⁻¹ - r_0⁻¹ = -(r_t - r_0) / (r_t * r_0) := by
        field_simp [hrt_pos.ne', hr0_pos.ne']; ring
      rw [heq, abs_div, abs_neg, abs_of_pos (mul_pos hrt_pos hr0_pos)]
      have hden : a_c ^ 2 ≤ r_t * r_0 := by nlinarith
      calc |r_t - r_0| / (r_t * r_0)
          ≤ (B_W' * |t|) / a_c ^ 2 := div_le_div₀ (by positivity) hr_diff (sq_pos_of_pos hac) hden
        _ = a_c⁻¹ ^ 2 * B_W' * |t| := by field_simp [hac.ne']
    have hr'_diff : |r'_t - r'_0| ≤ (smoothTransitionDerivBound / a_c) * B_W' * |t| := by
      calc |r'_t - r'_0|
          ≤ (smoothTransitionDerivBound / a_c) * |W_t j t A - W_t j 0 A| :=
            deriv_liftedDenom_lip hac _ _
        _ ≤ (smoothTransitionDerivBound / a_c) * (B_W' * |t|) :=
            mul_le_mul_of_nonneg_left hW_diff (div_nonneg smoothTransitionDerivBound_pos.le hac.le)
        _ = (smoothTransitionDerivBound / a_c) * B_W' * |t| := by ring
    set num_t := N'_t j t A - r'_t * W'_t j t A * X_t j t A
    set num_0 := N'_t j 0 A - r'_0 * W'_t j 0 A * X_t j 0 A
    have hnum_t_bd : |num_t| ≤ B_N' + B_W' * r_W := by
      have h01 := deriv_liftedDenom_mem_Icc hac (W_t j t A)
      calc |num_t|
          ≤ |N'_t j t A| + |r'_t * W'_t j t A * X_t j t A| := abs_sub _ _
        _ = |N'_t j t A| + r'_t * |W'_t j t A| * |X_t j t A| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h01.1]
        _ ≤ B_N' + 1 * B_W' * r_W := by
            refine add_le_add ((hN_info j).2.1 t A ht) ?_
            exact mul_le_mul (mul_le_mul h01.2 ((hW_info j).2.1 t A ht) (abs_nonneg _) zero_le_one)
              (hXc_bd _) (abs_nonneg _) (by positivity)
        _ = B_N' + B_W' * r_W := by ring
    have hnum_diff : |num_t - num_0| ≤
        (L_N' + (smoothTransitionDerivBound / a_c) * B_W' ^ 2 * r_W + L_W' * r_W + B_W' * B_X') * |t| := by
      have hdecomp : num_t - num_0 =
          (N'_t j t A - N'_t j 0 A) -
          (r'_t - r'_0) * W'_t j t A * X_t j t A -
          r'_0 * (W'_t j t A - W'_t j 0 A) * X_t j t A -
          r'_0 * W'_t j 0 A * (X_t j t A - X_t j 0 A) := by dsimp only [num_t, num_0]; ring
      rw [hdecomp]
      have h01 := deriv_liftedDenom_mem_Icc hac (W_t j 0 A)
      have h1 := (hN_info j).2.2 t A ht
      have hXt_bd : |X_t j t A| ≤ r_W := hXc_bd (fieldTranslate (t • e_v j) A)
      have h2 : |(r'_t - r'_0) * W'_t j t A * X_t j t A| ≤
          (smoothTransitionDerivBound / a_c) * B_W' ^ 2 * r_W * |t| := by
        rw [abs_mul, abs_mul]
        have ha := mul_le_mul hr'_diff ((hW_info j).2.1 t A ht) (abs_nonneg _) (by positivity)
        have hb := mul_le_mul ha hXt_bd (abs_nonneg _) (by positivity)
        exact hb.trans_eq (by ring)
      have h3 : |r'_0 * (W'_t j t A - W'_t j 0 A) * X_t j t A| ≤ L_W' * r_W * |t| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h01.1]
        have ha := mul_le_mul h01.2 ((hW_info j).2.2 t A ht) (abs_nonneg _) zero_le_one
        have hb := mul_le_mul ha hXt_bd (abs_nonneg _) (by positivity)
        exact hb.trans_eq (by ring)
      have h4 : |r'_0 * W'_t j 0 A * (X_t j t A - X_t j 0 A)| ≤ B_W' * B_X' * |t| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h01.1]
        have ha := mul_le_mul h01.2 ((hW_info j).2.1 0 A h0_mem) (abs_nonneg _) zero_le_one
        have hb := mul_le_mul ha hX_diff (abs_nonneg _) (by positivity)
        exact hb.trans_eq (by ring)
      have htri : |(N'_t j t A - N'_t j 0 A) - (r'_t - r'_0) * W'_t j t A * X_t j t A -
          r'_0 * (W'_t j t A - W'_t j 0 A) * X_t j t A - r'_0 * W'_t j 0 A * (X_t j t A - X_t j 0 A)| ≤
          |N'_t j t A - N'_t j 0 A| + |(r'_t - r'_0) * W'_t j t A * X_t j t A| +
          |r'_0 * (W'_t j t A - W'_t j 0 A) * X_t j t A| + |r'_0 * W'_t j 0 A * (X_t j t A - X_t j 0 A)| := by
        have ha := abs_sub ((N'_t j t A - N'_t j 0 A) - (r'_t - r'_0) * W'_t j t A * X_t j t A -
          r'_0 * (W'_t j t A - W'_t j 0 A) * X_t j t A) (r'_0 * W'_t j 0 A * (X_t j t A - X_t j 0 A))
        have hb := abs_sub ((N'_t j t A - N'_t j 0 A) - (r'_t - r'_0) * W'_t j t A * X_t j t A)
          (r'_0 * (W'_t j t A - W'_t j 0 A) * X_t j t A)
        have hc := abs_sub (N'_t j t A - N'_t j 0 A) ((r'_t - r'_0) * W'_t j t A * X_t j t A)
        linarith
      linarith
    change |r_t⁻¹ * num_t - r_0⁻¹ * num_0| ≤ M₂ * |t|
    have hsplit : r_t⁻¹ * num_t - r_0⁻¹ * num_0 = (r_t⁻¹ - r_0⁻¹) * num_t + r_0⁻¹ * (num_t - num_0) := by ring
    rw [hsplit]
    have htri := abs_add_le ((r_t⁻¹ - r_0⁻¹) * num_t) (r_0⁻¹ * (num_t - num_0))
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hr0_pos)] at htri
    have hterm1 : |r_t⁻¹ - r_0⁻¹| * |num_t| ≤ (a_c⁻¹ ^ 2 * B_W' * (B_N' + B_W' * r_W)) * |t| := by
      have h1 := mul_le_mul hinv_diff hnum_t_bd (abs_nonneg _) (by positivity)
      exact h1.trans_eq (by ring)
    have hterm2 : r_0⁻¹ * |num_t - num_0| ≤
        a_c⁻¹ * (L_N' + (smoothTransitionDerivBound / a_c) * B_W' ^ 2 * r_W + L_W' * r_W + B_W' * B_X') * |t| := by
      have h1 := mul_le_mul (inv_anti₀ hac hr0_ge) hnum_diff (abs_nonneg _) (inv_nonneg.2 hac.le)
      exact h1.trans_eq (by ring)
    dsimp only [M₂]
    linarith
  exact ⟨X'_t, M₂, hBX'_nn, hM₂_nn, hX_t_deriv, hX'_bd, hX'_lip⟩

/-- **Paper II, Definition 7.1 / Proposition 7.3 — Concrete `InClassC` membership for `coreLocator` (`X_c`)**:
for any `C¹` compactly-supported cutoff `χ_W` on `closedBall 0 r_W` with Lipschitz gradient, any
translation-covariant uniformly bounded `C¹` core weight `φM(Y; A)`, and any `FieldChannel` on
`RealFieldL2` intertwining `U` with `fieldTranslate`, EVERY coordinate `μ : Fin 3` of
`coreLocator χ_W φM a_c` belongs concretely to `InClassC` on `QSpace ι`, with its exact
Born-measure carré du champ formula. -/
theorem coreLocator_coord_inClassC {ι ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    {J : Conjugation ℌ} {b_onb : HilbertBasis ι ℂ ℌ} {hb_onb : ∀ i, J.toEquiv (b_onb i) = b_onb i}
    {S : SelfAdjointOperator ℌ}
    {U : Fin 3 → ℝ → (FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ)}
    (ch : FieldChannel J b_onb hb_onb S U RealFieldL2)
    {R_loc : ℝ}
    (hU_shift : LocalShiftCompat J b_onb hb_onb U ch.A R_loc)
    {χ_W : Vec3 → ℝ} {φM : Vec3 → RealFieldL2 → ℝ} {v_φ : Vec3 → RealFieldL2 → RealFieldL2}
    {r_W a_c M_χ M_χ1 L_χ1 M_φ M_v : ℝ}
    (hrW : 0 < r_W) (hac : 0 < a_c) (hMχ : 0 ≤ M_χ) (hMχ1 : 0 ≤ M_χ1) (hLχ1 : 0 ≤ L_χ1)
    (hMφ : 0 ≤ M_φ) (hMv : 0 ≤ M_v)
    (hχ_c1 : ContDiff ℝ 1 χ_W)
    (hχ_nn : ∀ Y, 0 ≤ χ_W Y)
    (hχ_le : ∀ Y, χ_W Y ≤ M_χ)
    (hχ_supp : ∀ Y, r_W < ‖Y‖ → χ_W Y = 0)
    (hχ_grad_bd : ∀ Y, ‖fderiv ℝ χ_W Y‖ ≤ M_χ1)
    (hχ_grad_lip : ∀ Y Y', ‖fderiv ℝ χ_W Y - fderiv ℝ χ_W Y'‖ ≤ L_χ1 * ‖Y - Y'‖)
    (hφ_loc : ∀ Y ∈ Metric.closedBall (0 : Vec3) r_W, DependsOnBall R_loc (φM Y))
    (hφ_cov : ∀ Y a A, φM Y (fieldTranslate a A) = φM (Y - a) A)
    (hφ_range : ∀ Y A, 0 ≤ φM Y A ∧ φM Y A ≤ M_φ)
    (hφ_cont : ∀ A, Continuous (fun Y => φM Y A))
    (hφ_fd : ∀ Y A, HasFDerivAt (fun B => φM Y B) (innerSL ℝ (v_φ Y A)) A)
    (hv_cont_Y : ∀ A, Continuous (fun Y => v_φ Y A))
    (hv_cont_A : ∀ Y, Continuous (fun A => v_φ Y A))
    (hv_bd : ∀ Y A, ‖v_φ Y A‖ ≤ M_v)
    (μ : Fin 3) :
    let Xc_μ : RealFieldL2 → ℝ := fun A => (coreLocator χ_W φM a_c A).ofLp μ
    ∃ (hX_mem : MemLp (fun q => (Xc_μ (ch.A q) : ℂ)) ⊤ (qMeasure ι))
      (G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ))
      (D : Fin 3 → FockSpace ℌ →L[ℂ] FockSpace ℌ),
      InClassC J b_onb hb_onb S U
        (fockMulOp J b_onb hb_onb (fun q => (Xc_μ (ch.A q) : ℂ)) hX_mem) G D ∧
      (∀ ψ : FockSpace ℌ, (⟪ψ, carreDuChamp G ψ⟫_ℂ).re =
        ∫ q : QSpace ι, (2 * ‖ch.ι_S (rieszGrad Xc_μ (ch.A q))‖ ^ 2) ∂stateMeasure J b_onb hb_onb ψ) := by
  intro Xc_μ
  obtain ⟨hXc_c1, hXc_bd, _, hXc_grad_bd⟩ := contDiff1_coreLocator_coord hrW hac hMχ hMv
    hχ_c1.continuous hχ_nn hχ_le hχ_supp (fun Y A => (hφ_range Y A).1)
    hφ_cont hφ_fd hv_cont_Y hv_cont_A hv_bd μ
  let e_v : Fin 3 → Vec3 := fun j => EuclideanSpace.single j (1 : ℝ)
  let X_t : Fin 3 → ℝ → RealFieldL2 → ℝ := fun j t A => Xc_μ (fieldTranslate (t • e_v j) A)
  obtain ⟨X'_t, M₂, _, hM₂_nn, hX_t_deriv, hX'_bd, hX'_lip⟩ :=
    coreLocator_coord_shift_calculus hrW hac hMχ hMχ1 hLχ1 hMφ hχ_c1 hχ_nn hχ_le hχ_supp
      hχ_grad_bd hχ_grad_lip hφ_cov hφ_range hφ_cont μ hXc_bd
  let B_X' : ℝ := a_c⁻¹ * ((r_W * M_χ1 + M_χ) * M_φ * volume.real (Metric.closedBall (0 : Vec3) (r_W + 1)) +
    M_χ1 * M_φ * volume.real (Metric.closedBall (0 : Vec3) (r_W + 1)) * r_W)
  -- Measurability of `X_t` and `X'_t 0` on `QSpace ι`
  have hA_meas : AEStronglyMeasurable ch.A (qMeasure ι) := ch.aestronglyMeasurable_A
  have hXt_meas : ∀ j t, AEStronglyMeasurable (fun q => (X_t j t (ch.A q) : ℂ)) (qMeasure ι) := fun j t => by
    have hcont : Continuous (X_t j t) := hXc_c1.continuous.comp (fieldTranslate (t • e_v j)).continuous
    exact (Complex.continuous_ofReal.comp hcont).comp_aestronglyMeasurable hA_meas
  have hX'0_meas : ∀ j, AEStronglyMeasurable (fun q => (X'_t j 0 (ch.A q) : ℂ)) (qMeasure ι) := fun j => by
    have hlim : ∀ q : QSpace ι,
        Tendsto (fun n : ℕ => (((((n : ℝ) + 1) * (X_t j (((n : ℝ) + 1)⁻¹) (ch.A q) - X_t j 0 (ch.A q))) : ℝ) : ℂ))
          atTop (𝓝 (X'_t j 0 (ch.A q) : ℂ)) := fun q => by
      have hd := (hX_t_deriv j (ch.A q) 0 ⟨by norm_num, by norm_num⟩).tendsto_slope_zero_right
      have hseq : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
          (Eventually.of_forall fun n : ℕ => show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ from inv_pos.2 (by positivity))
      have hcomp := hd.comp hseq
      have hreal : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (X_t j (((n : ℝ) + 1)⁻¹) (ch.A q) - X_t j 0 (ch.A q)))
          atTop (𝓝 (X'_t j 0 (ch.A q))) := by
        refine hcomp.congr fun n => ?_
        dsimp only [Function.comp_apply, X_t, Xc_μ, e_v]
        simp only [zero_add, smul_eq_mul, inv_inv]
      exact (Complex.continuous_ofReal.tendsto _).comp hreal
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => ?_) (Eventually.of_forall hlim)
    have h1 := ((hXt_meas j (((n : ℝ) + 1)⁻¹)).sub (hXt_meas j 0)).const_mul (((n : ℝ) + 1 : ℝ) : ℂ)
    refine h1.congr (Eventually.of_forall fun q => by push_cast; rfl)
  -- Wire directly into `FieldChannel.inClassC_of_contDiff1_trans_local`
  have hXc_loc : DependsOnBall R_loc Xc_μ := fun A B hAB => by
    have hpt : ∀ Y : Vec3, χ_W Y * φM Y A = χ_W Y * φM Y B := fun Y => by
      by_cases hY : ‖Y‖ ≤ r_W
      · rw [hφ_loc Y (by simpa [Metric.mem_closedBall, dist_zero_right] using hY) A B hAB]
      · rw [hχ_supp Y (not_le.1 hY), zero_mul, zero_mul]
    have hM_eq : coreLocatorMass χ_W φM A = coreLocatorMass χ_W φM B := by
      unfold coreLocatorMass; simp_rw [hpt]
    dsimp only [Xc_μ]; unfold coreLocator
    rw [hM_eq]; simp_rw [hpt]
  have hM'_nn : 0 ≤ (2 * r_W * M_χ * M_v * volume.real (Metric.closedBall (0 : Vec3) r_W)) / a_c := by
    have : 0 ≤ volume.real (Metric.closedBall (0 : Vec3) r_W) := ENNReal.toReal_nonneg
    positivity
  obtain ⟨hX_mem, G, hD_mem, hInC, hΓ_eq⟩ := ch.inClassC_of_contDiff1_trans_local hXc_c1 hrW.le hM'_nn
    hXc_bd hXc_grad_bd X_t X'_t
    (fun j A => by dsimp only [X_t]; rw [zero_smul, fieldTranslate_zero])
    hXt_meas (fun j t => ⟨r_W, fun A => hXc_bd _⟩)
    hX'0_meas (fun j => ⟨B_X', fun A => hX'_bd j 0 A ⟨by norm_num, by norm_num⟩⟩)
    zero_lt_one hM₂_nn hU_shift.trans_alg
    (fun j t htIcc h0 ht => by
      have h0_eq : fockMulOp J b_onb hb_onb (fun q => (X_t j 0 (ch.A q) : ℂ)) h0 =
          fockMulOp J b_onb hb_onb (fun q => (Xc_μ (ch.A q) : ℂ))
            (h0.ae_eq (Eventually.of_forall fun q => by dsimp only [X_t]; rw [zero_smul, fieldTranslate_zero])) :=
        fockMulOp_congr_ae J b_onb hb_onb _ _ (Eventually.of_forall fun q => by
          dsimp only [X_t]; rw [zero_smul, fieldTranslate_zero])
      rw [h0_eq]
      exact hU_shift.shift_eq j t htIcc Xc_μ hXc_loc hXc_c1.continuous ⟨r_W, hXc_bd⟩ _ ht)
    hX_t_deriv hX'_lip
  exact ⟨hX_mem, G, fun j => fockMulOp J b_onb hb_onb (fun q => (X'_t j 0 (ch.A q) : ℂ)) (hD_mem j),
    hInC, hΓ_eq⟩

end ConcreteCoreLocatorInClassC

end PauliFierzUV.PaperII.PartII
