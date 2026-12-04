import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import PauliFierzUV.Foundations.MinimalCoupling.CouplingData
import PauliFierzUV.Foundations.MinimalCoupling.VectorLaplacian
import PauliFierzUV.Foundations.MinimalCoupling.FieldOperators
import PauliFierzUV.Foundations.MinimalCoupling.FiberHamiltonian

/-!
# Full-Space Minimal-Coupling Pauli–Fierz Hamiltonians

This module develops the full-space minimal-coupling Hamiltonian
`H = (c / 2) (-i ∇ - e A(x))² + κ² H_f` on `L²(ℝ^d; FockSpace (TransversePhotonSpace d))`
for general dimension `d : ℕ`, general transverse coupling data `data : CouplingData d`,
kinetic coefficient `c > 0`, dispersion scale `κ > 0`, and coupling strength `e ∈ ℝ`.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate LinearPMap NNReal ENNReal Matrix ContDiff CStarAlgebra
open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Analysis.Fourier PauliFierzUV.Foundations.Analysis.Sobolev
open PauliFierzUV.Foundations.Operators
open PauliFierzUV.Foundations.Fock

namespace PauliFierzUV.Foundations.MinimalCoupling

private lemma mem_iInf_submodule {ι : Sort*} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (p : ι → Submodule ℂ H) (x : H) :
    x ∈ (⨅ i, p i) ↔ ∀ i, x ∈ p i :=
  Submodule.mem_iInf p

/-! ### 1. Nontriviality and Separability of Photon and Fock Hilbert Spaces -/

section Separability

instance instNontrivialFockSpace (ℌ : Type*) [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] :
    Nontrivial (FockSpace ℌ) where
  exists_pair_ne := ⟨vacuum ℌ, 0, fun h => by
    have h1 : ‖vacuum ℌ‖ = 1 := norm_vacuum (ℌ := ℌ)
    rw [h, norm_zero] at h1
    norm_num at h1⟩

open Classical in
private def closedBallExtFun (d N : ℕ)
    (g : C(Metric.closedBall (0 : Vec d) (N : ℝ), VecC d)) (x : Vec d) : VecC d :=
  if hx : x ∈ Metric.closedBall (0 : Vec d) (N : ℝ) then g ⟨x, hx⟩ else 0

private lemma closedBallExtFun_memLp (d N : ℕ)
    (g : C(Metric.closedBall (0 : Vec d) (N : ℝ), VecC d)) :
    MemLp (closedBallExtFun d N g) 2 (volume : Measure (Vec d)) := by
  classical
  have hmeas_set : MeasurableSet (Metric.closedBall (0 : Vec d) (N : ℝ)) :=
    Metric.isClosed_closedBall.measurableSet
  have hfin : volume (Metric.closedBall (0 : Vec d) (N : ℝ)) ≠ ⊤ :=
    (ProperSpace.isCompact_closedBall (0 : Vec d) (N : ℝ)).measure_lt_top.ne
  have hcont_on : ContinuousOn (closedBallExtFun d N g) (Metric.closedBall (0 : Vec d) (N : ℝ)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact g.continuous.congr fun ⟨x, hx⟩ => by simp [closedBallExtFun, hx]
  have hind : closedBallExtFun d N g =
      Set.indicator (Metric.closedBall (0 : Vec d) (N : ℝ)) (closedBallExtFun d N g) := by
    ext x; by_cases hx : x ∈ Metric.closedBall (0 : Vec d) (N : ℝ) <;>
      simp [closedBallExtFun, hx]
  have hmeas : AEStronglyMeasurable (closedBallExtFun d N g) volume := by
    rw [hind]
    exact (aestronglyMeasurable_indicator_iff hmeas_set).mpr (hcont_on.aestronglyMeasurable hmeas_set)
  obtain ⟨C, hC⟩ := (isCompact_univ.image g.continuous.norm).bddAbove
  have hdom : MemLp (Set.indicator (Metric.closedBall (0 : Vec d) (N : ℝ))
      (fun _ : Vec d => max C 0)) 2 (volume : Measure (Vec d)) :=
    memLp_indicator_const 2 hmeas_set.nullMeasurableSet (max C 0) (Or.inr hfin)
  refine hdom.mono' hmeas (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Metric.closedBall (0 : Vec d) (N : ℝ)
  · simp only [closedBallExtFun, hx, ↓reduceDIte, Set.indicator_of_mem]
    exact (hC ⟨⟨x, hx⟩, Set.mem_univ _, rfl⟩).trans (le_max_left C 0)
  · simp [closedBallExtFun, hx]

private def closedBallToLpVecC (d N : ℕ)
    (g : C(Metric.closedBall (0 : Vec d) (N : ℝ), VecC d)) :
    Lp (VecC d) 2 (volume : Measure (Vec d)) :=
  (closedBallExtFun_memLp d N g).toLp (closedBallExtFun d N g)

private lemma continuous_closedBallToLpVecC (d N : ℕ) :
    Continuous (closedBallToLpVecC d N) := by
  classical
  have hmeas_set : MeasurableSet (Metric.closedBall (0 : Vec d) (N : ℝ)) :=
    Metric.isClosed_closedBall.measurableSet
  have hfin : volume (Metric.closedBall (0 : Vec d) (N : ℝ)) ≠ ⊤ :=
    (ProperSpace.isCompact_closedBall (0 : Vec d) (N : ℝ)).measure_lt_top.ne
  rw [Metric.continuous_iff]
  intro f ε hε
  let M : ℝ := Real.sqrt (volume (Metric.closedBall (0 : Vec d) (N : ℝ))).toReal + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨ε / M, div_pos hε hM_pos, fun g hfg => ?_⟩
  rw [dist_eq_norm]
  set diff : Lp (VecC d) 2 (volume : Measure (Vec d)) :=
    closedBallToLpVecC d N g - closedBallToLpVecC d N f
  have hdiff_ae : (diff : Vec d → VecC d) =ᵐ[volume]
      fun x => if hx : x ∈ Metric.closedBall (0 : Vec d) (N : ℝ) then g ⟨x, hx⟩ - f ⟨x, hx⟩ else 0 := by
    filter_upwards [Lp.coeFn_sub (closedBallToLpVecC d N g) (closedBallToLpVecC d N f),
      (closedBallExtFun_memLp d N g).coeFn_toLp,
      (closedBallExtFun_memLp d N f).coeFn_toLp] with x h1 h2 h3
    simp only [Pi.sub_apply] at h1
    rw [show (diff : Vec d → VecC d) x =
        (closedBallToLpVecC d N g : Vec d → VecC d) x - (closedBallToLpVecC d N f : Vec d → VecC d) x from h1]
    dsimp only [closedBallToLpVecC]
    rw [h2, h3]
    by_cases hx : x ∈ Metric.closedBall (0 : Vec d) (N : ℝ)
    · simp [closedBallExtFun, hx]
    · simp [closedBallExtFun, hx]
  have hnorm_sq : ‖diff‖ ^ 2 ≤
      (volume (Metric.closedBall (0 : Vec d) (N : ℝ))).toReal * dist g f ^ 2 := by
    rw [DirectIntegral.norm_sq_eq_integral]
    have hle_ind : ∀ᵐ x : Vec d ∂volume,
        ‖(diff : Vec d → VecC d) x‖ ^ 2 ≤
        Set.indicator (Metric.closedBall (0 : Vec d) (N : ℝ)) (fun _ => dist g f ^ 2) x := by
      filter_upwards [hdiff_ae] with x hx
      rw [hx]
      by_cases hxm : x ∈ Metric.closedBall (0 : Vec d) (N : ℝ)
      · simp only [hxm, ↓reduceDIte, Set.indicator_of_mem]
        have hpt : ‖g ⟨x, hxm⟩ - f ⟨x, hxm⟩‖ ≤ dist g f := by
          rw [← dist_eq_norm]
          exact ContinuousMap.dist_apply_le_dist (⟨x, hxm⟩ : Metric.closedBall (0 : Vec d) (N : ℝ))
        exact sq_le_sq' (by linarith [norm_nonneg (g ⟨x, hxm⟩ - f ⟨x, hxm⟩), dist_nonneg (x := g) (y := f)]) hpt
      · simp [hxm]
    have hint1 : Integrable (fun x : Vec d => ‖(diff : Vec d → VecC d) x‖ ^ 2) volume :=
      (Lp.memLp diff).norm.integrable_sq
    have hint2 : Integrable (Set.indicator (Metric.closedBall (0 : Vec d) (N : ℝ)) (fun _ => dist g f ^ 2)) volume :=
      (integrable_indicator_iff hmeas_set).mpr (integrableOn_const hfin)
    calc ∫ x : Vec d, ‖(diff : Vec d → VecC d) x‖ ^ 2 ∂volume
        ≤ ∫ x : Vec d, Set.indicator (Metric.closedBall (0 : Vec d) (N : ℝ)) (fun _ => dist g f ^ 2) x ∂volume :=
          integral_mono_ae hint1 hint2 hle_ind
      _ = (volume (Metric.closedBall (0 : Vec d) (N : ℝ))).toReal * dist g f ^ 2 := by
          rw [integral_indicator_const _ hmeas_set, smul_eq_mul, Measure.real]
  have hnorm_le : ‖diff‖ ≤ M * dist g f := by
    have hsq : ‖diff‖ ^ 2 ≤ (M * dist g f) ^ 2 := by
      have hsqM : (volume (Metric.closedBall (0 : Vec d) (N : ℝ))).toReal ≤ M ^ 2 := by
        have hnn : 0 ≤ (volume (Metric.closedBall (0 : Vec d) (N : ℝ))).toReal := ENNReal.toReal_nonneg
        have hrt := Real.sq_sqrt hnn
        have hle : Real.sqrt (volume (Metric.closedBall (0 : Vec d) (N : ℝ))).toReal ≤ M := by
          dsimp only [M]; linarith
        nlinarith [Real.sqrt_nonneg (volume (Metric.closedBall (0 : Vec d) (N : ℝ))).toReal]
      rw [mul_pow]
      exact hnorm_sq.trans (mul_le_mul_of_nonneg_right hsqM (sq_nonneg _))
    nlinarith [norm_nonneg diff, mul_nonneg hM_pos.le (dist_nonneg (x := g) (y := f))]
  calc ‖diff‖ ≤ M * dist g f := hnorm_le
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hfg hM_pos
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

instance instSeparableSpaceLpVecC (d : ℕ) :
    TopologicalSpace.SeparableSpace (Lp (VecC d) 2 (volume : Measure (Vec d))) := by
  classical
  have hexD : ∀ N : ℕ, ∃ D : Set C(Metric.closedBall (0 : Vec d) (N : ℝ), VecC d),
      D.Countable ∧ Dense D := fun N =>
    TopologicalSpace.exists_countable_dense C(Metric.closedBall (0 : Vec d) (N : ℝ), VecC d)
  choose D hD_count hD_dense using hexD
  let S : Set (Lp (VecC d) 2 (volume : Measure (Vec d))) :=
    ⋃ N : ℕ, (closedBallToLpVecC d N) '' (D N)
  refine ⟨⟨S, Set.countable_iUnion fun N => (hD_count N).image _, ?_⟩⟩
  rw [Metric.dense_iff]
  intro f ε hε
  have hε2 : (ENNReal.ofReal (ε / 2)) ≠ 0 := by
    simp [ENNReal.ofReal_eq_zero]; linarith
  obtain ⟨h, hcs, heLp, hcont, hmem_h⟩ :=
    (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hε2
  have hdist_fh : dist f (hmem_h.toLp h) ≤ ε / 2 := by
    rw [dist_eq_norm, Lp.norm_def]
    have hsub : eLpNorm ((f - hmem_h.toLp h : Lp (VecC d) 2 volume) : Vec d → VecC d) 2 volume =
        eLpNorm ((f : Vec d → VecC d) - h) 2 volume := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub f (hmem_h.toLp h), hmem_h.coeFn_toLp] with x h1 h2
      simp only [Pi.sub_apply] at h1 ⊢
      rw [h1, h2]
    rw [hsub]
    calc (eLpNorm ((f : Vec d → VecC d) - h) 2 volume).toReal
        ≤ (ENNReal.ofReal (ε / 2)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp
      _ = ε / 2 := ENNReal.toReal_ofReal (by linarith)
  obtain ⟨R, hR⟩ := hcs.isBounded.subset_closedBall (0 : Vec d)
  obtain ⟨N, hN⟩ := exists_nat_ge (max R 0)
  let hC : C(Metric.closedBall (0 : Vec d) (N : ℝ), VecC d) :=
    ⟨fun x => h x.1, hcont.comp continuous_subtype_val⟩
  have hh_eq : hmem_h.toLp h = closedBallToLpVecC d N hC := by
    apply Lp.ext
    filter_upwards [hmem_h.coeFn_toLp, (closedBallExtFun_memLp d N hC).coeFn_toLp] with x h1 h2
    dsimp only [closedBallToLpVecC]
    rw [h1, h2]
    by_cases hx : x ∈ Metric.closedBall (0 : Vec d) (N : ℝ)
    · simp [closedBallExtFun, hx, hC]
    · simp only [closedBallExtFun, hx, ↓reduceDIte]
      refine image_eq_zero_of_notMem_tsupport fun hts => hx ?_
      have h1' : x ∈ Metric.closedBall (0 : Vec d) R := hR hts
      exact Metric.closedBall_subset_closedBall ((le_max_left R 0).trans hN) h1'
  have hcont_at : ContinuousAt (closedBallToLpVecC d N) hC :=
    (continuous_closedBallToLpVecC d N).continuousAt
  have hpre : (closedBallToLpVecC d N) ⁻¹' Metric.ball (closedBallToLpVecC d N hC) (ε / 2) ∈ nhds hC :=
    hcont_at.preimage_mem_nhds (Metric.ball_mem_nhds _ (by linarith))
  obtain ⟨g, hg_D, hg_mem⟩ := (hD_dense N).exists_mem_open
    isOpen_interior ⟨hC, mem_interior_iff_mem_nhds.mpr hpre⟩
  have hg_ball : dist (closedBallToLpVecC d N g) (closedBallToLpVecC d N hC) < ε / 2 :=
    Metric.mem_ball.mp (Set.mem_preimage.mp (interior_subset hg_mem))
  refine ⟨closedBallToLpVecC d N g, ?_, Set.mem_iUnion.mpr ⟨N, g, hg_D, rfl⟩⟩
  rw [Metric.mem_ball]
  calc dist (closedBallToLpVecC d N g) f
      ≤ dist (closedBallToLpVecC d N g) (hmem_h.toLp h) + dist (hmem_h.toLp h) f := dist_triangle _ _ _
    _ = dist (closedBallToLpVecC d N g) (closedBallToLpVecC d N hC) + dist f (hmem_h.toLp h) := by
        rw [dist_comm (hmem_h.toLp h) f, hh_eq]
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hg_ball hdist_fh
    _ = ε := add_halves ε

instance instSeparableSpaceTransversePhotonSpace (d : ℕ) :
    TopologicalSpace.SeparableSpace (TransversePhotonSpace d) := by
  have : SecondCountableTopology (Lp (VecC d) 2 (volume : Measure (Vec d))) :=
    UniformSpace.secondCountable_of_separable _
  have : SecondCountableTopology (TransversePhotonSpace d) :=
    ((TransversePhotonSpace.incl (d := d)).isometry.isUniformInducing.isInducing).secondCountableTopology
  infer_instance

private lemma dense_ratComplex :
    Dense {z : ℂ | ∃ a b : ℚ, z = (a : ℂ) + (b : ℂ) * Complex.I} := by
  rw [Metric.dense_iff]
  intro z ε hε
  obtain ⟨a, ha⟩ := exists_rat_btwn (show z.re - ε / 2 < z.re by linarith)
  obtain ⟨b, hb⟩ := exists_rat_btwn (show z.im - ε / 2 < z.im by linarith)
  refine ⟨(a : ℂ) + (b : ℂ) * Complex.I, ?_, ⟨a, b, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hre : |((a : ℂ) + (b : ℂ) * Complex.I - z).re| < ε / 2 := by
    have h1 : ((a : ℂ) + (b : ℂ) * Complex.I - z).re = (a : ℝ) - z.re := by simp
    rw [h1, abs_lt]; constructor <;> linarith
  have him : |((a : ℂ) + (b : ℂ) * Complex.I - z).im| < ε / 2 := by
    have h1 : ((a : ℂ) + (b : ℂ) * Complex.I - z).im = (b : ℝ) - z.im := by simp
    rw [h1, abs_lt]; constructor <;> linarith
  calc ‖(a : ℂ) + (b : ℂ) * Complex.I - z‖
      ≤ |((a : ℂ) + (b : ℂ) * Complex.I - z).re| + |((a : ℂ) + (b : ℂ) * Complex.I - z).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ < ε / 2 + ε / 2 := add_lt_add hre him
    _ = ε := add_halves ε

instance instSeparableSpaceFockSpace {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [TopologicalSpace.SeparableSpace ℌ] :
    TopologicalSpace.SeparableSpace (FockSpace ℌ) := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense ℌ
  have : Countable D := hD_count.to_subtype
  let evalList : List (ℚ × ℚ × D) → FockSpace ℌ := fun L =>
    (L.map fun t => (((t.1 : ℂ) + (t.2.1 : ℂ) * Complex.I) • expVec t.2.2.1)).sum
  refine ⟨⟨Set.range evalList, Set.countable_range evalList, ?_⟩⟩
  rw [Metric.dense_iff]
  intro ψ ε hε
  -- Step 1: approximate `ψ` within `ε / 2` by an element of `Submodule.span ℂ (Set.range expVec)`.
  have hmem_cl : ψ ∈ closure ((Submodule.span ℂ (Set.range (expVec (ℌ := ℌ))) :
      Submodule ℂ (FockSpace ℌ)) : Set (FockSpace ℌ)) := by
    rw [← Submodule.topologicalClosure_coe, dense_span_expVec ℌ]; trivial
  obtain ⟨φ, hφ_span, hφ_ball⟩ := Metric.mem_closure_iff.mp hmem_cl (ε / 2) (by linarith)
  -- Step 2: approximate any `φ ∈ span (range expVec)` within `δ` by `evalList L`.
  have happrox : ∀ (w : FockSpace ℌ), w ∈ Submodule.span ℂ (Set.range (expVec (ℌ := ℌ))) →
      ∀ δ > 0, ∃ L : List (ℚ × ℚ × D), ‖evalList L - w‖ < δ := by
    intro w hw
    refine Submodule.span_induction (p := fun w _ => ∀ δ > 0, ∃ L : List (ℚ × ℚ × D), ‖evalList L - w‖ < δ)
      ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨f, rfl⟩ δ hδ
      have hcont : ContinuousAt (expVec (ℌ := ℌ)) f := continuous_expVec.continuousAt
      obtain ⟨d0, hd0_ball, hd0_D⟩ := Metric.dense_iff.mp hD_dense f
        (Classical.choose (Metric.continuousAt_iff.mp hcont δ hδ))
        (Classical.choose_spec (Metric.continuousAt_iff.mp hcont δ hδ)).1
      have hlt : ‖expVec d0 - expVec f‖ < δ := by
        simpa [dist_eq_norm] using (Classical.choose_spec (Metric.continuousAt_iff.mp hcont δ hδ)).2
          (Metric.mem_ball.mp hd0_ball)
      refine ⟨[(1, 0, ⟨d0, hd0_D⟩)], ?_⟩
      simpa [evalList] using hlt
    · intro δ hδ
      exact ⟨[], by simpa [evalList] using hδ⟩
    · intro x y _ _ ihx ihy δ hδ
      obtain ⟨Lx, hLx⟩ := ihx (δ / 2) (by linarith)
      obtain ⟨Ly, hLy⟩ := ihy (δ / 2) (by linarith)
      refine ⟨Lx ++ Ly, ?_⟩
      have happ : evalList (Lx ++ Ly) = evalList Lx + evalList Ly := by
        simp [evalList]
      rw [happ, show evalList Lx + evalList Ly - (x + y) = (evalList Lx - x) + (evalList Ly - y) by abel]
      exact (norm_add_le _ _).trans_lt (by linarith)
    · intro c x _ ihx δ hδ
      let M : ℝ := ‖x‖ + 1
      have hM : 0 < M := by positivity
      obtain ⟨z, hz_ball, ⟨a, b, rfl⟩⟩ := Metric.dense_iff.mp dense_ratComplex c (δ / (2 * M)) (by positivity)
      have hcz : ‖((a : ℂ) + (b : ℂ) * Complex.I) - c‖ < δ / (2 * M) := by
        simpa [Metric.mem_ball, dist_eq_norm] using hz_ball
      let K : ℝ := ‖(a : ℂ) + (b : ℂ) * Complex.I‖ + 1
      have hK : 0 < K := by positivity
      have hscale : ∀ L : List (ℚ × ℚ × D),
          evalList (L.map fun t => (a * t.1 - b * t.2.1, a * t.2.1 + b * t.1, t.2.2)) =
            ((a : ℂ) + (b : ℂ) * Complex.I) • evalList L := fun L => by
        dsimp only [evalList]
        rw [List.map_map]
        induction L with
        | nil => simp
        | cons t ts ih =>
          simp only [List.map_cons, List.sum_cons, Function.comp_apply, smul_add]
          rw [← ih]
          congr 1
          rw [smul_smul]
          congr 1
          push_cast
          ring_nf
          rw [show Complex.I ^ 2 = -1 from Complex.I_sq]
          ring
      obtain ⟨Lx, hLx⟩ := ihx (δ / (2 * K)) (by positivity)
      refine ⟨Lx.map fun t => (a * t.1 - b * t.2.1, a * t.2.1 + b * t.1, t.2.2), ?_⟩
      rw [hscale Lx]
      have hsplit : ((a : ℂ) + (b : ℂ) * Complex.I) • evalList Lx - c • x =
          ((a : ℂ) + (b : ℂ) * Complex.I) • (evalList Lx - x) +
          (((a : ℂ) + (b : ℂ) * Complex.I) - c) • x := by
        rw [smul_sub, sub_smul]; abel
      rw [hsplit]
      have h1 : ‖((a : ℂ) + (b : ℂ) * Complex.I) • (evalList Lx - x)‖ < δ / 2 := by
        rw [norm_smul]
        calc ‖(a : ℂ) + (b : ℂ) * Complex.I‖ * ‖evalList Lx - x‖
            ≤ K * ‖evalList Lx - x‖ := mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) (norm_nonneg _)
          _ < K * (δ / (2 * K)) := mul_lt_mul_of_pos_left hLx hK
          _ = δ / 2 := by field_simp [hK.ne']
      have h2 : ‖(((a : ℂ) + (b : ℂ) * Complex.I) - c) • x‖ < δ / 2 := by
        rw [norm_smul]
        calc ‖((a : ℂ) + (b : ℂ) * Complex.I) - c‖ * ‖x‖
            ≤ ‖((a : ℂ) + (b : ℂ) * Complex.I) - c‖ * M :=
              mul_le_mul_of_nonneg_left (by dsimp only [M]; linarith) (norm_nonneg _)
          _ < (δ / (2 * M)) * M := mul_lt_mul_of_pos_right hcz hM
          _ = δ / 2 := by field_simp [hM.ne']
      exact (norm_add_le _ _).trans_lt (by linarith)
  obtain ⟨L, hL⟩ := happrox φ hφ_span (ε / 2) (by linarith)
  refine ⟨evalList L, ?_, ⟨L, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have h1 : ‖φ - ψ‖ < ε / 2 := by
    rw [norm_sub_rev]; simpa [dist_eq_norm] using hφ_ball
  rw [show evalList L - ψ = (evalList L - φ) + (φ - ψ) by abel]
  exact (norm_add_le _ _).trans_lt (by linarith)

end Separability

/-! ### 2. Tensor Operators and Lee–Low–Pines Unitary Transformation -/

section LeeLowPines

/-- Full-space particle Laplacian `-Δ ⊗ I` on `L²(ℝ^d; FockSpace (TransversePhotonSpace d))`. -/
def negLaplacianTensor (d : ℕ) :
    SelfAdjointOperator (Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d))) :=
  negLaplacianVec d (FockSpace (TransversePhotonSpace d))

/-- Full-space particle momentum `-i ∂_μ ⊗ I` on `L²(ℝ^d; FockSpace (TransversePhotonSpace d))`. -/
def momOpTensor (d : ℕ) (μ : Fin d) :
    SelfAdjointOperator (Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d))) :=
  momOpVec d (FockSpace (TransversePhotonSpace d)) μ

/-- Full-space free field energy `I ⊗ H_f` on `L²(ℝ^d; FockSpace (TransversePhotonSpace d))`. -/
def HfTensor (d : ℕ) :
    SelfAdjointOperator (Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d))) :=
  liftConstOp d (Hf d)

/-- Full-space photon momentum `I ⊗ P_{f, μ}` on `L²(ℝ^d; FockSpace (TransversePhotonSpace d))`. -/
def PfTensor (d : ℕ) (μ : Fin d) :
    SelfAdjointOperator (Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d))) :=
  liftConstOp d (Pf d μ)

lemma HfTensor_isSemiboundedBelow_zero (d : ℕ) :
    (HfTensor d).toPMap.IsSemiboundedBelow 0 :=
  liftConstOp_isSemiboundedBelow (Hf_isSemiboundedBelow_zero d)

lemma HfTensor_bddBelow (d : ℕ) : (HfTensor d).toPMap.BddBelow :=
  ⟨0, HfTensor_isSemiboundedBelow_zero d⟩

lemma HfTensor_form_eval_nonneg {d : ℕ}
    (Φ : ((HfTensor d).form (HfTensor_bddBelow d)).domain) :
    0 ≤ ((HfTensor d).form (HfTensor_bddBelow d)).eval Φ := by
  simpa only [zero_mul] using
    selfAdjoint_form_eval_ge (HfTensor d) (HfTensor_isSemiboundedBelow_zero d) (HfTensor_bddBelow d) Φ

/-- Strong continuity of `x ↦ Γ(phaseShiftUnitary x) ψ` on `FockSpace (TransversePhotonSpace d)`. -/
theorem continuous_secondQuantUnitary_phaseShift {d : ℕ}
    (ψ : FockSpace (TransversePhotonSpace d)) :
    Continuous (fun x : Vec d => secondQuantUnitary (phaseShiftUnitary x) ψ) := by
  have hspan : ∀ φ ∈ Submodule.span ℂ (Set.range (expVec (ℌ := TransversePhotonSpace d))),
      Continuous (fun x : Vec d => secondQuantUnitary (phaseShiftUnitary x) φ) := by
    intro φ hφ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hφ
    · rintro _ ⟨f, rfl⟩
      have heq : (fun x : Vec d => secondQuantUnitary (phaseShiftUnitary x) (expVec f)) =
          fun x : Vec d => expVec (phaseShiftUnitary x f) := by
        funext x; exact expVec_apply_secondQuantUnitary (phaseShiftUnitary x) f
      rw [heq]
      exact continuous_expVec.comp (continuous_phaseShiftUnitary_apply f)
    · simp only [map_zero]; exact continuous_const
    · intro u v _ _ ihu ihv
      simp only [map_add]; exact ihu.add ihv
    · intro c u _ ihu
      simp only [map_smul]; exact (continuous_const (y := c)).smul ihu
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  have hmem_cl : ψ ∈ closure ((Submodule.span ℂ (Set.range (expVec (ℌ := TransversePhotonSpace d))) :
      Submodule ℂ (FockSpace (TransversePhotonSpace d))) : Set (FockSpace (TransversePhotonSpace d))) := by
    rw [← Submodule.topologicalClosure_coe, dense_span_expVec]; trivial
  obtain ⟨φ, hφ_span, hφ_ball⟩ := Metric.mem_closure_iff.mp hmem_cl (ε / 3) (by linarith)
  have hφ_dist : ‖φ - ψ‖ < ε / 3 := by
    rw [norm_sub_rev]; simpa [dist_eq_norm] using hφ_ball
  obtain ⟨δ, hδ, hcont_φ⟩ := Metric.continuous_iff.mp (hspan φ hφ_span) x₀ (ε / 3) (by linarith)
  refine ⟨δ, hδ, fun x hx => ?_⟩
  rw [dist_eq_norm]
  have h1 : secondQuantUnitary (phaseShiftUnitary x) ψ - secondQuantUnitary (phaseShiftUnitary x₀) ψ =
      secondQuantUnitary (phaseShiftUnitary x) (ψ - φ) +
      (secondQuantUnitary (phaseShiftUnitary x) φ - secondQuantUnitary (phaseShiftUnitary x₀) φ) +
      secondQuantUnitary (phaseShiftUnitary x₀) (φ - ψ) := by
    rw [map_sub, map_sub]; abel
  rw [h1]
  have hn1 : ‖secondQuantUnitary (phaseShiftUnitary x) (ψ - φ)‖ < ε / 3 := by
    rw [(secondQuantUnitary (phaseShiftUnitary x)).norm_map, norm_sub_rev]; exact hφ_dist
  have hn2 : ‖secondQuantUnitary (phaseShiftUnitary x) φ - secondQuantUnitary (phaseShiftUnitary x₀) φ‖ < ε / 3 := by
    simpa [dist_eq_norm] using hcont_φ x hx
  have hn3 : ‖secondQuantUnitary (phaseShiftUnitary x₀) (φ - ψ)‖ < ε / 3 := by
    rw [(secondQuantUnitary (phaseShiftUnitary x₀)).norm_map]; exact hφ_dist
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans_lt (by linarith)

private lemma leeLowPines_meas (d : ℕ) :
    IsStronglyMeasurableFamily (volume : Measure (Vec d))
      (fun x : Vec d => (secondQuantUnitary (phaseShiftUnitary x)).toLinearIsometry.toContinuousLinearMap) :=
  fun v => (continuous_secondQuantUnitary_phaseShift v).aestronglyMeasurable

private lemma leeLowPines_symm_meas (d : ℕ) :
    IsStronglyMeasurableFamily (volume : Measure (Vec d))
      (fun x : Vec d => (secondQuantUnitary (phaseShiftUnitary x)).symm.toLinearIsometry.toContinuousLinearMap) :=
  fun v => by
    have heq : (fun x : Vec d => (secondQuantUnitary (phaseShiftUnitary x)).symm v) =
        fun x : Vec d => secondQuantUnitary (phaseShiftUnitary (-x)) v := by
      funext x; rw [secondQuantUnitary_symm, phaseShiftUnitary_symm]
    change AEStronglyMeasurable (fun x : Vec d => (secondQuantUnitary (phaseShiftUnitary x)).symm v) volume
    rw [heq]
    exact ((continuous_secondQuantUnitary_phaseShift v).comp continuous_neg).aestronglyMeasurable

/-- **Lee–Low–Pines unitary transformation** `(U_LLP Φ)(x) = Γ(phaseShiftUnitary x) (Φ x)`
(corresponding to `exp(i x · P_f)`) on `L²(ℝ^d; FockSpace (TransversePhotonSpace d))`. -/
def leeLowPinesUnitary (d : ℕ) :
    Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d)) ≃ₗᵢ[ℂ]
    Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d)) :=
  decomposableUnitary (volume : Measure (Vec d))
    (fun x : Vec d => secondQuantUnitary (phaseShiftUnitary x))
    (leeLowPines_meas d) (leeLowPines_symm_meas d)

lemma leeLowPinesUnitary_coeFn_ae {d : ℕ}
    (Φ : Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d))) :
    (leeLowPinesUnitary d Φ : Vec d → FockSpace (TransversePhotonSpace d)) =ᵐ[volume]
      fun x => secondQuantUnitary (phaseShiftUnitary x) (Φ x) :=
  decomposableUnitary_coeFn _ (leeLowPines_meas d) (leeLowPines_symm_meas d) Φ

lemma leeLowPinesUnitary_symm_coeFn_ae {d : ℕ}
    (Φ : Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d))) :
    ((leeLowPinesUnitary d).symm Φ : Vec d → FockSpace (TransversePhotonSpace d)) =ᵐ[volume]
      fun x => secondQuantUnitary (phaseShiftUnitary (-x)) (Φ x) := by
  dsimp only [leeLowPinesUnitary]
  filter_upwards [decomposableUnitary_symm_coeFn
    (fun x : Vec d => secondQuantUnitary (phaseShiftUnitary x))
    (leeLowPines_meas d) (leeLowPines_symm_meas d) Φ] with x hx
  rw [hx, secondQuantUnitary_symm, phaseShiftUnitary_symm]

/-- Full fiber-diagonalizing Lee–Low–Pines unitary `F ∘ U_LLP`: applies `leeLowPinesUnitary d`
followed by the vector-valued unitary Fourier transform `physFourierVecₗᵢ d`. -/
def totalLLPUnitary (d : ℕ) :
    Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d)) ≃ₗᵢ[ℂ]
    Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d)) :=
  (leeLowPinesUnitary d).trans (physFourierVecₗᵢ d (FockSpace (TransversePhotonSpace d)))

/-- Commutation of `phaseShiftUnitary x` with any real multiplication operator
`transverseMultOp d hm` on `TransversePhotonSpace d`. -/
lemma transverseMultOp_phaseShiftUnitary {d : ℕ} (x : Vec d) {m : Vec d → ℝ} (hm : Measurable m) :
    SelfAdjointOperator.conjUnitary (phaseShiftUnitary x) (transverseMultOp d hm) =
      transverseMultOp d hm := by
  let M := transverseMultOp d hm
  apply SelfAdjointOperator.ext
  refine LinearPMap.ext ?_ ?_
  · ext f
    change f ∈ M.toPMap.domain.map (phaseShiftUnitary x).toLinearMap ↔ f ∈ M.toPMap.domain
    rw [Submodule.mem_map]
    have hnorm_eq : ∀ g : TransversePhotonSpace d,
        MemLp (fun k => (m k : ℂ) • (phaseShiftUnitary x g).toLp k) 2 volume ↔
        MemLp (fun k => (m k : ℂ) • g.toLp k) 2 volume := fun g => by
      have hmeas1 : AEStronglyMeasurable (fun k => (m k : ℂ) • (phaseShiftUnitary x g).toLp k) volume :=
        (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable.smul
          (Lp.aestronglyMeasurable _)
      have hmeas2 : AEStronglyMeasurable (fun k => (m k : ℂ) • g.toLp k) volume :=
        (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable.smul
          (Lp.aestronglyMeasurable _)
      have hnorm : ∀ᵐ k ∂(volume : Measure (Vec d)),
          ‖(m k : ℂ) • (phaseShiftUnitary x g).toLp k‖ = ‖(m k : ℂ) • g.toLp k‖ := by
        filter_upwards [phaseShiftUnitary_coeFn_ae x g] with k hk
        rw [hk, norm_smul, norm_smul, norm_smul]
        have hexp : ‖Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))‖ = 1 := by
          rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
        rw [hexp, one_mul]
      exact ⟨fun h => h.norm.mono' hmeas2 (hnorm.mono fun _ hk => hk.ge),
        fun h => h.norm.mono' hmeas1 (hnorm.mono fun _ hk => hk.le)⟩
    constructor
    · rintro ⟨g, hg, rfl⟩
      rw [transverseMultOp_mem_domain_iff] at hg ⊢
      exact (hnorm_eq g).mpr hg
    · intro hf
      refine ⟨(phaseShiftUnitary x).symm f, ?_, (phaseShiftUnitary x).apply_symm_apply f⟩
      rw [transverseMultOp_mem_domain_iff] at hf ⊢
      rw [← hnorm_eq ((phaseShiftUnitary x).symm f), (phaseShiftUnitary x).apply_symm_apply]
      exact hf
  · intro f hf1 hf2
    have hsym_mem : (phaseShiftUnitary x).symm f ∈ M.toPMap.domain := by
      rcases Submodule.mem_map.mp hf1 with ⟨g, hg, hgf⟩
      have h1 : (phaseShiftUnitary x).symm f = g := by
        rw [← hgf]; exact (phaseShiftUnitary x).symm_apply_apply g
      rwa [h1]
    have hsub : (⟨f, hf1⟩ : (LinearPMap.conjUnitary (phaseShiftUnitary x) M.toPMap).domain) =
        ⟨phaseShiftUnitary x ((phaseShiftUnitary x).symm f),
          conjUnitary_mem (phaseShiftUnitary x) M.toPMap hsym_mem⟩ :=
      Subtype.ext ((phaseShiftUnitary x).apply_symm_apply f).symm
    change LinearPMap.conjUnitary (phaseShiftUnitary x) M.toPMap ⟨f, hf1⟩ = M.toPMap ⟨f, hf2⟩
    rw [hsub, conjUnitary_apply (phaseShiftUnitary x) M.toPMap ⟨(phaseShiftUnitary x).symm f, hsym_mem⟩]
    apply TransversePhotonSpace.ext_ae
    filter_upwards [phaseShiftUnitary_coeFn_ae x (M.toPMap ⟨(phaseShiftUnitary x).symm f, hsym_mem⟩),
      transverseMultOp_coeFn_ae d hm ⟨(phaseShiftUnitary x).symm f, hsym_mem⟩,
      phaseShiftUnitary_coeFn_ae (-x) f,
      transverseMultOp_coeFn_ae d hm ⟨f, hf2⟩] with k h1 h2 h3 h4
    rw [h1, h2, phaseShiftUnitary_symm, h3, h4, smul_comm (Complex.exp _), smul_smul, smul_smul,
      mul_assoc, ← Complex.exp_add, inner_neg_right]
    simp

theorem Hf_phaseShiftUnitary {d : ℕ} (x : Vec d) :
    SelfAdjointOperator.conjUnitary (secondQuantUnitary (phaseShiftUnitary x)) (Hf d) = Hf d := by
  rw [Hf, dGamma_conjUnitary, photonEnergyOp, transverseMultOp_phaseShiftUnitary]

theorem Pf_phaseShiftUnitary {d : ℕ} (x : Vec d) (μ : Fin d) :
    SelfAdjointOperator.conjUnitary (secondQuantUnitary (phaseShiftUnitary x)) (Pf d μ) = Pf d μ := by
  rw [Pf, dGamma_conjUnitary, photonMomentumOp, transverseMultOp_phaseShiftUnitary]

private lemma directIntegralOp_congr_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A B : X → SelfAdjointOperator K}
    (hA : IsMeasurableOperatorFamily μ A) (hB : IsMeasurableOperatorFamily μ B)
    (heq : ∀ x, A x = B x) :
    directIntegralOp μ A hA = directIntegralOp μ B hB := by
  have hfun : A = B := funext heq
  subst hfun
  rfl

/-- `I ⊗ H_f` commutes with the Lee–Low–Pines unitary `leeLowPinesUnitary d`. -/
theorem HfTensor_conj_leeLowPinesUnitary (d : ℕ) :
    SelfAdjointOperator.conjUnitary (leeLowPinesUnitary d) (HfTensor d) = HfTensor d := by
  dsimp only [HfTensor, liftConstOp, leeLowPinesUnitary]
  obtain ⟨hconj, heq⟩ := directIntegralOp_conjUnitary
    (fun x : Vec d => secondQuantUnitary (phaseShiftUnitary x))
    (fun v => (continuous_secondQuantUnitary_phaseShift v).aestronglyMeasurable)
    (fun v => by
      have heq : (fun x : Vec d => (secondQuantUnitary (phaseShiftUnitary x)).symm v) =
          fun x : Vec d => secondQuantUnitary (phaseShiftUnitary (-x)) v := by
        funext x; rw [secondQuantUnitary_symm, phaseShiftUnitary_symm]
      change AEStronglyMeasurable (fun x : Vec d => (secondQuantUnitary (phaseShiftUnitary x)).symm v) volume
      rw [heq]
      exact ((continuous_secondQuantUnitary_phaseShift v).comp continuous_neg).aestronglyMeasurable)
    (fun _ : Vec d => Hf d) (isMeasurableOperatorFamily_const volume (Hf d))
  rw [heq]
  exact directIntegralOp_congr_eq hconj (isMeasurableOperatorFamily_const volume (Hf d))
    fun x => Hf_phaseShiftUnitary x

private lemma conjUnitary_trans {H₁ H₂ H₃ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (V : H₂ ≃ₗᵢ[ℂ] H₃) (T : SelfAdjointOperator H₁) :
    T.conjUnitary (U.trans V) = (T.conjUnitary U).conjUnitary V := by
  apply SelfAdjointOperator.ext
  refine LinearPMap.ext ?_ ?_
  · ext z
    change z ∈ T.toPMap.domain.map (U.trans V).toLinearMap ↔
      z ∈ (T.toPMap.domain.map U.toLinearMap).map V.toLinearMap
    rw [Submodule.mem_map, Submodule.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨U x, Submodule.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  · intro z hz1 hz2
    rcases Submodule.mem_map.mp hz1 with ⟨x, hx, rfl⟩
    have h1 : LinearPMap.conjUnitary (U.trans V) T.toPMap ⟨(U.trans V) x, hz1⟩ =
        (U.trans V) (T.toPMap ⟨x, hx⟩) :=
      conjUnitary_apply (U.trans V) T.toPMap ⟨x, hx⟩
    have h2 : LinearPMap.conjUnitary V (LinearPMap.conjUnitary U T.toPMap) ⟨V (U x), hz2⟩ =
        V (LinearPMap.conjUnitary U T.toPMap ⟨U x, conjUnitary_mem U T.toPMap hx⟩) :=
      conjUnitary_apply V (LinearPMap.conjUnitary U T.toPMap) ⟨U x, conjUnitary_mem U T.toPMap hx⟩
    have h3 : LinearPMap.conjUnitary U T.toPMap ⟨U x, conjUnitary_mem U T.toPMap hx⟩ =
        U (T.toPMap ⟨x, hx⟩) :=
      conjUnitary_apply U T.toPMap ⟨x, hx⟩
    change LinearPMap.conjUnitary (U.trans V) T.toPMap ⟨(U.trans V) x, hz1⟩ =
      LinearPMap.conjUnitary V (LinearPMap.conjUnitary U T.toPMap) ⟨V (U x), hz2⟩
    rw [h1, h2, h3]; rfl

/-- `I ⊗ H_f` commutes with the full Lee–Low–Pines unitary `totalLLPUnitary d`. -/
theorem HfTensor_conj_totalLLPUnitary (d : ℕ) :
    SelfAdjointOperator.conjUnitary (totalLLPUnitary d) (HfTensor d) = HfTensor d := by
  rw [totalLLPUnitary, conjUnitary_trans, HfTensor_conj_leeLowPinesUnitary,
    HfTensor, liftConstOp_conj_physFourierVec]

/-- `I ⊗ P_{f, μ}` commutes with `leeLowPinesUnitary d`. -/
theorem PfTensor_conj_leeLowPinesUnitary (d : ℕ) (μ : Fin d) :
    SelfAdjointOperator.conjUnitary (leeLowPinesUnitary d) (PfTensor d μ) = PfTensor d μ := by
  dsimp only [PfTensor, liftConstOp, leeLowPinesUnitary]
  obtain ⟨hconj, heq⟩ := directIntegralOp_conjUnitary
    (fun x : Vec d => secondQuantUnitary (phaseShiftUnitary x))
    (fun v => (continuous_secondQuantUnitary_phaseShift v).aestronglyMeasurable)
    (fun v => by
      have heq : (fun x : Vec d => (secondQuantUnitary (phaseShiftUnitary x)).symm v) =
          fun x : Vec d => secondQuantUnitary (phaseShiftUnitary (-x)) v := by
        funext x; rw [secondQuantUnitary_symm, phaseShiftUnitary_symm]
      change AEStronglyMeasurable (fun x : Vec d => (secondQuantUnitary (phaseShiftUnitary x)).symm v) volume
      rw [heq]
      exact ((continuous_secondQuantUnitary_phaseShift v).comp continuous_neg).aestronglyMeasurable)
    (fun _ : Vec d => Pf d μ) (isMeasurableOperatorFamily_const volume (Pf d μ))
  rw [heq]
  exact directIntegralOp_congr_eq hconj (isMeasurableOperatorFamily_const volume (Pf d μ))
    fun x => Pf_phaseShiftUnitary x μ

theorem PfTensor_conj_totalLLPUnitary (d : ℕ) (μ : Fin d) :
    SelfAdjointOperator.conjUnitary (totalLLPUnitary d) (PfTensor d μ) = PfTensor d μ := by
  rw [totalLLPUnitary, conjUnitary_trans, PfTensor_conj_leeLowPinesUnitary,
    PfTensor, liftConstOp_conj_physFourierVec]

/-! #### Vector-Valued Fourier Differentiation and Derivative of `x ↦ Γ(T_x) v` on `ballCore d` -/

private def lpInnerLeft {d : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (w : K) :
    Lp K 2 (volume : Measure (Vec d)) →L[ℂ] Lp ℂ 2 (volume : Measure (Vec d)) :=
  decomposableCLM (volume : Measure (Vec d))
    (B := fun _ : Vec d => (innerSL ℂ w : K →L[ℂ] ℂ))
    (M := ‖w‖)
    (fun _ => aestronglyMeasurable_const)
    ⟨norm_nonneg w, Eventually.of_forall fun _ => by simp⟩

private lemma lpInnerLeft_coeFn_ae {d : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (w : K) (f : Lp K 2 (volume : Measure (Vec d))) :
    (lpInnerLeft w f : Vec d → ℂ) =ᵐ[volume] fun x => ⟪w, f x⟫_ℂ := by
  filter_upwards [decomposableCLM_coeFn (B := fun _ : Vec d => (innerSL ℂ w : K →L[ℂ] ℂ))
    (M := ‖w‖) _ _ f] with x hx
  exact hx

private lemma physFourierₗᵢ_comp_lpInnerLeft {d : ℕ} {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (w : K) (f : Lp K 2 (volume : Measure (Vec d))) :
    physFourierₗᵢ d (lpInnerLeft w f) = lpInnerLeft w (physFourierVecₗᵢ d K f) := by
  have heq : (((physFourierₗᵢ d).toLinearIsometry.toContinuousLinearMap.comp (lpInnerLeft w) :
        Lp K 2 volume →L[ℂ] Lp ℂ 2 volume) : Lp K 2 volume → Lp ℂ 2 volume) =
      (((lpInnerLeft w).comp (physFourierVecₗᵢ d K).toLinearIsometry.toContinuousLinearMap :
        Lp K 2 volume →L[ℂ] Lp ℂ 2 volume) : Lp K 2 volume → Lp ℂ 2 volume) := by
    refine Continuous.ext_on (dense_span_lpSmulVec d K)
      (((physFourierₗᵢ d).toLinearIsometry.toContinuousLinearMap.comp (lpInnerLeft w)).continuous)
      (((lpInnerLeft w).comp (physFourierVecₗᵢ d K).toLinearIsometry.toContinuousLinearMap).continuous) ?_
    intro Ψ hΨ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hΨ
    · rintro _ ⟨φ, v, rfl⟩
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry]
      rw [physFourierVecₗᵢ_lpSmulVec]
      have h1 : lpInnerLeft w (lpSmulVec φ v) = ⟪w, v⟫_ℂ • φ := by
        apply Lp.ext
        filter_upwards [lpInnerLeft_coeFn_ae w (lpSmulVec φ v), lpSmulVec_coeFn_ae φ v,
          Lp.coeFn_smul ⟪w, v⟫_ℂ φ] with x hx1 hx2 hx3
        simp only [Pi.smul_apply, smul_eq_mul] at hx3
        rw [hx1, hx2, hx3, inner_smul_right, mul_comm]
      have h2 : lpInnerLeft w (lpSmulVec (physFourierₗᵢ d φ) v) = ⟪w, v⟫_ℂ • physFourierₗᵢ d φ := by
        apply Lp.ext
        filter_upwards [lpInnerLeft_coeFn_ae w (lpSmulVec (physFourierₗᵢ d φ) v),
          lpSmulVec_coeFn_ae (physFourierₗᵢ d φ) v,
          Lp.coeFn_smul ⟪w, v⟫_ℂ (physFourierₗᵢ d φ)] with x hx1 hx2 hx3
        simp only [Pi.smul_apply, smul_eq_mul] at hx3
        rw [hx1, hx2, hx3, inner_smul_right, mul_comm]
      rw [h1, h2, map_smul]
    · simp
    · intro x y _ _ ihx ihy; simp [map_add, ihx, ihy]
    · intro c x _ ihx; simp [map_smul, ihx]
  exact congrFun heq f

/-- Vector-valued Fourier differentiation identity for `C¹_c(ℝ^d; K)` into any separable Hilbert space `K`. -/
theorem physFourierVecₗᵢ_partial_contDiff_ae {d : ℕ} {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [TopologicalSpace.SeparableSpace K]
    {F : Vec d → K} (hF : ContDiff ℝ 1 F) (hcs : HasCompactSupport F) (μ : Fin d)
    (hF2 : MemLp F 2 (volume : Measure (Vec d)))
    (hdF2 : MemLp (fun x => fderiv ℝ F x (stdBasis μ)) 2 (volume : Measure (Vec d))) :
    (physFourierVecₗᵢ d K (hdF2.toLp (fun x => fderiv ℝ F x (stdBasis μ))) : Vec d → K) =ᵐ[volume]
      fun P : Vec d => (Complex.I * (P μ : ℂ)) • (physFourierVecₗᵢ d K (hF2.toLp F) : Vec d → K) P := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense K
  have hD_ae : ∀ᵐ P : Vec d ∂volume, ∀ w ∈ D,
      ⟪w, (physFourierVecₗᵢ d K (hdF2.toLp (fun x => fderiv ℝ F x (stdBasis μ))) : Vec d → K) P⟫_ℂ =
      ⟪w, (Complex.I * (P μ : ℂ)) • (physFourierVecₗᵢ d K (hF2.toLp F) : Vec d → K) P⟫_ℂ := by
    refine (ae_ball_iff hD_count).mpr fun w _ => ?_
    let g : Vec d → ℂ := fun x => ⟪w, F x⟫_ℂ
    have hg_cd : ContDiff ℝ 1 g := (innerSL ℂ w).restrictScalars ℝ |>.contDiff.comp hF
    have hg_cs : HasCompactSupport g := hcs.comp_left (g := fun v : K => ⟪w, v⟫_ℂ) (inner_zero_right w)
    have hdg_eq : ∀ x : Vec d, fderiv ℝ g x (stdBasis μ) = ⟪w, fderiv ℝ F x (stdBasis μ)⟫_ℂ := fun x => by
      have h1 : HasFDerivAt g (((innerSL ℂ w).restrictScalars ℝ).comp (fderiv ℝ F x)) x :=
        ((innerSL ℂ w).restrictScalars ℝ).hasFDerivAt.comp x
          (hF.differentiable (by simp) x).hasFDerivAt
      rw [h1.fderiv]
      rfl
    have hg2 : MemLp g 2 (volume : Measure (Vec d)) := hg_cd.continuous.memLp_of_hasCompactSupport hg_cs
    have hdg2 : MemLp (fun x => fderiv ℝ g x (stdBasis μ)) 2 (volume : Measure (Vec d)) :=
      ((hg_cd.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        ((hg_cs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℂ => L (stdBasis μ)) (by simp))
    have hLg : lpInnerLeft w (hF2.toLp F) = hg2.toLp g := by
      apply Lp.ext
      filter_upwards [lpInnerLeft_coeFn_ae w (hF2.toLp F), hF2.coeFn_toLp, hg2.coeFn_toLp] with x h1 h2 h3
      rw [h1, h2, h3]
    have hLdg : lpInnerLeft w (hdF2.toLp (fun x => fderiv ℝ F x (stdBasis μ))) =
        hdg2.toLp (fun x => fderiv ℝ g x (stdBasis μ)) := by
      apply Lp.ext
      filter_upwards [lpInnerLeft_coeFn_ae w (hdF2.toLp _), hdF2.coeFn_toLp, hdg2.coeFn_toLp] with x h1 h2 h3
      rw [h1, h2, h3, hdg_eq x]
    have hsc := physFourierₗᵢ_partial_contDiff_ae hg_cd hg_cs μ hg2 hdg2
    rw [← hLg, ← hLdg, physFourierₗᵢ_comp_lpInnerLeft, physFourierₗᵢ_comp_lpInnerLeft] at hsc
    filter_upwards [hsc,
      lpInnerLeft_coeFn_ae w (physFourierVecₗᵢ d K (hdF2.toLp (fun x => fderiv ℝ F x (stdBasis μ)))),
      lpInnerLeft_coeFn_ae w (physFourierVecₗᵢ d K (hF2.toLp F))] with P h1 h2 h3
    rw [← h2, h1, h3, inner_smul_right]
  filter_upwards [hD_ae] with P hP
  have hcl : IsClosed {w : K | ⟪w, (physFourierVecₗᵢ d K (hdF2.toLp (fun x => fderiv ℝ F x (stdBasis μ))) : Vec d → K) P -
      (Complex.I * (P μ : ℂ)) • (physFourierVecₗᵢ d K (hF2.toLp F) : Vec d → K) P⟫_ℂ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hall : ∀ w : K, ⟪w, (physFourierVecₗᵢ d K (hdF2.toLp (fun x => fderiv ℝ F x (stdBasis μ))) : Vec d → K) P -
      (Complex.I * (P μ : ℂ)) • (physFourierVecₗᵢ d K (hF2.toLp F) : Vec d → K) P⟫_ℂ = 0 := fun w =>
    (hD_dense.closure_eq ▸ hcl.closure_subset_iff.mpr (fun u hu => by
      change ⟪u, _ - _⟫_ℂ = 0
      rw [inner_sub_right, hP u hu, sub_self])) (Set.mem_univ w)
  have h0 := hall ((physFourierVecₗᵢ d K (hdF2.toLp (fun x => fderiv ℝ F x (stdBasis μ))) : Vec d → K) P -
      (Complex.I * (P μ : ℂ)) • (physFourierVecₗᵢ d K (hF2.toLp F) : Vec d → K) P)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

/-! #### Differentiability of `x ↦ Γ(phaseShiftUnitary x) v` on `ballCore d` -/

private lemma norm_exp_I_sub_one_le (s : ℝ) :
    ‖Complex.exp (Complex.I * (s : ℂ)) - 1‖ ≤ |s| := by
  have hder : ∀ t : ℝ, HasDerivAt (fun r : ℝ => Complex.exp (Complex.I * (r : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := fun t => by
    have h1 : HasDerivAt (fun r : ℝ => Complex.I * (r : ℂ)) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
    simpa [mul_comm] using h1.cexp
  have hbd : ∀ t : ℝ, ‖Complex.I * Complex.exp (Complex.I * (t : ℂ))‖ ≤ 1 := fun t => by
    rw [norm_mul, Complex.norm_I, one_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (fun t _ => (hder t).differentiableAt)
    (fun t _ => by rw [(hder t).deriv]; exact hbd t)
    convex_univ (Set.mem_univ (0 : ℝ)) (Set.mem_univ s)
  simpa [Real.norm_eq_abs] using hmv

private lemma norm_exp_I_sub_one_sub_I_le (s : ℝ) :
    ‖Complex.exp (Complex.I * (s : ℂ)) - 1 - Complex.I * (s : ℂ)‖ ≤ s ^ 2 := by
  have hder : ∀ t : ℝ, HasDerivAt (fun r : ℝ => Complex.exp (Complex.I * (r : ℂ)) - 1 - Complex.I * (r : ℂ))
      (Complex.I * (Complex.exp (Complex.I * (t : ℂ)) - 1)) t := fun t => by
    have h1 : HasDerivAt (fun r : ℝ => Complex.I * (r : ℂ)) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
    have h2 : HasDerivAt (fun r : ℝ => Complex.exp (Complex.I * (r : ℂ)))
        (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := by
      simpa [mul_comm] using h1.cexp
    have h3 := (h2.sub_const (1 : ℂ)).sub h1
    convert h3 using 1; ring
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (C := |s|)
    (s := Set.uIcc 0 s)
    (fun t _ => (hder t).differentiableAt)
    (fun t ht => by
      rw [(hder t).deriv, norm_mul, Complex.norm_I, one_mul]
      have ht_le : |t| ≤ |s| := by
        rcases le_total 0 s with h0s | hs0
        · rw [Set.uIcc_of_le h0s] at ht
          rw [abs_of_nonneg ht.1, abs_of_nonneg h0s]; exact ht.2
        · rw [Set.uIcc_of_ge hs0] at ht
          rw [abs_of_nonpos ht.2, abs_of_nonpos hs0]; linarith [ht.1]
      exact (norm_exp_I_sub_one_le t).trans ht_le)
    (convex_uIcc 0 s) Set.left_mem_uIcc Set.right_mem_uIcc
  simpa [Real.norm_eq_abs, sq_abs, pow_two] using hmv

private lemma ballCutOp_phaseShiftUnitary_comm {d : ℕ} (R : ℕ) (x : Vec d)
    (f : TransversePhotonSpace d) :
    ballCutOp d R (phaseShiftUnitary x f) = phaseShiftUnitary x (ballCutOp d R f) := by
  apply TransversePhotonSpace.ext_ae
  filter_upwards [ballCutOp_coeFn_ae d R (phaseShiftUnitary x f),
    phaseShiftUnitary_coeFn_ae x f,
    phaseShiftUnitary_coeFn_ae x (ballCutOp d R f),
    ballCutOp_coeFn_ae d R f] with k h1 h2 h3 h4
  rw [h1, h3, h4]
  by_cases hk : k ∈ ballSet d R
  · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk, h2]
  · rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem hk, smul_zero]

private lemma norm_phaseShift_sub_id_ballCut_le {d : ℕ} (R : ℕ) (h : Vec d) :
    ‖((phaseShiftUnitary h).toLinearIsometry.toContinuousLinearMap -
        ContinuousLinearMap.id ℂ (TransversePhotonSpace d)).comp (ballCutOp d R)‖ ≤
      (R : ℝ) * ‖h‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
  have hsq : ‖phaseShiftUnitary h (ballCutOp d R f) - ballCutOp d R f‖ ^ 2 ≤
      ((R : ℝ) * ‖h‖ * ‖f‖) ^ 2 := by
    have hnorm_sq : ‖phaseShiftUnitary h (ballCutOp d R f) - ballCutOp d R f‖ ^ 2 =
        ∫ k : Vec d, ‖((phaseShiftUnitary h (ballCutOp d R f)).toLp - (ballCutOp d R f).toLp) k‖ ^ 2 ∂volume := by
      set g := (phaseShiftUnitary h (ballCutOp d R f)).toLp - (ballCutOp d R f).toLp
      rw [← TransversePhotonSpace.norm_toLp]
      change ‖g‖ ^ 2 = ∫ k : Vec d, ‖g k‖ ^ 2 ∂volume
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_eq_complex_re, L2.inner_def,
        ← Complex.reCLM_apply,
        ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (L2.integrable_inner g g)]
      exact integral_congr_ae (Eventually.of_forall fun k => inner_self_eq_norm_sq (𝕜 := ℂ) (g k))
    have hf_sq : ‖f‖ ^ 2 = ∫ k : Vec d, ‖f.toLp k‖ ^ 2 ∂volume := by
      rw [← TransversePhotonSpace.norm_toLp, ← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_eq_complex_re,
        L2.inner_def, ← Complex.reCLM_apply,
        ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (L2.integrable_inner f.toLp f.toLp)]
      exact integral_congr_ae (Eventually.of_forall fun k => inner_self_eq_norm_sq (𝕜 := ℂ) (f.toLp k))
    rw [hnorm_sq, mul_pow, hf_sq, ← integral_const_mul]
    refine integral_mono_ae ((Lp.memLp _).norm.integrable_sq)
      (((Lp.memLp f.toLp).norm.integrable_sq).const_mul _) ?_
    filter_upwards [Lp.coeFn_sub (phaseShiftUnitary h (ballCutOp d R f)).toLp (ballCutOp d R f).toLp,
      phaseShiftUnitary_coeFn_ae h (ballCutOp d R f), ballCutOp_coeFn_ae d R f] with k hsub hph hbc
    simp only [Pi.sub_apply] at hsub
    rw [hsub, hph, hbc]
    have hsm : Complex.exp (Complex.I * (⟪k, h⟫_ℝ : ℂ)) • Set.indicator (ballSet d R) f.toLp k -
          Set.indicator (ballSet d R) f.toLp k =
        (Complex.exp (Complex.I * (⟪k, h⟫_ℝ : ℂ)) - 1) • Set.indicator (ballSet d R) f.toLp k := by
      rw [sub_smul, one_smul]
    rw [hsm]
    by_cases hk : k ∈ ballSet d R
    · rw [Set.indicator_of_mem hk, norm_smul, mul_pow]
      have h1 : ‖Complex.exp (Complex.I * (⟪k, h⟫_ℝ : ℂ)) - 1‖ ≤ (R : ℝ) * ‖h‖ := by
        calc _ ≤ |⟪k, h⟫_ℝ| := norm_exp_I_sub_one_le _
          _ ≤ ‖k‖ * ‖h‖ := abs_real_inner_le_norm k h
          _ ≤ (R : ℝ) * ‖h‖ := mul_le_mul_of_nonneg_right (show ‖k‖ ≤ (R : ℝ) from hk) (norm_nonneg h)
      have hnn1 : 0 ≤ ‖Complex.exp (Complex.I * (⟪k, h⟫_ℝ : ℂ)) - 1‖ := norm_nonneg _
      have hnn2 : 0 ≤ (R : ℝ) * ‖h‖ := by positivity
      exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) h1) (sq_nonneg _)
    · rw [Set.indicator_of_notMem hk, smul_zero, norm_zero, zero_pow two_ne_zero]; positivity
  change ‖phaseShiftUnitary h (ballCutOp d R f) - ballCutOp d R f‖ ≤ _
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma norm_phaseShift_taylor_ballCut_le {d : ℕ} (R : ℕ) (h : Vec d) :
    ‖((phaseShiftUnitary h).toLinearIsometry.toContinuousLinearMap -
        ContinuousLinearMap.id ℂ (TransversePhotonSpace d)).comp (ballCutOp d R) -
        ∑ μ : Fin d, (((h μ : ℝ) : ℂ) * Complex.I) • ballMomentumOp d R μ‖ ≤
      (R : ℝ) ^ 2 * ‖h‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
  let rem : TransversePhotonSpace d :=
    (phaseShiftUnitary h (ballCutOp d R f) - ballCutOp d R f) -
      ∑ μ : Fin d, (((h μ : ℝ) : ℂ) * Complex.I) • ballMomentumOp d R μ f
  have hact_eq : (((phaseShiftUnitary h).toLinearIsometry.toContinuousLinearMap -
        ContinuousLinearMap.id ℂ (TransversePhotonSpace d)).comp (ballCutOp d R) -
        ∑ μ : Fin d, (((h μ : ℝ) : ℂ) * Complex.I) • ballMomentumOp d R μ) f = rem := by
    simp only [rem, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry]
  rw [hact_eq]
  have hsum_ae : ((∑ μ : Fin d, (((h μ : ℝ) : ℂ) * Complex.I) • ballMomentumOp d R μ f).toLp :
      Vec d → VecC d) =ᵐ[volume]
      fun k => (Complex.I * (⟪k, h⟫_ℝ : ℂ)) • Set.indicator (ballSet d R) f.toLp k := by
    have htoLp : (∑ μ : Fin d, (((h μ : ℝ) : ℂ) * Complex.I) • ballMomentumOp d R μ f).toLp =
        ∑ μ : Fin d, (((h μ : ℝ) : ℂ) * Complex.I) • (ballMomentumOp d R μ f).toLp := by
      have hfin : ∀ s : Finset (Fin d),
          (∑ μ ∈ s, (((h μ : ℝ) : ℂ) * Complex.I) • ballMomentumOp d R μ f).toLp =
          ∑ μ ∈ s, (((h μ : ℝ) : ℂ) * Complex.I) • (ballMomentumOp d R μ f).toLp := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp [TransversePhotonSpace.toLp_zero]
        | cons a t hat ih =>
          rw [Finset.sum_cons, Finset.sum_cons, TransversePhotonSpace.toLp_add,
            TransversePhotonSpace.toLp_smul, ih]
      exact hfin Finset.univ
    rw [htoLp]
    have hfin_ae : ∀ s : Finset (Fin d),
        ((∑ μ ∈ s, (((h μ : ℝ) : ℂ) * Complex.I) • (ballMomentumOp d R μ f).toLp :
          Lp (VecC d) 2 volume) : Vec d → VecC d) =ᵐ[volume]
        fun k => ∑ μ ∈ s, (((h μ : ℝ) : ℂ) * Complex.I) •
          ((ballMomentumOp d R μ f).toLp : Vec d → VecC d) k := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        filter_upwards [Lp.coeFn_zero (VecC d) 2 (volume : Measure (Vec d))] with k hk
        simp only [Finset.sum_empty]; exact hk
      | cons a t hat ih =>
        filter_upwards [Lp.coeFn_add ((((h a : ℝ) : ℂ) * Complex.I) • (ballMomentumOp d R a f).toLp)
            (∑ μ ∈ t, (((h μ : ℝ) : ℂ) * Complex.I) • (ballMomentumOp d R μ f).toLp),
          Lp.coeFn_smul (((h a : ℝ) : ℂ) * Complex.I) (ballMomentumOp d R a f).toLp, ih]
          with k hadd hsm ht
        simp only [Pi.add_apply, Pi.smul_apply] at hadd hsm
        rw [Finset.sum_cons, Finset.sum_cons, hadd, hsm, ht]
    have hbm_all : ∀ᵐ k ∂(volume : Measure (Vec d)), ∀ μ : Fin d,
        ((ballMomentumOp d R μ f).toLp : Vec d → VecC d) k =
          ((Set.indicator (ballSet d R) (fun q : Vec d => q μ) k : ℝ) : ℂ) • f.toLp k :=
      ae_all_iff.mpr fun μ => ballMomentumOp_coeFn_ae d R μ f
    filter_upwards [hfin_ae Finset.univ, hbm_all] with k h1 h2
    rw [h1]
    by_cases hk : k ∈ ballSet d R
    · rw [Set.indicator_of_mem hk]
      have hterm : ∀ μ : Fin d, (((h μ : ℝ) : ℂ) * Complex.I) •
            ((ballMomentumOp d R μ f).toLp : Vec d → VecC d) k =
          (Complex.I * ((k μ * h μ : ℝ) : ℂ)) • f.toLp k := fun μ => by
        rw [h2 μ, Set.indicator_of_mem hk, smul_smul]; push_cast; congr 1; ring
      simp_rw [hterm]
      rw [← Finset.sum_smul, ← Finset.mul_sum]
      congr 2
      have hinn : ⟪k, h⟫_ℝ = ∑ μ : Fin d, k μ * h μ := by
        rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun μ _ => mul_comm _ _
      rw [hinn, Complex.ofReal_sum]
    · rw [Set.indicator_of_notMem hk, smul_zero]
      refine Finset.sum_eq_zero fun μ _ => ?_
      rw [h2 μ, Set.indicator_of_notMem hk, Complex.ofReal_zero, zero_smul, smul_zero]
  have hsq : ‖rem‖ ^ 2 ≤ ((R : ℝ) ^ 2 * ‖h‖ ^ 2 * ‖f‖) ^ 2 := by
    have hrem_sq : ‖rem‖ ^ 2 = ∫ k : Vec d, ‖rem.toLp k‖ ^ 2 ∂volume := by
      rw [← TransversePhotonSpace.norm_toLp, ← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_eq_complex_re,
        L2.inner_def, ← Complex.reCLM_apply,
        ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (L2.integrable_inner rem.toLp rem.toLp)]
      exact integral_congr_ae (Eventually.of_forall fun k => inner_self_eq_norm_sq (𝕜 := ℂ) (rem.toLp k))
    have hf_sq : ‖f‖ ^ 2 = ∫ k : Vec d, ‖f.toLp k‖ ^ 2 ∂volume := by
      rw [← TransversePhotonSpace.norm_toLp, ← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_eq_complex_re,
        L2.inner_def, ← Complex.reCLM_apply,
        ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (L2.integrable_inner f.toLp f.toLp)]
      exact integral_congr_ae (Eventually.of_forall fun k => inner_self_eq_norm_sq (𝕜 := ℂ) (f.toLp k))
    rw [hrem_sq, mul_pow, hf_sq, ← integral_const_mul]
    refine integral_mono_ae ((Lp.memLp rem.toLp).norm.integrable_sq)
      (((Lp.memLp f.toLp).norm.integrable_sq).const_mul _) ?_
    filter_upwards [Lp.coeFn_sub (phaseShiftUnitary h (ballCutOp d R f) - ballCutOp d R f).toLp
        (∑ μ : Fin d, (((h μ : ℝ) : ℂ) * Complex.I) • ballMomentumOp d R μ f).toLp,
      Lp.coeFn_sub (phaseShiftUnitary h (ballCutOp d R f)).toLp (ballCutOp d R f).toLp,
      phaseShiftUnitary_coeFn_ae h (ballCutOp d R f), ballCutOp_coeFn_ae d R f, hsum_ae]
      with k hsub1 hsub2 hph hbc hsum
    have hrem_k : rem.toLp k =
        (Complex.exp (Complex.I * (⟪k, h⟫_ℝ : ℂ)) - 1 - Complex.I * (⟪k, h⟫_ℝ : ℂ)) •
          Set.indicator (ballSet d R) f.toLp k := by
      change ((phaseShiftUnitary h (ballCutOp d R f) - ballCutOp d R f).toLp -
        (∑ μ : Fin d, (((h μ : ℝ) : ℂ) * Complex.I) • ballMomentumOp d R μ f).toLp) k = _
      rw [hsub1, Pi.sub_apply]
      change ((phaseShiftUnitary h (ballCutOp d R f)).toLp - (ballCutOp d R f).toLp) k - _ = _
      rw [hsub2, Pi.sub_apply, hph, hbc, hsum, sub_smul, sub_smul, one_smul]
    rw [hrem_k]
    by_cases hk : k ∈ ballSet d R
    · rw [Set.indicator_of_mem hk, norm_smul, mul_pow]
      have h1 : ‖Complex.exp (Complex.I * (⟪k, h⟫_ℝ : ℂ)) - 1 - Complex.I * (⟪k, h⟫_ℝ : ℂ)‖ ≤
          (R : ℝ) ^ 2 * ‖h‖ ^ 2 := by
        calc _ ≤ ⟪k, h⟫_ℝ ^ 2 := norm_exp_I_sub_one_sub_I_le _
          _ = |⟪k, h⟫_ℝ| ^ 2 := (sq_abs _).symm
          _ ≤ (‖k‖ * ‖h‖) ^ 2 :=
              sq_le_sq' (by linarith [abs_nonneg ⟪k, h⟫_ℝ, mul_nonneg (norm_nonneg k) (norm_nonneg h)])
                (abs_real_inner_le_norm k h)
          _ ≤ ((R : ℝ) * ‖h‖) ^ 2 := by gcongr; exact hk
          _ = (R : ℝ) ^ 2 * ‖h‖ ^ 2 := mul_pow _ _ _
      exact mul_le_mul_of_nonneg_right
        (sq_le_sq' (by linarith [norm_nonneg (Complex.exp (Complex.I * (⟪k, h⟫_ℝ : ℂ)) - 1 -
          Complex.I * (⟪k, h⟫_ℝ : ℂ)), mul_nonneg (sq_nonneg (R : ℝ)) (sq_nonneg ‖h‖)]) h1) (sq_nonneg _)
    · rw [Set.indicator_of_notMem hk, smul_zero, norm_zero, zero_pow two_ne_zero]; positivity
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma tprodH_update_add' {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    {n : ℕ} (y : Fin n → ℌ) (j : Fin n) (a b : ℌ) :
    TensorPowerHilbert.tprodH (Function.update y j (a + b)) =
      TensorPowerHilbert.tprodH (Function.update y j a) +
      TensorPowerHilbert.tprodH (Function.update y j b) := by
  have h : TensorPowerPre.tprod (Function.update y j (a + b)) =
      TensorPowerPre.tprod (Function.update y j a) + TensorPowerPre.tprod (Function.update y j b) :=
    MultilinearMap.map_update_add (PiTensorProduct.tprod ℂ) y j a b
  change TensorPowerHilbert.ofPre n (TensorPowerPre.tprod (Function.update y j (a + b))) = _
  rw [h, map_add]; rfl

private lemma tprodH_update_smul' {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    {n : ℕ} (y : Fin n → ℌ) (j : Fin n) (c : ℂ) (a : ℌ) :
    TensorPowerHilbert.tprodH (Function.update y j (c • a)) =
      c • TensorPowerHilbert.tprodH (Function.update y j a) := by
  have h : TensorPowerPre.tprod (Function.update y j (c • a)) =
      c • TensorPowerPre.tprod (Function.update y j a) :=
    MultilinearMap.map_update_smul (PiTensorProduct.tprod ℂ) y j c a
  change TensorPowerHilbert.ofPre n (TensorPowerPre.tprod (Function.update y j (c • a))) = _
  rw [h, map_smul]; rfl

private lemma tprodH_update_zero' {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    {n : ℕ} (y : Fin n → ℌ) (j : Fin n) :
    TensorPowerHilbert.tprodH (Function.update y j 0) = 0 := by
  have h : TensorPowerPre.tprod (Function.update y j 0) = (0 : TensorPowerPre n ℌ) :=
    MultilinearMap.map_update_zero (PiTensorProduct.tprod ℂ) y j
  change TensorPowerHilbert.ofPre n (TensorPowerPre.tprod (Function.update y j 0)) = 0
  rw [h, map_zero]

/-- Multi-slot telescoping difference `A^{⊗ k} - B^{⊗ k} = ∑ j, A^{⊗ j} ⊗ (A - B) ⊗ B^{⊗ (k-1-j)}`. -/
private lemma tensorPower_map_sub_eq_sum {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (k : ℕ) (A B : ℌ →L[ℂ] ℌ) :
    TensorPowerHilbert.map k A - TensorPowerHilbert.map k B =
      ∑ j : Fin k, TensorPowerHilbert.mapPi k (fun i : Fin k =>
        if i.val < j.val then A else if i = j then (A - B) else B) := by
  have hstep : ∀ m : ℕ, m ≤ k →
      TensorPowerHilbert.mapPi k (fun i : Fin k => if i.val < m then A else B) -
        TensorPowerHilbert.mapPi k (fun _ : Fin k => B) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < m),
        TensorPowerHilbert.mapPi k (fun i : Fin k =>
          if i.val < j.val then A else if i = j then (A - B) else B) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      let jm : Fin k := ⟨m, hm⟩
      have hfilt : Finset.univ.filter (fun j : Fin k => j.val < m + 1) =
          insert jm (Finset.univ.filter (fun j : Fin k => j.val < m)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, jm]
        omega
      have hnot : jm ∉ Finset.univ.filter (fun j : Fin k => j.val < m) := by simp [jm]
      rw [hfilt, Finset.sum_insert hnot, ← ih (Nat.le_of_succ_le hm)]
      have hdiff : TensorPowerHilbert.mapPi k (fun i : Fin k => if i.val < m + 1 then A else B) -
            TensorPowerHilbert.mapPi k (fun i : Fin k => if i.val < m then A else B) =
          TensorPowerHilbert.mapPi k (fun i : Fin k =>
            if i.val < jm.val then A else if i = jm then (A - B) else B) := by
        let base : Fin k → ℌ →L[ℂ] ℌ := fun i => if i.val < m then A else B
        have h1 : (fun i : Fin k => if i.val < m + 1 then A else B) = Function.update base jm A := by
          ext1 i
          by_cases hij : i = jm
          · subst hij; simp [jm]
          · have hne : i.val ≠ m := fun heq => hij (Fin.ext heq)
            simp only [Function.update_of_ne hij, base]
            have hiff : i.val < m + 1 ↔ i.val < m := by omega
            simp [hiff]
        have h2 : (fun i : Fin k => if i.val < m then A else B) = Function.update base jm B := by
          ext1 i
          by_cases hij : i = jm
          · subst hij; simp [jm, base]
          · simp [Function.update_of_ne hij, base]
        have h3 : (fun i : Fin k => if i.val < jm.val then A else if i = jm then (A - B) else B) =
            Function.update base jm (A - B) := by
          ext1 i
          by_cases hij : i = jm
          · subst hij; simp [jm]
          · simp [base, jm, show i ≠ ⟨m, hm⟩ from hij]
        rw [h1, h2, h3]
        have hadd := TensorPowerHilbert.mapPi_update_add k base jm (A - B) B
        rw [sub_add_cancel] at hadd
        exact (eq_sub_of_add_eq hadd.symm).symm
      rw [← hdiff]; abel
  have hfull := hstep k le_rfl
  have hA : TensorPowerHilbert.mapPi k (fun i : Fin k => if i.val < k then A else B) =
      TensorPowerHilbert.map k A := by
    rw [← TensorPowerHilbert.mapPi_const]
    congr 1; ext1 i; simp [i.isLt]
  have hB : TensorPowerHilbert.mapPi k (fun _ : Fin k => B) = TensorPowerHilbert.map k B :=
    TensorPowerHilbert.mapPi_const k B
  have hfilt : Finset.univ.filter (fun j : Fin k => j.val < k) = Finset.univ := by
    ext j; simp
  rw [hA, hB, hfilt] at hfull
  exact hfull

private lemma finset_prod_nonneg_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    rw [Finset.prod_cons]
    exact (mul_le_of_le_one_left
      (Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_cons_of_mem hi))
      (hf1 a (Finset.mem_cons_self a t))).trans
      (ih (fun i hi => hf0 i (Finset.mem_cons_of_mem hi))
          (fun i hi => hf1 i (Finset.mem_cons_of_mem hi)))

private lemma symHilbert_map_phaseShift_taylor_le {d : ℕ} (k R : ℕ) (h : Vec d) :
    ‖(SymHilbert.map k ((phaseShiftUnitary h).toLinearIsometry.toContinuousLinearMap.comp (ballCutOp d R)) -
        SymHilbert.map k (ballCutOp d R)) -
        ∑ μ : Fin d, (((h μ : ℝ) : ℂ) * Complex.I) •
          ((dGammaSectorBounded k (ballMomentumOp d R μ)).comp (SymHilbert.map k (ballCutOp d R)))‖ ≤
      ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) * ‖h‖ ^ 2 := by
  let A : TransversePhotonSpace d →L[ℂ] TransversePhotonSpace d :=
    (phaseShiftUnitary h).toLinearIsometry.toContinuousLinearMap.comp (ballCutOp d R)
  let B : TransversePhotonSpace d →L[ℂ] TransversePhotonSpace d := ballCutOp d R
  let L : TransversePhotonSpace d →L[ℂ] TransversePhotonSpace d :=
    ∑ μ : Fin d, (((h μ : ℝ) : ℂ) * Complex.I) • ballMomentumOp d R μ
  have hA_le : ‖A‖ ≤ 1 := by
    calc ‖A‖ ≤ ‖(phaseShiftUnitary h).toLinearIsometry.toContinuousLinearMap‖ * ‖B‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := mul_le_mul ((phaseShiftUnitary h).toLinearIsometry.norm_toContinuousLinearMap_le)
          (norm_ballCutOp_le d R) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hB_le : ‖B‖ ≤ 1 := norm_ballCutOp_le d R
  have hAB_le : ‖A - B‖ ≤ (R : ℝ) * ‖h‖ := by
    have heq : A - B = ((phaseShiftUnitary h).toLinearIsometry.toContinuousLinearMap -
        ContinuousLinearMap.id ℂ (TransversePhotonSpace d)).comp (ballCutOp d R) := by
      ext1 f; simp [A, B]
    rw [heq]; exact norm_phaseShift_sub_id_ballCut_le R h
  have hrem_le : ‖(A - B) - L‖ ≤ (R : ℝ) ^ 2 * ‖h‖ ^ 2 := by
    have heq : A - B = ((phaseShiftUnitary h).toLinearIsometry.toContinuousLinearMap -
        ContinuousLinearMap.id ℂ (TransversePhotonSpace d)).comp (ballCutOp d R) := by
      ext1 f; simp [A, B]
    rw [heq]; exact norm_phaseShift_taylor_ballCut_le R h
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  rw [← (SymHilbert.toTensor k).norm_map]
  have hL_comp : L.comp B = L := by
    ext1 f
    simp only [L, ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply]
    refine Finset.sum_congr rfl fun μ _ => ?_
    congr 1
    exact congrArg (fun T => T f) (ballMomentumOp_comp_ballCutOp d R μ)
  have htoT : SymHilbert.toTensor k (((SymHilbert.map k A - SymHilbert.map k B) -
        ∑ μ : Fin d, (((h μ : ℝ) : ℂ) * Complex.I) •
          ((dGammaSectorBounded k (ballMomentumOp d R μ)).comp (SymHilbert.map k B))) u) =
      symProj k (TransversePhotonSpace d)
        ((∑ j : Fin k, (TensorPowerHilbert.mapPi k (fun i : Fin k =>
            if i.val < j.val then A else if i = j then (A - B) else B) -
          TensorPowerHilbert.mapPi k (fun i : Fin k =>
            if i = j then L else B))) (SymHilbert.toTensor k u)) := by
    have hmap_toT : ∀ T : TransversePhotonSpace d →L[ℂ] TransversePhotonSpace d,
        SymHilbert.toTensor k (SymHilbert.map k T u) =
          symProj k (TransversePhotonSpace d) (TensorPowerHilbert.map k T (SymHilbert.toTensor k u)) := fun T => by
      have h1 : SymHilbert.toTensor k (SymHilbert.map k T u) =
          TensorPowerHilbert.map k T (SymHilbert.toTensor k u) := rfl
      rw [h1]
      have hcomm : symProj k (TransversePhotonSpace d) (TensorPowerHilbert.map k T (SymHilbert.toTensor k u)) =
          TensorPowerHilbert.map k T (symProj k (TransversePhotonSpace d) (SymHilbert.toTensor k u)) :=
        (congrArg (fun M => M (SymHilbert.toTensor k u)) (map_comp_symProj k T)).symm
      rw [hcomm, SymHilbert.symProj_toTensor]
    have hdg_toT : SymHilbert.toTensor k ((∑ μ : Fin d, (((h μ : ℝ) : ℂ) * Complex.I) •
          ((dGammaSectorBounded k (ballMomentumOp d R μ)).comp (SymHilbert.map k B))) u) =
        symProj k (TransversePhotonSpace d)
          ((∑ j : Fin k, TensorPowerHilbert.mapPi k (fun i : Fin k => if i = j then L else B))
            (SymHilbert.toTensor k u)) := by
      have hCLM : (SymHilbert.toTensor k).toContinuousLinearMap.comp
            (∑ μ : Fin d, (((h μ : ℝ) : ℂ) * Complex.I) •
              ((dGammaSectorBounded k (ballMomentumOp d R μ)).comp (SymHilbert.map k B))) =
          (symProj k (TransversePhotonSpace d)).comp
            ((∑ j : Fin k, TensorPowerHilbert.mapPi k (fun i : Fin k => if i = j then L else B)).comp
              (SymHilbert.toTensor k).toContinuousLinearMap) := by
        refine SymHilbert.ext_symTprod fun x => ?_
        simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
          FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
          SymHilbert.map_symTprod, dGammaSectorBounded_symTprod, map_sum, map_smul]
        simp_rw [Finset.smul_sum]
        rw [Finset.sum_comm]
        have hLHS : ∑ j : Fin k, ∑ μ : Fin d, (((h μ : ℝ) : ℂ) * Complex.I) •
              symProj k (TransversePhotonSpace d)
                (TensorPowerHilbert.tprodH (Function.update (fun i => B (x i)) j (ballMomentumOp d R μ (B (x j))))) =
            symProj k (TransversePhotonSpace d)
              (∑ j : Fin k, TensorPowerHilbert.tprodH (Function.update (fun i => B (x i)) j (L (x j)))) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp_rw [← map_smul]
          rw [← map_sum]
          congr 1
          have hlin : ∀ s : Finset (Fin d),
              ∑ μ ∈ s, (((h μ : ℝ) : ℂ) * Complex.I) •
                TensorPowerHilbert.tprodH (Function.update (fun i => B (x i)) j (ballMomentumOp d R μ (B (x j)))) =
              TensorPowerHilbert.tprodH (Function.update (fun i => B (x i)) j
                (∑ μ ∈ s, (((h μ : ℝ) : ℂ) * Complex.I) • ballMomentumOp d R μ (B (x j)))) := by
            intro s
            induction s using Finset.cons_induction with
            | empty => simp only [Finset.sum_empty]; exact (tprodH_update_zero' _ j).symm
            | cons a t hat ih =>
              rw [Finset.sum_cons, Finset.sum_cons, ih, tprodH_update_add', tprodH_update_smul']
          rw [hlin Finset.univ]
          congr 2
          have := congrArg (fun T => T (x j)) hL_comp
          simpa [L, ContinuousLinearMap.comp_apply] using this
        change (∑ j : Fin k, ∑ μ : Fin d, (((h μ : ℝ) : ℂ) * Complex.I) •
            symProj k (TransversePhotonSpace d)
              (TensorPowerHilbert.tprodH (Function.update (fun i => B (x i)) j (ballMomentumOp d R μ (B (x j)))))) = _
        rw [hLHS]
        have hsym_comm : (symProj k (TransversePhotonSpace d)).comp
              (∑ j : Fin k, TensorPowerHilbert.mapPi k (fun i : Fin k => if i = j then L else B)) =
            (∑ j : Fin k, TensorPowerHilbert.mapPi k (fun i : Fin k => if i = j then L else B)).comp
              (symProj k (TransversePhotonSpace d)) := by
          have h1 : ∑ j : Fin k, TensorPowerHilbert.mapPi k (fun i : Fin k => if i = j then L else B) =
              (∑ j : Fin k, TensorPowerHilbert.mapPi k (fun i : Fin k => if i = j then L else
                ContinuousLinearMap.id ℂ (TransversePhotonSpace d))).comp (TensorPowerHilbert.map k B) := by
            refine TensorPowerHilbert.ext_tprodH fun y => ?_
            simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
              TensorPowerHilbert.map_tprodH, TensorPowerHilbert.mapPi_tprodH]
            refine Finset.sum_congr rfl fun j _ => ?_
            congr 1; funext i
            split_ifs
            · exact (congrArg (fun T => T (y i)) hL_comp).symm
            · rfl
          rw [h1, ← ContinuousLinearMap.comp_assoc]
          have h2 : (symProj k (TransversePhotonSpace d)).comp
                (∑ j : Fin k, TensorPowerHilbert.mapPi k (fun i : Fin k =>
                  if i = j then L else ContinuousLinearMap.id ℂ (TransversePhotonSpace d))) =
              (∑ j : Fin k, TensorPowerHilbert.mapPi k (fun i : Fin k =>
                  if i = j then L else ContinuousLinearMap.id ℂ (TransversePhotonSpace d))).comp
                (symProj k (TransversePhotonSpace d)) := by
            have hperm : ∀ σ : Equiv.Perm (Fin k),
                (permUnitary k (TransversePhotonSpace d) σ).toLinearIsometry.toContinuousLinearMap.comp
                  (∑ j : Fin k, TensorPowerHilbert.mapPi k (fun i : Fin k =>
                    if i = j then L else ContinuousLinearMap.id ℂ (TransversePhotonSpace d))) =
                (∑ j : Fin k, TensorPowerHilbert.mapPi k (fun i : Fin k =>
                    if i = j then L else ContinuousLinearMap.id ℂ (TransversePhotonSpace d))).comp
                  (permUnitary k (TransversePhotonSpace d) σ).toLinearIsometry.toContinuousLinearMap := fun σ => by
              refine TensorPowerHilbert.ext_tprodH fun y => ?_
              simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
                LinearIsometryEquiv.coe_toLinearIsometry, FunLike.coe_sum, Finset.sum_apply,
                map_sum, permUnitary_tprodH, TensorPowerHilbert.mapPi_tprodH]
              refine Fintype.sum_equiv σ _ _ fun j => ?_
              congr 1; funext i
              by_cases h1' : σ.symm i = j
              · have h2' : i = σ j := by rw [← h1', Equiv.apply_symm_apply]
                simp [h2']
              · have h2' : i ≠ σ j := fun heq => h1' (by rw [heq, Equiv.symm_apply_apply])
                simp [h1', h2']
            ext1 z
            simp only [ContinuousLinearMap.comp_apply, symProj_apply, map_smul, map_sum]
            congr 1
            refine Finset.sum_congr rfl fun σ _ => congrArg (fun M => M z) (hperm σ)
          rw [h2, ContinuousLinearMap.comp_assoc, ← map_comp_symProj, ← ContinuousLinearMap.comp_assoc]
        have hact := congrArg (fun M => M (TensorPowerHilbert.tprodH x)) hsym_comm
        simp only [ContinuousLinearMap.comp_apply] at hact
        rw [← map_sum, ← Finset.sum_apply, ← FunLike.coe_sum]
        change symProj k (TransversePhotonSpace d) _ =
          symProj k (TransversePhotonSpace d)
            ((∑ j : Fin k, TensorPowerHilbert.mapPi k (fun i : Fin k => if i = j then L else B))
              (symProj k (TransversePhotonSpace d) (TensorPowerHilbert.tprodH x)))
        rw [← hact]
        have hidem : symProj k (TransversePhotonSpace d) (symProj k (TransversePhotonSpace d)
              ((∑ j : Fin k, TensorPowerHilbert.mapPi k (fun i : Fin k => if i = j then L else B))
                (TensorPowerHilbert.tprodH x))) =
            symProj k (TransversePhotonSpace d)
              ((∑ j : Fin k, TensorPowerHilbert.mapPi k (fun i : Fin k => if i = j then L else B))
                (TensorPowerHilbert.tprodH x)) :=
          congrArg (fun M : TensorPowerHilbert k (TransversePhotonSpace d) →L[ℂ]
              TensorPowerHilbert k (TransversePhotonSpace d) =>
            M ((∑ j : Fin k, TensorPowerHilbert.mapPi k (fun i : Fin k => if i = j then L else B))
              (TensorPowerHilbert.tprodH x))) (symProj_comp_symProj k)
        rw [hidem]
        congr 1
        simp only [FunLike.coe_sum, Finset.sum_apply, TensorPowerHilbert.mapPi_tprodH]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1; funext i
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      exact congrArg (fun M => M u) hCLM
    simp only [sub_apply]
    rw [map_sub, map_sub, hmap_toT A, hmap_toT B, hdg_toT, ← map_sub, ← map_sub]
    congr 1
    rw [← sub_apply, tensorPower_map_sub_eq_sum k A B, ← sub_apply,
      ← Finset.sum_sub_distrib]
  rw [htoT]
  have hproj_le : ‖symProj k (TransversePhotonSpace d)‖ ≤ 1 := norm_symProj_le k
  calc ‖symProj k (TransversePhotonSpace d) _‖
      ≤ 1 * ‖(∑ j : Fin k, (TensorPowerHilbert.mapPi k (fun i : Fin k =>
            if i.val < j.val then A else if i = j then (A - B) else B) -
          TensorPowerHilbert.mapPi k (fun i : Fin k => if i = j then L else B)))
          (SymHilbert.toTensor k u)‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hproj_le (norm_nonneg _))
    _ = ‖∑ j : Fin k, (TensorPowerHilbert.mapPi k (fun i : Fin k =>
            if i.val < j.val then A else if i = j then (A - B) else B) -
          TensorPowerHilbert.mapPi k (fun i : Fin k => if i = j then L else B))
          (SymHilbert.toTensor k u)‖ := by simp
    _ ≤ ∑ j : Fin k, ‖(TensorPowerHilbert.mapPi k (fun i : Fin k =>
            if i.val < j.val then A else if i = j then (A - B) else B) -
          TensorPowerHilbert.mapPi k (fun i : Fin k => if i = j then L else B))
          (SymHilbert.toTensor k u)‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin k, ((k : ℝ) * (R : ℝ) ^ 2 * ‖h‖ ^ 2) * ‖u‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        let Tj := TensorPowerHilbert.mapPi k (fun i : Fin k =>
          if i.val < j.val then A else if i = j then (A - B) else B)
        let Mj := TensorPowerHilbert.mapPi k (fun i : Fin k => if i = j then (A - B) else B)
        let Sj := TensorPowerHilbert.mapPi k (fun i : Fin k => if i = j then L else B)
        have hMS : ‖Mj - Sj‖ ≤ (R : ℝ) ^ 2 * ‖h‖ ^ 2 := by
          have heq : Mj - Sj = TensorPowerHilbert.mapPi k (fun i : Fin k => if i = j then ((A - B) - L) else B) := by
            let base : Fin k → TransversePhotonSpace d →L[ℂ] TransversePhotonSpace d := fun _ => B
            have h1 : Mj = TensorPowerHilbert.mapPi k (Function.update base j (A - B)) := by
              dsimp only [Mj]; congr 1; funext i; by_cases hij : i = j <;> simp [hij, base]
            have h2 : Sj = TensorPowerHilbert.mapPi k (Function.update base j L) := by
              dsimp only [Sj]; congr 1; funext i; by_cases hij : i = j <;> simp [hij, base]
            have h3 : TensorPowerHilbert.mapPi k (fun i : Fin k => if i = j then ((A - B) - L) else B) =
                TensorPowerHilbert.mapPi k (Function.update base j ((A - B) - L)) := by
              congr 1; funext i; by_cases hij : i = j <;> simp [hij, base]
            rw [h1, h2, h3]
            have hadd := TensorPowerHilbert.mapPi_update_add k base j ((A - B) - L) L
            rw [sub_add_cancel] at hadd
            exact (eq_sub_of_add_eq hadd.symm).symm
          rw [heq]
          refine (TensorPowerHilbert.norm_mapPi_le k _).trans ?_
          have hprod : ∏ i : Fin k, ‖if i = j then (A - B) - L else B‖ ≤ ‖(A - B) - L‖ := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
            simp only [↓reduceIte]
            refine mul_le_of_le_one_right (norm_nonneg _) ?_
            exact finset_prod_nonneg_le_one _ _ (fun _ _ => norm_nonneg _) fun i hi => by
              have hne : i ≠ j := (Finset.mem_erase.mp hi).1
              simpa [hne] using hB_le
          exact hprod.trans hrem_le
        have hTM : ‖Tj - Mj‖ ≤ (j.val : ℝ) * ((R : ℝ) ^ 2 * ‖h‖ ^ 2) := by
          have hstep : ∀ m : ℕ, m ≤ j.val →
              ‖TensorPowerHilbert.mapPi k (fun i : Fin k =>
                  if i.val < m then A else if i = j then (A - B) else B) - Mj‖ ≤
                (m : ℝ) * ((R : ℝ) ^ 2 * ‖h‖ ^ 2) := by
            intro m
            induction m with
            | zero => intro _; simp [Mj]
            | succ m ih =>
              intro hm
              let im : Fin k := ⟨m, lt_trans hm j.isLt⟩
              have him_ne : im ≠ j := fun heq => by
                have := congrArg Fin.val heq; dsimp [im] at this; omega
              let prev := TensorPowerHilbert.mapPi k (fun i : Fin k =>
                if i.val < m then A else if i = j then (A - B) else B)
              let curr := TensorPowerHilbert.mapPi k (fun i : Fin k =>
                if i.val < m + 1 then A else if i = j then (A - B) else B)
              have hdiff : curr - prev = TensorPowerHilbert.mapPi k (fun i : Fin k =>
                  if i = im then (A - B) else if i.val < m then A else if i = j then (A - B) else B) := by
                let base : Fin k → TransversePhotonSpace d →L[ℂ] TransversePhotonSpace d :=
                  fun i => if i.val < m then A else if i = j then (A - B) else B
                have h1 : curr = TensorPowerHilbert.mapPi k (Function.update base im A) := by
                  dsimp only [curr]; congr 1; funext i
                  by_cases hi : i = im
                  · subst hi; simp [im]
                  · have hne : i.val ≠ m := fun h0 => hi (Fin.ext h0)
                    have hiff : i.val < m + 1 ↔ i.val < m := by omega
                    simp [Function.update_of_ne hi, base, hiff]
                have h2 : prev = TensorPowerHilbert.mapPi k (Function.update base im B) := by
                  dsimp only [prev]; congr 1; funext i
                  by_cases hi : i = im
                  · subst hi; simp [im, base, him_ne]
                  · simp [Function.update_of_ne hi, base]
                have h3 : TensorPowerHilbert.mapPi k (fun i : Fin k =>
                      if i = im then (A - B) else if i.val < m then A else if i = j then (A - B) else B) =
                    TensorPowerHilbert.mapPi k (Function.update base im (A - B)) := by
                  congr 1; funext i
                  by_cases hi : i = im <;> simp [hi, base]
                rw [h1, h2, h3]
                have hadd := TensorPowerHilbert.mapPi_update_add k base im (A - B) B
                rw [sub_add_cancel] at hadd
                exact (eq_sub_of_add_eq hadd.symm).symm
              have hdiff_le : ‖curr - prev‖ ≤ (R : ℝ) ^ 2 * ‖h‖ ^ 2 := by
                rw [hdiff]
                refine (TensorPowerHilbert.norm_mapPi_le k _).trans ?_
                have hj_mem : j ∈ Finset.univ.erase im := Finset.mem_erase.mpr ⟨him_ne.symm, Finset.mem_univ j⟩
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ im),
                  ← Finset.mul_prod_erase (Finset.univ.erase im) _ hj_mem]
                simp only [↓reduceIte, him_ne.symm, not_lt.mpr (Nat.le_of_succ_le hm)]
                have hrest : ∏ i ∈ (Finset.univ.erase im).erase j,
                    ‖if i = im then A - B else if i.val < m then A else if i = j then A - B else B‖ ≤ 1 :=
                  finset_prod_nonneg_le_one _ _ (fun _ _ => norm_nonneg _) fun i hi => by
                    have hne1 : i ≠ j := (Finset.mem_erase.mp hi).1
                    have hne2 : i ≠ im := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
                    simp only [hne2, ↓reduceIte, hne1]
                    split_ifs
                    · exact hA_le
                    · exact hB_le
                calc ‖A - B‖ * (‖A - B‖ * ∏ i ∈ (Finset.univ.erase im).erase j, _)
                    ≤ ‖A - B‖ * (‖A - B‖ * 1) := by gcongr
                  _ = ‖A - B‖ * ‖A - B‖ := by rw [mul_one]
                  _ ≤ ((R : ℝ) * ‖h‖) * ((R : ℝ) * ‖h‖) :=
                      mul_le_mul hAB_le hAB_le (norm_nonneg _) (by positivity)
                  _ = (R : ℝ) ^ 2 * ‖h‖ ^ 2 := by ring
              calc ‖curr - Mj‖ = ‖(curr - prev) + (prev - Mj)‖ := by rw [sub_add_sub_cancel]
                _ ≤ ‖curr - prev‖ + ‖prev - Mj‖ := norm_add_le _ _
                _ ≤ (R : ℝ) ^ 2 * ‖h‖ ^ 2 + (m : ℝ) * ((R : ℝ) ^ 2 * ‖h‖ ^ 2) :=
                    add_le_add hdiff_le (ih (Nat.le_of_succ_le hm))
                _ = ((m + 1 : ℕ) : ℝ) * ((R : ℝ) ^ 2 * ‖h‖ ^ 2) := by push_cast; ring
          exact hstep j.val le_rfl
        have hTjSj : ‖Tj - Sj‖ ≤ (k : ℝ) * (R : ℝ) ^ 2 * ‖h‖ ^ 2 := by
          have hj_le : (j.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast j.isLt
          calc ‖Tj - Sj‖ = ‖(Tj - Mj) + (Mj - Sj)‖ := by rw [sub_add_sub_cancel]
            _ ≤ ‖Tj - Mj‖ + ‖Mj - Sj‖ := norm_add_le _ _
            _ ≤ (j.val : ℝ) * ((R : ℝ) ^ 2 * ‖h‖ ^ 2) + (R : ℝ) ^ 2 * ‖h‖ ^ 2 := add_le_add hTM hMS
            _ = ((j.val : ℝ) + 1) * ((R : ℝ) ^ 2 * ‖h‖ ^ 2) := by ring
            _ ≤ (k : ℝ) * ((R : ℝ) ^ 2 * ‖h‖ ^ 2) :=
                mul_le_mul_of_nonneg_right hj_le (by positivity)
            _ = (k : ℝ) * (R : ℝ) ^ 2 * ‖h‖ ^ 2 := by ring
        calc ‖(Tj - Sj) (SymHilbert.toTensor k u)‖
            ≤ ‖Tj - Sj‖ * ‖SymHilbert.toTensor k u‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖Tj - Sj‖ * ‖u‖ := by rw [(SymHilbert.toTensor k).norm_map]
          _ ≤ ((k : ℝ) * (R : ℝ) ^ 2 * ‖h‖ ^ 2) * ‖u‖ := mul_le_mul_of_nonneg_right hTjSj (norm_nonneg u)
    _ = ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) * ‖h‖ ^ 2 * ‖u‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- For every `v ∈ ballCore d`, `x ↦ Γ(phaseShiftUnitary x) v` is `C¹` with
`fderiv ℝ (fun x => Γ(T_x) v) x (stdBasis μ) = i • P_{f, μ} (Γ(T_x) v)`. -/
theorem hasFDerivAt_secondQuantUnitary_phaseShift_ballCore {d : ℕ}
    {v : FockSpace (TransversePhotonSpace d)} (hv : v ∈ ballCore d) :
    ContDiff ℝ 1 (fun x : Vec d => secondQuantUnitary (phaseShiftUnitary x) v) ∧
    ∀ (x : Vec d) (μ : Fin d),
      ∃ hmem : secondQuantUnitary (phaseShiftUnitary x) v ∈ (Pf d μ).toPMap.domain,
        fderiv ℝ (fun y : Vec d => secondQuantUnitary (phaseShiftUnitary y) v) x (stdBasis μ) =
          Complex.I • (Pf d μ).toPMap ⟨secondQuantUnitary (phaseShiftUnitary x) v, hmem⟩ := by
  obtain ⟨N, R, hNR⟩ := exists_fockTruncBallProj_eq_self_of_ballCore hv
  have hcomm_proj : ∀ x : Vec d, fockTruncBallProj d N R (secondQuantUnitary (phaseShiftUnitary x) v) =
      secondQuantUnitary (phaseShiftUnitary x) v := fun x => by
    ext k
    rw [fockTruncBallProj_apply, secondQuantUnitary_apply]
    by_cases hk : k ≤ N
    · simp only [hk, ↓reduceIte]
      have hv_k : SymHilbert.map k (ballCutOp d R) (v k) = v k := by
        have := congrArg (fun φ : FockSpace (TransversePhotonSpace d) => φ k) hNR
        simpa [fockTruncBallProj_apply, hk] using this
      change SymHilbert.map k (ballCutOp d R)
        (SymHilbert.map k (phaseShiftUnitary x).toLinearIsometry.toContinuousLinearMap (v k)) =
        SymHilbert.map k (phaseShiftUnitary x).toLinearIsometry.toContinuousLinearMap (v k)
      rw [← ContinuousLinearMap.comp_apply, ← SymHilbert.map_comp]
      have h1 : (ballCutOp d R).comp (phaseShiftUnitary x).toLinearIsometry.toContinuousLinearMap =
          (phaseShiftUnitary x).toLinearIsometry.toContinuousLinearMap.comp (ballCutOp d R) := by
        ext1 f; exact ballCutOp_phaseShiftUnitary_comm R x f
      rw [h1, SymHilbert.map_comp, ContinuousLinearMap.comp_apply, hv_k]
    · simp only [hk, ↓reduceIte]
      have hv_k : v k = 0 := by
        have := congrArg (fun φ : FockSpace (TransversePhotonSpace d) => φ k) hNR
        simpa [fockTruncBallProj_apply, hk] using this.symm
      rw [hv_k, map_zero]
  let L : Vec d → (Vec d →L[ℝ] FockSpace (TransversePhotonSpace d)) := fun x =>
    ∑ μ : Fin d, ((EuclideanSpace.proj μ : Vec d →L[ℝ] ℝ).smulRight
      (Complex.I • PfTrunc d N R μ (secondQuantUnitary (phaseShiftUnitary x) v)))
  have hL_apply : ∀ (x h : Vec d),
      L x h = ∑ μ : Fin d, (((h μ : ℝ) : ℂ) * Complex.I) •
        PfTrunc d N R μ (secondQuantUnitary (phaseShiftUnitary x) v) := fun x h => by
    simp only [L, sum_apply, ContinuousLinearMap.smulRight_apply]
    refine Finset.sum_congr rfl fun μ _ => ?_
    change (h μ : ℝ) • (Complex.I • PfTrunc d N R μ (secondQuantUnitary (phaseShiftUnitary x) v)) = _
    rw [← smul_assoc, Complex.real_smul]
  have hder : ∀ x : Vec d,
      HasFDerivAt (fun y : Vec d => secondQuantUnitary (phaseShiftUnitary y) v) (L x) x := fun x => by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hrem : ∀ h : Vec d,
        ‖secondQuantUnitary (phaseShiftUnitary (x + h)) v -
          secondQuantUnitary (phaseShiftUnitary x) v - L x h‖ ≤
          (((N + 1 : ℝ) * (N : ℝ) ^ 2 * (R : ℝ) ^ 2 * ‖v‖)) * ‖h‖ ^ 2 := fun h => by
      have hadd : secondQuantUnitary (phaseShiftUnitary (x + h)) v =
          secondQuantUnitary (phaseShiftUnitary x) (secondQuantUnitary (phaseShiftUnitary h) v) := by
        ext k
        simp only [secondQuantUnitary_apply]
        change SymHilbert.map k (phaseShiftUnitary (x + h)).toLinearIsometry.toContinuousLinearMap (v k) =
          SymHilbert.map k (phaseShiftUnitary x).toLinearIsometry.toContinuousLinearMap
            (SymHilbert.map k (phaseShiftUnitary h).toLinearIsometry.toContinuousLinearMap (v k))
        rw [← ContinuousLinearMap.comp_apply, ← SymHilbert.map_comp]
        congr 2; ext1 f; exact phaseShiftUnitary_add x h f
      have hPf_comm : ∀ μ : Fin d,
          PfTrunc d N R μ (secondQuantUnitary (phaseShiftUnitary x) v) =
          secondQuantUnitary (phaseShiftUnitary x) (PfTrunc d N R μ v) := fun μ => by
        obtain ⟨h1, h2⟩ := Pf_fockTruncBallProj d N R μ (secondQuantUnitary (phaseShiftUnitary x) v)
        obtain ⟨h3, h4⟩ := Pf_fockTruncBallProj d N R μ v
        have hcomm_Pf := Pf_phaseShiftUnitary x μ
        have hdom_x : secondQuantUnitary (phaseShiftUnitary x) v ∈ (Pf d μ).toPMap.domain :=
          hcomm_proj x ▸ h1
        have hdom_v : v ∈ (Pf d μ).toPMap.domain := hNR ▸ h3
        have hsub1 : (⟨secondQuantUnitary (phaseShiftUnitary x) v, hdom_x⟩ : (Pf d μ).toPMap.domain) =
            ⟨fockTruncBallProj d N R (secondQuantUnitary (phaseShiftUnitary x) v), h1⟩ :=
          Subtype.ext (hcomm_proj x).symm
        have hsub2 : (⟨v, hdom_v⟩ : (Pf d μ).toPMap.domain) = ⟨fockTruncBallProj d N R v, h3⟩ :=
          Subtype.ext hNR.symm
        rw [← h2, ← hsub1, ← h4, ← hsub2]
        have happ : LinearPMap.conjUnitary (secondQuantUnitary (phaseShiftUnitary x)) (Pf d μ).toPMap
              ⟨secondQuantUnitary (phaseShiftUnitary x) v, conjUnitary_mem _ _ hdom_v⟩ =
            secondQuantUnitary (phaseShiftUnitary x) ((Pf d μ).toPMap ⟨v, hdom_v⟩) :=
          conjUnitary_apply _ _ ⟨v, hdom_v⟩
        have hgen : ∀ (S₁ S₂ : SelfAdjointOperator (FockSpace (TransversePhotonSpace d))) (heq : S₁ = S₂)
            (ha : secondQuantUnitary (phaseShiftUnitary x) v ∈ S₁.toPMap.domain)
            (hb : secondQuantUnitary (phaseShiftUnitary x) v ∈ S₂.toPMap.domain),
            S₁.toPMap ⟨_, ha⟩ = S₂.toPMap ⟨_, hb⟩ := by rintro S _ rfl ha hb; rfl
        exact (hgen _ _ hcomm_Pf _ _).symm.trans happ
      rw [hadd, hL_apply]
      have hpull : secondQuantUnitary (phaseShiftUnitary x) (secondQuantUnitary (phaseShiftUnitary h) v) -
            secondQuantUnitary (phaseShiftUnitary x) v -
            ∑ μ : Fin d, (((h μ : ℝ) : ℂ) * Complex.I) • PfTrunc d N R μ (secondQuantUnitary (phaseShiftUnitary x) v) =
          secondQuantUnitary (phaseShiftUnitary x)
            (secondQuantUnitary (phaseShiftUnitary h) v - v -
              ∑ μ : Fin d, (((h μ : ℝ) : ℂ) * Complex.I) • PfTrunc d N R μ v) := by
        simp_rw [hPf_comm]
        rw [map_sub, map_sub, map_sum]
        congr 1; refine Finset.sum_congr rfl fun μ _ => (map_smul _ _ _).symm
      rw [hpull, (secondQuantUnitary (phaseShiftUnitary x)).norm_map]
      set w : FockSpace (TransversePhotonSpace d) :=
        secondQuantUnitary (phaseShiftUnitary h) v - v -
          ∑ μ : Fin d, (((h μ : ℝ) : ℂ) * Complex.I) • PfTrunc d N R μ v
      have hw_gt : ∀ k : ℕ, ¬ k ≤ N → w k = 0 := fun k hk => by
        have hvk : v k = 0 := by
          have := congrArg (fun φ : FockSpace (TransversePhotonSpace d) => φ k) hNR
          simpa [fockTruncBallProj_apply, hk] using this.symm
        have hsum_k : (∑ μ : Fin d, (((h μ : ℝ) : ℂ) * Complex.I) • PfTrunc d N R μ v) k = 0 := by
          have hfin : ∀ s : Finset (Fin d),
              (∑ μ ∈ s, (((h μ : ℝ) : ℂ) * Complex.I) • PfTrunc d N R μ v) k = 0 := by
            intro s
            induction s using Finset.cons_induction with
            | empty => simp
            | cons a t hat ih =>
              rw [Finset.sum_cons, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, ih,
                add_zero]
              simp [PfTrunc, dGammaTrunc_apply, hk]
          exact hfin Finset.univ
        change ((secondQuantUnitary (phaseShiftUnitary h) v) k - v k) -
          (∑ μ : Fin d, (((h μ : ℝ) : ℂ) * Complex.I) • PfTrunc d N R μ v) k = 0
        rw [secondQuantUnitary_apply, hvk, map_zero, hsum_k, sub_zero, sub_zero]
      have hw_le : ∀ k : ℕ, k ≤ N → ‖w k‖ ≤ ((N : ℝ) ^ 2 * (R : ℝ) ^ 2) * ‖h‖ ^ 2 * ‖v‖ := fun k hk => by
        have hvk_fix : SymHilbert.map k (ballCutOp d R) (v k) = v k := by
          have := congrArg (fun φ : FockSpace (TransversePhotonSpace d) => φ k) hNR
          simpa [fockTruncBallProj_apply, hk] using this
        have hwk_eq : w k =
            ((SymHilbert.map k ((phaseShiftUnitary h).toLinearIsometry.toContinuousLinearMap.comp (ballCutOp d R)) -
              SymHilbert.map k (ballCutOp d R)) -
              ∑ μ : Fin d, (((h μ : ℝ) : ℂ) * Complex.I) •
                ((dGammaSectorBounded k (ballMomentumOp d R μ)).comp (SymHilbert.map k (ballCutOp d R)))) (v k) := by
          have hsum_k : (∑ μ : Fin d, (((h μ : ℝ) : ℂ) * Complex.I) • PfTrunc d N R μ v) k =
              ∑ μ : Fin d, (((h μ : ℝ) : ℂ) * Complex.I) •
                dGammaSectorBounded k (ballMomentumOp d R μ) (SymHilbert.map k (ballCutOp d R) (v k)) := by
            have hfin : ∀ s : Finset (Fin d),
                (∑ μ ∈ s, (((h μ : ℝ) : ℂ) * Complex.I) • PfTrunc d N R μ v) k =
                ∑ μ ∈ s, (((h μ : ℝ) : ℂ) * Complex.I) •
                  dGammaSectorBounded k (ballMomentumOp d R μ) (SymHilbert.map k (ballCutOp d R) (v k)) := by
              intro s
              induction s using Finset.cons_induction with
              | empty => simp
              | cons a t hat ih =>
                rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul,
                  Pi.smul_apply, ih]
                simp [PfTrunc, dGammaTrunc_apply, hk]
            exact hfin Finset.univ
          change ((secondQuantUnitary (phaseShiftUnitary h) v) k - v k) -
            (∑ μ : Fin d, (((h μ : ℝ) : ℂ) * Complex.I) • PfTrunc d N R μ v) k = _
          rw [hsum_k, secondQuantUnitary_apply]
          change (SymHilbert.map k (phaseShiftUnitary h).toLinearIsometry.toContinuousLinearMap (v k) - v k) - _ = _
          simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply,
            FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
            SymHilbert.map_comp, hvk_fix]
        rw [hwk_eq]
        have hvk_norm : ‖v k‖ ≤ ‖v‖ := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) v k
        calc ‖_‖ ≤ ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) * ‖h‖ ^ 2 * ‖v k‖ :=
              (ContinuousLinearMap.le_opNorm _ (v k)).trans
                (mul_le_mul_of_nonneg_right (symHilbert_map_phaseShift_taylor_le k R h) (norm_nonneg _))
          _ ≤ ((N : ℝ) ^ 2 * (R : ℝ) ^ 2) * ‖h‖ ^ 2 * ‖v‖ := by
              have hkN : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk
              gcongr
      have hw_sum : w = ∑ k ∈ Finset.range (N + 1), sectorIncl k (w k) := by
        ext m
        have hfin : ∀ s : Finset ℕ, (∑ k ∈ s, sectorIncl k (w k)) m = ∑ k ∈ s, (sectorIncl k (w k)) m := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a t hat ih => rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, Pi.add_apply, ih]
        rw [hfin (Finset.range (N + 1))]
        by_cases hm : m ≤ N
        · rw [Finset.sum_eq_single m]
          · exact (sectorIncl_apply_same m (w m)).symm
          · intro k _ hkm; exact sectorIncl_apply_ne (Ne.symm hkm) (w k)
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · rw [hw_gt m hm]
          refine (Finset.sum_eq_zero fun k hk => ?_).symm
          have hkn : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          exact sectorIncl_apply_ne (by omega : m ≠ k) (w k)
      rw [hw_sum]
      calc ‖∑ k ∈ Finset.range (N + 1), sectorIncl k (w k)‖
          ≤ ∑ k ∈ Finset.range (N + 1), ‖sectorIncl k (w k)‖ := norm_sum_le _ _
        _ = ∑ k ∈ Finset.range (N + 1), ‖w k‖ :=
            Finset.sum_congr rfl fun k _ => (sectorIncl k).norm_map (w k)
        _ ≤ ∑ _k ∈ Finset.range (N + 1), ((N : ℝ) ^ 2 * (R : ℝ) ^ 2) * ‖h‖ ^ 2 * ‖v‖ :=
            Finset.sum_le_sum fun k hk => hw_le k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
        _ = ((N + 1 : ℝ) * (N : ℝ) ^ 2 * (R : ℝ) ^ 2 * ‖v‖) * ‖h‖ ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    let C : ℝ := (N + 1 : ℝ) * (N : ℝ) ^ 2 * (R : ℝ) ^ 2 * ‖v‖ + 1
    have hC : 0 < C := by positivity
    rw [Metric.eventually_nhds_iff]
    refine ⟨ε / C, div_pos hε hC, fun h hh => ?_⟩
    rw [dist_zero_right] at hh
    have h1 : ‖secondQuantUnitary (phaseShiftUnitary (x + h)) v -
        secondQuantUnitary (phaseShiftUnitary x) v - L x h‖ ≤ C * ‖h‖ ^ 2 := by
      refine (hrem h).trans ?_
      have hleC : (N + 1 : ℝ) * (N : ℝ) ^ 2 * (R : ℝ) ^ 2 * ‖v‖ ≤ C := by dsimp only [C]; linarith
      exact mul_le_mul_of_nonneg_right hleC (sq_nonneg _)
    calc _ ≤ C * ‖h‖ ^ 2 := h1
      _ = (C * ‖h‖) * ‖h‖ := by ring
      _ ≤ (C * (ε / C)) * ‖h‖ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh.le hC.le) (norm_nonneg h)
      _ = ε * ‖h‖ := by rw [mul_div_cancel₀ ε hC.ne']
  have hL_cont : Continuous L := by
    dsimp only [L]
    refine continuous_finsetSum Finset.univ fun μ _ => ?_
    have hsm : Continuous (fun x : Vec d => Complex.I • PfTrunc d N R μ (secondQuantUnitary (phaseShiftUnitary x) v)) :=
      ((PfTrunc d N R μ).continuous.comp (continuous_secondQuantUnitary_phaseShift v)).const_smul Complex.I
    exact (ContinuousLinearMap.smulRightL ℝ (Vec d) (FockSpace (TransversePhotonSpace d))
      (EuclideanSpace.proj μ : Vec d →L[ℝ] ℝ)).continuous.comp hsm
  have hcd : ContDiff ℝ 1 (fun x : Vec d => secondQuantUnitary (phaseShiftUnitary x) v) := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x => (hder x).differentiableAt, ?_⟩
    have heq : fderiv ℝ (fun x : Vec d => secondQuantUnitary (phaseShiftUnitary x) v) = L :=
      funext fun x => (hder x).fderiv
    rw [heq]; exact hL_cont
  refine ⟨hcd, fun x μ => ?_⟩
  obtain ⟨hmem_p, happ_p⟩ := Pf_fockTruncBallProj d N R μ (secondQuantUnitary (phaseShiftUnitary x) v)
  have hmem : secondQuantUnitary (phaseShiftUnitary x) v ∈ (Pf d μ).toPMap.domain :=
    hcomm_proj x ▸ hmem_p
  refine ⟨hmem, ?_⟩
  rw [(hder x).fderiv, hL_apply]
  have hsum_std : ∑ ν : Fin d, ((((stdBasis μ) ν : ℝ) : ℂ) * Complex.I) •
        PfTrunc d N R ν (secondQuantUnitary (phaseShiftUnitary x) v) =
      Complex.I • PfTrunc d N R μ (secondQuantUnitary (phaseShiftUnitary x) v) := by
    rw [Finset.sum_eq_single μ]
    · simp [stdBasis]
    · intro ν _ hνμ; simp [stdBasis, hνμ]
    · intro hnot; exact absurd (Finset.mem_univ μ) hnot
  rw [hsum_std]
  congr 1
  have hsub : (⟨secondQuantUnitary (phaseShiftUnitary x) v, hmem⟩ : (Pf d μ).toPMap.domain) =
      ⟨fockTruncBallProj d N R (secondQuantUnitary (phaseShiftUnitary x) v), hmem_p⟩ :=
    Subtype.ext (hcomm_proj x).symm
  rw [hsub, happ_p]

open Classical in
/-- Action of `totalLLPUnitary d` on `momOpTensor d μ` applied to a pure tensor `u • v`
(`u ∈ C¹_c(ℝ^d; ℂ)`, `v ∈ ballCore d`):
`(totalLLPUnitary d (momOpTensor d μ (u • v))) P = (P_μ - P_{f, μ}) ((totalLLPUnitary d (u • v)) P)` a.e. -/
theorem totalLLPUnitary_momOpTensor_lpSmulVec {d : ℕ} {u : Vec d → ℂ}
    (hu : ContDiff ℝ 1 u) (hcs : HasCompactSupport u) (μ : Fin d)
    {v : FockSpace (TransversePhotonSpace d)} (hv : v ∈ ballCore d) :
    let hu2 : MemLp u 2 (volume : Measure (Vec d)) := hu.continuous.memLp_of_hasCompactSupport hcs
    let Φ := lpSmulVec (hu2.toLp u) v
    let hdom := (momOpVec_apply_lpSmulVec hu hcs μ v).1
    (∀ᵐ P : Vec d ∂volume,
      (totalLLPUnitary d Φ : Vec d → FockSpace (TransversePhotonSpace d)) P ∈ (Pf d μ).toPMap.domain) ∧
    ((totalLLPUnitary d ((momOpTensor d μ).toPMap ⟨Φ, hdom⟩) : Vec d → FockSpace (TransversePhotonSpace d)) =ᵐ[volume]
      fun P => ((P μ : ℝ) : ℂ) • (totalLLPUnitary d Φ : Vec d → FockSpace (TransversePhotonSpace d)) P -
        if h : (totalLLPUnitary d Φ : Vec d → FockSpace (TransversePhotonSpace d)) P ∈ (Pf d μ).toPMap.domain
        then (Pf d μ).toPMap ⟨(totalLLPUnitary d Φ : Vec d → FockSpace (TransversePhotonSpace d)) P, h⟩ else 0) := by
  classical
  intro hu2 Φ hdom
  obtain ⟨hU_cd, hU_der⟩ := hasFDerivAt_secondQuantUnitary_phaseShift_ballCore hv
  let F : Vec d → FockSpace (TransversePhotonSpace d) := fun x =>
    u x • secondQuantUnitary (phaseShiftUnitary x) v
  have hF_cd : ContDiff ℝ 1 F := hu.smul hU_cd
  have hF_cs : HasCompactSupport F :=
    HasCompactSupport.of_support_subset_isCompact hcs fun x hx => by
      rw [Function.mem_support] at hx
      by_contra hnot
      apply hx
      simp [F, image_eq_zero_of_notMem_tsupport hnot]
  have hF2 : MemLp F 2 (volume : Measure (Vec d)) := hF_cd.continuous.memLp_of_hasCompactSupport hF_cs
  have hdF2 : MemLp (fun x => fderiv ℝ F x (stdBasis μ)) 2 (volume : Measure (Vec d)) :=
    ((hF_cd.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((hF_cs.fderiv (𝕜 := ℝ)).comp_left
        (g := fun L : Vec d →L[ℝ] FockSpace (TransversePhotonSpace d) => L (stdBasis μ)) (by simp))
  have hUL_eq : leeLowPinesUnitary d Φ = hF2.toLp F := by
    apply Lp.ext
    filter_upwards [leeLowPinesUnitary_coeFn_ae Φ, lpSmulVec_coeFn_ae (hu2.toLp u) v,
      hu2.coeFn_toLp, hF2.coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, h2, h3, h4, map_smul]
  have hΦ_Pf : Φ ∈ (PfTensor d μ).toPMap.domain :=
    (liftConstOp_apply_lpSmulVec (Pf d μ) (hu2.toLp u) ⟨v, ballCore_le_Pf_domain d μ hv⟩).1
  have htot_Pf : totalLLPUnitary d Φ ∈ (PfTensor d μ).toPMap.domain := by
    have hconj := congrArg (fun S : SelfAdjointOperator (Lp _ 2 volume) => S.toPMap.domain)
      (PfTensor_conj_totalLLPUnitary d μ)
    have hmem : totalLLPUnitary d Φ ∈ ((PfTensor d μ).conjUnitary (totalLLPUnitary d)).toPMap.domain :=
      Submodule.mem_map.mpr ⟨Φ, hΦ_Pf, rfl⟩
    rwa [hconj] at hmem
  have htot_Pf_eq : (PfTensor d μ).toPMap ⟨totalLLPUnitary d Φ, htot_Pf⟩ =
      totalLLPUnitary d ((PfTensor d μ).toPMap ⟨Φ, hΦ_Pf⟩) := by
    have hconj := PfTensor_conj_totalLLPUnitary d μ
    have happ := conjUnitary_apply (totalLLPUnitary d) (PfTensor d μ).toPMap ⟨Φ, hΦ_Pf⟩
    have hgen : ∀ (S₁ S₂ : SelfAdjointOperator (Lp _ 2 volume)) (heq : S₁ = S₂)
        (ha : totalLLPUnitary d Φ ∈ S₁.toPMap.domain) (hb : totalLLPUnitary d Φ ∈ S₂.toPMap.domain),
        S₁.toPMap ⟨_, ha⟩ = S₂.toPMap ⟨_, hb⟩ := by rintro S _ rfl ha hb; rfl
    exact (hgen _ _ hconj _ _).symm.trans happ
  have hdu2 : MemLp (fun x => (-Complex.I) * fderiv ℝ u x (stdBasis μ)) 2 (volume : Measure (Vec d)) :=
    (((hu.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((hcs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℂ => L (stdBasis μ)) (by simp))).const_mul _
  have hmom_val : (momOpTensor d μ).toPMap ⟨Φ, hdom⟩ =
      lpSmulVec (hdu2.toLp (fun x => (-Complex.I) * fderiv ℝ u x (stdBasis μ))) v :=
    (momOpVec_apply_lpSmulVec hu hcs μ v).2
  have hPf_val : (PfTensor d μ).toPMap ⟨Φ, hΦ_Pf⟩ =
      lpSmulVec (hu2.toLp u) ((Pf d μ).toPMap ⟨v, ballCore_le_Pf_domain d μ hv⟩) :=
    (liftConstOp_apply_lpSmulVec (Pf d μ) (hu2.toLp u) ⟨v, ballCore_le_Pf_domain d μ hv⟩).2
  have hdF_split : (-Complex.I) • hdF2.toLp (fun x => fderiv ℝ F x (stdBasis μ)) =
      leeLowPinesUnitary d ((momOpTensor d μ).toPMap ⟨Φ, hdom⟩) +
      leeLowPinesUnitary d ((PfTensor d μ).toPMap ⟨Φ, hΦ_Pf⟩) := by
    have hmom_ae : (((momOpTensor d μ).toPMap ⟨Φ, hdom⟩ : Lp _ 2 volume) : Vec d → _) =ᵐ[volume]
        fun x => ((hdu2.toLp (fun y => (-Complex.I) * fderiv ℝ u y (stdBasis μ)) : Vec d → ℂ) x) • v := by
      rw [hmom_val]; exact lpSmulVec_coeFn_ae _ v
    have hPf_ae : (((PfTensor d μ).toPMap ⟨Φ, hΦ_Pf⟩ : Lp _ 2 volume) : Vec d → _) =ᵐ[volume]
        fun x => ((hu2.toLp u : Vec d → ℂ) x) • (Pf d μ).toPMap ⟨v, ballCore_le_Pf_domain d μ hv⟩ := by
      rw [hPf_val]; exact lpSmulVec_coeFn_ae _ _
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (-Complex.I) (hdF2.toLp _), hdF2.coeFn_toLp,
      Lp.coeFn_add (leeLowPinesUnitary d ((momOpTensor d μ).toPMap ⟨Φ, hdom⟩))
        (leeLowPinesUnitary d ((PfTensor d μ).toPMap ⟨Φ, hΦ_Pf⟩)),
      leeLowPinesUnitary_coeFn_ae ((momOpTensor d μ).toPMap ⟨Φ, hdom⟩),
      leeLowPinesUnitary_coeFn_ae ((PfTensor d μ).toPMap ⟨Φ, hΦ_Pf⟩),
      hmom_ae, hdu2.coeFn_toLp, hPf_ae, hu2.coeFn_toLp] with x h1 h2 h3 h4 h5 h6 h7 h8 h9
    simp only [Pi.smul_apply, Pi.add_apply] at h1 h3
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, map_smul, map_smul]
    have hprod : fderiv ℝ F x (stdBasis μ) =
        fderiv ℝ u x (stdBasis μ) • secondQuantUnitary (phaseShiftUnitary x) v +
        u x • fderiv ℝ (fun y : Vec d => secondQuantUnitary (phaseShiftUnitary y) v) x (stdBasis μ) := by
      have hfu := (hu.differentiable (by simp) x).hasFDerivAt
      have hfU := (hU_cd.differentiable (by simp) x).hasFDerivAt
      have hsm := hfu.smul hfU
      rw [show F = u • (fun y : Vec d => secondQuantUnitary (phaseShiftUnitary y) v) from rfl, hsm.fderiv]
      simp [add_comm]
    obtain ⟨hmem_Ux, hder_Ux⟩ := hU_der x μ
    have hPf_Ux : secondQuantUnitary (phaseShiftUnitary x)
          ((Pf d μ).toPMap ⟨v, ballCore_le_Pf_domain d μ hv⟩) =
        (Pf d μ).toPMap ⟨secondQuantUnitary (phaseShiftUnitary x) v, hmem_Ux⟩ := by
      have happ := conjUnitary_apply (secondQuantUnitary (phaseShiftUnitary x)) (Pf d μ).toPMap
        ⟨v, ballCore_le_Pf_domain d μ hv⟩
      have hgen : ∀ (S₁ S₂ : SelfAdjointOperator (FockSpace (TransversePhotonSpace d))) (heq : S₁ = S₂)
          (ha : secondQuantUnitary (phaseShiftUnitary x) v ∈ S₁.toPMap.domain)
          (hb : secondQuantUnitary (phaseShiftUnitary x) v ∈ S₂.toPMap.domain),
          S₁.toPMap ⟨_, ha⟩ = S₂.toPMap ⟨_, hb⟩ := by rintro S _ rfl ha hb; rfl
      exact happ.symm.trans (hgen _ _ (Pf_phaseShiftUnitary x μ) _ _)
    rw [hprod, hder_Ux, hPf_Ux, smul_add, smul_smul, smul_smul, smul_smul]
    congr 1
    rw [show (-Complex.I) * u x * Complex.I = u x by
      calc (-Complex.I) * u x * Complex.I = (-(Complex.I * Complex.I)) * u x := by ring
        _ = u x := by rw [Complex.I_mul_I]; ring]
  let gF : Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d)) :=
    physFourierVecₗᵢ d (FockSpace (TransversePhotonSpace d))
      (hdF2.toLp (fun x => fderiv ℝ F x (stdBasis μ)))
  have hFour : (gF : Vec d → FockSpace (TransversePhotonSpace d)) =ᵐ[volume]
      fun P => (Complex.I * (P μ : ℂ)) •
        (totalLLPUnitary d Φ : Vec d → FockSpace (TransversePhotonSpace d)) P := by
    have h1 := physFourierVecₗᵢ_partial_contDiff_ae hF_cd hF_cs μ hF2 hdF2
    have hF_tot : physFourierVecₗᵢ d (FockSpace (TransversePhotonSpace d)) (hF2.toLp F) =
        totalLLPUnitary d Φ := by
      rw [← hUL_eq]; rfl
    rwa [hF_tot] at h1
  have hFour_eq : (-Complex.I) • gF =
      totalLLPUnitary d ((momOpTensor d μ).toPMap ⟨Φ, hdom⟩) +
      (PfTensor d μ).toPMap ⟨totalLLPUnitary d Φ, htot_Pf⟩ := by
    have h1 : physFourierVecₗᵢ d (FockSpace (TransversePhotonSpace d))
        ((-Complex.I) • hdF2.toLp (fun x => fderiv ℝ F x (stdBasis μ))) =
        totalLLPUnitary d ((momOpTensor d μ).toPMap ⟨Φ, hdom⟩) +
        (PfTensor d μ).toPMap ⟨totalLLPUnitary d Φ, htot_Pf⟩ := by
      rw [hdF_split, map_add, htot_Pf_eq]; rfl
    rwa [map_smul] at h1
  have hFour_ae : (((-Complex.I) • gF : Lp _ 2 volume) : Vec d → _) =ᵐ[volume]
      fun P => (totalLLPUnitary d ((momOpTensor d μ).toPMap ⟨Φ, hdom⟩) : Vec d → _) P +
        ((PfTensor d μ).toPMap ⟨totalLLPUnitary d Φ, htot_Pf⟩ : Vec d → _) P := by
    rw [hFour_eq]
    exact Lp.coeFn_add _ _
  refine ⟨htot_Pf.1, ?_⟩
  have hPf_coe := directIntegralPMap_coeFn (fun _ : Vec d => Pf d μ)
    (⟨totalLLPUnitary d Φ, htot_Pf⟩ : (directIntegralPMap volume (fun _ : Vec d => Pf d μ)).domain)
  filter_upwards [hFour, Lp.coeFn_smul (-Complex.I) gF, hFour_ae, hPf_coe] with P h1 h2 h3 h4
  simp only [Pi.smul_apply] at h2
  have hlhs : ((P μ : ℝ) : ℂ) • (totalLLPUnitary d Φ : Vec d → FockSpace (TransversePhotonSpace d)) P =
      (totalLLPUnitary d ((momOpTensor d μ).toPMap ⟨Φ, hdom⟩) : Vec d → FockSpace (TransversePhotonSpace d)) P +
      (if h : (totalLLPUnitary d Φ : Vec d → FockSpace (TransversePhotonSpace d)) P ∈ (Pf d μ).toPMap.domain
        then (Pf d μ).toPMap ⟨(totalLLPUnitary d Φ : Vec d → FockSpace (TransversePhotonSpace d)) P, h⟩ else 0) := by
    have h5 : (-Complex.I) • ((Complex.I * (P μ : ℂ)) •
          (totalLLPUnitary d Φ : Vec d → FockSpace (TransversePhotonSpace d)) P) =
        ((P μ : ℝ) : ℂ) • (totalLLPUnitary d Φ : Vec d → FockSpace (TransversePhotonSpace d)) P := by
      rw [smul_smul, show (-Complex.I) * (Complex.I * (P μ : ℂ)) = (P μ : ℂ) by
        calc (-Complex.I) * (Complex.I * (P μ : ℂ)) = (-(Complex.I * Complex.I)) * (P μ : ℂ) := by ring
          _ = (P μ : ℂ) := by rw [Complex.I_mul_I]; ring]
    rw [← h5, ← h1, ← h2, h3]
    exact congrArg (_ + ·) h4
  exact eq_sub_of_add_eq hlhs.symm

private lemma mem_toSelfAdjointOperator_domain_of_inner {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {q : SemiboundedForm H} (hq : q.IsClosed) (hD : Dense (q.domain : Set H))
    {x w : H} (hx : x ∈ q.domain)
    (hw : ∀ y : q.domain, q.toSesq y ⟨x, hx⟩ = ⟪(y : H), w⟫_ℂ) :
    ∃ hdom : x ∈ (q.toSelfAdjointOperator hq hD).toPMap.domain,
      (q.toSelfAdjointOperator hq hD).toPMap ⟨x, hdom⟩ = w :=
  ⟨⟨hx, w, hw⟩, SemiboundedForm.associatedPMap_eq_of_inner hD ⟨x, ⟨hx, w, hw⟩⟩ hw⟩

private lemma mem_PfSq_of_Pf_twice {d : ℕ} {ψ : FockSpace (TransversePhotonSpace d)}
    (h1 : ∀ μ : Fin d, ψ ∈ (Pf d μ).toPMap.domain)
    (h2 : ∀ μ : Fin d, (Pf d μ).toPMap ⟨ψ, h1 μ⟩ ∈ (Pf d μ).toPMap.domain) :
    ∃ hdom : ψ ∈ (PfSq d).toPMap.domain,
      (PfSq d).toPMap ⟨ψ, hdom⟩ =
        ∑ μ : Fin d, (Pf d μ).toPMap ⟨(Pf d μ).toPMap ⟨ψ, h1 μ⟩, h2 μ⟩ := by
  have hq : ψ ∈ (pfSqForm d).domain := (mem_iInf_submodule _ _).mpr h1
  let w : FockSpace (TransversePhotonSpace d) :=
    ∑ μ : Fin d, (Pf d μ).toPMap ⟨(Pf d μ).toPMap ⟨ψ, h1 μ⟩, h2 μ⟩
  have hw : ∀ φ : (pfSqForm d).domain, (pfSqForm d).toSesq φ ⟨ψ, hq⟩ = ⟪(φ : FockSpace (TransversePhotonSpace d)), w⟫_ℂ := fun φ => by
    change ∑ μ : Fin d, ⟪(Pf d μ).toPMap ⟨φ.1, (mem_iInf_submodule _ _).mp φ.2 μ⟩,
        (Pf d μ).toPMap ⟨ψ, h1 μ⟩⟫_ℂ = ⟪φ.1, ∑ μ : Fin d, (Pf d μ).toPMap ⟨(Pf d μ).toPMap ⟨ψ, h1 μ⟩, h2 μ⟩⟫_ℂ
    rw [inner_sum]
    refine Finset.sum_congr rfl fun μ _ =>
      (Pf d μ).isSymmetric ⟨φ.1, (mem_iInf_submodule _ _).mp φ.2 μ⟩
        ⟨(Pf d μ).toPMap ⟨ψ, h1 μ⟩, h2 μ⟩
  exact mem_toSelfAdjointOperator_domain_of_inner (pfSqForm_isClosed d) (pfSqForm_dense_domain d) hq hw

private def freeOp_zeroCoupling (d : ℕ) : CouplingData d where
  formFactor := 0
  meas := aestronglyMeasurable_const
  sqrtOmega_memLp := by simp
  invSqrtOmega_memLp := by simp
  invOmega_memLp := by simp
  conj_neg := Eventually.of_forall fun _ => by simp

/-- Measurability of the free fiber operator family `P ↦ fiberFreeOp c κ hc hκ P`. -/
theorem fiberFreeOp_isMeasurableOperatorFamily {d : ℕ} (c κ : ℝ) (hc : 0 < c) (hκ : 0 < κ) :
    IsMeasurableOperatorFamily (volume : Measure (Vec d)) (fiberFreeOp c κ hc hκ) := by
  have heq : fiberFreeOp c κ hc hκ = fiberHamiltonian (freeOp_zeroCoupling d) c 0 κ hc hκ := by
    funext P
    apply SelfAdjointOperator.ext
    rw [(fiberHamiltonian_eq_sum (freeOp_zeroCoupling d) c 0 κ hc hκ P).1]
    refine LinearPMap.ext rfl fun ψ h1 h2 => ?_
    change (fiberFreeOp c κ hc hκ P).toPMap ⟨ψ, h1⟩ =
      (fiberFreeOp c κ hc hκ P).toPMap ⟨ψ, h2⟩ +
      fiberCrossOp (freeOp_zeroCoupling d) c 0 P ⟨ψ, h2⟩ +
      fiberQuadOp (freeOp_zeroCoupling d) c 0 ⟨ψ, h2⟩
    have hV1 : fiberCrossOp (freeOp_zeroCoupling d) c 0 P ⟨ψ, h2⟩ = 0 := by
      change -(((c * 0 : ℝ) : ℂ) • (_ : FockSpace (TransversePhotonSpace d))) = 0; simp
    have hV2 : fiberQuadOp (freeOp_zeroCoupling d) c 0 ⟨ψ, h2⟩ = 0 := by
      change (((c * 0 ^ 2 / 2 : ℝ) : ℂ) • (_ : FockSpace (TransversePhotonSpace d))) = 0; simp
    rw [hV1, hV2, add_zero, add_zero]
  rw [heq]
  exact fiberHamiltonian_isMeasurableOperatorFamily (freeOp_zeroCoupling d) c 0 κ hc hκ

private lemma shiftedPfSq_of_iterated_Pf {d : ℕ} (P : Vec d)
    (ψP : FockSpace (TransversePhotonSpace d))
    (vμ wμ : Fin d → FockSpace (TransversePhotonSpace d))
    (h1 : ∀ μ : Fin d, ψP ∈ (Pf d μ).toPMap.domain)
    (h2 : ∀ μ : Fin d, vμ μ ∈ (Pf d μ).toPMap.domain)
    (hv : ∀ μ : Fin d, vμ μ = ((P μ : ℝ) : ℂ) • ψP - (Pf d μ).toPMap ⟨ψP, h1 μ⟩)
    (hw : ∀ μ : Fin d, wμ μ = ((P μ : ℝ) : ℂ) • vμ μ - (Pf d μ).toPMap ⟨vμ μ, h2 μ⟩) :
    ∃ hPfSq : ψP ∈ (PfSq d).toPMap.domain,
      ∑ μ : Fin d, wμ μ = shiftedPfSqOp P ⟨ψP, mem_shiftedPfSqOp_domain P hPfSq⟩ := by
  have hP_Pf2 : ∀ μ : Fin d, (Pf d μ).toPMap ⟨ψP, h1 μ⟩ ∈ (Pf d μ).toPMap.domain := fun μ => by
    have hsub : (Pf d μ).toPMap ⟨ψP, h1 μ⟩ = ((P μ : ℝ) : ℂ) • ψP - vμ μ := by
      rw [hv μ]; abel
    rw [hsub]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (h1 μ)) (h2 μ)
  obtain ⟨hψP_PfSq, hPfSq_val⟩ := mem_PfSq_of_Pf_twice h1 hP_Pf2
  refine ⟨hψP_PfSq, ?_⟩
  have hterm : ∀ μ : Fin d,
      wμ μ = (((P μ ^ 2 : ℝ) : ℂ) • ψP) -
        (2 : ℂ) • (((P μ : ℝ) : ℂ) • (Pf d μ).toPMap ⟨ψP, h1 μ⟩) +
        (Pf d μ).toPMap ⟨(Pf d μ).toPMap ⟨ψP, h1 μ⟩, hP_Pf2 μ⟩ := fun μ => by
    have hPf_sub : (Pf d μ).toPMap ⟨vμ μ, h2 μ⟩ =
        ((P μ : ℝ) : ℂ) • (Pf d μ).toPMap ⟨ψP, h1 μ⟩ -
        (Pf d μ).toPMap ⟨(Pf d μ).toPMap ⟨ψP, h1 μ⟩, hP_Pf2 μ⟩ := by
      have hsub : (⟨vμ μ, h2 μ⟩ : (Pf d μ).toPMap.domain) =
          ((P μ : ℝ) : ℂ) • ⟨ψP, h1 μ⟩ - ⟨(Pf d μ).toPMap ⟨ψP, h1 μ⟩, hP_Pf2 μ⟩ :=
        Subtype.ext (hv μ)
      rw [hsub, (Pf d μ).toPMap.map_sub, (Pf d μ).toPMap.map_smul]
    rw [hw μ, hPf_sub, hv μ, smul_sub, smul_smul]
    have hsq : ((P μ : ℝ) : ℂ) * ((P μ : ℝ) : ℂ) = ((P μ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hsq, two_smul]
    abel
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.smul_sum, ← hPfSq_val]
  have hnormP : ∑ μ : Fin d, ((P μ ^ 2 : ℝ) : ℂ) = ((‖P‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun μ _ => by rw [Real.norm_eq_abs, sq_abs]
  rw [hnormP]
  rfl

private lemma conjUnitary_eq_of_core_span {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : H ≃ₗᵢ[ℂ] H) (H0 S₂ : SelfAdjointOperator H)
    {G : Set H} (hcore : H0.toPMap.HasCore (Submodule.span ℂ G))
    (hG : ∀ x ∈ G, ∃ (h1 : x ∈ H0.toPMap.domain) (h2 : U x ∈ S₂.toPMap.domain),
      S₂.toPMap ⟨U x, h2⟩ = U (H0.toPMap ⟨x, h1⟩)) :
    H0.conjUnitary U = S₂ := by
  let S₁ : SelfAdjointOperator H := H0.conjUnitary U
  let D : Submodule ℂ H := (Submodule.span ℂ G).map U.toLinearMap
  have hspan_act : ∀ Φ ∈ Submodule.span ℂ G,
      ∃ (h1 : Φ ∈ H0.toPMap.domain) (h2 : U Φ ∈ S₂.toPMap.domain),
        S₂.toPMap ⟨U Φ, h2⟩ = U (H0.toPMap ⟨Φ, h1⟩) := by
    intro Φ hΦ
    refine Submodule.span_induction hG ?_ ?_ ?_ hΦ
    · refine ⟨Submodule.zero_mem _, by rw [map_zero]; exact Submodule.zero_mem _, ?_⟩
      have h0 : (⟨0, Submodule.zero_mem _⟩ : H0.toPMap.domain) = 0 := rfl
      have h0' : (⟨U 0, by rw [map_zero]; exact Submodule.zero_mem _⟩ : S₂.toPMap.domain) = 0 :=
        Subtype.ext (map_zero U)
      rw [h0, h0', H0.toPMap.map_zero, S₂.toPMap.map_zero, map_zero]
    · rintro x y _ _ ⟨hx1, hx2, hxe⟩ ⟨hy1, hy2, hye⟩
      refine ⟨Submodule.add_mem _ hx1 hy1, by rw [map_add]; exact Submodule.add_mem _ hx2 hy2, ?_⟩
      have hsub1 : (⟨x + y, Submodule.add_mem _ hx1 hy1⟩ : H0.toPMap.domain) = ⟨x, hx1⟩ + ⟨y, hy1⟩ := rfl
      have hsub2 : (⟨U (x + y), by rw [map_add]; exact Submodule.add_mem _ hx2 hy2⟩ : S₂.toPMap.domain) =
          ⟨U x, hx2⟩ + ⟨U y, hy2⟩ := Subtype.ext (map_add U x y)
      rw [hsub1, hsub2, H0.toPMap.map_add, S₂.toPMap.map_add, map_add, hxe, hye]
    · rintro a x _ ⟨hx1, hx2, hxe⟩
      refine ⟨Submodule.smul_mem _ a hx1, by rw [map_smul]; exact Submodule.smul_mem _ a hx2, ?_⟩
      have hsub1 : (⟨a • x, Submodule.smul_mem _ a hx1⟩ : H0.toPMap.domain) = a • ⟨x, hx1⟩ := rfl
      have hsub2 : (⟨U (a • x), by rw [map_smul]; exact Submodule.smul_mem _ a hx2⟩ : S₂.toPMap.domain) =
          a • ⟨U x, hx2⟩ := Subtype.ext (map_smul U a x)
      rw [hsub1, hsub2, H0.toPMap.map_smul, S₂.toPMap.map_smul, map_smul, hxe]
  have hle_D : S₁.toPMap.domRestrict D ≤ S₂.toPMap := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨hD, _⟩
      rcases Submodule.mem_map.mp hD with ⟨Φ, hΦ, rfl⟩
      exact (hspan_act Φ hΦ).2.1
    · rintro ⟨x, hD, hS1⟩ y hy
      rcases Submodule.mem_map.mp hD with ⟨Φ, hΦ, hEq⟩
      have hx : x = U Φ := hEq.symm
      subst hx
      obtain ⟨h1, h2, heq⟩ := hspan_act Φ hΦ
      have hy_eq : y = ⟨U Φ, h2⟩ := Subtype.ext hy.symm
      have hS1_eq : (S₁.toPMap.domRestrict D) ⟨U Φ, hD, hS1⟩ = U (H0.toPMap ⟨Φ, h1⟩) := by
        change LinearPMap.conjUnitary U H0.toPMap ⟨U Φ, hS1⟩ = _
        have hsub : (⟨U Φ, hS1⟩ : (LinearPMap.conjUnitary U H0.toPMap).domain) =
            ⟨U Φ, conjUnitary_mem U H0.toPMap h1⟩ := Subtype.ext rfl
        rw [hsub, conjUnitary_apply U H0.toPMap ⟨Φ, h1⟩]
      rw [hy_eq, heq, hS1_eq]
  have hcore_S1 : S₁.toPMap.HasCore D := by
    have hleD : D ≤ S₁.toPMap.domain := Submodule.map_mono hcore.1
    have hcl_S1D : (S₁.toPMap.domRestrict D).IsClosable :=
      S₁.isClosed.isClosable.leIsClosable LinearPMap.domRestrict_le
    refine ⟨hleD, le_antisymm ?_ ?_⟩
    · have h1 := S₁.isClosed.isClosable.closure_mono
        (LinearPMap.domRestrict_le : S₁.toPMap.domRestrict D ≤ S₁.toPMap)
      have hcl_eq : S₁.toPMap.closure = S₁.toPMap :=
        LinearPMap.eq_of_eq_graph
          (S₁.isClosed.isClosable.graph_closure_eq_closure_graph.symm.trans
            S₁.isClosed.submodule_topologicalClosure_eq)
      rwa [hcl_eq] at h1
    · apply LinearPMap.le_of_le_graph
      rintro ⟨x, y⟩ hxy
      rw [LinearPMap.mem_graph_iff] at hxy
      obtain ⟨z, rfl, rfl⟩ := hxy
      rw [← hcl_S1D.graph_closure_eq_closure_graph]
      have hz_H0 : U.symm z.1 ∈ H0.toPMap.domain := by
        rcases Submodule.mem_map.mp z.2 with ⟨w, hw, hwz⟩
        have h1 : U.symm z.1 = w := by rw [← hwz]; exact U.symm_apply_apply w
        rwa [h1]
      have hz_val : S₁.toPMap z = U (H0.toPMap ⟨U.symm z.1, hz_H0⟩) := by
        have hsub : (⟨z.1, z.2⟩ : (LinearPMap.conjUnitary U H0.toPMap).domain) =
            ⟨U (U.symm z.1), conjUnitary_mem U H0.toPMap hz_H0⟩ :=
          Subtype.ext (U.apply_symm_apply z.1).symm
        change LinearPMap.conjUnitary U H0.toPMap ⟨z.1, z.2⟩ = _
        rw [hsub]
        exact conjUnitary_apply U H0.toPMap ⟨U.symm z.1, hz_H0⟩
      have hcl_H0 := H0.isClosed.isClosable.leIsClosable
        (LinearPMap.domRestrict_le : H0.toPMap.domRestrict (Submodule.span ℂ G) ≤ H0.toPMap)
      have hmem_gr : (U.symm z.1, H0.toPMap ⟨U.symm z.1, hz_H0⟩) ∈
          closure (((H0.toPMap.domRestrict (Submodule.span ℂ G)).graph : Set _)) := by
        rw [← Submodule.topologicalClosure_coe, hcl_H0.graph_closure_eq_closure_graph, hcore.2]
        change (U.symm z.1, H0.toPMap ⟨U.symm z.1, hz_H0⟩) ∈ H0.toPMap.graph
        rw [LinearPMap.mem_graph_iff]
        exact ⟨⟨U.symm z.1, hz_H0⟩, rfl, rfl⟩
      change (z.1, S₁.toPMap z) ∈ closure (((S₁.toPMap.domRestrict D).graph : Set _))
      rw [mem_closure_iff_seq_limit] at hmem_gr ⊢
      obtain ⟨p, hp_mem, hp_lim⟩ := hmem_gr
      refine ⟨fun n => (U (p n).1, U (p n).2), fun n => ?_, ?_⟩
      · have hpn := hp_mem n
        rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hpn ⊢
        obtain ⟨w, hw1, hw2⟩ := hpn
        refine ⟨⟨U w.1, Submodule.mem_map.mpr ⟨w.1, w.2.1, rfl⟩,
          conjUnitary_mem U H0.toPMap w.2.2⟩, congrArg U hw1, ?_⟩
        change LinearPMap.conjUnitary U H0.toPMap ⟨U w.1, conjUnitary_mem U H0.toPMap w.2.2⟩ = U (p n).2
        rw [conjUnitary_apply U H0.toPMap ⟨w.1, w.2.2⟩]
        exact congrArg U hw2
      · have hlim1 : Tendsto (fun n => U (p n).1) atTop (𝓝 z.1) := by
          simpa [Function.comp_def, U.apply_symm_apply] using (U.continuous.tendsto (U.symm z.1)).comp
            (continuous_fst.continuousAt.tendsto.comp hp_lim)
        have hlim2 : Tendsto (fun n => U (p n).2) atTop (𝓝 (S₁.toPMap z)) := by
          rw [hz_val]
          exact (U.continuous.tendsto _).comp (continuous_snd.continuousAt.tendsto.comp hp_lim)
        exact hlim1.prodMk_nhds hlim2
  have hS1_le_S2 : S₁.toPMap ≤ S₂.toPMap := by
    have hcl_eq : S₂.toPMap.closure = S₂.toPMap :=
      LinearPMap.eq_of_eq_graph
        (S₂.isClosed.isClosable.graph_closure_eq_closure_graph.symm.trans
          S₂.isClosed.submodule_topologicalClosure_eq)
    have h1 := S₂.isClosed.isClosable.closure_mono hle_D
    rw [hcore_S1.2, hcl_eq] at h1
    exact h1
  exact SelfAdjointOperator.ext
    (isSelfAdjoint_eq_of_isSelfAdjoint_of_le S₁.isSelfAdjoint S₂.isSelfAdjoint hS1_le_S2)

open Classical in
private lemma totalLLPUnitary_negLaplacianTensor_lpSmulVec {d : ℕ} {u : Vec d → ℂ}
    (hu : ContDiff ℝ ∞ u) (hcs : HasCompactSupport u)
    {v : FockSpace (TransversePhotonSpace d)} (hv : v ∈ ballCore d) :
    let U := totalLLPUnitary d
    let hu2 : MemLp u 2 (volume : Measure (Vec d)) := hu.continuous.memLp_of_hasCompactSupport hcs
    let Φ := lpSmulVec (hu2.toLp u) v
    ∃ hΦ_N : Φ ∈ (negLaplacianTensor d).toPMap.domain,
      ∀ᵐ P : Vec d ∂volume,
        (U Φ : Vec d → FockSpace (TransversePhotonSpace d)) P ∈ (PfSq d).toPMap.domain ∧
        (U ((negLaplacianTensor d).toPMap ⟨Φ, hΦ_N⟩) : Vec d → FockSpace (TransversePhotonSpace d)) P =
          if h : (U Φ : Vec d → FockSpace (TransversePhotonSpace d)) P ∈ (PfSq d).toPMap.domain
          then shiftedPfSqOp P ⟨(U Φ : Vec d → FockSpace (TransversePhotonSpace d)) P,
            mem_shiftedPfSqOp_domain P h⟩ else 0 := by
  classical
  intro U hu2 Φ
  obtain ⟨hdomN, hactN⟩ := negLaplacianVec_apply_lpSmulVec (hu.of_le (by simp)) hcs v
  refine ⟨hdomN, ?_⟩
  let uμ : Fin d → Vec d → ℂ := fun μ x => (-Complex.I) * fderiv ℝ u x (stdBasis μ)
  have huμ_cd : ∀ μ : Fin d, ContDiff ℝ 1 (uμ μ) := fun μ =>
    contDiff_const.mul ((ContinuousLinearMap.apply ℝ ℂ (stdBasis μ)).contDiff.comp
      (hu.fderiv_right (m := 1) (by simp)))
  have huμ_cs : ∀ μ : Fin d, HasCompactSupport (uμ μ) := fun μ =>
    ((hcs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℂ => L (stdBasis μ)) (by simp)).mul_left
  let huμ2 : ∀ μ : Fin d, MemLp (uμ μ) 2 (volume : Measure (Vec d)) := fun μ =>
    (huμ_cd μ).continuous.memLp_of_hasCompactSupport (huμ_cs μ)
  let Φμ : Fin d → Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d)) :=
    fun μ => lpSmulVec ((huμ2 μ).toLp (uμ μ)) v
  let hdom2 : ∀ μ : Fin d, Φμ μ ∈ (momOpTensor d μ).toPMap.domain := fun μ =>
    (momOpVec_apply_lpSmulVec (huμ_cd μ) (huμ_cs μ) μ v).1
  let d2u : Fin d → Vec d → ℂ := fun μ x => -fderiv ℝ (fun y => fderiv ℝ u y (stdBasis μ)) x (stdBasis μ)
  have hd2u2 : ∀ μ : Fin d, MemLp (d2u μ) 2 (volume : Measure (Vec d)) := fun μ =>
    ((((ContinuousLinearMap.apply ℝ ℂ (stdBasis μ)).contDiff.comp
      (hu.fderiv_right (m := 1) (by simp))).continuous_fderiv (by simp)).clm_apply
        continuous_const).memLp_of_hasCompactSupport
      ((((hcs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℂ => L (stdBasis μ)) (by simp)).fderiv
        (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℂ => L (stdBasis μ)) (by simp)) |>.neg
  have hμ_id : ∀ μ : Fin d, ∀ᵐ P : Vec d ∂volume,
      (U Φ : Vec d → FockSpace (TransversePhotonSpace d)) P ∈ (Pf d μ).toPMap.domain ∧
      (U (Φμ μ) : Vec d → FockSpace (TransversePhotonSpace d)) P ∈ (Pf d μ).toPMap.domain ∧
      (U ((momOpTensor d μ).toPMap ⟨Φμ μ, hdom2 μ⟩) : Vec d → FockSpace (TransversePhotonSpace d)) P =
        ((P μ : ℝ) : ℂ) • (U (Φμ μ) : Vec d → FockSpace (TransversePhotonSpace d)) P -
          (if h : (U (Φμ μ) : Vec d → FockSpace (TransversePhotonSpace d)) P ∈ (Pf d μ).toPMap.domain
            then (Pf d μ).toPMap ⟨(U (Φμ μ) : Vec d → FockSpace (TransversePhotonSpace d)) P, h⟩ else 0) ∧
      (U (Φμ μ) : Vec d → FockSpace (TransversePhotonSpace d)) P =
        ((P μ : ℝ) : ℂ) • (U Φ : Vec d → FockSpace (TransversePhotonSpace d)) P -
          (if h : (U Φ : Vec d → FockSpace (TransversePhotonSpace d)) P ∈ (Pf d μ).toPMap.domain
            then (Pf d μ).toPMap ⟨(U Φ : Vec d → FockSpace (TransversePhotonSpace d)) P, h⟩ else 0) := by
    intro μ
    obtain ⟨h1a, h1b⟩ := totalLLPUnitary_momOpTensor_lpSmulVec (hu.of_le (by simp)) hcs μ hv
    obtain ⟨h2a, h2b⟩ := totalLLPUnitary_momOpTensor_lpSmulVec (huμ_cd μ) (huμ_cs μ) μ hv
    have hΦμ_eq : (momOpTensor d μ).toPMap ⟨Φ, (momOpVec_apply_lpSmulVec (hu.of_le (by simp)) hcs μ v).1⟩ = Φμ μ :=
      (momOpVec_apply_lpSmulVec (hu.of_le (by simp)) hcs μ v).2
    filter_upwards [h1a, h1b, h2a, h2b] with P ha1 hb1 ha2 hb2
    refine ⟨ha1, ha2, hb2, ?_⟩
    dsimp only [U, Φ] at hb1 ⊢
    rwa [hΦμ_eq] at hb1
  have hall_μ := ae_all_iff.mpr hμ_id
  have hlap_eq : (negLaplacianTensor d).toPMap ⟨Φ, hdomN⟩ =
      ∑ μ : Fin d, (momOpTensor d μ).toPMap ⟨Φμ μ, hdom2 μ⟩ := by
    dsimp only [negLaplacianTensor]
    rw [hactN]
    have hterm_eq : ∀ μ : Fin d,
        (momOpTensor d μ).toPMap ⟨Φμ μ, hdom2 μ⟩ = lpSmulVec ((hd2u2 μ).toLp (d2u μ)) v := fun μ => by
      dsimp only [momOpTensor, Φμ, hdom2]
      rw [(momOpVec_apply_lpSmulVec (huμ_cd μ) (huμ_cs μ) μ v).2]
      congr 1
      apply Lp.ext
      filter_upwards [MemLp.coeFn_toLp (f := fun x => (-Complex.I) * fderiv ℝ (uμ μ) x (stdBasis μ)) _,
        (hd2u2 μ).coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2]
      have h1 : HasFDerivAt (uμ μ)
          ((-Complex.I) • fderiv ℝ (fun y : Vec d => fderiv ℝ u y (stdBasis μ)) x) x :=
        (((ContinuousLinearMap.apply ℝ ℂ (stdBasis μ)).contDiff.comp
          (hu.fderiv_right (m := 1) (by simp))).differentiable (by simp) x).hasFDerivAt.const_smul (-Complex.I)
      rw [h1.fderiv, smul_apply, smul_eq_mul, ← mul_assoc]
      have hI : (-Complex.I) * (-Complex.I) = -1 := by rw [neg_mul_neg, Complex.I_mul_I]
      rw [hI, neg_one_mul]
    have hsum_lp : ∀ (s : Finset (Fin d)) (g : Fin d → Lp ℂ 2 (volume : Measure (Vec d))),
        ∑ μ ∈ s, lpSmulVec (g μ) v = lpSmulVec (∑ μ ∈ s, g μ) v := by
      intro s g
      induction s using Finset.cons_induction with
      | empty => simp [lpSmulVec_zero_left]
      | cons a t hat ih => rw [Finset.sum_cons, Finset.sum_cons, ih, lpSmulVec_add_left]
    simp_rw [hterm_eq]
    rw [hsum_lp]
    congr 1
    apply Lp.ext
    have hfin_ae : ∀ (s : Finset (Fin d)) (g : Fin d → Lp ℂ 2 (volume : Measure (Vec d))),
        ((∑ μ ∈ s, g μ : Lp ℂ 2 volume) : Vec d → ℂ) =ᵐ[volume] fun x => ∑ μ ∈ s, (g μ : Vec d → ℂ) x := by
      intro s g
      induction s using Finset.cons_induction with
      | empty =>
        filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Vec d))] with x hx
        simp only [Finset.sum_empty]; exact hx
      | cons a t hat ih =>
        filter_upwards [Lp.coeFn_add (g a) (∑ μ ∈ t, g μ), ih] with x h1 h2
        rw [Finset.sum_cons, Finset.sum_cons, h1, Pi.add_apply, h2]
    have hmem_all : ∀ᵐ x : Vec d ∂volume, ∀ μ : Fin d,
        (((hd2u2 μ).toLp (d2u μ) : Lp ℂ 2 volume) : Vec d → ℂ) x = d2u μ x :=
      ae_all_iff.mpr fun μ => (hd2u2 μ).coeFn_toLp
    filter_upwards [MemLp.coeFn_toLp (f := fun x => -laplacianC u x) _,
      hfin_ae Finset.univ (fun μ => (hd2u2 μ).toLp (d2u μ)), hmem_all]
      with x h1 h2 h3
    rw [h1, h2]
    simp_rw [h3]
    simp [laplacianC, d2u]
  have hU_lap_sum : U ((negLaplacianTensor d).toPMap ⟨Φ, hdomN⟩) =
      ∑ μ : Fin d, U ((momOpTensor d μ).toPMap ⟨Φμ μ, hdom2 μ⟩) := by
    rw [hlap_eq, map_sum]
  have hsum_ae : ∀ (s : Finset (Fin d)) (g : Fin d → Lp (FockSpace (TransversePhotonSpace d)) 2 volume),
      ((∑ μ ∈ s, g μ : Lp _ 2 volume) : Vec d → _) =ᵐ[volume] fun P => ∑ μ ∈ s, (g μ : Vec d → _) P := by
    intro s g
    induction s using Finset.cons_induction with
    | empty =>
      filter_upwards [Lp.coeFn_zero (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d))]
        with P hP
      simp only [Finset.sum_empty]; exact hP
    | cons a t hat ih =>
      filter_upwards [Lp.coeFn_add (g a) (∑ μ ∈ t, g μ), ih] with P h1 h2
      rw [Finset.sum_cons, Finset.sum_cons, h1, Pi.add_apply, h2]
  have hU_lap_ae : (U ((negLaplacianTensor d).toPMap ⟨Φ, hdomN⟩) : Vec d → _) =ᵐ[volume]
      fun P => ∑ μ : Fin d, (U ((momOpTensor d μ).toPMap ⟨Φμ μ, hdom2 μ⟩) : Vec d → _) P := by
    rw [hU_lap_sum]
    exact hsum_ae Finset.univ (fun μ => U ((momOpTensor d μ).toPMap ⟨Φμ μ, hdom2 μ⟩))
  filter_upwards [hall_μ, hU_lap_ae] with P hP hsumP
  obtain ⟨hψP_PfSq, hPfSq_eq⟩ := shiftedPfSq_of_iterated_Pf P
    ((U Φ : Vec d → FockSpace (TransversePhotonSpace d)) P)
    (fun μ => (U (Φμ μ) : Vec d → FockSpace (TransversePhotonSpace d)) P)
    (fun μ => (U ((momOpTensor d μ).toPMap ⟨Φμ μ, hdom2 μ⟩) : Vec d → FockSpace (TransversePhotonSpace d)) P)
    (fun μ => (hP μ).1)
    (fun μ => (hP μ).2.1)
    (fun μ => by have h := (hP μ).2.2.2; simp only [(hP μ).1, ↓reduceDIte] at h; exact h)
    (fun μ => by have h := (hP μ).2.2.1; simp only [(hP μ).2.1, ↓reduceDIte] at h; exact h)
  refine ⟨hψP_PfSq, ?_⟩
  simp only [hψP_PfSq, ↓reduceDIte]
  exact hsumP.trans hPfSq_eq

private lemma freeCombinedOp_conj_totalLLPUnitary_lpSmulVec {d : ℕ} (c κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) (φ : smoothCompactLp d) (v : ballCore d) :
    let U := totalLLPUnitary d
    let H0 := freeCombinedOp d (a := c / 2) (b := κ ^ 2) (sq_pos_of_pos hκ) (Hf d)
    let S₂ := directIntegralOp (volume : Measure (Vec d)) (fiberFreeOp c κ hc hκ)
      (fiberFreeOp_isMeasurableOperatorFamily c κ hc hκ)
    ∃ (h1 : lpSmulVec φ.1 v.1 ∈ H0.toPMap.domain)
      (h2 : U (lpSmulVec φ.1 v.1) ∈ S₂.toPMap.domain),
      S₂.toPMap ⟨U (lpSmulVec φ.1 v.1), h2⟩ = U (H0.toPMap ⟨lpSmulVec φ.1 v.1, h1⟩) := by
  classical
  intro U H0 S₂
  rcases φ with ⟨_, u, hu, hcs, rfl⟩
  rcases v with ⟨v, hv⟩
  let hu2 : MemLp u 2 (volume : Measure (Vec d)) := hu.continuous.memLp_of_hasCompactSupport hcs
  let Φ := lpSmulVec (hu2.toLp u) v
  have hΦ_core : Φ ∈ tensorCore d (ballCore d) :=
    Submodule.subset_span ⟨⟨hu2.toLp u, u, hu, hcs, rfl⟩, ⟨v, hv⟩, rfl⟩
  have hΦ_H0 : Φ ∈ H0.toPMap.domain :=
    tensorCore_le_freeCombinedOp_domain d (by positivity : 0 < c / 2) (sq_pos_of_pos hκ)
      (Hf_isSemiboundedBelow_zero d) (ballCore_le_Hf_domain d) hΦ_core
  have hΦ_N : Φ ∈ (negLaplacianTensor d).toPMap.domain :=
    ((SetLike.ext_iff.mp (freeCombinedOp_domain_eq d (by positivity : 0 < c / 2)
      (sq_pos_of_pos hκ) (Hf_isSemiboundedBelow_zero d)) Φ).mp hΦ_H0).1
  have hΦ_Hf : Φ ∈ (HfTensor d).toPMap.domain :=
    ((SetLike.ext_iff.mp (freeCombinedOp_domain_eq d (by positivity : 0 < c / 2)
      (sq_pos_of_pos hκ) (Hf_isSemiboundedBelow_zero d)) Φ).mp hΦ_H0).2
  have hH0_act : H0.toPMap ⟨Φ, hΦ_H0⟩ =
      ((c / 2 : ℝ) : ℂ) • (negLaplacianTensor d).toPMap ⟨Φ, hΦ_N⟩ +
      ((κ ^ 2 : ℝ) : ℂ) • (HfTensor d).toPMap ⟨Φ, hΦ_Hf⟩ :=
    freeCombinedOp_apply d (by positivity : 0 < c / 2) (sq_pos_of_pos hκ)
      (Hf_isSemiboundedBelow_zero d) ⟨Φ, hΦ_H0⟩
  have hUΦ_Hf : U Φ ∈ (HfTensor d).toPMap.domain := by
    have hconj := congrArg (fun S : SelfAdjointOperator (Lp _ 2 volume) => S.toPMap.domain)
      (HfTensor_conj_totalLLPUnitary d)
    have hm : U Φ ∈ ((HfTensor d).conjUnitary U).toPMap.domain := Submodule.mem_map.mpr ⟨Φ, hΦ_Hf, rfl⟩
    rwa [hconj] at hm
  have hU_Hf_eq : U ((HfTensor d).toPMap ⟨Φ, hΦ_Hf⟩) = (HfTensor d).toPMap ⟨U Φ, hUΦ_Hf⟩ := by
    have happ := conjUnitary_apply U (HfTensor d).toPMap ⟨Φ, hΦ_Hf⟩
    have hgen : ∀ (A B : SelfAdjointOperator (Lp _ 2 volume)) (heq : A = B)
        (ha : U Φ ∈ A.toPMap.domain) (hb : U Φ ∈ B.toPMap.domain),
        A.toPMap ⟨_, ha⟩ = B.toPMap ⟨_, hb⟩ := by rintro A _ rfl ha hb; rfl
    exact happ.symm.trans (hgen _ _ (HfTensor_conj_totalLLPUnitary d) _ _)
  obtain ⟨hΦ_N', hUΦ_PfSq_ae⟩ := totalLLPUnitary_negLaplacianTensor_lpSmulVec hu hcs hv
  have hUΦ_S2_ae : ∀ᵐ P : Vec d ∂volume,
      (U Φ : Vec d → FockSpace (TransversePhotonSpace d)) P ∈ (fiberFreeOp c κ hc hκ P).toPMap.domain := by
    filter_upwards [hUΦ_Hf.1, hUΦ_PfSq_ae] with P hHfP hPfSqP
    exact mem_fiberFreeOp_domain hHfP hPfSqP.1
  have hUΦ_S2_val : (fun P : Vec d =>
      if h : (U Φ : Vec d → FockSpace (TransversePhotonSpace d)) P ∈ (fiberFreeOp c κ hc hκ P).toPMap.domain
      then (fiberFreeOp c κ hc hκ P).toPMap ⟨(U Φ : Vec d → FockSpace (TransversePhotonSpace d)) P, h⟩ else 0) =ᵐ[volume]
      (U (H0.toPMap ⟨Φ, hΦ_H0⟩) : Vec d → FockSpace (TransversePhotonSpace d)) := by
    let wN : Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d)) :=
      U ((negLaplacianTensor d).toPMap ⟨Φ, hΦ_N'⟩)
    let wH : Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d)) :=
      (HfTensor d).toPMap ⟨U Φ, hUΦ_Hf⟩
    have hUH0 : U (H0.toPMap ⟨Φ, hΦ_H0⟩) =
        ((c / 2 : ℝ) : ℂ) • wN + ((κ ^ 2 : ℝ) : ℂ) • wH := by
      dsimp only [wN, wH]
      have hNsub : (⟨Φ, hΦ_N⟩ : (negLaplacianTensor d).toPMap.domain) = ⟨Φ, hΦ_N'⟩ := Subtype.ext rfl
      rw [hH0_act, hNsub, map_add, map_smul, map_smul, hU_Hf_eq]
    have hUH0_ae : (U (H0.toPMap ⟨Φ, hΦ_H0⟩) : Vec d → FockSpace (TransversePhotonSpace d)) =ᵐ[volume]
        fun P => (((c / 2 : ℝ) : ℂ) • wN : Vec d → _) P + (((κ ^ 2 : ℝ) : ℂ) • wH : Vec d → _) P := by
      rw [hUH0]
      exact Lp.coeFn_add _ _
    have hHf_coe : (wH : Vec d → FockSpace (TransversePhotonSpace d)) =ᵐ[volume]
        fun P => if h : (U Φ : Vec d → FockSpace (TransversePhotonSpace d)) P ∈ (Hf d).toPMap.domain
          then (Hf d).toPMap ⟨(U Φ : Vec d → FockSpace (TransversePhotonSpace d)) P, h⟩ else 0 :=
      directIntegralPMap_coeFn (fun _ : Vec d => Hf d)
        (⟨U Φ, hUΦ_Hf⟩ : (directIntegralPMap volume (fun _ : Vec d => Hf d)).domain)
    filter_upwards [hUΦ_S2_ae, hUΦ_Hf.1, hUΦ_PfSq_ae, hUH0_ae,
      Lp.coeFn_smul ((c / 2 : ℝ) : ℂ) wN,
      Lp.coeFn_smul ((κ ^ 2 : ℝ) : ℂ) wH,
      hHf_coe] with P hS2P hHfP hPfSqP hadd hsm1 hsm2 hHfval
    simp only [Pi.smul_apply] at hsm1 hsm2
    simp only [hS2P, ↓reduceDIte]
    have hHfP_val : (wH : Vec d → FockSpace (TransversePhotonSpace d)) P =
        (Hf d).toPMap ⟨(U Φ : Vec d → FockSpace (TransversePhotonSpace d)) P, hHfP⟩ := by
      simpa only [hHfP, ↓reduceDIte] using hHfval
    have hNP_val : (wN : Vec d → FockSpace (TransversePhotonSpace d)) P =
        shiftedPfSqOp P ⟨(U Φ : Vec d → FockSpace (TransversePhotonSpace d)) P,
          mem_shiftedPfSqOp_domain P hPfSqP.1⟩ := by
      have h := hPfSqP.2
      simp only [hPfSqP.1, ↓reduceDIte] at h
      exact h
    have hR_eq : (U (H0.toPMap ⟨Φ, hΦ_H0⟩) : Vec d → FockSpace (TransversePhotonSpace d)) P =
        ((c / 2 : ℝ) : ℂ) • shiftedPfSqOp P ⟨(U Φ : Vec d → FockSpace (TransversePhotonSpace d)) P,
          mem_shiftedPfSqOp_domain P hPfSqP.1⟩ +
        ((κ ^ 2 : ℝ) : ℂ) • (Hf d).toPMap ⟨(U Φ : Vec d → FockSpace (TransversePhotonSpace d)) P, hHfP⟩ := by
      calc (U (H0.toPMap ⟨Φ, hΦ_H0⟩) : Vec d → FockSpace (TransversePhotonSpace d)) P
          = (((c / 2 : ℝ) : ℂ) • wN : Vec d → _) P + (((κ ^ 2 : ℝ) : ℂ) • wH : Vec d → _) P := hadd
        _ = ((c / 2 : ℝ) : ℂ) • (wN : Vec d → _) P + ((κ ^ 2 : ℝ) : ℂ) • (wH : Vec d → _) P :=
            congrArg₂ (· + ·) hsm1 hsm2
        _ = _ := congrArg₂ (· + ·) (congrArg _ hNP_val) (congrArg _ hHfP_val)
    rw [hR_eq]
    change ((κ ^ 2 : ℝ) : ℂ) • (Hf d).toPMap ⟨_, hHfP⟩ +
      ((c / 2 : ℝ) : ℂ) • shiftedPfSqOp P ⟨_, mem_shiftedPfSqOp_domain P hPfSqP.1⟩ = _
    rw [add_comm]
  have hUΦ_S2 : U Φ ∈ S₂.toPMap.domain :=
    ⟨hUΦ_S2_ae, (Lp.memLp (U (H0.toPMap ⟨Φ, hΦ_H0⟩))).ae_eq hUΦ_S2_val.symm⟩
  refine ⟨hΦ_H0, hUΦ_S2, ?_⟩
  apply Lp.ext
  filter_upwards [directIntegralPMap_coeFn (fiberFreeOp c κ hc hκ) ⟨U Φ, hUΦ_S2⟩, hUΦ_S2_val]
    with P h1 h2
  exact h1.trans h2

/-- **Exact Lee–Low–Pines Fiber Diagonalization of the Free Combined Hamiltonian**:
`totalLLPUnitary d ((c/2)(-Δ ⊗ I) + κ²(I ⊗ H_f)) (totalLLPUnitary d)⁻¹ = ∫^⊕ fiberFreeOp c κ P dP`. -/
theorem freeCombinedOp_conj_totalLLPUnitary {d : ℕ} (c κ : ℝ) (hc : 0 < c) (hκ : 0 < κ) :
    SelfAdjointOperator.conjUnitary (totalLLPUnitary d)
        (freeCombinedOp d (a := c / 2) (b := κ ^ 2) (sq_pos_of_pos hκ) (Hf d)) =
      directIntegralOp (volume : Measure (Vec d)) (fiberFreeOp c κ hc hκ)
        (fiberFreeOp_isMeasurableOperatorFamily c κ hc hκ) :=
  conjUnitary_eq_of_core_span (totalLLPUnitary d)
    (freeCombinedOp d (a := c / 2) (b := κ ^ 2) (sq_pos_of_pos hκ) (Hf d))
    (directIntegralOp (volume : Measure (Vec d)) (fiberFreeOp c κ hc hκ)
      (fiberFreeOp_isMeasurableOperatorFamily c κ hc hκ))
    (freeCombinedOp_hasCore d (by positivity : 0 < c / 2) (sq_pos_of_pos hκ)
      (Hf_isSemiboundedBelow_zero d) (Hf_hasCore_ballCore d))
    (by rintro _ ⟨φ, v, rfl⟩; exact freeCombinedOp_conj_totalLLPUnitary_lpSmulVec c κ hc hκ φ v)

end LeeLowPines

/-! ### 3. Full-Space Minimal-Coupling Form and Hamiltonian -/

section FullHamiltonian

lemma HfTensor_form_isCoerciveShift_one (d : ℕ) :
    ((HfTensor d).form (HfTensor_bddBelow d)).IsCoerciveShift 1 := fun Φ => by
  have hnn := HfTensor_form_eval_nonneg Φ
  linarith

private lemma semiboundedForm_eval_eq_of_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {q₁ q₂ : SemiboundedForm H} (h : q₁ = q₂)
    {x : H} (hx₁ : x ∈ q₁.domain) (hx₂ : x ∈ q₂.domain) :
    q₁.eval ⟨x, hx₁⟩ = q₂.eval ⟨x, hx₂⟩ := by
  subst h; rfl

private lemma norm_sq_add_two_le {E : Type*} [NormedAddCommGroup E] (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have htr : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
  have hsq : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
    sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr htr
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

private lemma norm_sq_sub_two_le {E : Type*} [NormedAddCommGroup E] (x y : E) :
    ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := norm_sq_add_two_le x (-y)
  simpa [sub_eq_add_neg, norm_neg] using h

private lemma fieldOp_eq_of_eq' {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] {f g : ℌ} (h : f = g) {ψ φ : FockSpace ℌ} (hψ : ψ = φ)
    (h1 : ψ ∈ createDomain f) (h2 : φ ∈ createDomain g) :
    fieldOp f ⟨ψ, h1⟩ = fieldOp g ⟨φ, h2⟩ := by
  subst h; subst hψ; rfl

private lemma linearPMap_map_add_of_eq {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] (T : E →ₗ.[ℂ] F) {x y z : E} (h : z = x + y)
    (hx : x ∈ T.domain) (hy : y ∈ T.domain) (hz : z ∈ T.domain) :
    T ⟨z, hz⟩ = T ⟨x, hx⟩ + T ⟨y, hy⟩ := by
  have hsub : (⟨z, hz⟩ : T.domain) = ⟨x, hx⟩ + ⟨y, hy⟩ := Subtype.ext h
  rw [hsub, T.map_add]

private lemma linearPMap_map_smul_of_eq {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] (T : E →ₗ.[ℂ] F) (c : ℂ) {x z : E} (h : z = c • x)
    (hx : x ∈ T.domain) (hz : z ∈ T.domain) :
    T ⟨z, hz⟩ = c • T ⟨x, hx⟩ := by
  have hsub : (⟨z, hz⟩ : T.domain) = c • ⟨x, hx⟩ := Subtype.ext h
  rw [hsub, T.map_smul]

private lemma linearPMap_map_sub_of_eq {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] (T : E →ₗ.[ℂ] F) {x y z : E} (h : z = x - y)
    (hx : x ∈ T.domain) (hy : y ∈ T.domain) (hz : z ∈ T.domain) :
    T ⟨z, hz⟩ = T ⟨x, hx⟩ - T ⟨y, hy⟩ := by
  have hsub : (⟨z, hz⟩ : T.domain) = ⟨x, hx⟩ - ⟨y, hy⟩ := Subtype.ext h
  rw [hsub, T.map_sub]

/-- Polymorphic bounded square-root resolvent `(T + 1)^{-1/2}` of a self-adjoint operator `T`. -/
private def sqrtResolventOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : SelfAdjointOperator H) : H →L[ℂ] H :=
  CFC.sqrt (resolvent T.toPMap ((-1 : ℝ) : ℂ))

private lemma sqrtResolvent_injective' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : SelfAdjointOperator H}
    (h0 : T.toPMap.IsSemiboundedBelow 0) :
    Function.Injective (sqrtResolventOp T : H →L[ℂ] H) := by
  set R := resolvent T.toPMap ((-1 : ℝ) : ℂ)
  have hres : ((-1 : ℝ) : ℂ) ∈ operatorResolventSet T.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint h0 (by norm_num)).1
  have hsq : CFC.sqrt R * CFC.sqrt R = R :=
    CFC.sqrt_mul_sqrt_self R (resolvent_real_nonneg T.isSelfAdjoint h0 (by norm_num))
  intro u v huv
  apply resolvent_real_injective hres
  have hmul : (CFC.sqrt R * CFC.sqrt R) u = (CFC.sqrt R * CFC.sqrt R) v := by
    change sqrtResolventOp T (sqrtResolventOp T u) = sqrtResolventOp T (sqrtResolventOp T v)
    rw [huv]
  rwa [hsq] at hmul

private lemma sqrtResolvent_form_eval_add_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : SelfAdjointOperator H)
    (h0 : T.toPMap.IsSemiboundedBelow 0) (w : H) :
    ∃ hmem : sqrtResolventOp T w ∈ (T.form ⟨0, h0⟩).domain,
      (T.form ⟨0, h0⟩).eval ⟨sqrtResolventOp T w, hmem⟩ +
        ‖sqrtResolventOp T w‖ ^ 2 = ‖w‖ ^ 2 := by
  set R := resolvent T.toPMap ((-1 : ℝ) : ℂ)
  set S := CFC.sqrt R
  set B := cfc (fun r : ℝ => Real.sqrt (1 - r)) R
  have hmem : S w ∈ (T.form ⟨0, h0⟩).domain := by
    rw [← sqrtOp_domain_eq_form_domain T h0]; exact ⟨w, rfl⟩
  refine ⟨hmem, ?_⟩
  have hres : ((-1 : ℝ) : ℂ) ∈ operatorResolventSet T.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint h0 (by norm_num)).1
  have hRsa : IsSelfAdjoint R := resolvent_real_isSelfAdjoint T.isSelfAdjoint hres
  have hRnn : 0 ≤ R := resolvent_real_nonneg T.isSelfAdjoint h0 (by norm_num)
  have hSsa : IsSelfAdjoint S := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg R)
  have hBsa : IsSelfAdjoint B := isSelfAdjoint_cfc_real _
  have hspec : spectrum ℝ R ⊆ Set.Icc 0 1 := spectrum_resolvent_neg_one_subset_Icc h0
  have hBB : B * B = 1 - R := by
    rw [← cfc_mul (fun r : ℝ => Real.sqrt (1 - r)) (fun r : ℝ => Real.sqrt (1 - r)) R
      (by fun_prop) (by fun_prop)]
    have hcongr : cfc (fun r : ℝ => Real.sqrt (1 - r) * Real.sqrt (1 - r)) R =
        cfc (fun r : ℝ => (1 : ℝ) - r) R :=
      cfc_congr fun r hr => Real.mul_self_sqrt (by linarith [(hspec hr).2])
    rw [hcongr, cfc_sub (fun _ => (1 : ℝ)) (fun r => r) R continuousOn_const continuousOn_id,
      cfc_const_one ℝ R, cfc_id' ℝ R]
  have hBBSS : B * B + S * S = 1 := by
    rw [hBB, CFC.sqrt_mul_sqrt_self R hRnn, sub_add_cancel]
  have hform_eq : (T.form ⟨0, h0⟩).eval ⟨S w, hmem⟩ = ‖B w‖ ^ 2 := by
    have h1 := norm_sqrtOp_sq_eq_form_eval T h0 ⟨S w, ⟨w, rfl⟩⟩
    have h2 : (sqrtOp T h0).toPMap ⟨S w, ⟨w, rfl⟩⟩ = B w := sqrtOp_apply_sqrtResolvent T h0 w
    rw [h2] at h1
    exact h1.symm
  change (T.form ⟨0, h0⟩).eval ⟨S w, hmem⟩ + ‖S w‖ ^ 2 = ‖w‖ ^ 2
  rw [hform_eq]
  have hB_sq : (⟪B w, B w⟫_ℂ).re = ‖B w‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (B w)
  have hS_sq : (⟪S w, S w⟫_ℂ).re = ‖S w‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (S w)
  have hw_sq : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) w
  rw [← hB_sq, ← hS_sq, ← Complex.add_re]
  have h1 : ⟪B w, B w⟫_ℂ = ⟪w, (B * B) w⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, show B.adjoint = B from hBsa]; rfl
  have h2 : ⟪S w, S w⟫_ℂ = ⟪w, (S * S) w⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, show S.adjoint = S from hSsa]; rfl
  rw [h1, h2, ← inner_add_right]
  have h3 : (B * B) w + (S * S) w = w := congrArg (fun L : H →L[ℂ] H => L w) hBBSS
  rw [h3, hw_sq]

private lemma sqrtResolvent_comm_unitary {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : SelfAdjointOperator H)
    (h0 : T.toPMap.IsSemiboundedBelow 0) (U : H ≃ₗᵢ[ℂ] H)
    (hU : T.conjUnitary U = T) (w : H) :
    U (sqrtResolventOp T w) = sqrtResolventOp T (U w) := by
  set R := resolvent T.toPMap ((-1 : ℝ) : ℂ)
  set S := CFC.sqrt R
  have hres : ((-1 : ℝ) : ℂ) ∈ operatorResolventSet T.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint h0 (by norm_num)).1
  have hR_comm : U.toLinearIsometry.toContinuousLinearMap.comp
        (R.comp U.symm.toLinearIsometry.toContinuousLinearMap) = R := by
    have h1 := resolvent_conjUnitary U T.toPMap hres
    have h2 : LinearPMap.conjUnitary U T.toPMap = T.toPMap := congrArg SelfAdjointOperator.toPMap hU
    rw [h2] at h1
    exact h1.symm
  let S' : H →L[ℂ] H :=
    U.toLinearIsometry.toContinuousLinearMap.comp (S.comp U.symm.toLinearIsometry.toContinuousLinearMap)
  have hS'_sq : S' * S' = R := by
    have hmul : S' * S' = U.toLinearIsometry.toContinuousLinearMap.comp
        ((S * S).comp U.symm.toLinearIsometry.toContinuousLinearMap) := by
      ext1 v; change U (S (U.symm (U (S (U.symm v))))) = _; rw [U.symm_apply_apply]; rfl
    rw [hmul, CFC.sqrt_mul_sqrt_self R (resolvent_real_nonneg T.isSelfAdjoint h0 (by norm_num))]
    exact hR_comm
  have hSnn : 0 ≤ S := CFC.sqrt_nonneg R
  have hSsa : IsSelfAdjoint S := IsSelfAdjoint.of_nonneg hSnn
  have hS'_sa : IsSelfAdjoint S' := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪U (S (U.symm x)), y⟫_ℂ = ⟪x, U (S (U.symm y))⟫_ℂ
    calc ⟪U (S (U.symm x)), y⟫_ℂ
        = ⟪U (S (U.symm x)), U (U.symm y)⟫_ℂ := by rw [U.apply_symm_apply]
      _ = ⟪S (U.symm x), U.symm y⟫_ℂ := U.inner_map_map _ _
      _ = ⟪U.symm x, S (U.symm y)⟫_ℂ := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hSsa _ _
      _ = ⟪U (U.symm x), U (S (U.symm y))⟫_ℂ := (U.inner_map_map _ _).symm
      _ = ⟪x, U (S (U.symm y))⟫_ℂ := by rw [U.apply_symm_apply]
  have hS'_nn : 0 ≤ S' := le_of_forall_inner_re_le (IsSelfAdjoint.zero _) hS'_sa fun v => by
    simp only [zero_apply, inner_zero_right, Complex.zero_re]
    change 0 ≤ (⟪v, U (S (U.symm v))⟫_ℂ).re
    have h1 : ⟪v, U (S (U.symm v))⟫_ℂ = ⟪U.symm v, S (U.symm v)⟫_ℂ := by
      calc ⟪v, U (S (U.symm v))⟫_ℂ
          = ⟪U (U.symm v), U (S (U.symm v))⟫_ℂ := by rw [U.apply_symm_apply]
        _ = ⟪U.symm v, S (U.symm v)⟫_ℂ := U.inner_map_map _ _
    rw [h1]
    exact inner_re_nonneg_of_nonneg hSnn (U.symm v)
  have hS'_eq : S' = S := (CFC.sqrt_unique hS'_sq hS'_nn).symm
  have h := congrArg (fun L : H →L[ℂ] H => L (U w)) hS'_eq
  change U (S (U.symm (U w))) = S (U w) at h
  rw [U.symm_apply_apply] at h
  exact h

private lemma selfAdjoint_mem_range_sqrtResolvent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : SelfAdjointOperator H)
    (h0 : T.toPMap.IsSemiboundedBelow 0) {x : H} (hx : x ∈ (T.form ⟨0, h0⟩).domain) :
    ∃ w : H, sqrtResolventOp T w = x := by
  have hx' : x ∈ (sqrtOp T h0).toPMap.domain := by
    rw [sqrtOp_domain_eq_form_domain T h0]; exact hx
  exact hx'

private def selfAdjointFormInv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : SelfAdjointOperator H)
    (h0 : T.toPMap.IsSemiboundedBelow 0) :
    (T.form ⟨0, h0⟩).domain →ₗ[ℂ] H where
  toFun Φ := (selfAdjoint_mem_range_sqrtResolvent T h0 Φ.2).choose
  map_add' Φ₁ Φ₂ := by
    have hinj := sqrtResolvent_injective' h0
    have h1 := (selfAdjoint_mem_range_sqrtResolvent T h0 Φ₁.2).choose_spec
    have h2 := (selfAdjoint_mem_range_sqrtResolvent T h0 Φ₂.2).choose_spec
    have h12 := (selfAdjoint_mem_range_sqrtResolvent T h0 (Φ₁ + Φ₂).2).choose_spec
    exact hinj (by rw [map_add, h12, h1, h2]; rfl)
  map_smul' c Φ := by
    have hinj := sqrtResolvent_injective' h0
    have h1 := (selfAdjoint_mem_range_sqrtResolvent T h0 Φ.2).choose_spec
    have hc := (selfAdjoint_mem_range_sqrtResolvent T h0 (c • Φ).2).choose_spec
    exact hinj (by rw [map_smul, hc, h1]; rfl)

private lemma sqrtResolvent_selfAdjointFormInv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : SelfAdjointOperator H)
    (h0 : T.toPMap.IsSemiboundedBelow 0) (Φ : (T.form ⟨0, h0⟩).domain) :
    sqrtResolventOp T (selfAdjointFormInv T h0 Φ) = Φ.1 :=
  (selfAdjoint_mem_range_sqrtResolvent T h0 Φ.2).choose_spec

/-- Bounded square-root resolvent `(H_f + 1)^{-1/2}` on `FockSpace (TransversePhotonSpace d)`. -/
private def HfSqrtRes (d : ℕ) :
    FockSpace (TransversePhotonSpace d) →L[ℂ] FockSpace (TransversePhotonSpace d) :=
  sqrtResolventOp (Hf d)

private lemma HfSqrtRes_mem_form_domain {d : ℕ} (w : FockSpace (TransversePhotonSpace d)) :
    HfSqrtRes d w ∈ ((Hf d).form (Hf_bddBelow d)).domain :=
  (sqrtResolvent_form_eval_add_norm_sq (Hf d) (Hf_isSemiboundedBelow_zero d) w).1

private lemma Hf_form_eval_HfSqrtRes_add_norm_sq {d : ℕ}
    (w : FockSpace (TransversePhotonSpace d)) :
    ((Hf d).form (Hf_bddBelow d)).eval ⟨HfSqrtRes d w, HfSqrtRes_mem_form_domain w⟩ +
      ‖HfSqrtRes d w‖ ^ 2 = ‖w‖ ^ 2 :=
  (sqrtResolvent_form_eval_add_norm_sq (Hf d) (Hf_isSemiboundedBelow_zero d) w).2

/-- Bounded linear map `A_μ(0) ∘ (H_f + 1)^{-1/2}` on `FockSpace (TransversePhotonSpace d)`. -/
private def fieldOpZeroCompSqrt {d : ℕ} (data : CouplingData d) (μ : Fin d) :
    FockSpace (TransversePhotonSpace d) →L[ℂ] FockSpace (TransversePhotonSpace d) :=
  LinearMap.mkContinuous
    { toFun := fun w => fieldOp (couplingVec data 0 μ)
        ⟨HfSqrtRes d w, Hf_form_domain_le_createDomain_couplingVec data 0 μ (HfSqrtRes_mem_form_domain w)⟩
      map_add' := fun w₁ w₂ =>
        linearPMap_map_add_of_eq (fieldOp (couplingVec data 0 μ)) (map_add (HfSqrtRes d) w₁ w₂)
          (Hf_form_domain_le_createDomain_couplingVec data 0 μ (HfSqrtRes_mem_form_domain w₁))
          (Hf_form_domain_le_createDomain_couplingVec data 0 μ (HfSqrtRes_mem_form_domain w₂))
          (Hf_form_domain_le_createDomain_couplingVec data 0 μ (HfSqrtRes_mem_form_domain (w₁ + w₂)))
      map_smul' := fun c w => by
        rw [RingHom.id_apply]
        exact linearPMap_map_smul_of_eq (fieldOp (couplingVec data 0 μ)) c (map_smul (HfSqrtRes d) c w)
          (Hf_form_domain_le_createDomain_couplingVec data 0 μ (HfSqrtRes_mem_form_domain w))
          (Hf_form_domain_le_createDomain_couplingVec data 0 μ (HfSqrtRes_mem_form_domain (c • w))) }
    (Real.sqrt (4 * ‖couplingVecInvSqrtOmega data 0 μ‖ ^ 2 + 2 * ‖couplingVec data 0 μ‖ ^ 2))
    (fun w => by
      let C : ℝ := 4 * ‖couplingVecInvSqrtOmega data 0 μ‖ ^ 2 + 2 * ‖couplingVec data 0 μ‖ ^ 2
      have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
      have hsq : ‖fieldOp (couplingVec data 0 μ)
            ⟨HfSqrtRes d w, Hf_form_domain_le_createDomain_couplingVec data 0 μ
              (HfSqrtRes_mem_form_domain w)⟩‖ ^ 2 ≤ (Real.sqrt C * ‖w‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hC_nn]
        have hb := norm_fieldOp_couplingVec_sq_le_Hf_form data 0 μ
          ⟨HfSqrtRes d w, HfSqrtRes_mem_form_domain w⟩
        have hid := Hf_form_eval_HfSqrtRes_add_norm_sq w
        have hqnn := Hf_form_eval_nonneg ⟨HfSqrtRes d w, HfSqrtRes_mem_form_domain w⟩
        have hsnn : 0 ≤ ‖HfSqrtRes d w‖ ^ 2 := sq_nonneg _
        have h1 : 4 * ‖couplingVecInvSqrtOmega data 0 μ‖ ^ 2 ≤ C :=
          le_add_of_nonneg_right (by positivity)
        have h2 : 2 * ‖couplingVec data 0 μ‖ ^ 2 ≤ C :=
          le_add_of_nonneg_left (by positivity)
        have hm1 := mul_le_mul_of_nonneg_right h1 hqnn
        have hm2 := mul_le_mul_of_nonneg_right h2 hsnn
        nlinarith only [hb, hid, hm1, hm2]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq)

private lemma HfSqrtRes_comm_unitary {d : ℕ}
    (U : FockSpace (TransversePhotonSpace d) ≃ₗᵢ[ℂ] FockSpace (TransversePhotonSpace d))
    (hU : (Hf d).conjUnitary U = Hf d) (w : FockSpace (TransversePhotonSpace d)) :
    U (HfSqrtRes d w) = HfSqrtRes d (U w) :=
  sqrtResolvent_comm_unitary (Hf d) (Hf_isSemiboundedBelow_zero d) U hU w

private lemma liftConstOp_sqrtRes_eq_decomposableCLM {d : ℕ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (T : SelfAdjointOperator K) (h0 : T.toPMap.IsSemiboundedBelow 0) :
    sqrtResolventOp (liftConstOp d T) =
      decomposableCLM (volume : Measure (Vec d))
        (fun _ => aestronglyMeasurable_const : IsStronglyMeasurableFamily volume (fun _ : Vec d => sqrtResolventOp T))
        ⟨norm_nonneg _, Eventually.of_forall fun _ => le_rfl⟩ := by
  let S₀ : K →L[ℂ] K := sqrtResolventOp T
  let hSm : IsStronglyMeasurableFamily (volume : Measure (Vec d)) (fun _ : Vec d => S₀) :=
    fun _ => aestronglyMeasurable_const
  let hSb : IsEssBoundedFamily (volume : Measure (Vec d)) (fun _ : Vec d => S₀) ‖S₀‖ :=
    ⟨norm_nonneg _, Eventually.of_forall fun _ => le_rfl⟩
  let S : Lp K 2 (volume : Measure (Vec d)) →L[ℂ] Lp K 2 (volume : Measure (Vec d)) :=
    decomposableCLM volume hSm hSb
  let hR0m : IsStronglyMeasurableFamily (volume : Measure (Vec d))
      (fun _ : Vec d => resolvent T.toPMap ((-1 : ℝ) : ℂ)) :=
    fun _ => aestronglyMeasurable_const
  let hR0b : IsEssBoundedFamily (volume : Measure (Vec d))
      (fun _ : Vec d => resolvent T.toPMap ((-1 : ℝ) : ℂ)) ‖resolvent T.toPMap ((-1 : ℝ) : ℂ)‖ :=
    ⟨norm_nonneg _, Eventually.of_forall fun _ => le_rfl⟩
  have hR_eq : resolvent (liftConstOp d T).toPMap ((-1 : ℝ) : ℂ) = decomposableCLM volume hR0m hR0b := by
    obtain ⟨hRm, hRb, hReq⟩ := resolvent_directIntegralOp_real (fun _ : Vec d => T)
      (isMeasurableOperatorFamily_const volume T)
      (Eventually.of_forall fun _ => h0) (by norm_num : (-1 : ℝ) < 0)
    rw [show resolvent (liftConstOp d T).toPMap ((-1 : ℝ) : ℂ) = decomposableCLM volume hRm hRb from hReq]
    refine ContinuousLinearMap.ext fun Φ => Lp.ext ?_
    filter_upwards [decomposableCLM_coeFn hRm hRb Φ, decomposableCLM_coeFn hR0m hR0b Φ] with x h1 h2
    exact h1.trans h2.symm
  have hS_sq : S * S = resolvent (liftConstOp d T).toPMap ((-1 : ℝ) : ℂ) := by
    rw [hR_eq]
    refine ContinuousLinearMap.ext fun Φ => Lp.ext ?_
    filter_upwards [decomposableCLM_coeFn hSm hSb (S Φ),
      decomposableCLM_coeFn hSm hSb Φ, decomposableCLM_coeFn hR0m hR0b Φ] with x h1 h2 h3
    change ((decomposableCLM volume hSm hSb (S Φ) : Lp K 2 volume) : Vec d → K) x = _
    rw [h1, h2, h3]
    exact congrArg (fun L : K →L[ℂ] K => L ((Φ : Vec d → K) x))
      (CFC.sqrt_mul_sqrt_self _ (resolvent_real_nonneg T.isSelfAdjoint h0 (by norm_num)))
  have hS₀_nn : 0 ≤ S₀ := CFC.sqrt_nonneg (resolvent T.toPMap ((-1 : ℝ) : ℂ))
  have hS₀_sa : IsSelfAdjoint S₀ := IsSelfAdjoint.of_nonneg hS₀_nn
  have hS_sa : IsSelfAdjoint S := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro Φ Ψ
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [decomposableCLM_coeFn hSm hSb Φ, decomposableCLM_coeFn hSm hSb Ψ] with x h1 h2
    change ⟪((decomposableCLM volume hSm hSb Φ : Lp K 2 volume) : Vec d → K) x, (Ψ : Vec d → K) x⟫_ℂ =
      ⟪(Φ : Vec d → K) x, ((decomposableCLM volume hSm hSb Ψ : Lp K 2 volume) : Vec d → K) x⟫_ℂ
    rw [h1, h2]
    exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hS₀_sa ((Φ : Vec d → K) x) ((Ψ : Vec d → K) x)
  have hS_nn : 0 ≤ S := le_of_forall_inner_re_le (IsSelfAdjoint.zero _) hS_sa fun Φ => by
    simp only [zero_apply, inner_zero_right, Complex.zero_re]
    rw [L2.inner_def, ← Complex.reCLM_apply,
      ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (L2.integrable_inner Φ (S Φ))]
    refine integral_nonneg_of_ae ?_
    filter_upwards [decomposableCLM_coeFn hSm hSb Φ] with x hx
    change 0 ≤ (⟪(Φ : Vec d → K) x, ((decomposableCLM volume hSm hSb Φ : Lp K 2 volume) : Vec d → K) x⟫_ℂ).re
    rw [hx]; exact inner_re_nonneg_of_nonneg hS₀_nn ((Φ : Vec d → K) x)
  exact CFC.sqrt_unique hS_sq hS_nn

private lemma HfTensor_sqrtRes_eq_decomposableCLM (d : ℕ) :
    sqrtResolventOp (HfTensor d) =
      decomposableCLM (volume : Measure (Vec d))
        (fun _ => aestronglyMeasurable_const : IsStronglyMeasurableFamily volume (fun _ : Vec d => HfSqrtRes d))
        ⟨norm_nonneg _, Eventually.of_forall fun _ => le_rfl⟩ :=
  liftConstOp_sqrtRes_eq_decomposableCLM (Hf d) (Hf_isSemiboundedBelow_zero d)

private lemma HfTensor_sqrtRes_comm_unitary {d : ℕ}
    (U : Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d)) ≃ₗᵢ[ℂ]
      Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d)))
    (hU : (HfTensor d).conjUnitary U = HfTensor d)
    (Φ : Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d))) :
    U (sqrtResolventOp (HfTensor d) Φ) = sqrtResolventOp (HfTensor d) (U Φ) :=
  sqrtResolvent_comm_unitary (HfTensor d) (HfTensor_isSemiboundedBelow_zero d) U hU Φ

/-- Unique preimage `(I ⊗ H_f + 1)^{1/2} Φ` of `Φ ∈ Q(I ⊗ H_f)` under `(I ⊗ H_f + 1)^{-1/2}`. -/
private def HfTensorFormInv {d : ℕ} :
    ((HfTensor d).form (HfTensor_bddBelow d)).domain →ₗ[ℂ]
      Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d)) :=
  selfAdjointFormInv (HfTensor d) (HfTensor_isSemiboundedBelow_zero d)

private lemma HfTensor_sqrtRes_HfTensorFormInv {d : ℕ}
    (Φ : ((HfTensor d).form (HfTensor_bddBelow d)).domain) :
    sqrtResolventOp (HfTensor d) (HfTensorFormInv Φ) = Φ.1 :=
  sqrtResolvent_selfAdjointFormInv (HfTensor d) (HfTensor_isSemiboundedBelow_zero d) Φ

/-- Full-space magnetic vector potential multiplication operator `A_μ(x)` on `Q(I ⊗ H_f)`,
acting pointwise a.e. by `(A_μ(x) Φ)(x) = fieldOp (couplingVec data x μ) (Φ x)`. -/
def fullFieldMultOp {d : ℕ} (data : CouplingData d) (μ : Fin d) :
    ((HfTensor d).form (HfTensor_bddBelow d)).domain →ₗ[ℂ]
      Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d)) where
  toFun Φ := (leeLowPinesUnitary d).symm
    (decomposableCLM (volume : Measure (Vec d))
      (fun _ => aestronglyMeasurable_const : IsStronglyMeasurableFamily volume
        (fun _ : Vec d => fieldOpZeroCompSqrt data μ))
      ⟨norm_nonneg _, Eventually.of_forall fun _ => le_rfl⟩
      (leeLowPinesUnitary d (HfTensorFormInv Φ)))
  map_add' Φ₁ Φ₂ := by rw [map_add, map_add, map_add, map_add]
  map_smul' c Φ := by rw [map_smul, map_smul, map_smul, map_smul]; rfl

open Classical in
/-- Pointwise a.e. spatial action of `fullFieldMultOp`:
`(fullFieldMultOp data μ Φ) x = fieldOp (couplingVec data x μ) (Φ x)` a.e. -/
theorem fullFieldMultOp_coeFn_ae {d : ℕ} (data : CouplingData d) (μ : Fin d)
    (Φ : ((HfTensor d).form (HfTensor_bddBelow d)).domain) :
    (∀ᵐ x : Vec d ∂volume, (Φ.1 : Vec d → FockSpace (TransversePhotonSpace d)) x ∈
      ((Hf d).form (Hf_bddBelow d)).domain) ∧
    ((fullFieldMultOp data μ Φ : Vec d → FockSpace (TransversePhotonSpace d)) =ᵐ[volume]
      fun x => if h : (Φ.1 : Vec d → FockSpace (TransversePhotonSpace d)) x ∈
          ((Hf d).form (Hf_bddBelow d)).domain
        then fieldOp (couplingVec data x μ)
          ⟨(Φ.1 : Vec d → FockSpace (TransversePhotonSpace d)) x,
            Hf_form_domain_le_createDomain_couplingVec data x μ h⟩
        else 0) := by
  classical
  let η := HfTensorFormInv Φ
  have hΦ_eq : decomposableCLM (volume : Measure (Vec d))
        (fun _ => aestronglyMeasurable_const : IsStronglyMeasurableFamily volume (fun _ : Vec d => HfSqrtRes d))
        ⟨norm_nonneg _, Eventually.of_forall fun _ => le_rfl⟩ η = Φ.1 := by
    rw [← HfTensor_sqrtRes_eq_decomposableCLM d]
    exact HfTensor_sqrtRes_HfTensorFormInv Φ
  have hΦ_ae : (Φ.1 : Vec d → FockSpace (TransversePhotonSpace d)) =ᵐ[volume]
      fun x => HfSqrtRes d ((η : Vec d → FockSpace (TransversePhotonSpace d)) x) := by
    rw [← hΦ_eq]
    exact decomposableCLM_coeFn _ _ η
  have hdom_ae : ∀ᵐ x : Vec d ∂volume, (Φ.1 : Vec d → FockSpace (TransversePhotonSpace d)) x ∈
      ((Hf d).form (Hf_bddBelow d)).domain := by
    filter_upwards [hΦ_ae] with x hx
    rw [hx]; exact HfSqrtRes_mem_form_domain _
  refine ⟨hdom_ae, ?_⟩
  let hBm : IsStronglyMeasurableFamily (volume : Measure (Vec d))
      (fun _ : Vec d => fieldOpZeroCompSqrt data μ) := fun _ => aestronglyMeasurable_const
  let hBb : IsEssBoundedFamily (volume : Measure (Vec d))
      (fun _ : Vec d => fieldOpZeroCompSqrt data μ) ‖fieldOpZeroCompSqrt data μ‖ :=
    ⟨norm_nonneg _, Eventually.of_forall fun _ => le_rfl⟩
  filter_upwards [leeLowPinesUnitary_symm_coeFn_ae (decomposableCLM volume hBm hBb (leeLowPinesUnitary d η)),
    decomposableCLM_coeFn hBm hBb (leeLowPinesUnitary d η),
    leeLowPinesUnitary_coeFn_ae η, hΦ_ae, hdom_ae] with x h1 h2 h3 hΦx hdx
  change ((leeLowPinesUnitary d).symm (decomposableCLM volume hBm hBb (leeLowPinesUnitary d η)) : Vec d → _) x = _
  rw [h1, h2, h3]
  simp only [hdx, ↓reduceDIte]
  change secondQuantUnitary (phaseShiftUnitary (-x))
      (fieldOp (couplingVec data 0 μ)
        ⟨HfSqrtRes d (secondQuantUnitary (phaseShiftUnitary x) ((η : Vec d → _) x)), _⟩) = _
  have hcomm := HfSqrtRes_comm_unitary (secondQuantUnitary (phaseShiftUnitary x))
    (Hf_phaseShiftUnitary x) ((η : Vec d → _) x)
  have hF := secondQuantUnitary_fieldOp (phaseShiftUnitary (-x)) (couplingVec data 0 μ)
    ⟨HfSqrtRes d (secondQuantUnitary (phaseShiftUnitary x) ((η : Vec d → _) x)),
      Hf_form_domain_le_createDomain_couplingVec data 0 μ (HfSqrtRes_mem_form_domain _)⟩
  have hvec : phaseShiftUnitary (-x) (couplingVec data 0 μ) = couplingVec data x μ := by
    rw [phaseShiftUnitary_couplingVec]; simp
  have harg : secondQuantUnitary (phaseShiftUnitary (-x))
        (HfSqrtRes d (secondQuantUnitary (phaseShiftUnitary x) ((η : Vec d → _) x))) =
      (Φ.1 : Vec d → FockSpace (TransversePhotonSpace d)) x := by
    rw [← hcomm, ← phaseShiftUnitary_symm, ← secondQuantUnitary_symm,
      LinearIsometryEquiv.symm_apply_apply, hΦx]
  exact hF.trans (fieldOp_eq_of_eq' hvec harg _ _)

open Classical in
/-- Exact Lee–Low–Pines + Fourier diagonalization of `fullFieldMultOp`:
`(totalLLPUnitary d (fullFieldMultOp data μ Φ)) P = fieldOp (couplingVec data 0 μ) ((totalLLPUnitary d Φ) P)` a.e. -/
theorem totalLLPUnitary_fullFieldMultOp_ae {d : ℕ} (data : CouplingData d) (μ : Fin d)
    (Φ : ((HfTensor d).form (HfTensor_bddBelow d)).domain) :
    (∀ᵐ P : Vec d ∂volume, (totalLLPUnitary d Φ.1 : Vec d → FockSpace (TransversePhotonSpace d)) P ∈
      ((Hf d).form (Hf_bddBelow d)).domain) ∧
    ((totalLLPUnitary d (fullFieldMultOp data μ Φ) : Vec d → FockSpace (TransversePhotonSpace d)) =ᵐ[volume]
      fun P => if h : (totalLLPUnitary d Φ.1 : Vec d → FockSpace (TransversePhotonSpace d)) P ∈
          ((Hf d).form (Hf_bddBelow d)).domain
        then fieldOp (couplingVec data 0 μ)
          ⟨(totalLLPUnitary d Φ.1 : Vec d → FockSpace (TransversePhotonSpace d)) P,
            Hf_form_domain_le_createDomain_couplingVec data 0 μ h⟩
        else 0) := by
  classical
  let η := HfTensorFormInv Φ
  let hBm : IsStronglyMeasurableFamily (volume : Measure (Vec d))
      (fun _ : Vec d => fieldOpZeroCompSqrt data μ) := fun _ => aestronglyMeasurable_const
  let hBb : IsEssBoundedFamily (volume : Measure (Vec d))
      (fun _ : Vec d => fieldOpZeroCompSqrt data μ) ‖fieldOpZeroCompSqrt data μ‖ :=
    ⟨norm_nonneg _, Eventually.of_forall fun _ => le_rfl⟩
  have hUΦ_eq : decomposableCLM (volume : Measure (Vec d))
        (fun _ => aestronglyMeasurable_const : IsStronglyMeasurableFamily volume (fun _ : Vec d => HfSqrtRes d))
        ⟨norm_nonneg _, Eventually.of_forall fun _ => le_rfl⟩ (totalLLPUnitary d η) =
      totalLLPUnitary d Φ.1 := by
    rw [← HfTensor_sqrtRes_eq_decomposableCLM d,
      ← HfTensor_sqrtRes_comm_unitary (totalLLPUnitary d) (HfTensor_conj_totalLLPUnitary d) η,
      HfTensor_sqrtRes_HfTensorFormInv Φ]
  have hUΦ_ae : (totalLLPUnitary d Φ.1 : Vec d → FockSpace (TransversePhotonSpace d)) =ᵐ[volume]
      fun P => HfSqrtRes d ((totalLLPUnitary d η : Vec d → FockSpace (TransversePhotonSpace d)) P) := by
    rw [← hUΦ_eq]
    exact decomposableCLM_coeFn _ _ (totalLLPUnitary d η)
  have hdom_ae : ∀ᵐ P : Vec d ∂volume,
      (totalLLPUnitary d Φ.1 : Vec d → FockSpace (TransversePhotonSpace d)) P ∈
        ((Hf d).form (Hf_bddBelow d)).domain := by
    filter_upwards [hUΦ_ae] with P hP
    rw [hP]; exact HfSqrtRes_mem_form_domain _
  refine ⟨hdom_ae, ?_⟩
  have htot_eq : totalLLPUnitary d (fullFieldMultOp data μ Φ) =
      decomposableCLM volume hBm hBb (totalLLPUnitary d η) := by
    change physFourierVecₗᵢ d _ (leeLowPinesUnitary d ((leeLowPinesUnitary d).symm
      (decomposableCLM volume hBm hBb (leeLowPinesUnitary d η)))) = _
    rw [(leeLowPinesUnitary d).apply_symm_apply]
    have hcomm := physFourierVecₗᵢ_comp_decomposableCLM_const (d := d) (fieldOpZeroCompSqrt data μ)
    exact congrArg (fun L => L (leeLowPinesUnitary d η)) hcomm
  have htot_ae : (totalLLPUnitary d (fullFieldMultOp data μ Φ) : Vec d → FockSpace (TransversePhotonSpace d)) =ᵐ[volume]
      fun P => fieldOpZeroCompSqrt data μ ((totalLLPUnitary d η : Vec d → _) P) := by
    rw [htot_eq]
    exact decomposableCLM_coeFn hBm hBb (totalLLPUnitary d η)
  filter_upwards [htot_ae, hUΦ_ae, hdom_ae] with P h1 h2 hP
  rw [h1]
  simp only [hP, ↓reduceDIte]
  exact fieldOp_eq_of_eq' rfl h2.symm _ _

/-- Global `I ⊗ H_f`-form relative bound on `fullFieldMultOp data μ`. -/
theorem norm_fullFieldMultOp_sq_le_HfTensor_form {d : ℕ} (data : CouplingData d) (μ : Fin d)
    (Φ : ((HfTensor d).form (HfTensor_bddBelow d)).domain) :
    ‖fullFieldMultOp data μ Φ‖ ^ 2 ≤
      4 * ‖couplingVecInvSqrtOmega data 0 μ‖ ^ 2 *
        ((HfTensor d).form (HfTensor_bddBelow d)).eval Φ +
      2 * ‖couplingVec data 0 μ‖ ^ 2 * ‖Φ.1‖ ^ 2 := by
  classical
  have hdi := directIntegralOp_form_eval_eq_integral (fun _ : Vec d => Hf d)
    (isMeasurableOperatorFamily_const volume (Hf d)) (fun _ => Hf_isSemiboundedBelow_zero d) Φ
  have hcoe := fullFieldMultOp_coeFn_ae data μ Φ
  have hq_int : Integrable (fun x : Vec d =>
      if h : (Φ.1 : Vec d → FockSpace (TransversePhotonSpace d)) x ∈
          ((Hf d).form (Hf_bddBelow d)).domain
        then ((Hf d).form (Hf_bddBelow d)).eval ⟨(Φ.1 : Vec d → _) x, h⟩
        else 0) volume := by
    obtain ⟨hsqrt_m, hsqrt_eq⟩ := sqrtOp_directIntegralOp (fun _ : Vec d => Hf d)
      (isMeasurableOperatorFamily_const volume (Hf d)) (fun _ => Hf_isSemiboundedBelow_zero d)
    have hΦ_s : Φ.1 ∈ (directIntegralOp volume (fun _ : Vec d => sqrtOp (Hf d) (Hf_isSemiboundedBelow_zero d)) hsqrt_m).toPMap.domain := by
      rw [← hsqrt_eq]
      change Φ.1 ∈ (sqrtOp (HfTensor d) (HfTensor_isSemiboundedBelow_zero d)).toPMap.domain
      rw [sqrtOp_domain_eq_form_domain (HfTensor d) (HfTensor_isSemiboundedBelow_zero d)]
      exact Φ.2
    have hS_int : Integrable (fun x : Vec d =>
        ‖((directIntegralPMap volume (fun _ : Vec d => sqrtOp (Hf d) (Hf_isSemiboundedBelow_zero d))
          ⟨Φ.1, hΦ_s⟩ : Lp _ 2 volume) : Vec d → _) x‖ ^ 2) volume :=
      (Lp.memLp _).norm.integrable_sq
    refine hS_int.congr ?_
    filter_upwards [directIntegralPMap_coeFn (fun _ : Vec d => sqrtOp (Hf d) (Hf_isSemiboundedBelow_zero d))
        ⟨Φ.1, hΦ_s⟩, hΦ_s.1, hdi.1] with x h1 hsd hfd
    rw [h1]
    simp only [hsd, hfd, ↓reduceDIte]
    exact norm_sqrtOp_sq_eq_form_eval (Hf d) (Hf_isSemiboundedBelow_zero d) ⟨_, hsd⟩
  have hdi_ev : ((HfTensor d).form (HfTensor_bddBelow d)).eval Φ =
      ∫ x : Vec d, if h : (Φ.1 : Vec d → FockSpace (TransversePhotonSpace d)) x ∈
          ((Hf d).form (Hf_bddBelow d)).domain
        then ((Hf d).form (Hf_bddBelow d)).eval ⟨(Φ.1 : Vec d → _) x, h⟩ else 0 := hdi.2
  rw [DirectIntegral.norm_sq_eq_integral, hdi_ev, DirectIntegral.norm_sq_eq_integral,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hq_int.const_mul _) ((Lp.memLp Φ.1).norm.integrable_sq.const_mul _)]
  refine integral_mono_ae (Lp.memLp (fullFieldMultOp data μ Φ)).norm.integrable_sq
    ((hq_int.const_mul _).add ((Lp.memLp Φ.1).norm.integrable_sq.const_mul _)) ?_
  filter_upwards [hcoe.1, hcoe.2] with x hdx hval
  rw [hval]
  simp only [hdx, ↓reduceDIte]
  exact norm_fieldOp_couplingVec_sq_le_Hf_form data x μ ⟨(Φ.1 : Vec d → _) x, hdx⟩

/-- Symmetry of `fullFieldMultOp data μ` on `Q(I ⊗ H_f)`. -/
theorem fullFieldMultOp_isSymmetric {d : ℕ} (data : CouplingData d) (μ : Fin d)
    (Φ Ψ : ((HfTensor d).form (HfTensor_bddBelow d)).domain) :
    ⟪fullFieldMultOp data μ Φ, Ψ.1⟫_ℂ = ⟪Φ.1, fullFieldMultOp data μ Ψ⟫_ℂ := by
  classical
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(fullFieldMultOp_coeFn_ae data μ Φ).1, (fullFieldMultOp_coeFn_ae data μ Φ).2,
    (fullFieldMultOp_coeFn_ae data μ Ψ).1, (fullFieldMultOp_coeFn_ae data μ Ψ).2] with x hΦd hΦv hΨd hΨv
  rw [hΦv, hΨv]
  simp only [hΦd, hΨd, ↓reduceDIte]
  exact fieldOp_isFormalAdjoint (couplingVec data x μ)
    ⟨(Φ.1 : Vec d → _) x, Hf_form_domain_le_createDomain_couplingVec data x μ hΦd⟩
    ⟨(Ψ.1 : Vec d → _) x, Hf_form_domain_le_createDomain_couplingVec data x μ hΨd⟩

private lemma mem_form_domain_of_sqrtResolventOp_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : SelfAdjointOperator H)
    (h0 : T.toPMap.IsSemiboundedBelow 0) {x w : H} (hw : sqrtResolventOp T w = x) :
    x ∈ (T.form ⟨0, h0⟩).domain := by
  rw [← sqrtOp_domain_eq_form_domain T h0]; exact ⟨w, hw⟩

/-- Action of `fullFieldMultOp` on a rank-one tensor `lpSmulVec φ v` (`v ∈ Q(H_f)`). -/
lemma fullFieldMultOp_lpSmulVec {d : ℕ} (data : CouplingData d) (μ : Fin d)
    (φ : Lp ℂ 2 (volume : Measure (Vec d))) (v : ((Hf d).form (Hf_bddBelow d)).domain) :
    ∃ hdom : lpSmulVec φ v.1 ∈ ((HfTensor d).form (HfTensor_bddBelow d)).domain,
      (fullFieldMultOp data μ ⟨lpSmulVec φ v.1, hdom⟩ : Vec d → FockSpace (TransversePhotonSpace d)) =ᵐ[volume]
        fun x => (φ : Vec d → ℂ) x •
          fieldOp (couplingVec data x μ) ⟨v.1, Hf_form_domain_le_createDomain_couplingVec data x μ v.2⟩ := by
  classical
  obtain ⟨w, hw⟩ := selfAdjoint_mem_range_sqrtResolvent (Hf d) (Hf_isSemiboundedBelow_zero d) v.2
  have hmem : lpSmulVec φ v.1 ∈ ((HfTensor d).form (HfTensor_bddBelow d)).domain := by
    refine mem_form_domain_of_sqrtResolventOp_eq (HfTensor d) (HfTensor_isSemiboundedBelow_zero d)
      (w := lpSmulVec φ w) ?_
    rw [HfTensor_sqrtRes_eq_decomposableCLM d]
    apply Lp.ext
    filter_upwards [decomposableCLM_coeFn (B := fun _ : Vec d => HfSqrtRes d)
        (fun _ => aestronglyMeasurable_const) ⟨norm_nonneg _, Eventually.of_forall fun _ => le_rfl⟩
        (lpSmulVec φ w), lpSmulVec_coeFn_ae φ w,
      lpSmulVec_coeFn_ae φ v.1] with x h1 h2 h3
    rw [h1, h2, h3, map_smul]
    exact congrArg ((φ : Vec d → ℂ) x • ·) hw
  refine ⟨hmem, ?_⟩
  filter_upwards [(fullFieldMultOp_coeFn_ae data μ ⟨lpSmulVec φ v.1, hmem⟩).1,
    (fullFieldMultOp_coeFn_ae data μ ⟨lpSmulVec φ v.1, hmem⟩).2,
    lpSmulVec_coeFn_ae φ v.1] with x hdx hval hlp
  rw [hval]
  simp only [hdx, ↓reduceDIte]
  exact (fieldOp_eq_of_eq' rfl hlp _ (Submodule.smul_mem _ _
    (Hf_form_domain_le_createDomain_couplingVec data x μ v.2))).trans
    ((fieldOp (couplingVec data x μ)).map_smul ((φ : Vec d → ℂ) x)
      ⟨v.1, Hf_form_domain_le_createDomain_couplingVec data x μ v.2⟩)

/-- Common quadratic form domain of the full-space Pauli–Fierz Hamiltonian:
`Q(H) = (⨅ μ, D(-i ∂_μ ⊗ I)) ⊓ Q(I ⊗ H_f)`. -/
def fullFormDomain (d : ℕ) :
    Submodule ℂ (Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d))) :=
  (⨅ μ : Fin d, (momOpTensor d μ).toPMap.domain) ⊓
    ((HfTensor d).form (HfTensor_bddBelow d)).domain

private def subLinearPMapMap {H : Type*} [AddCommGroup H] [Module ℂ H]
    {D₁ D₂ : Submodule ℂ H} (T : H →ₗ.[ℂ] H) (hT : D₁ ≤ T.domain) (e : ℝ) (B : D₂ →ₗ[ℂ] H) :
    (D₁ ⊓ D₂ : Submodule ℂ H) →ₗ[ℂ] H where
  toFun Φ := T ⟨Φ.1, hT Φ.2.1⟩ - (e : ℂ) • B ⟨Φ.1, Φ.2.2⟩
  map_add' Φ Ψ := by
    have h1 := linearPMap_map_add_of_eq T (Submodule.coe_add Φ Ψ) (hT Φ.2.1) (hT Ψ.2.1) (hT (Φ + Ψ).2.1)
    have h2 : B ⟨(Φ + Ψ).1, (Φ + Ψ).2.2⟩ = B ⟨Φ.1, Φ.2.2⟩ + B ⟨Ψ.1, Ψ.2.2⟩ :=
      B.map_add ⟨Φ.1, Φ.2.2⟩ ⟨Ψ.1, Ψ.2.2⟩
    rw [h1, h2, smul_add]; abel
  map_smul' a Φ := by
    have h1 := linearPMap_map_smul_of_eq T a (Submodule.coe_smul a Φ) (hT Φ.2.1) (hT (a • Φ).2.1)
    have h2 : B ⟨(a • Φ).1, (a • Φ).2.2⟩ = a • B ⟨Φ.1, Φ.2.2⟩ :=
      B.map_smul a ⟨Φ.1, Φ.2.2⟩
    rw [h1, h2, RingHom.id_apply, smul_sub, smul_comm (e : ℂ) a]

/-- Component minimal-coupling momentum operator `Φ ↦ (-i ∂_μ ⊗ I) Φ - e A_μ(x) Φ`
on `fullFormDomain d`. -/
def fullKinMap {d : ℕ} (data : CouplingData d) (e : ℝ) (μ : Fin d) :
    fullFormDomain d →ₗ[ℂ] Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d)) :=
  subLinearPMapMap (momOpTensor d μ).toPMap (fun _ h => (mem_iInf_submodule _ _).mp h μ) e
    (fullFieldMultOp data μ)

lemma fullKinMap_apply {d : ℕ} (data : CouplingData d) (e : ℝ) (μ : Fin d)
    (Φ : fullFormDomain d) :
    fullKinMap data e μ Φ =
      (momOpTensor d μ).toPMap ⟨Φ.1, (mem_iInf_submodule _ _).mp Φ.2.1 μ⟩ -
      (e : ℂ) • fullFieldMultOp data μ ⟨Φ.1, Φ.2.2⟩ := rfl

private def fullKineticSesq {d : ℕ} (data : CouplingData d) (c e : ℝ) :
    fullFormDomain d →ₗ⋆[ℂ] fullFormDomain d →ₗ[ℂ] ℂ where
  toFun Φ :=
    { toFun := fun Ψ =>
        ((c / 2 : ℝ) : ℂ) * ∑ μ : Fin d, ⟪fullKinMap data e μ Φ, fullKinMap data e μ Ψ⟫_ℂ
      map_add' := fun Ψ₁ Ψ₂ => by
        simp only [map_add, inner_add_right, Finset.sum_add_distrib, mul_add]
      map_smul' := fun a Ψ => by
        simp only [map_smul, inner_smul_right, ← Finset.mul_sum, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' Φ₁ Φ₂ := by
    ext Ψ
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, inner_add_left,
      Finset.sum_add_distrib, mul_add]
  map_smul' a Φ := by
    ext Ψ
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
      inner_smul_left, ← Finset.mul_sum, smul_eq_mul]; ring

/-- Nonnegative kinetic quadratic form `(c/2) ∑_μ ‖(-i ∂_μ - e A_μ(x)) Φ‖²` on `fullFormDomain d`. -/
def fullKineticForm {d : ℕ} (data : CouplingData d) (c e : ℝ) (hc : 0 < c) :
    SemiboundedForm (Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d))) where
  domain := fullFormDomain d
  toSesq := fullKineticSesq data c e
  isHermitian := fun Φ Ψ => by
    change starRingEnd ℂ (((c / 2 : ℝ) : ℂ) * ∑ μ : Fin d, ⟪fullKinMap data e μ Φ, fullKinMap data e μ Ψ⟫_ℂ) = _
    simp only [map_mul, map_sum, Complex.conj_ofReal, inner_conj_symm]; rfl
  bddBelow := ⟨0, fun Φ => by
    rw [zero_mul]
    change 0 ≤ (((c / 2 : ℝ) : ℂ) * ∑ μ : Fin d, ⟪fullKinMap data e μ Φ, fullKinMap data e μ Φ⟫_ℂ).re
    rw [Complex.re_ofReal_mul, Complex.re_sum]
    refine mul_nonneg (by linarith) (Finset.sum_nonneg fun μ _ => ?_)
    have hsq : (⟪fullKinMap data e μ Φ, fullKinMap data e μ Φ⟫_ℂ).re = ‖fullKinMap data e μ Φ‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [hsq]; exact sq_nonneg _⟩

lemma fullKineticForm_eval {d : ℕ} (data : CouplingData d) (c e : ℝ) (hc : 0 < c)
    (Φ : (fullKineticForm data c e hc).domain) :
    (fullKineticForm data c e hc).eval Φ =
      (c / 2) * ∑ μ : Fin d, ‖fullKinMap data e μ Φ‖ ^ 2 := by
  change (((c / 2 : ℝ) : ℂ) * ∑ μ : Fin d, ⟪fullKinMap data e μ Φ, fullKinMap data e μ Φ⟫_ℂ).re = _
  rw [Complex.re_ofReal_mul, Complex.re_sum]
  congr 1; refine Finset.sum_congr rfl fun μ _ => inner_self_eq_norm_sq (𝕜 := ℂ) _

lemma fullKineticForm_eval_nonneg {d : ℕ} (data : CouplingData d) (c e : ℝ) (hc : 0 < c)
    (Φ : (fullKineticForm data c e hc).domain) :
    0 ≤ (fullKineticForm data c e hc).eval Φ := by
  rw [fullKineticForm_eval]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private def fullFieldSesq {d : ℕ} (κ : ℝ) :
    ((HfTensor d).form (HfTensor_bddBelow d)).domain →ₗ⋆[ℂ]
    ((HfTensor d).form (HfTensor_bddBelow d)).domain →ₗ[ℂ] ℂ where
  toFun Φ :=
    { toFun := fun Ψ =>
        ((κ ^ 2 : ℝ) : ℂ) * ((HfTensor d).form (HfTensor_bddBelow d)).toSesq Φ Ψ
      map_add' := fun Ψ₁ Ψ₂ => by simp only [map_add, mul_add]
      map_smul' := fun a Ψ => by simp only [map_smul, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' Φ₁ Φ₂ := by
    ext Ψ
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, mul_add]
  map_smul' a Φ := by
    ext Ψ
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smulₛₗ, smul_eq_mul]; ring

/-- Nonnegative free field quadratic form `κ² q_{I ⊗ H_f}[Φ]` on `Q(I ⊗ H_f)`. -/
def fullFieldForm {d : ℕ} (κ : ℝ) (_hκ : 0 < κ) :
    SemiboundedForm (Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d))) where
  domain := ((HfTensor d).form (HfTensor_bddBelow d)).domain
  toSesq := fullFieldSesq κ
  isHermitian := fun Φ Ψ => by
    change starRingEnd ℂ (((κ ^ 2 : ℝ) : ℂ) * ((HfTensor d).form (HfTensor_bddBelow d)).toSesq Φ Ψ) = _
    simp only [map_mul, Complex.conj_ofReal, ((HfTensor d).form (HfTensor_bddBelow d)).isHermitian]; rfl
  bddBelow := ⟨0, fun Φ => by
    rw [zero_mul]
    change 0 ≤ (((κ ^ 2 : ℝ) : ℂ) * ((HfTensor d).form (HfTensor_bddBelow d)).toSesq Φ Φ).re
    rw [Complex.re_ofReal_mul]
    exact mul_nonneg (sq_nonneg κ) (HfTensor_form_eval_nonneg Φ)⟩

lemma fullFieldForm_eval {d : ℕ} (κ : ℝ) (hκ : 0 < κ)
    (Φ : (fullFieldForm (d := d) κ hκ).domain) :
    (fullFieldForm (d := d) κ hκ).eval Φ =
      κ ^ 2 * ((HfTensor d).form (HfTensor_bddBelow d)).eval Φ := by
  change (((κ ^ 2 : ℝ) : ℂ) * ((HfTensor d).form (HfTensor_bddBelow d)).toSesq Φ Φ).re = _
  rw [Complex.re_ofReal_mul]; rfl

lemma fullFieldForm_eval_nonneg {d : ℕ} (κ : ℝ) (hκ : 0 < κ)
    (Φ : (fullFieldForm (d := d) κ hκ).domain) :
    0 ≤ (fullFieldForm (d := d) κ hκ).eval Φ := by
  rw [fullFieldForm_eval]
  exact mul_nonneg (sq_nonneg κ) (HfTensor_form_eval_nonneg Φ)

/-- Nonnegative quadratic form of the full-space Pauli–Fierz Hamiltonian:
`fullForm = fullKineticForm + fullFieldForm`. -/
def fullForm {d : ℕ} (data : CouplingData d) (c e κ : ℝ) (hc : 0 < c) (hκ : 0 < κ) :
    SemiboundedForm (Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d))) :=
  fullKineticForm data c e hc + fullFieldForm κ hκ

lemma fullForm_domain_eq {d : ℕ} (data : CouplingData d) (c e κ : ℝ) (hc : 0 < c) (hκ : 0 < κ) :
    (fullForm data c e κ hc hκ).domain = fullFormDomain d := by
  ext Φ
  change (Φ ∈ fullFormDomain d ∧ Φ ∈ ((HfTensor d).form (HfTensor_bddBelow d)).domain) ↔
    Φ ∈ fullFormDomain d
  exact ⟨fun h => h.1, fun h => ⟨h, h.2⟩⟩

lemma fullForm_toSesq {d : ℕ} (data : CouplingData d) (c e κ : ℝ) (hc : 0 < c) (hκ : 0 < κ)
    (Φ Ψ : (fullForm data c e κ hc hκ).domain) :
    (fullForm data c e κ hc hκ).toSesq Φ Ψ =
      ((c / 2 : ℝ) : ℂ) * (∑ μ : Fin d,
        ⟪fullKinMap data e μ ⟨Φ.1, Φ.2.1⟩, fullKinMap data e μ ⟨Ψ.1, Ψ.2.1⟩⟫_ℂ) +
      ((κ ^ 2 : ℝ) : ℂ) * ((HfTensor d).form (HfTensor_bddBelow d)).toSesq
        ⟨Φ.1, Φ.2.2⟩ ⟨Ψ.1, Ψ.2.2⟩ := rfl

lemma fullForm_eval {d : ℕ} (data : CouplingData d) (c e κ : ℝ) (hc : 0 < c) (hκ : 0 < κ)
    (Φ : (fullForm data c e κ hc hκ).domain) :
    (fullForm data c e κ hc hκ).eval Φ =
      (c / 2) * (∑ μ : Fin d, ‖fullKinMap data e μ ⟨Φ.1, Φ.2.1⟩‖ ^ 2) +
      κ ^ 2 * ((HfTensor d).form (HfTensor_bddBelow d)).eval ⟨Φ.1, Φ.2.2⟩ :=
  (SemiboundedForm.add_eval (fullKineticForm data c e hc) (fullFieldForm (d := d) κ hκ) Φ).trans
    (by rw [fullKineticForm_eval, fullFieldForm_eval]; rfl)

lemma fullForm_eval_nonneg {d : ℕ} (data : CouplingData d) (c e κ : ℝ) (hc : 0 < c) (hκ : 0 < κ)
    (Φ : (fullForm data c e κ hc hκ).domain) :
    0 ≤ (fullForm data c e κ hc hκ).eval Φ := by
  rw [fullForm_eval]
  exact add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (mul_nonneg (sq_nonneg κ) (HfTensor_form_eval_nonneg ⟨Φ.1, Φ.2.2⟩))

/-- Polymorphic closed sum-of-squares form `∑_μ ‖T_μ x‖²` for a finite family of self-adjoint operators. -/
private def sumOpSqForm {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ops : Fin d → SelfAdjointOperator H) : SemiboundedForm H where
  domain := ⨅ μ : Fin d, (ops μ).toPMap.domain
  toSesq :=
    { toFun := fun Φ =>
        { toFun := fun Ψ => ∑ μ : Fin d,
            ⟪(ops μ).toPMap ⟨Φ.1, (mem_iInf_submodule _ _).mp Φ.2 μ⟩,
              (ops μ).toPMap ⟨Ψ.1, (mem_iInf_submodule _ _).mp Ψ.2 μ⟩⟫_ℂ
          map_add' := fun Ψ₁ Ψ₂ => by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun μ _ => ?_
            rw [linearPMap_map_add_of_eq (ops μ).toPMap (Submodule.coe_add Ψ₁ Ψ₂)
              ((mem_iInf_submodule _ _).mp Ψ₁.2 μ) ((mem_iInf_submodule _ _).mp Ψ₂.2 μ)
              ((mem_iInf_submodule _ _).mp (Ψ₁ + Ψ₂).2 μ), inner_add_right]
          map_smul' := fun a Ψ => by
            rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun μ _ => ?_
            rw [linearPMap_map_smul_of_eq (ops μ).toPMap a (Submodule.coe_smul a Ψ)
              ((mem_iInf_submodule _ _).mp Ψ.2 μ) ((mem_iInf_submodule _ _).mp (a • Ψ).2 μ),
              inner_smul_right] }
      map_add' := fun Φ₁ Φ₂ => by
        ext Ψ
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [linearPMap_map_add_of_eq (ops μ).toPMap (Submodule.coe_add Φ₁ Φ₂)
          ((mem_iInf_submodule _ _).mp Φ₁.2 μ) ((mem_iInf_submodule _ _).mp Φ₂.2 μ)
          ((mem_iInf_submodule _ _).mp (Φ₁ + Φ₂).2 μ), inner_add_left]
      map_smul' := fun a Φ => by
        ext Ψ
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [linearPMap_map_smul_of_eq (ops μ).toPMap a (Submodule.coe_smul a Φ)
          ((mem_iInf_submodule _ _).mp Φ.2 μ) ((mem_iInf_submodule _ _).mp (a • Φ).2 μ),
          inner_smul_left] }
  isHermitian := fun Φ Ψ => by
    change starRingEnd ℂ (∑ μ : Fin d, _) = _
    simp only [map_sum, inner_conj_symm]; rfl
  bddBelow := ⟨0, fun Φ => by
    rw [zero_mul]
    change 0 ≤ (∑ μ : Fin d, ⟪(ops μ).toPMap _, (ops μ).toPMap _⟫_ℂ).re
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun μ _ => ?_
    have hsq : (⟪(ops μ).toPMap ⟨Φ.1, (mem_iInf_submodule _ _).mp Φ.2 μ⟩,
        (ops μ).toPMap ⟨Φ.1, (mem_iInf_submodule _ _).mp Φ.2 μ⟩⟫_ℂ).re =
        ‖(ops μ).toPMap ⟨Φ.1, (mem_iInf_submodule _ _).mp Φ.2 μ⟩‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [hsq]; exact sq_nonneg _⟩

private lemma sumOpSqForm_eval {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ops : Fin d → SelfAdjointOperator H) (Φ : (sumOpSqForm ops).domain) :
    (sumOpSqForm ops).eval Φ =
      ∑ μ : Fin d, ‖(ops μ).toPMap ⟨Φ.1, (mem_iInf_submodule _ _).mp Φ.2 μ⟩‖ ^ 2 := by
  change (∑ μ : Fin d, ⟪(ops μ).toPMap _, (ops μ).toPMap _⟫_ℂ).re = _
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun μ _ => inner_self_eq_norm_sq (𝕜 := ℂ) _

private lemma sumOpSqForm_isClosed {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (ops : Fin d → SelfAdjointOperator H) :
    (sumOpSqForm ops).IsClosed := by
  have hγ : (sumOpSqForm ops).IsCoerciveShift 1 := fun Φ => by
    rw [sumOpSqForm_eval, one_mul]
    have hnn : 0 ≤ ∑ μ : Fin d, ‖(ops μ).toPMap ⟨Φ.1, (mem_iInf_submodule _ _).mp Φ.2 μ⟩‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  refine ⟨1, hγ, Metric.complete_of_cauchySeq_tendsto fun u hu => ?_⟩
  have hH_c : CauchySeq (fun n => ((u n).val : H)) :=
    (SemiboundedForm.FormSpace.toHilbert (sumOpSqForm ops) 1 hγ).uniformContinuous.comp_cauchySeq hu
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hH_c
  have hμ_c : ∀ μ : Fin d, CauchySeq (fun n =>
      (ops μ).toPMap ⟨(u n).val.1, (mem_iInf_submodule _ _).mp (u n).val.2 μ⟩) := fun μ => by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have hd := hN m hm n hn
    rw [dist_eq_norm] at hd ⊢
    have hsub : (ops μ).toPMap ⟨(u m).val.1, (mem_iInf_submodule _ _).mp (u m).val.2 μ⟩ -
        (ops μ).toPMap ⟨(u n).val.1, (mem_iInf_submodule _ _).mp (u n).val.2 μ⟩ =
        (ops μ).toPMap ⟨(u m - u n).val.1, (mem_iInf_submodule _ _).mp (u m - u n).val.2 μ⟩ :=
      ((ops μ).toPMap.map_sub _ _).symm
    rw [hsub]
    have hsq : ‖(ops μ).toPMap ⟨(u m - u n).val.1, (mem_iInf_submodule _ _).mp (u m - u n).val.2 μ⟩‖ ^ 2 ≤
        ‖u m - u n‖ ^ 2 := by
      rw [SemiboundedForm.FormSpace.norm_sq_eq, sumOpSqForm_eval]
      have h1 : ‖(ops μ).toPMap ⟨(u m - u n).val.1, (mem_iInf_submodule _ _).mp (u m - u n).val.2 μ⟩‖ ^ 2 ≤
          ∑ ν : Fin d, ‖(ops ν).toPMap ⟨(u m - u n).val.1, (mem_iInf_submodule _ _).mp (u m - u n).val.2 ν⟩‖ ^ 2 :=
        Finset.single_le_sum (f := fun ν : Fin d =>
          ‖(ops ν).toPMap ⟨(u m - u n).val.1, (mem_iInf_submodule _ _).mp (u m - u n).val.2 ν⟩‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ μ)
      linarith [sq_nonneg ‖((u m - u n).val : H)‖]
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).trans_lt hd
  choose y hy using fun μ => cauchySeq_tendsto_of_complete (hμ_c μ)
  have hx_mem : ∀ μ : Fin d, ∃ hm : x ∈ (ops μ).toPMap.domain, (ops μ).toPMap ⟨x, hm⟩ = y μ := fun μ => by
    have hgr : (x, y μ) ∈ ((ops μ).toPMap.graph : Set _) := by
      rw [← (ops μ).isClosed.closure_eq]
      exact mem_closure_of_tendsto (hx.prodMk_nhds (hy μ)) (Eventually.of_forall fun n =>
        (ops μ).toPMap.mem_graph ⟨(u n).val.1, (mem_iInf_submodule _ _).mp (u n).val.2 μ⟩)
    rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hgr
    obtain ⟨w, hw1, hw2⟩ := hgr
    dsimp only at hw1 hw2
    have hm : x ∈ (ops μ).toPMap.domain := by rw [← hw1]; exact w.2
    refine ⟨hm, ?_⟩
    have hsub : (⟨x, hm⟩ : (ops μ).toPMap.domain) = w := Subtype.ext hw1.symm
    rw [hsub, hw2]
  have hx_dom : x ∈ (sumOpSqForm ops).domain := (mem_iInf_submodule _ _).mpr fun μ => (hx_mem μ).1
  refine ⟨⟨⟨x, hx_dom⟩⟩, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq_lim : Tendsto (fun n => ‖u n - ⟨⟨x, hx_dom⟩⟩‖ ^ 2) atTop (𝓝 0) := by
    have heq : ∀ n, ‖u n - ⟨⟨x, hx_dom⟩⟩‖ ^ 2 =
        (∑ μ : Fin d, ‖(ops μ).toPMap ⟨(u n).val.1, (mem_iInf_submodule _ _).mp (u n).val.2 μ⟩ - y μ‖ ^ 2) +
        ‖((u n).val : H) - x‖ ^ 2 := fun n => by
      rw [SemiboundedForm.FormSpace.norm_sq_eq, sumOpSqForm_eval, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun μ _ => ?_
      have hsub := (ops μ).toPMap.map_sub
        ⟨(u n).val.1, (mem_iInf_submodule _ _).mp (u n).val.2 μ⟩ ⟨x, (hx_mem μ).1⟩
      have hval : (ops μ).toPMap ⟨x, (hx_mem μ).1⟩ = y μ := (hx_mem μ).2
      rw [← hval, ← hsub]; rfl
    simp_rw [heq]
    have h1 : Tendsto (fun n => ∑ μ : Fin d,
        ‖(ops μ).toPMap ⟨(u n).val.1, (mem_iInf_submodule _ _).mp (u n).val.2 μ⟩ - y μ‖ ^ 2)
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun μ _ =>
        (tendsto_iff_norm_sub_tendsto_zero.mp (hy μ)).pow 2
    have h2 : Tendsto (fun n => ‖((u n).val : H) - x‖ ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hx).pow 2
    simpa using h1.add h2
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq_lim.sqrt

/-- Closed reference form `∑_μ ‖(-i ∂_μ ⊗ I) Φ‖²` on `⨅ μ, D(-i ∂_μ ⊗ I)`. -/
private def momSqForm (d : ℕ) :
    SemiboundedForm (Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d))) :=
  sumOpSqForm (momOpTensor d)

private lemma momSqForm_eval {d : ℕ} (Φ : (momSqForm d).domain) :
    (momSqForm d).eval Φ =
      ∑ μ : Fin d, ‖(momOpTensor d μ).toPMap ⟨Φ.1, (mem_iInf_submodule _ _).mp Φ.2 μ⟩‖ ^ 2 :=
  sumOpSqForm_eval (momOpTensor d) Φ

private lemma momSqForm_isClosed (d : ℕ) : (momSqForm d).IsClosed :=
  sumOpSqForm_isClosed (momOpTensor d)

/-- The full-space minimal-coupling quadratic form `fullForm` is closed on `fullFormDomain d`. -/
theorem fullForm_isClosed {d : ℕ} (data : CouplingData d) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) :
    (fullForm data c e κ hc hκ).IsClosed := by
  let q₀ := momSqForm d + (HfTensor d).form (HfTensor_bddBelow d)
  have hq₀_closed : q₀.IsClosed :=
    SemiboundedForm.IsClosed.add (momSqForm_isClosed d) ((HfTensor d).form_isClosed (HfTensor_bddBelow d))
  have hq₀_eval : ∀ Φ : q₀.domain,
      q₀.eval Φ = (momSqForm d).eval ⟨Φ.1, Φ.2.1⟩ + ((HfTensor d).form (HfTensor_bddBelow d)).eval ⟨Φ.1, Φ.2.2⟩ :=
    fun Φ => SemiboundedForm.add_eval (momSqForm d) ((HfTensor d).form (HfTensor_bddBelow d)) Φ
  have hmom_nn : ∀ Φ : (momSqForm d).domain, 0 ≤ (momSqForm d).eval Φ := fun Φ => by
    rw [momSqForm_eval]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hγ₀ : q₀.IsCoerciveShift 1 := fun Φ => by
    rw [hq₀_eval]; linarith [hmom_nn ⟨Φ.1, Φ.2.1⟩, HfTensor_form_eval_nonneg ⟨Φ.1, Φ.2.2⟩]
  let K_H : ℝ := 2 * e ^ 2 * ∑ μ : Fin d, 4 * ‖couplingVecInvSqrtOmega data 0 μ‖ ^ 2
  let K_0 : ℝ := 2 * e ^ 2 * ∑ μ : Fin d, 2 * ‖couplingVec data 0 μ‖ ^ 2
  have hKH_nn : 0 ≤ K_H := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  have hK0_nn : 0 ≤ K_0 := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  have hA_sum : ∀ Φ : ((HfTensor d).form (HfTensor_bddBelow d)).domain,
      2 * e ^ 2 * ∑ μ : Fin d, ‖fullFieldMultOp data μ Φ‖ ^ 2 ≤
        K_H * ((HfTensor d).form (HfTensor_bddBelow d)).eval Φ + K_0 * ‖Φ.1‖ ^ 2 := fun Φ => by
    have hsum : ∑ μ : Fin d, ‖fullFieldMultOp data μ Φ‖ ^ 2 ≤
        (∑ μ : Fin d, 4 * ‖couplingVecInvSqrtOmega data 0 μ‖ ^ 2) *
          ((HfTensor d).form (HfTensor_bddBelow d)).eval Φ +
        (∑ μ : Fin d, 2 * ‖couplingVec data 0 μ‖ ^ 2) * ‖Φ.1‖ ^ 2 := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun μ _ => norm_fullFieldMultOp_sq_le_HfTensor_form data μ Φ
    have hm := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 * e ^ 2)
    have hr : 2 * e ^ 2 * ((∑ μ : Fin d, 4 * ‖couplingVecInvSqrtOmega data 0 μ‖ ^ 2) *
          ((HfTensor d).form (HfTensor_bddBelow d)).eval Φ +
        (∑ μ : Fin d, 2 * ‖couplingVec data 0 μ‖ ^ 2) * ‖Φ.1‖ ^ 2) =
        K_H * ((HfTensor d).form (HfTensor_bddBelow d)).eval Φ + K_0 * ‖Φ.1‖ ^ 2 := by
      dsimp only [K_H, K_0]; ring
    exact hm.trans_eq hr
  have hkin_upper : ∀ Φ : fullFormDomain d,
      ∑ μ : Fin d, ‖fullKinMap data e μ Φ‖ ^ 2 ≤
        2 * (momSqForm d).eval ⟨Φ.1, Φ.2.1⟩ +
        K_H * ((HfTensor d).form (HfTensor_bddBelow d)).eval ⟨Φ.1, Φ.2.2⟩ + K_0 * ‖Φ.1‖ ^ 2 := fun Φ => by
    have hstep : ∀ μ : Fin d, ‖fullKinMap data e μ Φ‖ ^ 2 ≤
        2 * ‖(momOpTensor d μ).toPMap ⟨Φ.1, (mem_iInf_submodule _ _).mp Φ.2.1 μ⟩‖ ^ 2 +
        2 * e ^ 2 * ‖fullFieldMultOp data μ ⟨Φ.1, Φ.2.2⟩‖ ^ 2 := fun μ => by
      rw [fullKinMap_apply]
      have h2 := norm_sq_sub_two_le ((momOpTensor d μ).toPMap ⟨Φ.1, (mem_iInf_submodule _ _).mp Φ.2.1 μ⟩)
        ((e : ℂ) • fullFieldMultOp data μ ⟨Φ.1, Φ.2.2⟩)
      simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at h2
      linarith only [h2]
    have hsum : ∑ μ : Fin d, ‖fullKinMap data e μ Φ‖ ^ 2 ≤
        2 * (momSqForm d).eval ⟨Φ.1, Φ.2.1⟩ +
        2 * e ^ 2 * ∑ μ : Fin d, ‖fullFieldMultOp data μ ⟨Φ.1, Φ.2.2⟩‖ ^ 2 := by
      rw [momSqForm_eval]
      calc ∑ μ : Fin d, ‖fullKinMap data e μ Φ‖ ^ 2
          ≤ ∑ μ : Fin d, (2 * ‖(momOpTensor d μ).toPMap ⟨Φ.1, (mem_iInf_submodule _ _).mp Φ.2.1 μ⟩‖ ^ 2 +
              2 * e ^ 2 * ‖fullFieldMultOp data μ ⟨Φ.1, Φ.2.2⟩‖ ^ 2) := Finset.sum_le_sum fun μ _ => hstep μ
        _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith only [hsum, hA_sum ⟨Φ.1, Φ.2.2⟩]
  have hmom_upper : ∀ Φ : fullFormDomain d,
      (momSqForm d).eval ⟨Φ.1, Φ.2.1⟩ ≤
        2 * (∑ μ : Fin d, ‖fullKinMap data e μ Φ‖ ^ 2) +
        K_H * ((HfTensor d).form (HfTensor_bddBelow d)).eval ⟨Φ.1, Φ.2.2⟩ + K_0 * ‖Φ.1‖ ^ 2 := fun Φ => by
    have hstep : ∀ μ : Fin d, ‖(momOpTensor d μ).toPMap ⟨Φ.1, (mem_iInf_submodule _ _).mp Φ.2.1 μ⟩‖ ^ 2 ≤
        2 * ‖fullKinMap data e μ Φ‖ ^ 2 + 2 * e ^ 2 * ‖fullFieldMultOp data μ ⟨Φ.1, Φ.2.2⟩‖ ^ 2 := fun μ => by
      have heq : (momOpTensor d μ).toPMap ⟨Φ.1, (mem_iInf_submodule _ _).mp Φ.2.1 μ⟩ =
          fullKinMap data e μ Φ + (e : ℂ) • fullFieldMultOp data μ ⟨Φ.1, Φ.2.2⟩ := by
        rw [fullKinMap_apply]; abel
      rw [heq]
      have h2 := norm_sq_add_two_le (fullKinMap data e μ Φ) ((e : ℂ) • fullFieldMultOp data μ ⟨Φ.1, Φ.2.2⟩)
      simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at h2
      linarith only [h2]
    have hsum : (momSqForm d).eval ⟨Φ.1, Φ.2.1⟩ ≤
        2 * (∑ μ : Fin d, ‖fullKinMap data e μ Φ‖ ^ 2) +
        2 * e ^ 2 * ∑ μ : Fin d, ‖fullFieldMultOp data μ ⟨Φ.1, Φ.2.2⟩‖ ^ 2 := by
      rw [momSqForm_eval]
      calc ∑ μ : Fin d, ‖(momOpTensor d μ).toPMap ⟨Φ.1, (mem_iInf_submodule _ _).mp Φ.2.1 μ⟩‖ ^ 2
          ≤ ∑ μ : Fin d, (2 * ‖fullKinMap data e μ Φ‖ ^ 2 +
              2 * e ^ 2 * ‖fullFieldMultOp data μ ⟨Φ.1, Φ.2.2⟩‖ ^ 2) := Finset.sum_le_sum fun μ _ => hstep μ
        _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith only [hsum, hA_sum ⟨Φ.1, Φ.2.2⟩]
  let m : ℝ := min (c / 4) (κ ^ 2 / (K_H + 1))
  have hm_pos : 0 < m := lt_min (by positivity) (div_pos (sq_pos_of_pos hκ) (by linarith))
  let γ : ℝ := 1 + m + m * K_0
  have hγ_ge1 : 1 ≤ γ := by dsimp only [γ]; nlinarith [hm_pos.le, hK0_nn]
  have hγ : (fullForm data c e κ hc hκ).IsCoerciveShift γ := fun Φ => by
    have hnn := fullForm_eval_nonneg data c e κ hc hκ Φ
    have hsq : 0 ≤ ‖Φ.1‖ ^ 2 := sq_nonneg _
    nlinarith only [hnn, hγ_ge1, hsq]
  let c₂ : ℝ := max (2 * (c / 2)) (κ ^ 2 + (c / 2) * K_H) + ((c / 2) * K_0 + γ) + 1
  have hc₂_pos : 0 < c₂ := by
    dsimp only [c₂]
    have h1 : 0 ≤ max (2 * (c / 2)) (κ ^ 2 + (c / 2) * K_H) := le_max_of_le_left (by positivity)
    have h2 : 0 ≤ (c / 2) * K_0 + γ := by positivity
    linarith
  have hdom_eq : (fullForm data c e κ hc hκ).domain = q₀.domain := fullForm_domain_eq data c e κ hc hκ
  have hq₀_eq : ∀ Φ : (fullForm data c e κ hc hκ).domain,
      q₀.eval ⟨Φ.1, hdom_eq ▸ Φ.2⟩ =
        (momSqForm d).eval ⟨Φ.1, Φ.2.1.1⟩ + ((HfTensor d).form (HfTensor_bddBelow d)).eval ⟨Φ.1, Φ.2.2⟩ :=
    fun Φ => hq₀_eval ⟨Φ.1, hdom_eq ▸ Φ.2⟩
  refine isClosed_of_equiv_norm hq₀_closed hdom_eq hγ hγ₀ hm_pos hc₂_pos (fun Φ => ?_) (fun Φ => ?_)
  · rw [hq₀_eq Φ, fullForm_eval]
    have hmom := hmom_upper ⟨Φ.1, Φ.2.1⟩
    have hSnn : 0 ≤ ∑ μ : Fin d, ‖fullKinMap data e μ ⟨Φ.1, Φ.2.1⟩‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hHnn : 0 ≤ ((HfTensor d).form (HfTensor_bddBelow d)).eval ⟨Φ.1, Φ.2.2⟩ :=
      HfTensor_form_eval_nonneg ⟨Φ.1, Φ.2.2⟩
    have hNnn : 0 ≤ ‖Φ.1‖ ^ 2 := sq_nonneg _
    have hm1 : 2 * m ≤ c / 2 := by have h : m ≤ c / 4 := min_le_left _ _; linarith
    have hm2 : m * (K_H + 1) ≤ κ ^ 2 :=
      (le_div_iff₀ (by linarith : 0 < K_H + 1)).mp (min_le_right _ _)
    have hmul : m * (momSqForm d).eval ⟨Φ.1, Φ.2.1.1⟩ ≤
        (2 * m) * (∑ μ : Fin d, ‖fullKinMap data e μ ⟨Φ.1, Φ.2.1⟩‖ ^ 2) +
        (m * K_H) * ((HfTensor d).form (HfTensor_bddBelow d)).eval ⟨Φ.1, Φ.2.2⟩ +
        (m * K_0) * ‖Φ.1‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hmom hm_pos.le; linarith only [this]
    have h1 := mul_le_mul_of_nonneg_right hm1 hSnn
    have h2 := mul_le_mul_of_nonneg_right hm2 hHnn
    have h3 : m + m * K_0 ≤ γ := by dsimp only [γ]; linarith
    have h4 := mul_le_mul_of_nonneg_right h3 hNnn
    linarith only [hmul, h1, h2, h4]
  · rw [hq₀_eq Φ, fullForm_eval]
    have hkin := hkin_upper ⟨Φ.1, Φ.2.1⟩
    have hMnn : 0 ≤ (momSqForm d).eval ⟨Φ.1, Φ.2.1.1⟩ := hmom_nn ⟨Φ.1, Φ.2.1.1⟩
    have hHnn : 0 ≤ ((HfTensor d).form (HfTensor_bddBelow d)).eval ⟨Φ.1, Φ.2.2⟩ :=
      HfTensor_form_eval_nonneg ⟨Φ.1, Φ.2.2⟩
    have hNnn : 0 ≤ ‖Φ.1‖ ^ 2 := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hkin (by positivity : 0 ≤ c / 2)
    have h2nn : 0 ≤ (c / 2) * K_0 + γ := by positivity
    have h1nn : 0 ≤ max (2 * (c / 2)) (κ ^ 2 + (c / 2) * K_H) := le_max_of_le_left (by positivity)
    have hcM : 2 * (c / 2) ≤ c₂ := by
      have h1 : 2 * (c / 2) ≤ max (2 * (c / 2)) (κ ^ 2 + (c / 2) * K_H) := le_max_left _ _
      dsimp only [c₂]; linarith only [h1, h2nn]
    have hcH : κ ^ 2 + (c / 2) * K_H ≤ c₂ := by
      have h1 : κ ^ 2 + (c / 2) * K_H ≤ max (2 * (c / 2)) (κ ^ 2 + (c / 2) * K_H) := le_max_right _ _
      dsimp only [c₂]; linarith only [h1, h2nn]
    have hcN : (c / 2) * K_0 + γ ≤ c₂ := by dsimp only [c₂]; linarith only [h1nn]
    have h1 := mul_le_mul_of_nonneg_right hcM hMnn
    have h2 := mul_le_mul_of_nonneg_right hcH hHnn
    have h3 := mul_le_mul_of_nonneg_right hcN hNnn
    linarith only [hmul, h1, h2, h3]

/-- Closed-form split identity: on `(fullForm ...).closure.domain`, the closed form splits
exactingly into the sum of `fullKineticForm` and `fullFieldForm`. -/
theorem fullForm_closure_eval_eq_add {d : ℕ} (data : CouplingData d) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) (Φ : (fullForm data c e κ hc hκ).closure.domain) :
    ∃ (hkin : Φ.1 ∈ (fullKineticForm data c e hc).domain)
      (hfld : Φ.1 ∈ (fullFieldForm (d := d) κ hκ).domain),
      (fullForm data c e κ hc hκ).closure.eval Φ =
        (fullKineticForm data c e hc).eval ⟨Φ.1, hkin⟩ +
        (fullFieldForm (d := d) κ hκ).eval ⟨Φ.1, hfld⟩ := by
  have hcl : (fullForm data c e κ hc hκ).closure = fullForm data c e κ hc hκ :=
    SemiboundedForm.closure_eq_self (fullForm_isClosed data c e κ hc hκ)
  have hmem : Φ.1 ∈ (fullForm data c e κ hc hκ).domain :=
    (SetLike.ext_iff.mp (congrArg SemiboundedForm.domain hcl) Φ.1).mp Φ.2
  refine ⟨hmem.1, hmem.2, ?_⟩
  have hev : (fullForm data c e κ hc hκ).closure.eval Φ =
      (fullForm data c e κ hc hκ).eval ⟨Φ.1, hmem⟩ :=
    semiboundedForm_eval_eq_of_eq hcl Φ.2 hmem
  rw [hev]
  exact SemiboundedForm.add_eval (fullKineticForm data c e hc) (fullFieldForm (d := d) κ hκ) ⟨Φ.1, hmem⟩

lemma negLaplacianTensor_domain_le_momOpTensor_domain {d : ℕ} (μ : Fin d) :
    (negLaplacianTensor d).toPMap.domain ≤ (momOpTensor d μ).toPMap.domain := by
  intro Φ hΦ
  change Φ ∈ (momOpVec d (FockSpace (TransversePhotonSpace d)) μ).toPMap.domain
  rw [mem_momOpVec_domain_iff]
  have hN : MemLp (fun P : Vec d => ((‖P‖ ^ 2 : ℝ) : ℂ) •
      (physFourierVecₗᵢ d (FockSpace (TransversePhotonSpace d)) Φ : Vec d → _) P) 2 volume :=
    (mem_negLaplacianVec_domain_iff Φ).mp hΦ
  have hmeas : AEStronglyMeasurable (fun P : Vec d => (P μ : ℂ) •
      (physFourierVecₗᵢ d (FockSpace (TransversePhotonSpace d)) Φ : Vec d → _) P) volume :=
    (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ μ)).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable _)
  refine (hN.norm.add (Lp.memLp (physFourierVecₗᵢ d _ Φ)).norm).mono' hmeas (Eventually.of_forall fun P => ?_)
  simp only [Pi.add_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖P‖)]
  have h1 : |P μ| ≤ ‖P‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le P μ
  have h2 : ‖P‖ ≤ ‖P‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖P‖ - 1 / 2)]
  have h3 : |P μ| ≤ ‖P‖ ^ 2 + 1 := h1.trans h2
  have h4 := mul_le_mul_of_nonneg_right h3 (norm_nonneg ((physFourierVecₗᵢ d _ Φ : Vec d → _) P))
  linarith

lemma tensorCore_le_fullFormDomain (d : ℕ) :
    tensorCore d (ballCore d) ≤ fullFormDomain d := by
  have hle_free := tensorCore_le_freeCombinedOp_domain d zero_lt_one zero_lt_one
    (Hf_isSemiboundedBelow_zero d) (ballCore_le_Hf_domain d)
  intro Φ hΦ
  have hdom := (SetLike.ext_iff.mp (freeCombinedOp_domain_eq d zero_lt_one zero_lt_one
    (Hf_isSemiboundedBelow_zero d)) Φ).mp (hle_free hΦ)
  refine ⟨(mem_iInf_submodule _ _).mpr fun μ => negLaplacianTensor_domain_le_momOpTensor_domain μ hdom.1,
    ((HfTensor d).form_hasFormCore_domain (HfTensor_bddBelow d)).le_domain hdom.2⟩

lemma fullFormDomain_dense (d : ℕ) :
    Dense (fullFormDomain d : Set (Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d)))) := by
  have hfree_dense : Dense ((freeCombinedOp d (a := 1) (b := 1) zero_lt_one (Hf d)).toPMap.domain :
      Set (Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d)))) :=
    (freeCombinedOp d (a := 1) (b := 1) zero_lt_one (Hf d)).dense_domain
  refine hfree_dense.mono fun Φ hΦ => ?_
  have hdom := (SetLike.ext_iff.mp (freeCombinedOp_domain_eq d zero_lt_one zero_lt_one
    (Hf_isSemiboundedBelow_zero d)) Φ).mp hΦ
  exact ⟨(mem_iInf_submodule _ _).mpr fun μ => negLaplacianTensor_domain_le_momOpTensor_domain μ hdom.1,
    ((HfTensor d).form_hasFormCore_domain (HfTensor_bddBelow d)).le_domain hdom.2⟩

lemma fullForm_dense_domain {d : ℕ} (data : CouplingData d) (c e κ : ℝ) (hc : 0 < c) (hκ : 0 < κ) :
    Dense ((fullForm data c e κ hc hκ).domain :
      Set (Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d)))) := by
  rw [fullForm_domain_eq]; exact fullFormDomain_dense d

/-- **Full-Space Minimal-Coupling Pauli–Fierz Hamiltonian**:
`H = (c/2) (-i∇ - e A(x))² + κ² H_f` on `L²(ℝ^d; FockSpace (TransversePhotonSpace d))`,
defined as the Friedrichs self-adjoint operator of the closed nonnegative quadratic form `fullForm`. -/
def fullHamiltonian {d : ℕ} (data : CouplingData d) (c e κ : ℝ) (hc : 0 < c) (hκ : 0 < κ) :
    SelfAdjointOperator (Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d))) :=
  (fullForm data c e κ hc hκ).toSelfAdjointOperator
    (fullForm_isClosed data c e κ hc hκ) (fullForm_dense_domain data c e κ hc hκ)

lemma fullHamiltonian_isSemiboundedBelow_zero {d : ℕ} (data : CouplingData d) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) :
    (fullHamiltonian data c e κ hc hκ).toPMap.IsSemiboundedBelow 0 :=
  SemiboundedForm.associatedPMap_isSemiboundedBelow (fullForm_dense_domain data c e κ hc hκ)
    fun Φ => by rw [zero_mul]; exact fullForm_eval_nonneg data c e κ hc hκ Φ

lemma fullHamiltonian_bddBelow {d : ℕ} (data : CouplingData d) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) :
    (fullHamiltonian data c e κ hc hκ).toPMap.BddBelow :=
  ⟨0, fullHamiltonian_isSemiboundedBelow_zero data c e κ hc hκ⟩

theorem fullHamiltonian_form_eq {d : ℕ} (data : CouplingData d) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) :
    (fullHamiltonian data c e κ hc hκ).form (fullHamiltonian_bddBelow data c e κ hc hκ) =
      fullForm data c e κ hc hκ := by
  have hcl := fullForm_isClosed data c e κ hc hκ
  have hD := fullForm_dense_domain data c e κ hc hκ
  refine SemiboundedForm.eq_of_hasFormCore_eq
    ((fullHamiltonian data c e κ hc hκ).form_isClosed _) hcl
    ((fullHamiltonian data c e κ hc hκ).form_hasFormCore_domain _)
    (SemiboundedForm.hasFormCore_associatedDomain hcl hD) fun Φ => ?_
  rw [(fullHamiltonian data c e κ hc hκ).form_eval_domain]
  exact congrArg Complex.re
    (SemiboundedForm.associatedPMap_inner (fullForm data c e κ hc hκ) hD Φ
      ⟨Φ.1, (fullForm data c e κ hc hκ).associatedDomain_le Φ.2⟩)

end FullHamiltonian

/-! ### 4. Direct-Integral Fiber Decomposition, Exact Domain, Smooth Core, and Spectral Bottom -/

section FiberDecomposition

/-- Pointwise a.e. strong measurability of applying a measurable family of nonnegative self-adjoint
operators `A x` to an `L²` section `f` taking values in `D(A x)` a.e., proved via the Yosida
approximants `n (1 - n (A x + n)⁻¹) f(x) = n (A x + n)⁻¹ (A x f(x)) → A x f(x)`. -/
private lemma aestronglyMeasurable_directIntegral_apply {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : X → SelfAdjointOperator K) (hA : IsMeasurableOperatorFamily μ A)
    (h0 : ∀ x, (A x).toPMap.IsSemiboundedBelow 0)
    (f : Lp K 2 μ) (hf : ∀ᵐ x ∂μ, (f : X → K) x ∈ (A x).toPMap.domain) :
    open Classical in
    AEStronglyMeasurable (fun x => if h : (f : X → K) x ∈ (A x).toPMap.domain
      then (A x).toPMap ⟨(f : X → K) x, h⟩ else 0) μ := by
  classical
  have hres_fam : ∀ n : ℕ,
      ∃ (hRm : IsStronglyMeasurableFamily μ
          (fun x => resolvent (A x).toPMap ((-(n + 1 : ℝ) : ℝ) : ℂ)))
        (hRb : IsEssBoundedFamily μ
          (fun x => resolvent (A x).toPMap ((-(n + 1 : ℝ) : ℝ) : ℂ)) (0 - (-(n + 1 : ℝ)))⁻¹),
        resolvent (directIntegralOp μ A hA).toPMap ((-(n + 1 : ℝ) : ℝ) : ℂ) =
          decomposableCLM μ hRm hRb := fun n =>
    resolvent_directIntegralOp_real A hA (Eventually.of_forall h0) (by positivity |> neg_lt_zero.mpr)
  choose hRm hRb hReq using hres_fam
  let g : ℕ → X → K := fun n x =>
    ((n + 1 : ℝ) : ℂ) • ((f : X → K) x -
      ((n + 1 : ℝ) : ℂ) • (decomposableCLM μ (hRm n) (hRb n) f : X → K) x)
  have hg_meas : ∀ n : ℕ, AEStronglyMeasurable (g n) μ := fun n =>
    aestronglyMeasurable_const.smul ((Lp.aestronglyMeasurable f).sub
      (aestronglyMeasurable_const.smul (Lp.aestronglyMeasurable (decomposableCLM μ (hRm n) (hRb n) f))))
  have hg_coe : ∀ᵐ x ∂μ, ∀ n : ℕ,
      (decomposableCLM μ (hRm n) (hRb n) f : X → K) x =
        resolvent (A x).toPMap ((-(n + 1 : ℝ) : ℝ) : ℂ) ((f : X → K) x) :=
    ae_all_iff.mpr fun n => decomposableCLM_coeFn (hRm n) (hRb n) f
  have hlim_single : ∀ (T : SelfAdjointOperator K) (hT0 : T.toPMap.IsSemiboundedBelow 0) (w : K),
      Tendsto (fun n : ℕ => ((n + 1 : ℝ) : ℂ) • resolvent T.toPMap ((-(n + 1 : ℝ) : ℝ) : ℂ) w)
        atTop (𝓝 w) := fun T hT0 w => by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨u, hu_dom, hu_dist⟩ := Metric.mem_closure_iff.mp (T.dense_domain w) (ε / 3) (by linarith)
    rw [dist_eq_norm] at hu_dist
    have hnorm_u : ‖w - u‖ < ε / 3 := hu_dist
    have hN_ex : ∃ N : ℕ, (‖T.toPMap ⟨u, hu_dom⟩‖ + 1) / (N + 1 : ℝ) < ε / 3 := by
      obtain ⟨N, hN⟩ := exists_nat_gt (3 * (‖T.toPMap ⟨u, hu_dom⟩‖ + 1) / ε)
      refine ⟨N, ?_⟩
      have hpos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
      rw [div_lt_iff₀ hpos]
      have h1 : 3 * (‖T.toPMap ⟨u, hu_dom⟩‖ + 1) < (N : ℝ) * ε := by
        rwa [div_lt_iff₀ hε] at hN
      nlinarith
    obtain ⟨N, hN⟩ := hN_ex
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    rw [dist_eq_norm]
    let m : ℝ := (n + 1 : ℝ)
    have hm_pos : 0 < m := by positivity
    have hres_m := mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint hT0 (neg_lt_zero.mpr hm_pos)
    have hR_le : ‖resolvent T.toPMap ((-m : ℝ) : ℂ)‖ ≤ m⁻¹ := by
      simpa using hres_m.2
    have hmR_le : ‖(m : ℂ) • resolvent T.toPMap ((-m : ℝ) : ℂ)‖ ≤ 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hm_pos.le]
      exact (mul_le_mul_of_nonneg_left hR_le hm_pos.le).trans_eq (mul_inv_cancel₀ hm_pos.ne')
    have hu_id : (m : ℂ) • resolvent T.toPMap ((-m : ℝ) : ℂ) u - u =
        -resolvent T.toPMap ((-m : ℝ) : ℂ) (T.toPMap ⟨u, hu_dom⟩) := by
      have h1 := resolvent_subScalar_apply hres_m.1 ⟨u, hu_dom⟩
      have hsc : T.toPMap ⟨u, hu_dom⟩ - ((-m : ℝ) : ℂ) • u = T.toPMap ⟨u, hu_dom⟩ + (m : ℂ) • u := by
        rw [Complex.ofReal_neg, neg_smul, sub_neg_eq_add]
      change resolvent T.toPMap ((-m : ℝ) : ℂ) (T.toPMap ⟨u, hu_dom⟩ - ((-m : ℝ) : ℂ) • u) = u at h1
      rw [hsc, map_add, map_smul] at h1
      calc (m : ℂ) • resolvent T.toPMap ((-m : ℝ) : ℂ) u - u
          = (m : ℂ) • resolvent T.toPMap ((-m : ℝ) : ℂ) u -
              (resolvent T.toPMap ((-m : ℝ) : ℂ) (T.toPMap ⟨u, hu_dom⟩) +
                (m : ℂ) • resolvent T.toPMap ((-m : ℝ) : ℂ) u) := by rw [h1]
        _ = -resolvent T.toPMap ((-m : ℝ) : ℂ) (T.toPMap ⟨u, hu_dom⟩) := by abel
    have hterm2 : ‖(m : ℂ) • resolvent T.toPMap ((-m : ℝ) : ℂ) u - u‖ < ε / 3 := by
      rw [hu_id, norm_neg]
      have h1 : ‖resolvent T.toPMap ((-m : ℝ) : ℂ) (T.toPMap ⟨u, hu_dom⟩)‖ ≤
          m⁻¹ * ‖T.toPMap ⟨u, hu_dom⟩‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hR_le (norm_nonneg _))
      have h2 : m⁻¹ * ‖T.toPMap ⟨u, hu_dom⟩‖ ≤ (‖T.toPMap ⟨u, hu_dom⟩‖ + 1) / (N + 1 : ℝ) := by
        rw [inv_mul_eq_div]
        have hmN : (N + 1 : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast Nat.add_le_add_right hn 1
        exact div_le_div₀ (by positivity) (by linarith) (by positivity) hmN
      exact (h1.trans h2).trans_lt hN
    have hsplit : (m : ℂ) • resolvent T.toPMap ((-m : ℝ) : ℂ) w - w =
        ((m : ℂ) • resolvent T.toPMap ((-m : ℝ) : ℂ)) (w - u) +
        ((m : ℂ) • resolvent T.toPMap ((-m : ℝ) : ℂ) u - u) - (w - u) := by
      simp only [smul_apply, map_sub]; abel
    rw [hsplit]
    have hterm1 : ‖((m : ℂ) • resolvent T.toPMap ((-m : ℝ) : ℂ)) (w - u)‖ ≤ ‖w - u‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hmR_le)
    calc ‖_‖ ≤ ‖((m : ℂ) • resolvent T.toPMap ((-m : ℝ) : ℂ)) (w - u) +
            ((m : ℂ) • resolvent T.toPMap ((-m : ℝ) : ℂ) u - u)‖ + ‖w - u‖ := norm_sub_le _ _
      _ ≤ (‖((m : ℂ) • resolvent T.toPMap ((-m : ℝ) : ℂ)) (w - u)‖ +
            ‖(m : ℂ) • resolvent T.toPMap ((-m : ℝ) : ℂ) u - u‖) + ‖w - u‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith only [hterm1, hterm2, hnorm_u]
      _ = ε := by ring
  refine aestronglyMeasurable_of_tendsto_ae atTop hg_meas ?_
  filter_upwards [hf, hg_coe] with x hfx hgx
  simp only [hfx, ↓reduceDIte]
  have hgn_eq : ∀ n : ℕ, g n x =
      ((n + 1 : ℝ) : ℂ) • resolvent (A x).toPMap ((-(n + 1 : ℝ) : ℝ) : ℂ)
        ((A x).toPMap ⟨(f : X → K) x, hfx⟩) := fun n => by
    dsimp only [g]
    rw [hgx n]
    congr 1
    let m : ℝ := (n + 1 : ℝ)
    have hres_n := (mem_operatorResolventSet_of_lt_lowerBound (A x).isSelfAdjoint (h0 x)
      (by dsimp only [m]; positivity |> neg_lt_zero.mpr : -m < 0)).1
    have h1 := resolvent_subScalar_apply hres_n ⟨(f : X → K) x, hfx⟩
    have hsc : (A x).toPMap ⟨(f : X → K) x, hfx⟩ - ((-m : ℝ) : ℂ) • (f : X → K) x =
        (A x).toPMap ⟨(f : X → K) x, hfx⟩ + (m : ℂ) • (f : X → K) x := by
      rw [Complex.ofReal_neg, neg_smul, sub_neg_eq_add]
    change resolvent (A x).toPMap ((-m : ℝ) : ℂ)
      ((A x).toPMap ⟨(f : X → K) x, hfx⟩ - ((-m : ℝ) : ℂ) • (f : X → K) x) = (f : X → K) x at h1
    rw [hsc, map_add, map_smul] at h1
    calc (f : X → K) x - (m : ℂ) • resolvent (A x).toPMap ((-m : ℝ) : ℂ) ((f : X → K) x)
        = (resolvent (A x).toPMap ((-m : ℝ) : ℂ) ((A x).toPMap ⟨(f : X → K) x, hfx⟩) +
            (m : ℂ) • resolvent (A x).toPMap ((-m : ℝ) : ℂ) ((f : X → K) x)) -
          (m : ℂ) • resolvent (A x).toPMap ((-m : ℝ) : ℂ) ((f : X → K) x) := by rw [h1]
      _ = resolvent (A x).toPMap ((-m : ℝ) : ℂ) ((A x).toPMap ⟨(f : X → K) x, hfx⟩) := by abel
  simp_rw [hgn_eq]
  exact hlim_single (A x) (h0 x) ((A x).toPMap ⟨(f : X → K) x, hfx⟩)

/-- Uniform fiber graph-norm equivalence implies exact domain equality of direct integrals. -/
private lemma directIntegralOp_domain_eq_of_equiv_norm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A B : X → SelfAdjointOperator K) (hA : IsMeasurableOperatorFamily μ A)
    (hB : IsMeasurableOperatorFamily μ B)
    (hA0 : ∀ x, (A x).toPMap.IsSemiboundedBelow 0) (hB0 : ∀ x, (B x).toPMap.IsSemiboundedBelow 0)
    (hdom : ∀ x, (A x).toPMap.domain = (B x).toPMap.domain)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hle₁ : ∀ x (v : (B x).toPMap.domain),
      ‖(A x).toPMap ⟨v.1, (hdom x).symm ▸ v.2⟩‖ ≤ C₁ * (‖(B x).toPMap v‖ + ‖v.1‖))
    (hle₂ : ∀ x (v : (A x).toPMap.domain),
      ‖(B x).toPMap ⟨v.1, (hdom x) ▸ v.2⟩‖ ≤ C₂ * (‖(A x).toPMap v‖ + ‖v.1‖)) :
    (directIntegralOp μ A hA).toPMap.domain = (directIntegralOp μ B hB).toPMap.domain := by
  classical
  have hdir : ∀ (P Q : X → SelfAdjointOperator K) (hP : IsMeasurableOperatorFamily μ P)
      (hQ : IsMeasurableOperatorFamily μ Q)
      (hP0 : ∀ x, (P x).toPMap.IsSemiboundedBelow 0)
      (hPQ : ∀ x, (P x).toPMap.domain = (Q x).toPMap.domain)
      {C : ℝ} (hC : 0 ≤ C)
      (hle : ∀ x (v : (Q x).toPMap.domain),
        ‖(P x).toPMap ⟨v.1, (hPQ x).symm ▸ v.2⟩‖ ≤ C * (‖(Q x).toPMap v‖ + ‖v.1‖)),
      (directIntegralOp μ Q hQ).toPMap.domain ≤ (directIntegralOp μ P hP).toPMap.domain := by
    intro P Q hP hQ hP0 hPQ C hC hle f ⟨hfQ, hfQ_lp⟩
    have hfP : ∀ᵐ x ∂μ, (f : X → K) x ∈ (P x).toPMap.domain :=
      hfQ.mono fun x hx => (hPQ x).symm ▸ hx
    refine ⟨hfP, ?_⟩
    have hmeas := aestronglyMeasurable_directIntegral_apply P hP hP0 f hfP
    refine ((hfQ_lp.norm.add (Lp.memLp f).norm).const_mul C).mono' hmeas ?_
    filter_upwards [hfQ, hfP] with x hxQ hxP
    simp only [hxQ, hxP, ↓reduceDIte, Pi.add_apply]
    exact hle x ⟨(f : X → K) x, hxQ⟩
  exact le_antisymm
    (hdir B A hB hA hB0 (fun x => (hdom x).symm) hC₂ hle₂)
    (hdir A B hA hB hA0 hdom hC₁ hle₁)

private lemma selfAdjoint_form_eq_of_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A B : SelfAdjointOperator H} (h : A = B)
    (hA : A.toPMap.BddBelow) (hB : B.toPMap.BddBelow) :
    A.form hA = B.form hB := by
  subst h; rfl

private lemma conjUnitary_symm_apply_of_mem {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (T : SelfAdjointOperator H₂) {x : H₁}
    (hx : x ∈ (T.conjUnitary U.symm).toPMap.domain) (hUx : U x ∈ T.toPMap.domain) :
    U ((T.conjUnitary U.symm).toPMap ⟨x, hx⟩) = T.toPMap ⟨U x, hUx⟩ := by
  have h1 := conjUnitary_apply U.symm T.toPMap ⟨U x, hUx⟩
  have hsub : (⟨x, hx⟩ : (T.conjUnitary U.symm).toPMap.domain) =
      ⟨U.symm (U x), conjUnitary_mem U.symm T.toPMap hUx⟩ :=
    Subtype.ext (U.symm_apply_apply x).symm
  rw [hsub]
  exact (congrArg U h1).trans (U.apply_symm_apply _)

/-- Polymorphic Parseval integration by parts:
`∑_μ ⟪(-i ∂_μ ⊗ I) Φ, (-i ∂_μ ⊗ I) Ψ⟫ = ⟪Φ, (-Δ ⊗ I) Ψ⟫`. -/
private lemma sum_inner_momOpVec_eq_inner_negLaplacianVec {d : ℕ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Φ : Lp K 2 (volume : Measure (Vec d)))
    (hΦ : ∀ μ : Fin d, Φ ∈ (momOpVec d K μ).toPMap.domain)
    (Ψ : (negLaplacianVec d K).toPMap.domain)
    (hΨ : ∀ μ : Fin d, Ψ.1 ∈ (momOpVec d K μ).toPMap.domain) :
    ∑ μ : Fin d, ⟪(momOpVec d K μ).toPMap ⟨Φ, hΦ μ⟩, (momOpVec d K μ).toPMap ⟨Ψ.1, hΨ μ⟩⟫_ℂ =
      ⟪Φ, (negLaplacianVec d K).toPMap Ψ⟫_ℂ := by
  let F := physFourierVecₗᵢ d K
  have hΦ_m : ∀ μ : Fin d, F Φ ∈ (momMultOpVec d K μ).toPMap.domain := fun μ => by
    rw [momMultOpVec, mem_scalarMultOpVec_domain_iff]; exact (mem_momOpVec_domain_iff μ Φ).mp (hΦ μ)
  have hΨ_m : ∀ μ : Fin d, F Ψ.1 ∈ (momMultOpVec d K μ).toPMap.domain := fun μ => by
    rw [momMultOpVec, mem_scalarMultOpVec_domain_iff]; exact (mem_momOpVec_domain_iff μ Ψ.1).mp (hΨ μ)
  have hF_apply : ∀ (μ : Fin d) (x : Lp K 2 volume) (hx : x ∈ (momOpVec d K μ).toPMap.domain)
      (hxm : F x ∈ (momMultOpVec d K μ).toPMap.domain),
      F ((momOpVec d K μ).toPMap ⟨x, hx⟩) = (momMultOpVec d K μ).toPMap ⟨F x, hxm⟩ := fun μ x hx hxm =>
    conjUnitary_symm_apply_of_mem F (momMultOpVec d K μ) hx hxm
  have hterm : ∀ μ : Fin d,
      ⟪(momOpVec d K μ).toPMap ⟨Φ, hΦ μ⟩, (momOpVec d K μ).toPMap ⟨Ψ.1, hΨ μ⟩⟫_ℂ =
      ∫ P : Vec d, ((P μ ^ 2 : ℝ) : ℂ) * ⟪(F Φ : Vec d → K) P, (F Ψ.1 : Vec d → K) P⟫_ℂ := fun μ => by
    rw [← F.inner_map_map, hF_apply μ Φ (hΦ μ) (hΦ_m μ), hF_apply μ Ψ.1 (hΨ μ) (hΨ_m μ), L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [scalarMultOpVec_coeFn_ae (m := fun P : Vec d => P μ)
        (PiLp.continuous_apply 2 _ μ).aestronglyMeasurable ⟨F Φ, hΦ_m μ⟩,
      scalarMultOpVec_coeFn_ae (m := fun P : Vec d => P μ)
        (PiLp.continuous_apply 2 _ μ).aestronglyMeasurable ⟨F Ψ.1, hΨ_m μ⟩] with P h1 h2
    dsimp only [momMultOpVec]
    rw [h1, h2, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc]
    congr 1; push_cast; ring
  have hint : ∀ μ : Fin d, Integrable (fun P : Vec d => ((P μ ^ 2 : ℝ) : ℂ) *
      ⟪(F Φ : Vec d → K) P, (F Ψ.1 : Vec d → K) P⟫_ℂ) volume := fun μ => by
    refine (L2.integrable_inner ((momMultOpVec d K μ).toPMap ⟨F Φ, hΦ_m μ⟩)
      ((momMultOpVec d K μ).toPMap ⟨F Ψ.1, hΨ_m μ⟩)).congr ?_
    filter_upwards [scalarMultOpVec_coeFn_ae (m := fun P : Vec d => P μ)
        (PiLp.continuous_apply 2 _ μ).aestronglyMeasurable ⟨F Φ, hΦ_m μ⟩,
      scalarMultOpVec_coeFn_ae (m := fun P : Vec d => P μ)
        (PiLp.continuous_apply 2 _ μ).aestronglyMeasurable ⟨F Ψ.1, hΨ_m μ⟩] with P h1 h2
    dsimp only [momMultOpVec]
    rw [h1, h2, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc]
    congr 1; push_cast; ring
  simp_rw [hterm]
  rw [← integral_finsetSum Finset.univ fun μ _ => hint μ, ← F.inner_map_map]
  have hΨ_sq : F Ψ.1 ∈ (momSqMultOpVec d K).toPMap.domain := by
    rw [momSqMultOpVec, mem_scalarMultOpVec_domain_iff]
    exact (mem_negLaplacianVec_domain_iff Ψ.1).mp Ψ.2
  have hFN : F ((negLaplacianVec d K).toPMap Ψ) = (momSqMultOpVec d K).toPMap ⟨F Ψ.1, hΨ_sq⟩ :=
    conjUnitary_symm_apply_of_mem F (momSqMultOpVec d K) Ψ.2 hΨ_sq
  rw [hFN, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [scalarMultOpVec_coeFn_ae (m := fun P : Vec d => ‖P‖ ^ 2)
      (by fun_prop : Continuous fun P : Vec d => ‖P‖ ^ 2).aestronglyMeasurable ⟨F Ψ.1, hΨ_sq⟩] with P h1
  dsimp only [momSqMultOpVec]
  rw [h1, inner_smul_right, ← Finset.sum_mul]
  congr 1
  rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun μ _ => by rw [Real.norm_eq_abs, sq_abs]

private lemma fullKinMap_zero_eq {d : ℕ} (data : CouplingData d) (μ : Fin d)
    (Φ : fullFormDomain d) :
    fullKinMap data 0 μ Φ = (momOpTensor d μ).toPMap ⟨Φ.1, (mem_iInf_submodule _ _).mp Φ.2.1 μ⟩ := by
  rw [fullKinMap_apply]
  simp

private lemma selfAdjoint_eq_toSelfAdjointOperator_of_inner {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : SelfAdjointOperator H) (q : SemiboundedForm H)
    (hcl : q.IsClosed) (hD : Dense (q.domain : Set H))
    (hdom : A.toPMap.domain ≤ q.domain)
    (hinner : ∀ (Ψ : A.toPMap.domain) (Φ : q.domain),
      q.toSesq Φ ⟨Ψ.1, hdom Ψ.2⟩ = ⟪Φ.1, A.toPMap Ψ⟫_ℂ) :
    A = q.toSelfAdjointOperator hcl hD := by
  have hle : A.toPMap ≤ (q.toSelfAdjointOperator hcl hD).toPMap := by
    have hmem : ∀ Ψ : A.toPMap.domain,
        ∃ hd : Ψ.1 ∈ (q.toSelfAdjointOperator hcl hD).toPMap.domain,
          (q.toSelfAdjointOperator hcl hD).toPMap ⟨Ψ.1, hd⟩ = A.toPMap Ψ := fun Ψ =>
      mem_toSelfAdjointOperator_domain_of_inner hcl hD (hdom Ψ.2) (hinner Ψ)
    refine ⟨fun x hx => (hmem ⟨x, hx⟩).1, fun x y hxy => ?_⟩
    obtain ⟨hd, hact⟩ := hmem x
    have hy : y = ⟨x.1, hd⟩ := Subtype.ext hxy.symm
    rw [hy, hact]
  exact SelfAdjointOperator.ext
    (isSelfAdjoint_eq_of_isSelfAdjoint_of_le A.isSelfAdjoint
      (q.toSelfAdjointOperator hcl hD).isSelfAdjoint hle)

private lemma fullForm_zero_toSesq_eq {d : ℕ} (c κ : ℝ) (hc : 0 < c) (hκ : 0 < κ)
    (Φ : (fullForm (freeOp_zeroCoupling d) c 0 κ hc hκ).domain)
    (Ψ : (negLaplacianTensor d).toPMap.domain)
    (hΨ_Hf : Ψ.1 ∈ (HfTensor d).toPMap.domain)
    (hΨ_q : Ψ.1 ∈ (fullForm (freeOp_zeroCoupling d) c 0 κ hc hκ).domain) :
    (fullForm (freeOp_zeroCoupling d) c 0 κ hc hκ).toSesq Φ ⟨Ψ.1, hΨ_q⟩ =
      ((c / 2 : ℝ) : ℂ) * ⟪Φ.1, (negLaplacianTensor d).toPMap Ψ⟫_ℂ +
      ((κ ^ 2 : ℝ) : ℂ) * ⟪Φ.1, (HfTensor d).toPMap ⟨Ψ.1, hΨ_Hf⟩⟫_ℂ := by
  rw [fullForm_toSesq]
  have hHf_sesq := selfAdjoint_form_toSesq_eq_inner (HfTensor_bddBelow d)
    ⟨Φ.1, Φ.2.2⟩ ⟨Ψ.1, hΨ_Hf⟩
  have hsum_eq : ∑ μ : Fin d,
        ⟪fullKinMap (freeOp_zeroCoupling d) 0 μ ⟨Φ.1, Φ.2.1⟩,
          fullKinMap (freeOp_zeroCoupling d) 0 μ ⟨Ψ.1, hΨ_q.1⟩⟫_ℂ =
      ∑ μ : Fin d,
        ⟪(momOpTensor d μ).toPMap ⟨Φ.1, (mem_iInf_submodule _ _).mp Φ.2.1.1 μ⟩,
          (momOpTensor d μ).toPMap ⟨Ψ.1, (mem_iInf_submodule _ _).mp hΨ_q.1.1 μ⟩⟫_ℂ :=
    Finset.sum_congr rfl fun μ _ =>
      congrArg₂ (inner ℂ) (fullKinMap_zero_eq _ μ ⟨Φ.1, Φ.2.1⟩) (fullKinMap_zero_eq _ μ ⟨Ψ.1, hΨ_q.1⟩)
  have hmom_sesq : ∑ μ : Fin d,
        ⟪fullKinMap (freeOp_zeroCoupling d) 0 μ ⟨Φ.1, Φ.2.1⟩,
          fullKinMap (freeOp_zeroCoupling d) 0 μ ⟨Ψ.1, hΨ_q.1⟩⟫_ℂ =
      ⟪Φ.1, (negLaplacianTensor d).toPMap Ψ⟫_ℂ :=
    hsum_eq.trans (sum_inner_momOpVec_eq_inner_negLaplacianVec Φ.1
      (fun μ => (mem_iInf_submodule _ _).mp Φ.2.1.1 μ) Ψ
      (fun μ => (mem_iInf_submodule _ _).mp hΨ_q.1.1 μ))
  exact congrArg₂ (· + ·) (congrArg (((c / 2 : ℝ) : ℂ) * ·) hmom_sesq)
    (congrArg (((κ ^ 2 : ℝ) : ℂ) * ·) hHf_sesq)

/-- `freeCombinedOp` equals `fullHamiltonian (freeOp_zeroCoupling d) c 0 κ hc hκ` and hence its
quadratic form is `fullForm (freeOp_zeroCoupling d) c 0 κ hc hκ`. -/
private lemma freeCombinedOp_eq_fullHamiltonian_zero {d : ℕ} (c κ : ℝ) (hc : 0 < c) (hκ : 0 < κ) :
    freeCombinedOp d (a := c / 2) (b := κ ^ 2) (sq_pos_of_pos hκ) (Hf d) =
      fullHamiltonian (freeOp_zeroCoupling d) c 0 κ hc hκ := by
  have hdom_le : (freeCombinedOp d (a := c / 2) (b := κ ^ 2) (sq_pos_of_pos hκ) (Hf d)).toPMap.domain ≤
      (fullForm (freeOp_zeroCoupling d) c 0 κ hc hκ).domain := fun Ψ hΨ => by
    have hdom := (SetLike.ext_iff.mp (freeCombinedOp_domain_eq d (by positivity : 0 < c / 2)
      (sq_pos_of_pos hκ) (Hf_isSemiboundedBelow_zero d)) Ψ).mp hΨ
    have hΨ_mom : Ψ ∈ ⨅ μ : Fin d, (momOpTensor d μ).toPMap.domain :=
      (mem_iInf_submodule _ _).mpr fun μ => negLaplacianTensor_domain_le_momOpTensor_domain μ hdom.1
    have hΨ_Hf_form : Ψ ∈ ((HfTensor d).form (HfTensor_bddBelow d)).domain :=
      ((HfTensor d).form_hasFormCore_domain (HfTensor_bddBelow d)).le_domain hdom.2
    exact ⟨⟨hΨ_mom, hΨ_Hf_form⟩, hΨ_Hf_form⟩
  exact selfAdjoint_eq_toSelfAdjointOperator_of_inner
    (freeCombinedOp d (a := c / 2) (b := κ ^ 2) (sq_pos_of_pos hκ) (Hf d))
    (fullForm (freeOp_zeroCoupling d) c 0 κ hc hκ)
    (fullForm_isClosed (freeOp_zeroCoupling d) c 0 κ hc hκ)
    (fullForm_dense_domain (freeOp_zeroCoupling d) c 0 κ hc hκ)
    hdom_le fun Ψ Φ => by
      have hdom := (SetLike.ext_iff.mp (freeCombinedOp_domain_eq d (by positivity : 0 < c / 2)
        (sq_pos_of_pos hκ) (Hf_isSemiboundedBelow_zero d)) Ψ.1).mp Ψ.2
      have hact := freeCombinedOp_apply d (by positivity : 0 < c / 2) (sq_pos_of_pos hκ)
        (Hf_isSemiboundedBelow_zero d) Ψ
      rw [hact, inner_add_right, inner_smul_right, inner_smul_right]
      exact fullForm_zero_toSesq_eq c κ hc hκ Φ ⟨Ψ.1, hdom.1⟩ hdom.2 (hdom_le Ψ.2)

/-- Polymorphic helper: every operator core `D` of a nonnegative self-adjoint operator `T`
is a form core of `T.form`. -/
private lemma hasFormCore_of_hasCore {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : SelfAdjointOperator H) (h0 : T.toPMap.IsSemiboundedBelow 0)
    {D : Submodule ℂ H} (hcore : T.toPMap.HasCore D) :
    (T.form ⟨0, h0⟩).HasFormCore D := by
  let q := T.form ⟨0, h0⟩
  have hγ : q.IsCoerciveShift 1 := fun Φ => by
    have hnn : 0 ≤ q.eval Φ := by
      simpa only [zero_mul] using selfAdjoint_form_eval_ge T h0 ⟨0, h0⟩ Φ
    linarith
  rw [SemiboundedForm.hasFormCore_iff_of_shift hγ]
  have hle : D ≤ q.domain := hcore.1.trans (T.form_hasFormCore_domain ⟨0, h0⟩).le_domain
  refine ⟨hle, ?_⟩
  rw [Metric.dense_iff]
  intro Φ ε hε
  obtain ⟨Ψ, hΨ_dist, hΨ_dom⟩ := Metric.dense_iff.mp ((T.form_hasFormCore_domain ⟨0, h0⟩).2 1 hγ)
    Φ (ε / 2) (by linarith)
  rw [Metric.mem_ball, dist_eq_norm] at hΨ_dist
  have hcl_T := T.isClosed.isClosable.leIsClosable
    (LinearPMap.domRestrict_le : T.toPMap.domRestrict D ≤ T.toPMap)
  have hmem_gr : (Ψ.val.1, T.toPMap ⟨Ψ.val.1, hΨ_dom⟩) ∈
      closure (((T.toPMap.domRestrict D).graph : Set _)) := by
    rw [← Submodule.topologicalClosure_coe, hcl_T.graph_closure_eq_closure_graph, hcore.2]
    exact T.toPMap.mem_graph ⟨Ψ.val.1, hΨ_dom⟩
  obtain ⟨p, hp_mem, hp_lim⟩ := mem_closure_iff_seq_limit.mp hmem_gr
  have hpn_spec : ∀ n, ∃ u : D, (p n).1 = u.1 ∧ (p n).2 = T.toPMap ⟨u.1, hcore.1 u.2⟩ := fun n => by
    have hm := hp_mem n
    rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hm
    obtain ⟨w, hw1, hw2⟩ := hm
    exact ⟨⟨w.1, w.2.1⟩, hw1.symm, hw2.symm⟩
  choose un hun1 hun2 using hpn_spec
  have h1_lim : Tendsto (fun n => (un n).1) atTop (𝓝 Ψ.val.1) :=
    (continuous_fst.continuousAt.tendsto.comp hp_lim).congr hun1
  have h2_lim : Tendsto (fun n => T.toPMap ⟨(un n).1, hcore.1 (un n).2⟩) atTop
      (𝓝 (T.toPMap ⟨Ψ.val.1, hΨ_dom⟩)) :=
    (continuous_snd.continuousAt.tendsto.comp hp_lim).congr hun2
  have hform_lim : Tendsto (fun n => (⟨⟨(un n).1, hle (un n).2⟩⟩ : SemiboundedForm.FormSpace q 1 hγ))
      atTop (𝓝 Ψ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ n, ‖(⟨⟨(un n).1, hle (un n).2⟩⟩ : SemiboundedForm.FormSpace q 1 hγ) - Ψ‖ ^ 2 ≤
        ‖(un n).1 - Ψ.val.1‖ * ‖T.toPMap ⟨(un n).1, hcore.1 (un n).2⟩ - T.toPMap ⟨Ψ.val.1, hΨ_dom⟩‖ +
        ‖(un n).1 - Ψ.val.1‖ ^ 2 := fun n => by
      rw [SemiboundedForm.FormSpace.norm_sq_eq, one_mul]
      let dn : T.toPMap.domain := ⟨(un n).1, hcore.1 (un n).2⟩ - ⟨Ψ.val.1, hΨ_dom⟩
      have hev : q.eval ⟨dn.1, q.domain.sub_mem (hle (un n).2) Ψ.val.2⟩ = (⟪dn.1, T.toPMap dn⟫_ℂ).re :=
        T.form_eval_domain ⟨0, h0⟩ dn
      have hdn_eq : dn.1 = (un n).1 - Ψ.val.1 := rfl
      have hTdn_eq : T.toPMap dn = T.toPMap ⟨(un n).1, hcore.1 (un n).2⟩ - T.toPMap ⟨Ψ.val.1, hΨ_dom⟩ :=
        T.toPMap.map_sub _ _
      change q.eval ⟨dn.1, _⟩ + ‖dn.1‖ ^ 2 ≤ _
      rw [hev, hdn_eq, hTdn_eq]
      have hcs := (Complex.re_le_norm _).trans (norm_inner_le_norm
        ((un n).1 - Ψ.val.1) (T.toPMap ⟨(un n).1, hcore.1 (un n).2⟩ - T.toPMap ⟨Ψ.val.1, hΨ_dom⟩))
      linarith
    have hrhs : Tendsto (fun n => ‖(un n).1 - Ψ.val.1‖ *
        ‖T.toPMap ⟨(un n).1, hcore.1 (un n).2⟩ - T.toPMap ⟨Ψ.val.1, hΨ_dom⟩‖ +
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

/-- `tensorCore d (ballCore d)` is a form core of the free combined quadratic form
`fullForm (freeOp_zeroCoupling d) c 0 κ hc hκ`. -/
private lemma freeFullForm_hasFormCore_tensorCore {d : ℕ} (c κ : ℝ) (hc : 0 < c) (hκ : 0 < κ) :
    (fullForm (freeOp_zeroCoupling d) c 0 κ hc hκ).HasFormCore (tensorCore d (ballCore d)) := by
  let H0 := freeCombinedOp d (a := c / 2) (b := κ ^ 2) (sq_pos_of_pos hκ) (Hf d)
  have hH0_0 := freeCombinedOp_isSemiboundedBelow_zero d (by positivity : (0 : ℝ) ≤ c / 2)
    (sq_pos_of_pos hκ) (Hf_isSemiboundedBelow_zero d)
  have hq_eq : H0.form ⟨0, hH0_0⟩ = fullForm (freeOp_zeroCoupling d) c 0 κ hc hκ :=
    (selfAdjoint_form_eq_of_eq (freeCombinedOp_eq_fullHamiltonian_zero c κ hc hκ) _ _).trans
      (fullHamiltonian_form_eq (freeOp_zeroCoupling d) c 0 κ hc hκ)
  rw [← hq_eq]
  exact hasFormCore_of_hasCore H0 hH0_0
    (freeCombinedOp_hasCore d (by positivity : 0 < c / 2) (sq_pos_of_pos hκ)
      (Hf_isSemiboundedBelow_zero d) (Hf_hasCore_ballCore d))

open Classical in
private lemma totalLLPUnitary_momOpTensor_tensorCore_ae {d : ℕ} (μ : Fin d)
    {x : Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d))}
    (hx_sp : x ∈ tensorCore d (ballCore d)) (hx : x ∈ (momOpTensor d μ).toPMap.domain) :
    (∀ᵐ P : Vec d ∂volume, (totalLLPUnitary d x : Vec d → _) P ∈ (Pf d μ).toPMap.domain) ∧
    ((totalLLPUnitary d ((momOpTensor d μ).toPMap ⟨x, hx⟩) : Vec d → _) =ᵐ[volume]
      fun P => ((P μ : ℝ) : ℂ) • (totalLLPUnitary d x : Vec d → _) P -
        if h : (totalLLPUnitary d x : Vec d → _) P ∈ (Pf d μ).toPMap.domain
        then (Pf d μ).toPMap ⟨(totalLLPUnitary d x : Vec d → _) P, h⟩ else 0) := by
  classical
  let U := totalLLPUnitary d
  revert hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx_sp
  · rintro _ ⟨⟨_, u, hu, hcs, rfl⟩, ⟨v, hv⟩, rfl⟩ hx
    have h1 := totalLLPUnitary_momOpTensor_lpSmulVec (hu.of_le (by simp)) hcs μ hv
    refine ⟨h1.1, ?_⟩
    have hsub : (⟨lpSmulVec _ v, hx⟩ : (momOpTensor d μ).toPMap.domain) =
        ⟨lpSmulVec _ v, (momOpVec_apply_lpSmulVec (hu.of_le (by simp)) hcs μ v).1⟩ := Subtype.ext rfl
    rw [hsub]; exact h1.2
  · intro hx
    have h0 : (momOpTensor d μ).toPMap ⟨0, hx⟩ = 0 := (momOpTensor d μ).toPMap.map_zero
    refine ⟨?_, ?_⟩
    · filter_upwards [show (U 0 : Vec d → _) =ᵐ[volume] 0 from by rw [map_zero]; exact Lp.coeFn_zero _ 2 volume]
        with P hP; rw [hP]; exact Submodule.zero_mem _
    · filter_upwards [show (U ((momOpTensor d μ).toPMap ⟨0, hx⟩) : Vec d → _) =ᵐ[volume] 0 from by
          rw [h0, map_zero]; exact Lp.coeFn_zero _ 2 volume,
        show (U 0 : Vec d → _) =ᵐ[volume] 0 from by rw [map_zero]; exact Lp.coeFn_zero _ 2 volume]
        with P h1 h2
      rw [h1, h2]
      have hz : (0 : FockSpace (TransversePhotonSpace d)) ∈ (Pf d μ).toPMap.domain := Submodule.zero_mem _
      have h0p : ((0 : Vec d → FockSpace (TransversePhotonSpace d)) P) = 0 := rfl
      rw [h0p]
      simp only [hz, ↓reduceDIte, smul_zero, zero_sub, eq_neg_iff_add_eq_zero, zero_add]
      exact (Pf d μ).toPMap.map_zero
  · rintro x y hx_sp hy_sp ihx ihy hxy
    have hx : x ∈ (momOpTensor d μ).toPMap.domain :=
      (mem_iInf_submodule _ _).mp (tensorCore_le_fullFormDomain d hx_sp).1 μ
    have hy : y ∈ (momOpTensor d μ).toPMap.domain :=
      (mem_iInf_submodule _ _).mp (tensorCore_le_fullFormDomain d hy_sp).1 μ
    obtain ⟨hx1, hx2⟩ := ihx hx
    obtain ⟨hy1, hy2⟩ := ihy hy
    have hUadd : (U (x + y) : Vec d → _) =ᵐ[volume] fun P => (U x : Vec d → _) P + (U y : Vec d → _) P := by
      rw [map_add]; exact Lp.coeFn_add _ _
    have hMadd : (U ((momOpTensor d μ).toPMap ⟨x + y, hxy⟩) : Vec d → _) =ᵐ[volume]
        fun P => (U ((momOpTensor d μ).toPMap ⟨x, hx⟩) : Vec d → _) P +
          (U ((momOpTensor d μ).toPMap ⟨y, hy⟩) : Vec d → _) P := by
      have hm := linearPMap_map_add_of_eq (momOpTensor d μ).toPMap rfl hx hy hxy
      rw [hm, map_add]; exact Lp.coeFn_add _ _
    refine ⟨?_, ?_⟩
    · filter_upwards [hUadd, hx1, hy1] with P hP h1 h2
      rw [hP]; exact Submodule.add_mem _ h1 h2
    · filter_upwards [hUadd, hMadd, hx1, hx2, hy1, hy2] with P hUa hMa h1x h2x h1y h2y
      rw [hMa, h2x, h2y, hUa]
      have hadd_m : (U x : Vec d → _) P + (U y : Vec d → _) P ∈ (Pf d μ).toPMap.domain :=
        Submodule.add_mem _ h1x h1y
      simp only [h1x, h1y, hadd_m, ↓reduceDIte]
      rw [linearPMap_map_add_of_eq (Pf d μ).toPMap rfl h1x h1y hadd_m, smul_add]; abel
  · rintro a x hx_sp ihx hax
    have hx : x ∈ (momOpTensor d μ).toPMap.domain :=
      (mem_iInf_submodule _ _).mp (tensorCore_le_fullFormDomain d hx_sp).1 μ
    obtain ⟨hx1, hx2⟩ := ihx hx
    have hUsm : (U (a • x) : Vec d → _) =ᵐ[volume] fun P => a • (U x : Vec d → _) P := by
      rw [map_smul]; exact Lp.coeFn_smul _ _
    have hMsm : (U ((momOpTensor d μ).toPMap ⟨a • x, hax⟩) : Vec d → _) =ᵐ[volume]
        fun P => a • (U ((momOpTensor d μ).toPMap ⟨x, hx⟩) : Vec d → _) P := by
      have hm := linearPMap_map_smul_of_eq (momOpTensor d μ).toPMap a rfl hx hax
      rw [hm, map_smul]; exact Lp.coeFn_smul _ _
    refine ⟨?_, ?_⟩
    · filter_upwards [hUsm, hx1] with P hP h1
      rw [hP]; exact Submodule.smul_mem _ a h1
    · filter_upwards [hUsm, hMsm, hx1, hx2] with P hUs hMs h1x h2x
      rw [hMs, h2x, hUs]
      have hsm_m : a • (U x : Vec d → _) P ∈ (Pf d μ).toPMap.domain := Submodule.smul_mem _ a h1x
      simp only [h1x, hsm_m, ↓reduceDIte]
      rw [linearPMap_map_smul_of_eq (Pf d μ).toPMap a rfl h1x hsm_m, smul_sub, smul_comm a ((P μ : ℝ) : ℂ)]

private lemma norm_momOpTensor_sq_le_freeForm {d : ℕ} (μ : Fin d)
    (Ψ : (fullForm (freeOp_zeroCoupling d) 2 0 1 zero_lt_two zero_lt_one).domain) :
    ‖(momOpTensor d μ).toPMap ⟨Ψ.1, (mem_iInf_submodule _ _).mp Ψ.2.1.1 μ⟩‖ ^ 2 ≤
      (fullForm (freeOp_zeroCoupling d) 2 0 1 zero_lt_two zero_lt_one).eval Ψ + ‖Ψ.1‖ ^ 2 := by
  rw [fullForm_eval]
  have h0 : ∀ ν : Fin d, fullKinMap (freeOp_zeroCoupling d) 0 ν ⟨Ψ.1, Ψ.2.1⟩ =
      (momOpTensor d ν).toPMap ⟨Ψ.1, (mem_iInf_submodule _ _).mp Ψ.2.1.1 ν⟩ := fun ν => by
    rw [fullKinMap_apply]; simp
  have hsum_eq : ∑ ν : Fin d, ‖fullKinMap (freeOp_zeroCoupling d) 0 ν ⟨Ψ.1, Ψ.2.1⟩‖ ^ 2 =
      ∑ ν : Fin d, ‖(momOpTensor d ν).toPMap ⟨Ψ.1, (mem_iInf_submodule _ _).mp Ψ.2.1.1 ν⟩‖ ^ 2 :=
    Finset.sum_congr rfl fun ν _ => congrArg (· ^ 2) (congrArg norm (h0 ν))
  rw [hsum_eq]
  have h1 : ‖(momOpTensor d μ).toPMap ⟨Ψ.1, (mem_iInf_submodule _ _).mp Ψ.2.1.1 μ⟩‖ ^ 2 ≤
      ∑ ν : Fin d, ‖(momOpTensor d ν).toPMap ⟨Ψ.1, (mem_iInf_submodule _ _).mp Ψ.2.1.1 ν⟩‖ ^ 2 :=
    Finset.single_le_sum (f := fun ν : Fin d =>
      ‖(momOpTensor d ν).toPMap ⟨Ψ.1, (mem_iInf_submodule _ _).mp Ψ.2.1.1 ν⟩‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ μ)
  have hHnn := HfTensor_form_eval_nonneg ⟨Ψ.1, Ψ.2.2⟩
  have hNnn : 0 ≤ ‖Ψ.1‖ ^ 2 := sq_nonneg _
  norm_num
  linarith only [h1, hHnn, hNnn]

private lemma mem_domain_of_tendsto_sub_linear {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (T : SelfAdjointOperator K) (c : ℂ)
    {u : ℕ → K} {x y : K} (hu : Tendsto u atTop (𝓝 x))
    (hdom : ∀ k, u k ∈ T.toPMap.domain)
    (hT : Tendsto (fun k => c • u k - T.toPMap ⟨u k, hdom k⟩) atTop (𝓝 y)) :
    ∃ hmem : x ∈ T.toPMap.domain, y = c • x - T.toPMap ⟨x, hmem⟩ := by
  have hlim : Tendsto (fun k => T.toPMap ⟨u k, hdom k⟩) atTop (𝓝 (c • x - y)) := by
    have hsub := (hu.const_smul c).sub hT
    simpa [sub_sub_cancel] using hsub
  have hgr : (x, c • x - y) ∈ (T.toPMap.graph : Set _) := by
    rw [← T.isClosed.closure_eq]
    exact mem_closure_of_tendsto (hu.prodMk_nhds hlim)
      (Eventually.of_forall fun k => T.toPMap.mem_graph ⟨u k, hdom k⟩)
  rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hgr
  obtain ⟨w, hw1, hw2⟩ := hgr
  dsimp only at hw1 hw2
  have hmem : x ∈ T.toPMap.domain := hw1 ▸ w.2
  refine ⟨hmem, ?_⟩
  have hsub : (⟨x, hmem⟩ : T.toPMap.domain) = w := Subtype.ext hw1.symm
  rw [hsub, hw2]; abel

private lemma exists_core_seq_tendsto_of_hasFormCore {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (q : SemiboundedForm H) {D : Submodule ℂ H}
    (hcore : q.HasFormCore D) (hγ : q.IsCoerciveShift 1) (x : q.domain) :
    ∃ u : ℕ → q.domain,
      (∀ n, (u n).1 ∈ D) ∧
      Tendsto (fun n => (u n).1) atTop (𝓝 x.1) ∧
      Tendsto (fun n => q.eval (u n - x) + ‖(u n - x).1‖ ^ 2) atTop (𝓝 0) := by
  have hcd := (SemiboundedForm.hasFormCore_iff_of_shift hγ).mp hcore
  have hex : ∀ n : ℕ, ∃ v : SemiboundedForm.FormSpace q 1 hγ,
      v.val.1 ∈ D ∧ dist v ⟨x⟩ < (n + 1 : ℝ)⁻¹ := fun n => by
    obtain ⟨v, hv_ball, hv_mem⟩ := Metric.dense_iff.mp hcd.2 ⟨x⟩ (n + 1 : ℝ)⁻¹ (by positivity)
    exact ⟨v, hv_mem, Metric.mem_ball.mp hv_ball⟩
  choose vn hvn_D hvn_dist using hex
  have hvn_lim : Tendsto vn atTop (𝓝 ⟨x⟩) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    calc dist (vn n) ⟨x⟩ < (n + 1 : ℝ)⁻¹ := hvn_dist n
      _ ≤ (N + 1 : ℝ)⁻¹ := inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      _ = 1 / (N + 1 : ℝ) := (one_div _).symm
      _ < ε := hN
  refine ⟨fun n => (vn n).val, hvn_D,
    (SemiboundedForm.FormSpace.toHilbert q 1 hγ).continuous.tendsto ⟨x⟩ |>.comp hvn_lim, ?_⟩
  have hsq : Tendsto (fun n => ‖vn n - ⟨x⟩‖ ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hvn_lim).pow 2
  refine hsq.congr fun n => ?_
  rw [SemiboundedForm.FormSpace.norm_sq_eq, one_mul]; rfl

private lemma exists_tensorCore_seq_tendsto_momOpTensor {d : ℕ} (μ : Fin d) (Φ : fullFormDomain d) :
    ∃ (u : ℕ → Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d)))
      (_hcore : ∀ n, u n ∈ tensorCore d (ballCore d))
      (hdom : ∀ n, u n ∈ (momOpTensor d μ).toPMap.domain),
      Tendsto u atTop (𝓝 Φ.1) ∧
      Tendsto (fun n => (momOpTensor d μ).toPMap ⟨u n, hdom n⟩) atTop
        (𝓝 ((momOpTensor d μ).toPMap ⟨Φ.1, (mem_iInf_submodule _ _).mp Φ.2.1 μ⟩)) := by
  have hγ : (fullForm (freeOp_zeroCoupling d) 2 0 1 zero_lt_two zero_lt_one).IsCoerciveShift 1 :=
    fun Ψ => by
      have hnn := fullForm_eval_nonneg (freeOp_zeroCoupling d) 2 0 1 zero_lt_two zero_lt_one Ψ
      linarith
  have hΦ_q : Φ.1 ∈ (fullForm (freeOp_zeroCoupling d) 2 0 1 zero_lt_two zero_lt_one).domain := by
    rw [fullForm_domain_eq]; exact Φ.2
  obtain ⟨un, hun_core, hun_lim, hun_q⟩ := exists_core_seq_tendsto_of_hasFormCore
    (fullForm (freeOp_zeroCoupling d) 2 0 1 zero_lt_two zero_lt_one)
    (freeFullForm_hasFormCore_tensorCore 2 1 zero_lt_two zero_lt_one) hγ ⟨Φ.1, hΦ_q⟩
  have hun_dom : ∀ n : ℕ, (un n).1 ∈ (momOpTensor d μ).toPMap.domain := fun n => by
    have hdom : (un n).1 ∈ fullFormDomain d := by
      rw [← fullForm_domain_eq (freeOp_zeroCoupling d) 2 0 1 zero_lt_two zero_lt_one]
      exact (un n).2
    exact (mem_iInf_submodule _ _).mp hdom.1 μ
  refine ⟨fun n => (un n).1, hun_core, hun_dom, hun_lim, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun n => ‖(momOpTensor d μ).toPMap ⟨(un n).1, hun_dom n⟩ -
        (momOpTensor d μ).toPMap ⟨Φ.1, (mem_iInf_submodule _ _).mp Φ.2.1 μ⟩‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => sq_nonneg _) (fun n => ?_) hun_q
    let dn := un n - ⟨Φ.1, hΦ_q⟩
    have hdn_mem : dn.1 ∈ fullFormDomain d := by
      rw [← fullForm_domain_eq (freeOp_zeroCoupling d) 2 0 1 zero_lt_two zero_lt_one]
      exact dn.2
    have hsub := linearPMap_map_sub_of_eq (momOpTensor d μ).toPMap
      (rfl : dn.1 = (un n).1 - Φ.1) (hun_dom n)
      ((mem_iInf_submodule _ _).mp Φ.2.1 μ) ((mem_iInf_submodule _ _).mp hdn_mem.1 μ)
    rw [← hsub]
    exact norm_momOpTensor_sq_le_freeForm μ dn
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

open Classical in
private lemma ae_mem_domain_of_tendsto_Lp_sub {d : ℕ} {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (T : SelfAdjointOperator K) (c : Vec d → ℂ)
    {un vn : ℕ → Lp K 2 (volume : Measure (Vec d))} {x y : Lp K 2 (volume : Measure (Vec d))}
    (hu : Tendsto un atTop (𝓝 x)) (hv : Tendsto vn atTop (𝓝 y))
    (hcore : ∀ n,
      (∀ᵐ P : Vec d ∂volume, (un n : Vec d → K) P ∈ T.toPMap.domain) ∧
      ((vn n : Vec d → K) =ᵐ[volume] fun P => c P • (un n : Vec d → K) P -
        if h : (un n : Vec d → K) P ∈ T.toPMap.domain then T.toPMap ⟨(un n : Vec d → K) P, h⟩ else 0)) :
    (∀ᵐ P : Vec d ∂volume, (x : Vec d → K) P ∈ T.toPMap.domain) ∧
    ((y : Vec d → K) =ᵐ[volume] fun P => c P • (x : Vec d → K) P -
      if h : (x : Vec d → K) P ∈ T.toPMap.domain then T.toPMap ⟨(x : Vec d → K) P, h⟩ else 0) := by
  obtain ⟨ns1, hns1_mono, hns1_ae⟩ := (MeasureTheory.tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  obtain ⟨ns2, hns2_mono, hns2_ae⟩ :=
    (MeasureTheory.tendstoInMeasure_of_tendsto_Lp (hv.comp hns1_mono.tendsto_atTop)).exists_seq_tendsto_ae
  have hall : ∀ᵐ P : Vec d ∂volume, ∀ k : ℕ,
      (un (ns1 (ns2 k)) : Vec d → K) P ∈ T.toPMap.domain ∧
      (vn (ns1 (ns2 k)) : Vec d → K) P = c P • (un (ns1 (ns2 k)) : Vec d → K) P -
        if h : (un (ns1 (ns2 k)) : Vec d → K) P ∈ T.toPMap.domain
        then T.toPMap ⟨(un (ns1 (ns2 k)) : Vec d → K) P, h⟩ else 0 :=
    ae_all_iff.mpr fun k => by
      have h := hcore (ns1 (ns2 k))
      filter_upwards [h.1, h.2] with P h1 h2; exact ⟨h1, h2⟩
  have hpoint : ∀ᵐ P : Vec d ∂volume,
      ∃ hmem : (x : Vec d → K) P ∈ T.toPMap.domain,
        (y : Vec d → K) P = c P • (x : Vec d → K) P - T.toPMap ⟨(x : Vec d → K) P, hmem⟩ := by
    filter_upwards [hns1_ae, hns2_ae, hall] with P h1 h2 h3
    have hU_k : Tendsto (fun k => (un (ns1 (ns2 k)) : Vec d → K) P) atTop (𝓝 ((x : Vec d → K) P)) :=
      h1.comp hns2_mono.tendsto_atTop
    have hdom_k : ∀ k, (un (ns1 (ns2 k)) : Vec d → K) P ∈ T.toPMap.domain := fun k => (h3 k).1
    have hT_k : Tendsto (fun k => c P • (un (ns1 (ns2 k)) : Vec d → K) P -
          T.toPMap ⟨(un (ns1 (ns2 k)) : Vec d → K) P, hdom_k k⟩)
        atTop (𝓝 ((y : Vec d → K) P)) := by
      refine h2.congr fun k => ?_
      have hk := (h3 k).2
      rw [dite_eq_left (hdom_k k)] at hk
      exact hk
    exact mem_domain_of_tendsto_sub_linear T (c P) hU_k hdom_k hT_k
  refine ⟨hpoint.mono fun P ⟨h, _⟩ => h, ?_⟩
  filter_upwards [hpoint] with P ⟨hmem, heq⟩
  rw [dite_eq_left hmem]
  exact heq

open Classical in
/-- Exact Lee–Low–Pines fiber action of `momOpTensor d μ` on the ENTIRE form domain `fullFormDomain d`:
`(totalLLPUnitary d ((-i ∂_μ ⊗ I) Φ)) P = (P_μ - P_{f, μ}) ((totalLLPUnitary d Φ) P)` a.e. -/
theorem totalLLPUnitary_momOpTensor_ae {d : ℕ} (μ : Fin d) (Φ : fullFormDomain d) :
    (∀ᵐ P : Vec d ∂volume,
      (totalLLPUnitary d Φ.1 : Vec d → FockSpace (TransversePhotonSpace d)) P ∈ (Pf d μ).toPMap.domain) ∧
    ((totalLLPUnitary d ((momOpTensor d μ).toPMap ⟨Φ.1, (mem_iInf_submodule _ _).mp Φ.2.1 μ⟩) :
        Vec d → FockSpace (TransversePhotonSpace d)) =ᵐ[volume]
      fun P => ((P μ : ℝ) : ℂ) • (totalLLPUnitary d Φ.1 : Vec d → FockSpace (TransversePhotonSpace d)) P -
        if h : (totalLLPUnitary d Φ.1 : Vec d → FockSpace (TransversePhotonSpace d)) P ∈ (Pf d μ).toPMap.domain
        then (Pf d μ).toPMap ⟨(totalLLPUnitary d Φ.1 : Vec d → FockSpace (TransversePhotonSpace d)) P, h⟩ else 0) := by
  obtain ⟨u, hcore, hdom, hu_lim, hM_lim⟩ := exists_tensorCore_seq_tendsto_momOpTensor μ Φ
  exact ae_mem_domain_of_tendsto_Lp_sub (Pf d μ) (fun P : Vec d => ((P μ : ℝ) : ℂ))
    ((totalLLPUnitary d).continuous.tendsto Φ.1 |>.comp hu_lim)
    ((totalLLPUnitary d).continuous.tendsto _ |>.comp hM_lim)
    (fun n => totalLLPUnitary_momOpTensor_tensorCore_ae μ (hcore n) (hdom n))

private lemma fiberFreeOp_eq_fiberHamiltonian_zero {d : ℕ} (c κ : ℝ) (hc : 0 < c) (hκ : 0 < κ)
    (P : Vec d) :
    fiberFreeOp c κ hc hκ P = fiberHamiltonian (freeOp_zeroCoupling d) c 0 κ hc hκ P := by
  apply SelfAdjointOperator.ext
  rw [(fiberHamiltonian_eq_sum (freeOp_zeroCoupling d) c 0 κ hc hκ P).1]
  refine LinearPMap.ext rfl fun ψ h1 h2 => ?_
  change (fiberFreeOp c κ hc hκ P).toPMap ⟨ψ, h1⟩ =
    (fiberFreeOp c κ hc hκ P).toPMap ⟨ψ, h2⟩ +
    fiberCrossOp (freeOp_zeroCoupling d) c 0 P ⟨ψ, h2⟩ +
    fiberQuadOp (freeOp_zeroCoupling d) c 0 ⟨ψ, h2⟩
  have hV1 : fiberCrossOp (freeOp_zeroCoupling d) c 0 P ⟨ψ, h2⟩ = 0 := by
    change -(((c * 0 : ℝ) : ℂ) • (_ : FockSpace (TransversePhotonSpace d))) = 0; simp
  have hV2 : fiberQuadOp (freeOp_zeroCoupling d) c 0 ⟨ψ, h2⟩ = 0 := by
    change (((c * 0 ^ 2 / 2 : ℝ) : ℂ) • (_ : FockSpace (TransversePhotonSpace d))) = 0; simp
  rw [hV1, hV2, add_zero, add_zero]

private lemma fiberFreeOp_isSemiboundedBelow_zero {d : ℕ} (c κ : ℝ) (hc : 0 < c) (hκ : 0 < κ)
    (P : Vec d) : (fiberFreeOp c κ hc hκ P).toPMap.IsSemiboundedBelow 0 := by
  rw [fiberFreeOp_eq_fiberHamiltonian_zero c κ hc hκ P]
  exact fiberHamiltonian_isSemiboundedBelow_zero _ c 0 κ hc hκ P

/-- Uniform-in-`P` form equivalence between `fiberForm data c e κ hc hκ P` and
`fiberForm (freeOp_zeroCoupling d) c 0 κ hc hκ P`, giving exact form-domain equality of their
direct integrals! -/
private lemma fiberForm_equiv_free_unif {d : ℕ} (data : CouplingData d) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) :
    ∃ (C₁ C₂ : ℝ), 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ (P : Vec d) (ψ : FockSpace (TransversePhotonSpace d)) (hψ : ψ ∈ fiberFormDomain d),
        (fiberForm data c e κ hc hκ P).eval ⟨ψ, hψ⟩ ≤
          C₁ * ((fiberForm (freeOp_zeroCoupling d) c 0 κ hc hκ P).eval ⟨ψ, hψ⟩ + ‖ψ‖ ^ 2) ∧
        (fiberForm (freeOp_zeroCoupling d) c 0 κ hc hκ P).eval ⟨ψ, hψ⟩ ≤
          C₂ * ((fiberForm data c e κ hc hκ P).eval ⟨ψ, hψ⟩ + ‖ψ‖ ^ 2) := by
  let K_H : ℝ := 2 * e ^ 2 * ∑ μ : Fin d, 4 * ‖couplingVecInvSqrtOmega data 0 μ‖ ^ 2
  let K_0 : ℝ := 2 * e ^ 2 * ∑ μ : Fin d, 2 * ‖couplingVec data 0 μ‖ ^ 2
  have hKH_nn : 0 ≤ K_H := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  have hK0_nn : 0 ≤ K_0 := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  have hA_sum : ∀ ψ : fiberFormDomain d,
      2 * e ^ 2 * ∑ μ : Fin d, ‖fieldOp (couplingVec data 0 μ)
        ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ ψ.2.2⟩‖ ^ 2 ≤
        K_H * ((Hf d).form (Hf_bddBelow d)).eval ⟨ψ.1, ψ.2.2⟩ + K_0 * ‖ψ.1‖ ^ 2 := fun ψ => by
    have hsum : ∑ μ : Fin d, ‖fieldOp (couplingVec data 0 μ)
          ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ ψ.2.2⟩‖ ^ 2 ≤
        (∑ μ : Fin d, 4 * ‖couplingVecInvSqrtOmega data 0 μ‖ ^ 2) *
          ((Hf d).form (Hf_bddBelow d)).eval ⟨ψ.1, ψ.2.2⟩ +
        (∑ μ : Fin d, 2 * ‖couplingVec data 0 μ‖ ^ 2) * ‖ψ.1‖ ^ 2 := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun μ _ => norm_fieldOp_couplingVec_sq_le_Hf_form data 0 μ ⟨ψ.1, ψ.2.2⟩
    have hm := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 * e ^ 2)
    have hr : 2 * e ^ 2 * ((∑ μ : Fin d, 4 * ‖couplingVecInvSqrtOmega data 0 μ‖ ^ 2) *
          ((Hf d).form (Hf_bddBelow d)).eval ⟨ψ.1, ψ.2.2⟩ +
        (∑ μ : Fin d, 2 * ‖couplingVec data 0 μ‖ ^ 2) * ‖ψ.1‖ ^ 2) =
        K_H * ((Hf d).form (Hf_bddBelow d)).eval ⟨ψ.1, ψ.2.2⟩ + K_0 * ‖ψ.1‖ ^ 2 := by
      dsimp only [K_H, K_0]; ring
    exact hm.trans_eq hr
  let C : ℝ := 2 + (c / 2) * K_H / κ ^ 2 + (c / 2) * K_0
  refine ⟨C, C, by positivity, by positivity, fun P ψ hψ => ?_⟩
  have hfree_eq : (fiberForm (freeOp_zeroCoupling d) c 0 κ hc hκ P).eval ⟨ψ, hψ⟩ =
      (c / 2) * (∑ μ : Fin d, ‖shiftedPfMap P μ ⟨ψ, hψ.1⟩‖ ^ 2) +
      κ ^ 2 * ((Hf d).form (Hf_bddBelow d)).eval ⟨ψ, hψ.2⟩ := by
    rw [fiberForm_eval (freeOp_zeroCoupling d) c 0 κ hc hκ P ⟨ψ, hψ⟩]
    congr 2; refine Finset.sum_congr rfl fun μ _ => ?_
    change ‖shiftedPfMap P μ ⟨ψ, hψ.1⟩ - (0 : ℂ) • _‖ ^ 2 = _; simp
  have hH_nn := Hf_form_eval_nonneg ⟨ψ, hψ.2⟩
  have hN_nn : 0 ≤ ‖ψ‖ ^ 2 := sq_nonneg _
  have hC_ge2 : 2 ≤ C := by dsimp only [C]; linarith [show 0 ≤ (c / 2) * K_H / κ ^ 2 + (c / 2) * K_0 by positivity]
  have hC_geH : 1 + (c / 2) * K_H / κ ^ 2 ≤ C := by dsimp only [C]; linarith [show 0 ≤ (c / 2) * K_0 by positivity]
  have hC_ge0 : (c / 2) * K_0 ≤ C := by dsimp only [C]; linarith [show 0 ≤ (c / 2) * K_H / κ ^ 2 by positivity]
  have hK_cancel : ((c / 2) * K_H / κ ^ 2) * κ ^ 2 = (c / 2) * K_H := by field_simp [hκ.ne']
  constructor
  · rw [fiberForm_eval data c e κ hc hκ P ⟨ψ, hψ⟩, hfree_eq]
    have hkin_le : ∑ μ : Fin d, ‖fiberKinMap data e P μ ⟨ψ, hψ⟩‖ ^ 2 ≤
        2 * (∑ μ : Fin d, ‖shiftedPfMap P μ ⟨ψ, hψ.1⟩‖ ^ 2) +
        K_H * ((Hf d).form (Hf_bddBelow d)).eval ⟨ψ, hψ.2⟩ + K_0 * ‖ψ‖ ^ 2 := by
      have hstep : ∀ μ : Fin d, ‖fiberKinMap data e P μ ⟨ψ, hψ⟩‖ ^ 2 ≤
          2 * ‖shiftedPfMap P μ ⟨ψ, hψ.1⟩‖ ^ 2 +
          2 * e ^ 2 * ‖fieldOp (couplingVec data 0 μ)
            ⟨ψ, Hf_form_domain_le_createDomain_couplingVec data 0 μ hψ.2⟩‖ ^ 2 := fun μ => by
        have h2 := norm_sq_sub_two_le (shiftedPfMap P μ ⟨ψ, hψ.1⟩)
          ((e : ℂ) • fieldOp (couplingVec data 0 μ)
            ⟨ψ, Hf_form_domain_le_createDomain_couplingVec data 0 μ hψ.2⟩)
        simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at h2
        change ‖shiftedPfMap P μ ⟨ψ, hψ.1⟩ - (e : ℂ) • fieldOp (couplingVec data 0 μ)
          ⟨ψ, Hf_form_domain_le_createDomain_couplingVec data 0 μ hψ.2⟩‖ ^ 2 ≤ _
        linarith only [h2]
      have hsum : ∑ μ : Fin d, ‖fiberKinMap data e P μ ⟨ψ, hψ⟩‖ ^ 2 ≤
          2 * (∑ μ : Fin d, ‖shiftedPfMap P μ ⟨ψ, hψ.1⟩‖ ^ 2) +
          2 * e ^ 2 * ∑ μ : Fin d, ‖fieldOp (couplingVec data 0 μ)
            ⟨ψ, Hf_form_domain_le_createDomain_couplingVec data 0 μ hψ.2⟩‖ ^ 2 := by
        calc _ ≤ ∑ μ : Fin d, (2 * ‖shiftedPfMap P μ ⟨ψ, hψ.1⟩‖ ^ 2 +
              2 * e ^ 2 * ‖fieldOp (couplingVec data 0 μ)
                ⟨ψ, Hf_form_domain_le_createDomain_couplingVec data 0 μ hψ.2⟩‖ ^ 2) :=
              Finset.sum_le_sum fun μ _ => hstep μ
          _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith only [hsum, hA_sum ⟨ψ, hψ⟩]
    have hmul := mul_le_mul_of_nonneg_left hkin_le (by positivity : 0 ≤ c / 2)
    have hSnn : 0 ≤ (c / 2) * ∑ μ : Fin d, ‖shiftedPfMap P μ ⟨ψ, hψ.1⟩‖ ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h1 := mul_le_mul_of_nonneg_right hC_ge2 hSnn
    have h2 := mul_le_mul_of_nonneg_right hC_geH (mul_nonneg (sq_nonneg κ) hH_nn)
    have h3 := mul_le_mul_of_nonneg_right hC_ge0 hN_nn
    have h2' : (1 + (c / 2) * K_H / κ ^ 2) * (κ ^ 2 * ((Hf d).form (Hf_bddBelow d)).eval ⟨ψ, hψ.2⟩) =
        (κ ^ 2 + (c / 2) * K_H) * ((Hf d).form (Hf_bddBelow d)).eval ⟨ψ, hψ.2⟩ := by
      have : (1 + (c / 2) * K_H / κ ^ 2) * κ ^ 2 = κ ^ 2 + (c / 2) * K_H := by
        rw [add_mul, one_mul, hK_cancel]
      nlinarith
    linarith only [hmul, h1, h2, h2', h3]
  · rw [fiberForm_eval data c e κ hc hκ P ⟨ψ, hψ⟩, hfree_eq]
    have hsh_le : ∑ μ : Fin d, ‖shiftedPfMap P μ ⟨ψ, hψ.1⟩‖ ^ 2 ≤
        2 * (∑ μ : Fin d, ‖fiberKinMap data e P μ ⟨ψ, hψ⟩‖ ^ 2) +
        K_H * ((Hf d).form (Hf_bddBelow d)).eval ⟨ψ, hψ.2⟩ + K_0 * ‖ψ‖ ^ 2 := by
      have hstep : ∀ μ : Fin d, ‖shiftedPfMap P μ ⟨ψ, hψ.1⟩‖ ^ 2 ≤
          2 * ‖fiberKinMap data e P μ ⟨ψ, hψ⟩‖ ^ 2 +
          2 * e ^ 2 * ‖fieldOp (couplingVec data 0 μ)
            ⟨ψ, Hf_form_domain_le_createDomain_couplingVec data 0 μ hψ.2⟩‖ ^ 2 := fun μ => by
        have heq : shiftedPfMap P μ ⟨ψ, hψ.1⟩ =
            fiberKinMap data e P μ ⟨ψ, hψ⟩ + (e : ℂ) • fieldOp (couplingVec data 0 μ)
              ⟨ψ, Hf_form_domain_le_createDomain_couplingVec data 0 μ hψ.2⟩ := by
          change _ = (shiftedPfMap P μ ⟨ψ, hψ.1⟩ - (e : ℂ) • _) + _; abel
        rw [heq]
        have h2 := norm_sq_add_two_le (fiberKinMap data e P μ ⟨ψ, hψ⟩)
          ((e : ℂ) • fieldOp (couplingVec data 0 μ)
            ⟨ψ, Hf_form_domain_le_createDomain_couplingVec data 0 μ hψ.2⟩)
        simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at h2
        linarith only [h2]
      have hsum : ∑ μ : Fin d, ‖shiftedPfMap P μ ⟨ψ, hψ.1⟩‖ ^ 2 ≤
          2 * (∑ μ : Fin d, ‖fiberKinMap data e P μ ⟨ψ, hψ⟩‖ ^ 2) +
          2 * e ^ 2 * ∑ μ : Fin d, ‖fieldOp (couplingVec data 0 μ)
            ⟨ψ, Hf_form_domain_le_createDomain_couplingVec data 0 μ hψ.2⟩‖ ^ 2 := by
        calc _ ≤ ∑ μ : Fin d, (2 * ‖fiberKinMap data e P μ ⟨ψ, hψ⟩‖ ^ 2 +
              2 * e ^ 2 * ‖fieldOp (couplingVec data 0 μ)
                ⟨ψ, Hf_form_domain_le_createDomain_couplingVec data 0 μ hψ.2⟩‖ ^ 2) :=
              Finset.sum_le_sum fun μ _ => hstep μ
          _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith only [hsum, hA_sum ⟨ψ, hψ⟩]
    have hmul := mul_le_mul_of_nonneg_left hsh_le (by positivity : 0 ≤ c / 2)
    have hSnn : 0 ≤ (c / 2) * ∑ μ : Fin d, ‖fiberKinMap data e P μ ⟨ψ, hψ⟩‖ ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h1 := mul_le_mul_of_nonneg_right hC_ge2 hSnn
    have h2 := mul_le_mul_of_nonneg_right hC_geH (mul_nonneg (sq_nonneg κ) hH_nn)
    have h3 := mul_le_mul_of_nonneg_right hC_ge0 hN_nn
    have h2' : (1 + (c / 2) * K_H / κ ^ 2) * (κ ^ 2 * ((Hf d).form (Hf_bddBelow d)).eval ⟨ψ, hψ.2⟩) =
        (κ ^ 2 + (c / 2) * K_H) * ((Hf d).form (Hf_bddBelow d)).eval ⟨ψ, hψ.2⟩ := by
      have : (1 + (c / 2) * K_H / κ ^ 2) * κ ^ 2 = κ ^ 2 + (c / 2) * K_H := by
        rw [add_mul, one_mul, hK_cancel]
      nlinarith
    linarith only [hmul, h1, h2, h2', h3]

private lemma fiberHamiltonian_directIntegral_form_domain_eq {d : ℕ} (data : CouplingData d)
    (c e κ : ℝ) (hc : 0 < c) (hκ : 0 < κ) :
    let S_int := directIntegralOp (volume : Measure (Vec d)) (fiberHamiltonian data c e κ hc hκ)
      (fiberHamiltonian_isMeasurableOperatorFamily data c e κ hc hκ)
    let S_free := directIntegralOp (volume : Measure (Vec d)) (fiberFreeOp c κ hc hκ)
      (fiberFreeOp_isMeasurableOperatorFamily c κ hc hκ)
    let hS_int0 : S_int.toPMap.IsSemiboundedBelow 0 :=
      directIntegralOp_isSemiboundedBelow _ _ (Eventually.of_forall fun P =>
        fiberHamiltonian_isSemiboundedBelow_zero data c e κ hc hκ P)
    let hS_free0 : S_free.toPMap.IsSemiboundedBelow 0 :=
      directIntegralOp_isSemiboundedBelow _ _ (Eventually.of_forall fun P =>
        fiberFreeOp_isSemiboundedBelow_zero c κ hc hκ P)
    (S_int.form ⟨0, hS_int0⟩).domain = (S_free.form ⟨0, hS_free0⟩).domain := by
  intro S_int S_free hS_int0 hS_free0
  have h0_int : ∀ P : Vec d, (fiberHamiltonian data c e κ hc hκ P).toPMap.IsSemiboundedBelow 0 :=
    fun P => fiberHamiltonian_isSemiboundedBelow_zero data c e κ hc hκ P
  have h0_free : ∀ P : Vec d, (fiberFreeOp c κ hc hκ P).toPMap.IsSemiboundedBelow 0 :=
    fun P => fiberFreeOp_isSemiboundedBelow_zero c κ hc hκ P
  obtain ⟨hsm_int, hsq_int⟩ := sqrtOp_directIntegralOp (fiberHamiltonian data c e κ hc hκ)
    (fiberHamiltonian_isMeasurableOperatorFamily data c e κ hc hκ) h0_int
  obtain ⟨hsm_free, hsq_free⟩ := sqrtOp_directIntegralOp (fiberFreeOp c κ hc hκ)
    (fiberFreeOp_isMeasurableOperatorFamily c κ hc hκ) h0_free
  obtain ⟨C₁, C₂, hC₁, hC₂, hequiv⟩ := fiberForm_equiv_free_unif data c e κ hc hκ
  have hf2 : ∀ P, (fiberFreeOp c κ hc hκ P).form ⟨0, h0_free P⟩ =
      fiberForm (freeOp_zeroCoupling d) c 0 κ hc hκ P := fun P =>
    (selfAdjoint_form_eq_of_eq (fiberFreeOp_eq_fiberHamiltonian_zero c κ hc hκ P) _ _).trans
      (fiberHamiltonian_form_eq _ c 0 κ hc hκ P)
  have hdom_sq : ∀ P, (sqrtOp (fiberHamiltonian data c e κ hc hκ P) (h0_int P)).toPMap.domain =
      (sqrtOp (fiberFreeOp c κ hc hκ P) (h0_free P)).toPMap.domain := fun P => by
    rw [sqrtOp_domain_eq_form_domain, sqrtOp_domain_eq_form_domain,
      fiberHamiltonian_form_eq, hf2 P]; rfl
  have hD_eq := directIntegralOp_domain_eq_of_equiv_norm
    (fun P => sqrtOp (fiberHamiltonian data c e κ hc hκ P) (h0_int P))
    (fun P => sqrtOp (fiberFreeOp c κ hc hκ P) (h0_free P))
    hsm_int hsm_free
    (fun P => sqrtOp_isSemiboundedBelow_zero _ _) (fun P => sqrtOp_isSemiboundedBelow_zero _ _)
    hdom_sq (Real.sqrt_nonneg C₁) (Real.sqrt_nonneg C₂)
    (fun P ψ => by
      have h1 := norm_sqrtOp_sq_eq_form_eval (fiberHamiltonian data c e κ hc hκ P) (h0_int P)
        ⟨ψ.1, (hdom_sq P).symm ▸ ψ.2⟩
      have h2 := norm_sqrtOp_sq_eq_form_eval (fiberFreeOp c κ hc hκ P) (h0_free P) ψ
      have hψ_dom : ψ.1 ∈ fiberFormDomain d := by
        have h0 : ψ.1 ∈ ((fiberFreeOp c κ hc hκ P).form ⟨0, h0_free P⟩).domain := by
          rw [← sqrtOp_domain_eq_form_domain (fiberFreeOp c κ hc hκ P) (h0_free P)]; exact ψ.2
        rw [hf2 P] at h0; exact h0
      have h1' : ‖(sqrtOp (fiberHamiltonian data c e κ hc hκ P) (h0_int P)).toPMap
          ⟨ψ.1, (hdom_sq P).symm ▸ ψ.2⟩‖ ^ 2 = (fiberForm data c e κ hc hκ P).eval ⟨ψ.1, hψ_dom⟩ :=
        h1.trans (semiboundedForm_eval_eq_of_eq (fiberHamiltonian_form_eq data c e κ hc hκ P) _ _)
      have h2' : ‖(sqrtOp (fiberFreeOp c κ hc hκ P) (h0_free P)).toPMap ψ‖ ^ 2 =
          (fiberForm (freeOp_zeroCoupling d) c 0 κ hc hκ P).eval ⟨ψ.1, hψ_dom⟩ :=
        h2.trans (semiboundedForm_eval_eq_of_eq (hf2 P) _ _)
      have hsq : ‖(sqrtOp (fiberHamiltonian data c e κ hc hκ P) (h0_int P)).toPMap
            ⟨ψ.1, (hdom_sq P).symm ▸ ψ.2⟩‖ ^ 2 ≤
          (Real.sqrt C₁ * (‖(sqrtOp (fiberFreeOp c κ hc hκ P) (h0_free P)).toPMap ψ‖ + ‖ψ.1‖)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hC₁, h1']
        have heq1 := (hequiv P ψ.1 hψ_dom).1
        rw [← h2'] at heq1
        have hxy : ‖(sqrtOp (fiberFreeOp c κ hc hκ P) (h0_free P)).toPMap ψ‖ ^ 2 + ‖ψ.1‖ ^ 2 ≤
            (‖(sqrtOp (fiberFreeOp c κ hc hκ P) (h0_free P)).toPMap ψ‖ + ‖ψ.1‖) ^ 2 := by
          nlinarith [norm_nonneg ((sqrtOp (fiberFreeOp c κ hc hκ P) (h0_free P)).toPMap ψ), norm_nonneg ψ.1]
        exact heq1.trans (mul_le_mul_of_nonneg_left hxy hC₁)
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq)
    (fun P ψ => by
      have h1 := norm_sqrtOp_sq_eq_form_eval (fiberHamiltonian data c e κ hc hκ P) (h0_int P) ψ
      have h2 := norm_sqrtOp_sq_eq_form_eval (fiberFreeOp c κ hc hκ P) (h0_free P)
        ⟨ψ.1, (hdom_sq P) ▸ ψ.2⟩
      have hψ_dom : ψ.1 ∈ fiberFormDomain d := by
        have h0 : ψ.1 ∈ ((fiberHamiltonian data c e κ hc hκ P).form ⟨0, h0_int P⟩).domain := by
          rw [← sqrtOp_domain_eq_form_domain (fiberHamiltonian data c e κ hc hκ P) (h0_int P)]; exact ψ.2
        rw [fiberHamiltonian_form_eq] at h0; exact h0
      have h1' : ‖(sqrtOp (fiberHamiltonian data c e κ hc hκ P) (h0_int P)).toPMap ψ‖ ^ 2 =
          (fiberForm data c e κ hc hκ P).eval ⟨ψ.1, hψ_dom⟩ :=
        h1.trans (semiboundedForm_eval_eq_of_eq (fiberHamiltonian_form_eq data c e κ hc hκ P) _ _)
      have h2' : ‖(sqrtOp (fiberFreeOp c κ hc hκ P) (h0_free P)).toPMap ⟨ψ.1, (hdom_sq P) ▸ ψ.2⟩‖ ^ 2 =
          (fiberForm (freeOp_zeroCoupling d) c 0 κ hc hκ P).eval ⟨ψ.1, hψ_dom⟩ :=
        h2.trans (semiboundedForm_eval_eq_of_eq (hf2 P) _ _)
      have hsq : ‖(sqrtOp (fiberFreeOp c κ hc hκ P) (h0_free P)).toPMap ⟨ψ.1, (hdom_sq P) ▸ ψ.2⟩‖ ^ 2 ≤
          (Real.sqrt C₂ * (‖(sqrtOp (fiberHamiltonian data c e κ hc hκ P) (h0_int P)).toPMap ψ‖ + ‖ψ.1‖)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hC₂, h2']
        have heq2 := (hequiv P ψ.1 hψ_dom).2
        rw [← h1'] at heq2
        have hxy : ‖(sqrtOp (fiberHamiltonian data c e κ hc hκ P) (h0_int P)).toPMap ψ‖ ^ 2 + ‖ψ.1‖ ^ 2 ≤
            (‖(sqrtOp (fiberHamiltonian data c e κ hc hκ P) (h0_int P)).toPMap ψ‖ + ‖ψ.1‖) ^ 2 := by
          nlinarith [norm_nonneg ((sqrtOp (fiberHamiltonian data c e κ hc hκ P) (h0_int P)).toPMap ψ), norm_nonneg ψ.1]
        exact heq2.trans (mul_le_mul_of_nonneg_left hxy hC₂)
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq)
  rw [← sqrtOp_domain_eq_form_domain S_int hS_int0, ← sqrtOp_domain_eq_form_domain S_free hS_free0]
  have h1 : (sqrtOp S_int hS_int0).toPMap.domain =
      (directIntegralOp volume (fun P => sqrtOp (fiberHamiltonian data c e κ hc hκ P) (h0_int P)) hsm_int).toPMap.domain :=
    congrArg (fun S : SelfAdjointOperator _ => S.toPMap.domain) hsq_int
  have h2 : (sqrtOp S_free hS_free0).toPMap.domain =
      (directIntegralOp volume (fun P => sqrtOp (fiberFreeOp c κ hc hκ P) (h0_free P)) hsm_free).toPMap.domain :=
    congrArg (fun S : SelfAdjointOperator _ => S.toPMap.domain) hsq_free
  rw [h1, h2, hD_eq]

open Classical in
private lemma integrable_HfTensor_form_fiber {d : ℕ}
    (Ψ : ((HfTensor d).form (HfTensor_bddBelow d)).domain) :
    Integrable (fun P : Vec d =>
      if h : (Ψ.1 : Vec d → _) P ∈ ((Hf d).form (Hf_bddBelow d)).domain
      then ((Hf d).form (Hf_bddBelow d)).eval ⟨(Ψ.1 : Vec d → _) P, h⟩ else 0) volume := by
  classical
  have hdi_Hf := directIntegralOp_form_eval_eq_integral (fun _ : Vec d => Hf d)
    (isMeasurableOperatorFamily_const volume (Hf d)) (fun _ => Hf_isSemiboundedBelow_zero d) Ψ
  obtain ⟨hsm_H, hsq_H⟩ := sqrtOp_directIntegralOp (fun _ : Vec d => Hf d)
    (isMeasurableOperatorFamily_const volume (Hf d)) (fun _ => Hf_isSemiboundedBelow_zero d)
  have hΨ_s : Ψ.1 ∈ (directIntegralPMap volume
      (fun _ : Vec d => sqrtOp (Hf d) (Hf_isSemiboundedBelow_zero d))).domain := by
    change Ψ.1 ∈ (directIntegralOp volume
      (fun _ : Vec d => sqrtOp (Hf d) (Hf_isSemiboundedBelow_zero d)) hsm_H).toPMap.domain
    rw [← hsq_H]
    change Ψ.1 ∈ (sqrtOp (HfTensor d) (HfTensor_isSemiboundedBelow_zero d)).toPMap.domain
    rw [sqrtOp_domain_eq_form_domain (HfTensor d) (HfTensor_isSemiboundedBelow_zero d)]
    exact Ψ.2
  refine (Lp.memLp (directIntegralPMap volume (fun _ : Vec d => sqrtOp (Hf d) (Hf_isSemiboundedBelow_zero d))
    ⟨Ψ.1, hΨ_s⟩)).norm.integrable_sq.congr ?_
  filter_upwards [directIntegralPMap_coeFn (fun _ : Vec d => sqrtOp (Hf d) (Hf_isSemiboundedBelow_zero d))
      ⟨Ψ.1, hΨ_s⟩, hΨ_s.1, hdi_Hf.1] with P h1 hsd hfd
  change ‖((directIntegralPMap volume (fun _ : Vec d => sqrtOp (Hf d) (Hf_isSemiboundedBelow_zero d))
    ⟨Ψ.1, hΨ_s⟩ : Lp _ 2 volume) : Vec d → _) P‖ ^ 2 = _
  rw [h1, dite_eq_left hsd, dite_eq_left hfd]
  exact norm_sqrtOp_sq_eq_form_eval (Hf d) (Hf_isSemiboundedBelow_zero d) ⟨_, hsd⟩

private lemma fiberKinMap_apply' {d : ℕ} (data : CouplingData d) (e : ℝ) (P : Vec d) (μ : Fin d)
    (ψ : fiberFormDomain d) :
    fiberKinMap data e P μ ψ =
      ((P μ : ℝ) : ℂ) • ψ.1 - (Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2.1 μ⟩ -
      (e : ℂ) • fieldOp (couplingVec data 0 μ)
        ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ ψ.2.2⟩ := rfl

open Classical in
private lemma totalLLPUnitary_fullKinMap_ae {d : ℕ} (data : CouplingData d) (e : ℝ) (μ : Fin d)
    (Φ : fullFormDomain d)
    (hfib_ae : ∀ᵐ P : Vec d ∂volume,
      (totalLLPUnitary d Φ.1 : Vec d → FockSpace (TransversePhotonSpace d)) P ∈ fiberFormDomain d) :
    (totalLLPUnitary d (fullKinMap data e μ Φ) : Vec d → FockSpace (TransversePhotonSpace d)) =ᵐ[volume]
      fun P => if h : (totalLLPUnitary d Φ.1 : Vec d → _) P ∈ fiberFormDomain d
        then fiberKinMap data e P μ ⟨(totalLLPUnitary d Φ.1 : Vec d → _) P, h⟩ else 0 := by
  classical
  let U := totalLLPUnitary d
  have hmom_ae := totalLLPUnitary_momOpTensor_ae μ Φ
  have hA_ae := totalLLPUnitary_fullFieldMultOp_ae data μ ⟨Φ.1, Φ.2.2⟩
  have hU_sub : U (fullKinMap data e μ Φ) =
      U ((momOpTensor d μ).toPMap ⟨Φ.1, (mem_iInf_submodule _ _).mp Φ.2.1 μ⟩) -
      (e : ℂ) • U (fullFieldMultOp data μ ⟨Φ.1, Φ.2.2⟩) := by
    rw [fullKinMap_apply, map_sub, map_smul]
  have hU_sub_ae : (U (fullKinMap data e μ Φ) : Vec d → _) =ᵐ[volume]
      fun P => (U ((momOpTensor d μ).toPMap ⟨Φ.1, (mem_iInf_submodule _ _).mp Φ.2.1 μ⟩) : Vec d → _) P -
        (((e : ℂ) • U (fullFieldMultOp data μ ⟨Φ.1, Φ.2.2⟩) : Lp _ 2 volume) : Vec d → _) P := by
    rw [hU_sub]; exact Lp.coeFn_sub _ _
  filter_upwards [hU_sub_ae, Lp.coeFn_smul (e : ℂ) (U (fullFieldMultOp data μ ⟨Φ.1, Φ.2.2⟩)),
    hmom_ae.1, hmom_ae.2, hA_ae.1, hA_ae.2, hfib_ae] with P hs hsm hP1 hP2 hA1 hA2 hfib
  simp only [Pi.smul_apply] at hsm
  rw [hs, hsm, hP2, hA2, dite_eq_left hP1, dite_eq_left hA1, dite_eq_left hfib, fiberKinMap_apply']

private lemma fullForm_eval_eq_directIntegral_fiberForm {d : ℕ} (data : CouplingData d)
    (c e κ : ℝ) (hc : 0 < c) (hκ : 0 < κ)
    (hS_intB : (directIntegralOp (volume : Measure (Vec d)) (fiberHamiltonian data c e κ hc hκ)
      (fiberHamiltonian_isMeasurableOperatorFamily data c e κ hc hκ)).toPMap.BddBelow)
    (Ψ : ((directIntegralOp (volume : Measure (Vec d)) (fiberHamiltonian data c e κ hc hκ)
      (fiberHamiltonian_isMeasurableOperatorFamily data c e κ hc hκ)).form hS_intB).domain)
    (hΦ_q : (totalLLPUnitary d).symm Ψ.1 ∈ (fullForm data c e κ hc hκ).domain) :
    (fullForm data c e κ hc hκ).eval ⟨(totalLLPUnitary d).symm Ψ.1, hΦ_q⟩ =
      ((directIntegralOp (volume : Measure (Vec d)) (fiberHamiltonian data c e κ hc hκ)
        (fiberHamiltonian_isMeasurableOperatorFamily data c e κ hc hκ)).form hS_intB).eval Ψ := by
  classical
  let U := totalLLPUnitary d
  rw [fullForm_eval]
  have hΦ_dom : U.symm Ψ.1 ∈ fullFormDomain d := by
    rw [← fullForm_domain_eq data c e κ hc hκ]; exact hΦ_q
  let Φ : fullFormDomain d := ⟨U.symm Ψ.1, hΦ_dom⟩
  have hUΦ : U Φ.1 = Ψ.1 := U.apply_symm_apply Ψ.1
  have hdi := directIntegralOp_form_eval_eq_integral (fiberHamiltonian data c e κ hc hκ)
    (fiberHamiltonian_isMeasurableOperatorFamily data c e κ hc hκ)
    (fun P => fiberHamiltonian_isSemiboundedBelow_zero data c e κ hc hκ P) Ψ
  have hfib_ae : ∀ᵐ P : Vec d ∂volume,
      (U Φ.1 : Vec d → FockSpace (TransversePhotonSpace d)) P ∈ fiberFormDomain d := by
    rw [hUΦ]
    filter_upwards [hdi.1] with P hfib
    rw [fiberHamiltonian_form_eq] at hfib; exact hfib
  have hHf_U : SelfAdjointOperator.conjUnitary U (HfTensor d) =
      smulRealSelfAdjoint 1 zero_lt_one (HfTensor d) := by
    rw [smulRealSelfAdjoint_one]; exact HfTensor_conj_totalLLPUnitary d
  have hΨ_Hf : Ψ.1 ∈ ((HfTensor d).form (HfTensor_bddBelow d)).domain :=
    (selfAdjoint_form_mem_conjUnitary_smul U zero_lt_one (HfTensor_bddBelow d)
      (HfTensor_bddBelow d) hHf_U Ψ.1).mpr hΦ_q.2
  have hHf_ev : ((HfTensor d).form (HfTensor_bddBelow d)).eval ⟨Φ.1, hΦ_q.2⟩ =
      ((HfTensor d).form (HfTensor_bddBelow d)).eval ⟨Ψ.1, hΨ_Hf⟩ := by
    simpa [one_mul] using selfAdjoint_form_eval_conjUnitary_smul U zero_lt_one
      (HfTensor_bddBelow d) (HfTensor_bddBelow d) hHf_U ⟨Ψ.1, hΨ_Hf⟩
  have hdi_Hf := directIntegralOp_form_eval_eq_integral (fun _ : Vec d => Hf d)
    (isMeasurableOperatorFamily_const volume (Hf d)) (fun _ => Hf_isSemiboundedBelow_zero d) ⟨Ψ.1, hΨ_Hf⟩
  have hkin_ae : ∀ μ : Fin d,
      (U (fullKinMap data e μ Φ) : Vec d → FockSpace (TransversePhotonSpace d)) =ᵐ[volume]
        fun P => if h : (Ψ.1 : Vec d → _) P ∈ fiberFormDomain d
          then fiberKinMap data e P μ ⟨(Ψ.1 : Vec d → _) P, h⟩ else 0 := fun μ => by
    have h := totalLLPUnitary_fullKinMap_ae data e μ Φ hfib_ae
    rwa [hUΦ] at h
  have hkin_eq : ∀ μ : Fin d, ‖fullKinMap data e μ Φ‖ ^ 2 =
      ∫ P : Vec d, ‖if h : (Ψ.1 : Vec d → _) P ∈ fiberFormDomain d
        then fiberKinMap data e P μ ⟨(Ψ.1 : Vec d → _) P, h⟩ else 0‖ ^ 2 ∂volume := fun μ => by
    rw [← U.norm_map, DirectIntegral.norm_sq_eq_integral]
    exact integral_congr_ae ((hkin_ae μ).mono fun P hP => congrArg (fun v => ‖v‖ ^ 2) hP)
  have hkin_int : ∀ μ : Fin d, Integrable (fun P : Vec d =>
      ‖if h : (Ψ.1 : Vec d → _) P ∈ fiberFormDomain d
        then fiberKinMap data e P μ ⟨(Ψ.1 : Vec d → _) P, h⟩ else 0‖ ^ 2) volume := fun μ =>
    (Lp.memLp (U (fullKinMap data e μ Φ))).norm.integrable_sq.congr
      ((hkin_ae μ).mono fun P hP => congrArg (fun v => ‖v‖ ^ 2) hP)
  have hHf_int := integrable_HfTensor_form_fiber ⟨Ψ.1, hΨ_Hf⟩
  have hdi_Hf_ev : ((HfTensor d).form (HfTensor_bddBelow d)).eval ⟨Ψ.1, hΨ_Hf⟩ =
      ∫ P : Vec d, if h : (Ψ.1 : Vec d → _) P ∈ ((Hf d).form (Hf_bddBelow d)).domain
        then ((Hf d).form (Hf_bddBelow d)).eval ⟨(Ψ.1 : Vec d → _) P, h⟩ else 0 := hdi_Hf.2
  rw [hHf_ev, hdi_Hf_ev, hdi.2]
  have hsum_kin : ∑ μ : Fin d, ‖fullKinMap data e μ ⟨U.symm Ψ.1, hΦ_q.1⟩‖ ^ 2 =
      ∑ μ : Fin d, ∫ P : Vec d, ‖if h : (Ψ.1 : Vec d → _) P ∈ fiberFormDomain d
        then fiberKinMap data e P μ ⟨(Ψ.1 : Vec d → _) P, h⟩ else 0‖ ^ 2 ∂volume :=
    Finset.sum_congr rfl fun μ _ => hkin_eq μ
  rw [hsum_kin]
  rw [← integral_finsetSum Finset.univ fun μ _ => hkin_int μ,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_finsetSum Finset.univ fun μ _ => hkin_int μ).const_mul _)
      (hHf_int.const_mul _)]
  refine integral_congr_ae ?_
  filter_upwards [hdi.1, hdi_Hf.1] with P hfib hHfP
  have hfib' : (Ψ.1 : Vec d → _) P ∈ fiberFormDomain d := by
    rw [fiberHamiltonian_form_eq] at hfib; exact hfib
  rw [dite_eq_left hfib, dite_eq_left hHfP]
  have hsum_d : ∑ μ : Fin d, ‖if h : (Ψ.1 : Vec d → _) P ∈ fiberFormDomain d
      then fiberKinMap data e P μ ⟨(Ψ.1 : Vec d → _) P, h⟩ else 0‖ ^ 2 =
      ∑ μ : Fin d, ‖fiberKinMap data e P μ ⟨(Ψ.1 : Vec d → _) P, hfib'⟩‖ ^ 2 :=
    Finset.sum_congr rfl fun μ _ => by rw [dite_eq_left hfib']
  rw [hsum_d]
  have hev := semiboundedForm_eval_eq_of_eq (fiberHamiltonian_form_eq data c e κ hc hκ P) hfib hfib'
  rw [hev, fiberForm_eval]

/-- **Exact Lee–Low–Pines Fiber Decomposition of the Full Pauli–Fierz Hamiltonian**:
`totalLLPUnitary d (fullHamiltonian data c e κ) (totalLLPUnitary d)⁻¹ = ∫^⊕ fiberHamiltonian data c e κ P dP`. -/
theorem fullHamiltonian_fiber_decomposition {d : ℕ} (data : CouplingData d) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) :
    SelfAdjointOperator.conjUnitary (totalLLPUnitary d)
        (fullHamiltonian data c e κ hc hκ) =
      directIntegralOp (volume : Measure (Vec d)) (fiberHamiltonian data c e κ hc hκ)
        (fiberHamiltonian_isMeasurableOperatorFamily data c e κ hc hκ) := by
  let U := totalLLPUnitary d
  let S_int := directIntegralOp (volume : Measure (Vec d)) (fiberHamiltonian data c e κ hc hκ)
    (fiberHamiltonian_isMeasurableOperatorFamily data c e κ hc hκ)
  let S_free := directIntegralOp (volume : Measure (Vec d)) (fiberFreeOp c κ hc hκ)
    (fiberFreeOp_isMeasurableOperatorFamily c κ hc hκ)
  have hS_int0 : S_int.toPMap.IsSemiboundedBelow 0 :=
    directIntegralOp_isSemiboundedBelow _ _ (Eventually.of_forall fun P =>
      fiberHamiltonian_isSemiboundedBelow_zero data c e κ hc hκ P)
  have hS_intB : S_int.toPMap.BddBelow := ⟨0, hS_int0⟩
  have hS_free0 : S_free.toPMap.IsSemiboundedBelow 0 :=
    directIntegralOp_isSemiboundedBelow _ _ (Eventually.of_forall fun P =>
      fiberFreeOp_isSemiboundedBelow_zero c κ hc hκ P)
  have hS_freeB : S_free.toPMap.BddBelow := ⟨0, hS_free0⟩
  have hQ_eq : (S_int.form hS_intB).domain = (S_free.form hS_freeB).domain :=
    fiberHamiltonian_directIntegral_form_domain_eq data c e κ hc hκ
  have hdom_iff : ∀ Ψ : Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d)),
      Ψ ∈ (S_int.form hS_intB).domain ↔ U.symm Ψ ∈ (fullForm data c e κ hc hκ).domain := fun Ψ => by
    rw [hQ_eq]
    have hconj_free : SelfAdjointOperator.conjUnitary U
        (fullHamiltonian (freeOp_zeroCoupling d) c 0 κ hc hκ) = smulRealSelfAdjoint 1 zero_lt_one S_free := by
      rw [smulRealSelfAdjoint_one, ← freeCombinedOp_eq_fullHamiltonian_zero c κ hc hκ]
      exact freeCombinedOp_conj_totalLLPUnitary c κ hc hκ
    have hm := selfAdjoint_form_mem_conjUnitary_smul U zero_lt_one
      (fullHamiltonian_bddBelow (freeOp_zeroCoupling d) c 0 κ hc hκ) hS_freeB hconj_free Ψ
    rw [fullHamiltonian_form_eq, fullForm_domain_eq] at hm
    rw [fullForm_domain_eq]
    exact hm
  have h1 := toSelfAdjointOperator_conjUnitary_smul U zero_lt_one
    (fullForm_isClosed data c e κ hc hκ) (fullForm_dense_domain data c e κ hc hκ)
    (S_int.form_isClosed hS_intB) (S_int.form_dense_domain hS_intB)
    hdom_iff fun Ψ => by
      rw [one_mul]
      exact fullForm_eval_eq_directIntegral_fiberForm data c e κ hc hκ hS_intB Ψ
        ((hdom_iff Ψ.1).mp Ψ.2)
  rw [smulRealSelfAdjoint_one, S_int.form_toSelfAdjointOperator hS_intB] at h1
  exact h1

/-- **Exact Operator Domain of the Full Pauli–Fierz Hamiltonian**:
`D(fullHamiltonian data c e κ) = D(-Δ ⊗ I) ∩ D(I ⊗ H_f)`. -/
theorem fullHamiltonian_domain_eq {d : ℕ} (data : CouplingData d) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) :
    (fullHamiltonian data c e κ hc hκ).toPMap.domain =
      (negLaplacianTensor d).toPMap.domain ⊓ (HfTensor d).toPMap.domain := by
  let U := totalLLPUnitary d
  let H0 := freeCombinedOp d (a := c / 2) (b := κ ^ 2) (sq_pos_of_pos hκ) (Hf d)
  let S_int := directIntegralOp (volume : Measure (Vec d)) (fiberHamiltonian data c e κ hc hκ)
    (fiberHamiltonian_isMeasurableOperatorFamily data c e κ hc hκ)
  let S_free := directIntegralOp (volume : Measure (Vec d)) (fiberFreeOp c κ hc hκ)
    (fiberFreeOp_isMeasurableOperatorFamily c κ hc hκ)
  obtain ⟨C₁, hC₁, hap⟩ := fiberHamiltonian_apriori_unif data c e κ hc hκ
  obtain ⟨C₂, hC₂, hle⟩ := fiberHamiltonian_le_fiberFreeOp_unif data c e κ hc hκ
  have hS_dom : S_int.toPMap.domain = S_free.toPMap.domain :=
    directIntegralOp_domain_eq_of_equiv_norm
      (fiberHamiltonian data c e κ hc hκ) (fiberFreeOp c κ hc hκ)
      (fiberHamiltonian_isMeasurableOperatorFamily data c e κ hc hκ)
      (fiberFreeOp_isMeasurableOperatorFamily c κ hc hκ)
      (fun P => fiberHamiltonian_isSemiboundedBelow_zero data c e κ hc hκ P)
      (fun P => fiberFreeOp_isSemiboundedBelow_zero c κ hc hκ P)
      (fun P => fiberHamiltonian_domain_eq data c e κ hc hκ P)
      hC₂ hC₁
      (fun P ψ => hle P ⟨ψ.1, (fiberHamiltonian_domain_eq data c e κ hc hκ P).symm ▸ ψ.2⟩)
      (fun P ψ => hap P ψ)
  have h1 := congrArg (fun S : SelfAdjointOperator _ => S.toPMap.domain)
    (fullHamiltonian_fiber_decomposition data c e κ hc hκ)
  have h2 := congrArg (fun S : SelfAdjointOperator _ => S.toPMap.domain)
    (freeCombinedOp_conj_totalLLPUnitary (d := d) c κ hc hκ)
  have hdom_H0 : (fullHamiltonian data c e κ hc hκ).toPMap.domain = H0.toPMap.domain := by
    ext Φ
    have hm1 : Φ ∈ (fullHamiltonian data c e κ hc hκ).toPMap.domain ↔ U Φ ∈ S_int.toPMap.domain := by
      rw [← h1]
      change Φ ∈ _ ↔ U Φ ∈ ((fullHamiltonian data c e κ hc hκ).toPMap.domain).map U.toLinearMap
      rw [Submodule.mem_map]
      exact ⟨fun h => ⟨Φ, h, rfl⟩, fun ⟨x, hx, hEq⟩ => U.injective hEq ▸ hx⟩
    have hm2 : Φ ∈ H0.toPMap.domain ↔ U Φ ∈ S_free.toPMap.domain := by
      rw [← h2]
      change Φ ∈ _ ↔ U Φ ∈ (H0.toPMap.domain).map U.toLinearMap
      rw [Submodule.mem_map]
      exact ⟨fun h => ⟨Φ, h, rfl⟩, fun ⟨x, hx, hEq⟩ => U.injective hEq ▸ hx⟩
    rw [hm1, hm2, hS_dom]
  rw [hdom_H0]
  exact freeCombinedOp_domain_eq d (by positivity : 0 < c / 2) (sq_pos_of_pos hκ)
    (Hf_isSemiboundedBelow_zero d)

/-- **Smooth Tensor Core Theorem for the Full Pauli–Fierz Hamiltonian**:
`tensorCore d (ballCore d)` is an operator core of `fullHamiltonian data c e κ`. -/
theorem fullHamiltonian_hasCore {d : ℕ} (data : CouplingData d) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) :
    (fullHamiltonian data c e κ hc hκ).toPMap.HasCore (tensorCore d (ballCore d)) := by
  let H0 := freeCombinedOp d (a := c / 2) (b := κ ^ 2) (sq_pos_of_pos hκ) (Hf d)
  have hdom : (fullHamiltonian data c e κ hc hκ).toPMap.domain = H0.toPMap.domain :=
    (fullHamiltonian_domain_eq data c e κ hc hκ).trans
      (freeCombinedOp_domain_eq d (by positivity : 0 < c / 2) (sq_pos_of_pos hκ)
        (Hf_isSemiboundedBelow_zero d)).symm
  exact (hasCore_iff_of_domain_eq (fullHamiltonian data c e κ hc hκ).isClosed H0.isClosed hdom _).mpr
    (freeCombinedOp_hasCore d (by positivity : 0 < c / 2) (sq_pos_of_pos hκ)
      (Hf_isSemiboundedBelow_zero d) (Hf_hasCore_ballCore d))

/-- **Bottom of the Spectrum Equals Essential Infimum of Fiber Energies**:
`inf σ(H) = essInf_P inf σ(H(P))`. -/
theorem infSpectrum_fullHamiltonian_eq_essInf_fiber {d : ℕ} (data : CouplingData d) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) :
    infSpectrum (fullHamiltonian data c e κ hc hκ).toPMap =
      essInf (fun P : Vec d => infSpectrum (fiberHamiltonian data c e κ hc hκ P).toPMap) volume := by
  have hvol_ne : (volume : Measure (Vec d)) ≠ 0 :=
    NeZero.ne (volume : Measure (Vec d))
  have h1 := infSpectrum_conjUnitary (totalLLPUnitary d) (fullHamiltonian data c e κ hc hκ).toPMap
  have h2 := congrArg (fun S : SelfAdjointOperator _ => infSpectrum S.toPMap)
    (fullHamiltonian_fiber_decomposition data c e κ hc hκ)
  rw [← h1]
  exact h2.trans (infSpectrum_directIntegral_eq_essInf hvol_ne
    (fiberHamiltonian data c e κ hc hκ)
    (fiberHamiltonian_isMeasurableOperatorFamily data c e κ hc hκ)
    (Eventually.of_forall fun P => fiberHamiltonian_isSemiboundedBelow_zero data c e κ hc hκ P))

/-- **Spectral Bottom Form-Infimum Identity for the Full Hamiltonian**:
`inf σ(fullHamiltonian) = (fullForm ...).formInf`. -/
theorem infSpectrum_fullHamiltonian_eq_formInf {d : ℕ} (data : CouplingData d) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) :
    infSpectrum (fullHamiltonian data c e κ hc hκ).toPMap =
      (fullForm data c e κ hc hκ).formInf := by
  have hvol_ne : (volume : Measure (Vec d)) ≠ 0 := NeZero.ne (volume : Measure (Vec d))
  have : Nontrivial (Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d))) :=
    DirectIntegral.nontrivial_of_sigmaFinite hvol_ne
  rw [SelfAdjointOperator.infSpectrum_eq_formInf _ (fullHamiltonian_bddBelow data c e κ hc hκ),
    fullHamiltonian_form_eq]

/-- **Spectral Bottom Form-Infimum Identity for the Fiber Hamiltonian**:
`inf σ(fiberHamiltonian P) = (fiberForm ... P).formInf`. -/
theorem infSpectrum_fiberHamiltonian_eq_formInf {d : ℕ} (data : CouplingData d) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) (P : Vec d) :
    infSpectrum (fiberHamiltonian data c e κ hc hκ P).toPMap =
      (fiberForm data c e κ hc hκ P).formInf := by
  rw [SelfAdjointOperator.infSpectrum_eq_formInf _ (fiberHamiltonian_bddBelow data c e κ hc hκ P),
    fiberHamiltonian_form_eq]

end FiberDecomposition

/-! ### 5. Full-Space Symmetries (`Γ(-1)`, `O(d)`, Dilation) and Polarized-Frame Equivalence -/

section FullSymmetries

private lemma conjUnitary_apply_of_mem {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (T : SelfAdjointOperator H₁) {y : H₂}
    (hy : y ∈ (T.conjUnitary U).toPMap.domain) (hx : U.symm y ∈ T.toPMap.domain) :
    (T.conjUnitary U).toPMap ⟨y, hy⟩ = U (T.toPMap ⟨U.symm y, hx⟩) := by
  have hsub : (⟨y, hy⟩ : (LinearPMap.conjUnitary U T.toPMap).domain) =
      ⟨U (U.symm y), conjUnitary_mem U T.toPMap hx⟩ :=
    Subtype.ext (U.apply_symm_apply y).symm
  change LinearPMap.conjUnitary U T.toPMap ⟨y, hy⟩ = U (T.toPMap ⟨U.symm y, hx⟩)
  exact (congrArg (LinearPMap.conjUnitary U T.toPMap) hsub).trans
    (conjUnitary_apply U T.toPMap ⟨U.symm y, hx⟩)

private lemma mem_conjUnitary_iff {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (T : SelfAdjointOperator H₁) (y : H₂) :
    y ∈ (T.conjUnitary U).toPMap.domain ↔ U.symm y ∈ T.toPMap.domain := by
  change y ∈ T.toPMap.domain.map U.toLinearMap ↔ U.symm y ∈ T.toPMap.domain
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, hxy⟩
    change U x = y at hxy
    have : U.symm y = x := by rw [← hxy, U.symm_apply_apply]
    rwa [this]
  · intro h
    exact ⟨U.symm y, h, U.apply_symm_apply y⟩

private lemma conjUnitary_symm_self {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (T : SelfAdjointOperator H₁) :
    (T.conjUnitary U).conjUnitary U.symm = T := by
  rw [← conjUnitary_trans]
  have hid : U.trans U.symm = LinearIsometryEquiv.refl ℂ H₁ := LinearIsometryEquiv.ext fun x => by simp
  rw [hid]
  apply SelfAdjointOperator.ext
  refine LinearPMap.ext ?_ ?_
  · ext x; rw [mem_conjUnitary_iff]; rfl
  · intro x hx1 hx2
    exact conjUnitary_apply_of_mem (LinearIsometryEquiv.refl ℂ H₁) T hx1 hx2

private lemma conjUnitary_injective {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) {T₁ T₂ : SelfAdjointOperator H₁}
    (h : T₁.conjUnitary U = T₂.conjUnitary U) : T₁ = T₂ := by
  have h1 := congrArg (fun S : SelfAdjointOperator H₂ => S.conjUnitary U.symm) h
  rwa [conjUnitary_symm_self, conjUnitary_symm_self] at h1

private lemma conjUnitary_smulRealSelfAdjoint {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) {s : ℝ} (hs : 0 < s) (T : SelfAdjointOperator H₁) :
    (smulRealSelfAdjoint s hs T).conjUnitary U = smulRealSelfAdjoint s hs (T.conjUnitary U) := by
  apply SelfAdjointOperator.ext
  refine LinearPMap.ext rfl fun y hy1 hy2 => ?_
  have hx : U.symm y ∈ T.toPMap.domain := (mem_conjUnitary_iff U T y).mp hy2
  have h1 := conjUnitary_apply_of_mem U (smulRealSelfAdjoint s hs T) hy1 hx
  have h2 := conjUnitary_apply_of_mem U T hy2 hx
  change ((smulRealSelfAdjoint s hs T).conjUnitary U).toPMap ⟨y, hy1⟩ =
    (s : ℂ) • (T.conjUnitary U).toPMap ⟨y, hy2⟩
  rw [h1, h2]
  exact map_smul U (s : ℂ) (T.toPMap ⟨U.symm y, hx⟩)

private lemma conjUnitary_smul_mem_and_apply' {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) {a : ℝ} (ha : 0 < a)
    {T₁ : SelfAdjointOperator H₁} {T₂ : SelfAdjointOperator H₂}
    (hU : SelfAdjointOperator.conjUnitary U T₁ = smulRealSelfAdjoint a ha T₂) :
    (∀ y : H₂, y ∈ T₂.toPMap.domain ↔ U.symm y ∈ T₁.toPMap.domain) ∧
    ∀ (y : H₂) (hy2 : y ∈ T₂.toPMap.domain) (hy1 : U.symm y ∈ T₁.toPMap.domain),
      U (T₁.toPMap ⟨U.symm y, hy1⟩) = (a : ℂ) • T₂.toPMap ⟨y, hy2⟩ := by
  have heq : (T₁.conjUnitary U).toPMap = (smulRealSelfAdjoint a ha T₂).toPMap :=
    congrArg SelfAdjointOperator.toPMap hU
  have hdom_eq : (T₁.conjUnitary U).toPMap.domain = (smulRealSelfAdjoint a ha T₂).toPMap.domain :=
    congrArg (fun S : SelfAdjointOperator H₂ => S.toPMap.domain) hU
  have hmem : ∀ y : H₂, y ∈ T₂.toPMap.domain ↔ U.symm y ∈ T₁.toPMap.domain := fun y => by
    change y ∈ (smulRealSelfAdjoint a ha T₂).toPMap.domain ↔ _
    rw [← hdom_eq]; exact mem_conjUnitary_iff U T₁ y
  refine ⟨hmem, fun y hy2 hy1 => ?_⟩
  have hmem_c : y ∈ (T₁.conjUnitary U).toPMap.domain := hdom_eq.symm ▸ hy2
  have hgen : ∀ (A B : H₂ →ₗ.[ℂ] H₂) (_h : A = B) (h1 : y ∈ A.domain) (h2 : y ∈ B.domain),
      A ⟨y, h1⟩ = B ⟨y, h2⟩ := by rintro A _ rfl _ _; rfl
  have happ : (T₁.conjUnitary U).toPMap ⟨y, hmem_c⟩ = (a : ℂ) • T₂.toPMap ⟨y, hy2⟩ :=
    hgen _ _ heq hmem_c hy2
  exact (conjUnitary_apply_of_mem U T₁ hmem_c hy1).symm.trans happ

private lemma secondQuantUnitary_comp_apply {ℌ₁ ℌ₂ ℌ₃ : Type*}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁] [CompleteSpace ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂] [CompleteSpace ℌ₂]
    [NormedAddCommGroup ℌ₃] [InnerProductSpace ℂ ℌ₃] [CompleteSpace ℌ₃]
    (U : ℌ₁ ≃ₗᵢ[ℂ] ℌ₂) (V : ℌ₂ ≃ₗᵢ[ℂ] ℌ₃) (ψ : FockSpace ℌ₁) :
    secondQuantUnitary V (secondQuantUnitary U ψ) = secondQuantUnitary (U.trans V) ψ := by
  ext n
  rw [secondQuantUnitary_apply, secondQuantUnitary_apply, secondQuantUnitary_apply]
  change SymHilbert.map n V.toLinearIsometry.toContinuousLinearMap
      (SymHilbert.map n U.toLinearIsometry.toContinuousLinearMap (ψ n)) =
    SymHilbert.map n (U.trans V).toLinearIsometry.toContinuousLinearMap (ψ n)
  rw [← ContinuousLinearMap.comp_apply, ← SymHilbert.map_comp]
  rfl

private lemma decomposableUnitary_const_lpSmulVec {d : ℕ} {K₁ K₂ : Type*}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (U₀ : K₁ ≃ₗᵢ[ℂ] K₂) (φ : Lp ℂ 2 (volume : Measure (Vec d))) (v : K₁) :
    decomposableUnitary (volume : Measure (Vec d)) (fun _ : Vec d => U₀)
        (fun _ => aestronglyMeasurable_const) (fun _ => aestronglyMeasurable_const)
        (lpSmulVec φ v) = lpSmulVec φ (U₀ v) := by
  apply Lp.ext
  filter_upwards [decomposableUnitary_coeFn (fun _ : Vec d => U₀)
      (fun _ => aestronglyMeasurable_const) (fun _ => aestronglyMeasurable_const) (lpSmulVec φ v),
    lpSmulVec_coeFn_ae φ v, lpSmulVec_coeFn_ae φ (U₀ v)] with x h1 h2 h3
  rw [h1, h2, h3, map_smul]

private lemma physFourierVecₗᵢ_comm_decomposableUnitary_const {d : ℕ} {K₁ K₂ : Type*}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (U₀ : K₁ ≃ₗᵢ[ℂ] K₂) (Φ : Lp K₁ 2 (volume : Measure (Vec d))) :
    physFourierVecₗᵢ d K₂ (decomposableUnitary (volume : Measure (Vec d)) (fun _ : Vec d => U₀)
        (fun _ => aestronglyMeasurable_const) (fun _ => aestronglyMeasurable_const) Φ) =
      decomposableUnitary (volume : Measure (Vec d)) (fun _ : Vec d => U₀)
        (fun _ => aestronglyMeasurable_const) (fun _ => aestronglyMeasurable_const)
        (physFourierVecₗᵢ d K₁ Φ) := by
  let W := decomposableUnitary (volume : Measure (Vec d)) (fun _ : Vec d => U₀)
    (fun _ => aestronglyMeasurable_const) (fun _ => aestronglyMeasurable_const)
  have heq : (fun f : Lp K₁ 2 volume => physFourierVecₗᵢ d K₂ (W f)) =
      fun f => W (physFourierVecₗᵢ d K₁ f) := by
    refine Continuous.ext_on (dense_span_lpSmulVec d K₁)
      ((physFourierVecₗᵢ d K₂).continuous.comp W.continuous)
      (W.continuous.comp (physFourierVecₗᵢ d K₁).continuous) fun f hf => ?_
    refine Submodule.span_induction (p := fun x _ => physFourierVecₗᵢ d K₂ (W x) = W (physFourierVecₗᵢ d K₁ x))
      ?_ (by simp) (fun x y _ _ hx hy => by simp [hx, hy]) (fun a x _ hx => by simp [hx]) hf
    rintro _ ⟨φ, v, rfl⟩
    dsimp only [W]
    rw [decomposableUnitary_const_lpSmulVec, physFourierVecₗᵢ_lpSmulVec,
      physFourierVecₗᵢ_lpSmulVec, decomposableUnitary_const_lpSmulVec]
  exact congrFun heq Φ

/-- Full-space field reflection unitary `I ⊗ Γ(-1)` on `L²(ℝ^d; FockSpace (TransversePhotonSpace d))`. -/
def fullFieldReflection (d : ℕ) :
    Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d)) ≃ₗᵢ[ℂ]
    Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d)) :=
  decomposableUnitary (volume : Measure (Vec d))
    (fun _ : Vec d => fieldReflection (TransversePhotonSpace d))
    (fun _ => aestronglyMeasurable_const)
    (fun _ => aestronglyMeasurable_const)

private lemma leeLowPinesUnitary_comm_fullFieldReflection (d : ℕ)
    (Φ : Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d))) :
    leeLowPinesUnitary d (fullFieldReflection d Φ) = fullFieldReflection d (leeLowPinesUnitary d Φ) := by
  apply Lp.ext
  filter_upwards [leeLowPinesUnitary_coeFn_ae (fullFieldReflection d Φ),
    decomposableUnitary_coeFn (fun _ : Vec d => fieldReflection (TransversePhotonSpace d))
      (fun _ => aestronglyMeasurable_const) (fun _ => aestronglyMeasurable_const) Φ,
    decomposableUnitary_coeFn (fun _ : Vec d => fieldReflection (TransversePhotonSpace d))
      (fun _ => aestronglyMeasurable_const) (fun _ => aestronglyMeasurable_const) (leeLowPinesUnitary d Φ),
    leeLowPinesUnitary_coeFn_ae Φ] with x h1 h2 h3 h4
  rw [h1]; dsimp only [fullFieldReflection]
  rw [h2, h3, h4]
  change secondQuantUnitary (phaseShiftUnitary x) (secondQuantUnitary (phaseUnitary _ (-1) (by simp)) _) =
    secondQuantUnitary (phaseUnitary _ (-1) (by simp)) (secondQuantUnitary (phaseShiftUnitary x) _)
  rw [secondQuantUnitary_comp_apply, secondQuantUnitary_comp_apply]
  have hcomm : (phaseUnitary (TransversePhotonSpace d) (-1) (by simp)).trans (phaseShiftUnitary x) =
      (phaseShiftUnitary x).trans (phaseUnitary (TransversePhotonSpace d) (-1) (by simp)) :=
    LinearIsometryEquiv.ext fun f => by simp
  rw [hcomm]

private lemma totalLLPUnitary_comm_fullFieldReflection (d : ℕ) :
    (fullFieldReflection d).trans (totalLLPUnitary d) =
      (totalLLPUnitary d).trans (fullFieldReflection d) :=
  LinearIsometryEquiv.ext fun Φ => by
    change physFourierVecₗᵢ d _ (leeLowPinesUnitary d (fullFieldReflection d Φ)) =
      fullFieldReflection d (physFourierVecₗᵢ d _ (leeLowPinesUnitary d Φ))
    rw [leeLowPinesUnitary_comm_fullFieldReflection]
    exact physFourierVecₗᵢ_comm_decomposableUnitary_const
      (fieldReflection (TransversePhotonSpace d)) (leeLowPinesUnitary d Φ)

/-- **Charge-Sign Symmetry of the Full Pauli–Fierz Hamiltonian**:
`(I ⊗ Γ(-1)) H(e) (I ⊗ Γ(-1))⁻¹ = H(-e)`. -/
theorem fullHamiltonian_charge_sign {d : ℕ} (data : CouplingData d) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) :
    SelfAdjointOperator.conjUnitary (fullFieldReflection d)
        (fullHamiltonian data c e κ hc hκ) =
      fullHamiltonian data c (-e) κ hc hκ := by
  apply conjUnitary_injective (totalLLPUnitary d)
  rw [← conjUnitary_trans, totalLLPUnitary_comm_fullFieldReflection, conjUnitary_trans,
    fullHamiltonian_fiber_decomposition data c e κ hc hκ,
    fullHamiltonian_fiber_decomposition data c (-e) κ hc hκ]
  obtain ⟨hconj, hEq⟩ := directIntegralOp_conjUnitary
    (fun _ : Vec d => fieldReflection (TransversePhotonSpace d))
    (fun _ => aestronglyMeasurable_const) (fun _ => aestronglyMeasurable_const)
    (fiberHamiltonian data c e κ hc hκ)
    (fiberHamiltonian_isMeasurableOperatorFamily data c e κ hc hκ)
  change (directIntegralOp volume (fiberHamiltonian data c e κ hc hκ) _).conjUnitary
    (decomposableUnitary volume (fun _ : Vec d => fieldReflection (TransversePhotonSpace d)) _ _) = _
  rw [hEq]
  have hfun : (fun P : Vec d => (fiberHamiltonian data c e κ hc hκ P).conjUnitary
        (fieldReflection (TransversePhotonSpace d))) =
      fiberHamiltonian data c (-e) κ hc hκ :=
    funext fun P => fiberHamiltonian_charge_sign data c e κ hc hκ P
  have hgen : ∀ (A B : Vec d → SelfAdjointOperator (FockSpace (TransversePhotonSpace d)))
      (hA : IsMeasurableOperatorFamily volume A) (hB : IsMeasurableOperatorFamily volume B),
      A = B → directIntegralOp volume A hA = directIntegralOp volume B hB := by
    rintro A _ hA hB rfl; rfl
  exact hgen _ _ hconj _ hfun

private lemma eLpNorm_rotVec_eq {d : ℕ} {K : Type*} [NormedAddCommGroup K]
    (R : Matrix.orthogonalGroup (Fin d) ℝ) (f : Vec d → K) :
    eLpNorm (fun x : Vec d => f (orthVecEquiv R⁻¹ x)) 2 (volume : Measure (Vec d)) =
      eLpNorm f 2 (volume : Measure (Vec d)) := by
  have hcomp : eLpNorm (f ∘ orthVecEquiv R⁻¹) 2 (volume : Measure (Vec d)) =
      eLpNorm f 2 (Measure.map (orthVecEquiv R⁻¹) (volume : Measure (Vec d))) :=
    ((orthVecEquiv R⁻¹).toHomeomorph.measurableEmbedding.eLpNorm_map_measure (p := 2) (μ := volume) (g := f)).symm
  change eLpNorm (f ∘ orthVecEquiv R⁻¹) 2 volume = _
  rw [hcomp, (orthVecEquiv R⁻¹).measurePreserving.map_eq]

private lemma memLp_rotVec {d : ℕ} {K : Type*} [NormedAddCommGroup K]
    (R : Matrix.orthogonalGroup (Fin d) ℝ) {f : Vec d → K}
    (hf : MemLp f 2 (volume : Measure (Vec d))) :
    MemLp (fun x : Vec d => f (orthVecEquiv R⁻¹ x)) 2 (volume : Measure (Vec d)) := by
  change eLpNorm (fun x : Vec d => f (orthVecEquiv R⁻¹ x)) 2 (volume : Measure (Vec d)) < ⊤
  rw [eLpNorm_rotVec_eq R f]
  exact hf.eLpNorm_lt_top

private lemma orthVecEquiv_mul_inv {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) :
    orthVecEquiv R (orthVecEquiv R⁻¹ x) = x := by
  have h1 : R.1 * R⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel R)
  ext i
  change (R.1.mulVec (R⁻¹.1.mulVec (WithLp.ofLp x))) i = x i
  rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]

private lemma orthVecEquiv_inv_mul {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) :
    orthVecEquiv R⁻¹ (orthVecEquiv R x) = x := by
  simpa using orthVecEquiv_mul_inv R⁻¹ x

/-- Unitary spatial rotation `(U_R f)(x) = f(R⁻¹ x)` on `L²(ℝ^d; K)`. -/
def rotL2Vecₗᵢ {d : ℕ} (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (R : Matrix.orthogonalGroup (Fin d) ℝ) :
    Lp K 2 (volume : Measure (Vec d)) ≃ₗᵢ[ℂ] Lp K 2 (volume : Measure (Vec d)) :=
  let toFun : Lp K 2 (volume : Measure (Vec d)) → Lp K 2 (volume : Measure (Vec d)) :=
    fun f => (memLp_rotVec R (Lp.memLp f)).toLp _
  let invFun : Lp K 2 (volume : Measure (Vec d)) → Lp K 2 (volume : Measure (Vec d)) :=
    fun f => (memLp_rotVec R⁻¹ (Lp.memLp f)).toLp _
  have hq : QuasiMeasurePreserving (orthVecEquiv R⁻¹) (volume : Measure (Vec d)) volume :=
    (orthVecEquiv R⁻¹).measurePreserving.quasiMeasurePreserving
  have hq' : QuasiMeasurePreserving (orthVecEquiv R) (volume : Measure (Vec d)) volume :=
    (orthVecEquiv R).measurePreserving.quasiMeasurePreserving
  have hnorm : ∀ f, ‖toFun f‖ = ‖f‖ := fun f => by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    rw [eLpNorm_congr_ae (MemLp.coeFn_toLp _)]
    exact eLpNorm_rotVec_eq R f
  have hadd : ∀ f g, toFun (f + g) = toFun f + toFun g := fun f g => by
    apply Lp.ext
    filter_upwards [(memLp_rotVec R (Lp.memLp (f + g))).coeFn_toLp,
      Lp.coeFn_add (toFun f) (toFun g), (memLp_rotVec R (Lp.memLp f)).coeFn_toLp,
      (memLp_rotVec R (Lp.memLp g)).coeFn_toLp, hq.ae (Lp.coeFn_add f g)] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
  have hsmul : ∀ (c : ℂ) f, toFun (c • f) = c • toFun f := fun c f => by
    apply Lp.ext
    filter_upwards [(memLp_rotVec R (Lp.memLp (c • f))).coeFn_toLp,
      Lp.coeFn_smul c (toFun f), (memLp_rotVec R (Lp.memLp f)).coeFn_toLp,
      hq.ae (Lp.coeFn_smul c f)] with x h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply]
  have hleft : ∀ f, invFun (toFun f) = f := fun f => by
    apply Lp.ext
    filter_upwards [(memLp_rotVec R⁻¹ (Lp.memLp (toFun f))).coeFn_toLp,
      hq'.ae ((memLp_rotVec R (Lp.memLp f)).coeFn_toLp)] with x h1 h2
    dsimp only [invFun]
    rw [h1]; simp only [inv_inv]
    rw [h2, orthVecEquiv_inv_mul]
  have hright : ∀ f, toFun (invFun f) = f := fun f => by
    apply Lp.ext
    filter_upwards [(memLp_rotVec R (Lp.memLp (invFun f))).coeFn_toLp,
      hq.ae ((memLp_rotVec R⁻¹ (Lp.memLp f)).coeFn_toLp)] with x h1 h2
    dsimp only [toFun]
    rw [h1]; dsimp only [invFun]
    rw [h2]; simp only [inv_inv, orthVecEquiv_mul_inv]
  { toLinearEquiv :=
      { toFun := toFun
        invFun := invFun
        map_add' := hadd
        map_smul' := hsmul
        left_inv := hleft
        right_inv := hright }
    norm_map' := hnorm }

lemma rotL2Vecₗᵢ_coeFn_ae {d : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (R : Matrix.orthogonalGroup (Fin d) ℝ)
    (f : Lp K 2 (volume : Measure (Vec d))) :
    (rotL2Vecₗᵢ K R f : Vec d → K) =ᵐ[volume] fun x => (f : Vec d → K) (orthVecEquiv R⁻¹ x) :=
  (memLp_rotVec R (Lp.memLp f)).coeFn_toLp

private lemma rotL2Vecₗᵢ_lpSmulVec {d : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (R : Matrix.orthogonalGroup (Fin d) ℝ)
    (φ : Lp ℂ 2 (volume : Measure (Vec d))) (v : K) :
    rotL2Vecₗᵢ K R (lpSmulVec φ v) = lpSmulVec (rotL2Vecₗᵢ ℂ R φ) v := by
  apply Lp.ext
  have hq := (orthVecEquiv R⁻¹).measurePreserving.quasiMeasurePreserving
  filter_upwards [rotL2Vecₗᵢ_coeFn_ae R (lpSmulVec φ v), hq.ae (lpSmulVec_coeFn_ae φ v),
    lpSmulVec_coeFn_ae (rotL2Vecₗᵢ ℂ R φ) v, rotL2Vecₗᵢ_coeFn_ae R φ] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]

private lemma physFourierₗᵢ_rotL2Vecₗᵢ {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ)
    (φ : Lp ℂ 2 (volume : Measure (Vec d))) :
    physFourierₗᵢ d (rotL2Vecₗᵢ ℂ R φ) = rotL2Vecₗᵢ ℂ R (physFourierₗᵢ d φ) := by
  have heq : (fun f : Lp ℂ 2 volume => physFourierₗᵢ d (rotL2Vecₗᵢ ℂ R f)) =
      fun f => rotL2Vecₗᵢ ℂ R (physFourierₗᵢ d f) := by
    refine Continuous.ext_on (SchwartzMap.denseRange_toLpCLM (E := Vec d) (F := ℂ)
      (p := 2) (μ := volume) ENNReal.ofNat_ne_top)
      ((physFourierₗᵢ d).continuous.comp (rotL2Vecₗᵢ ℂ R).continuous)
      ((rotL2Vecₗᵢ ℂ R).continuous.comp (physFourierₗᵢ d).continuous) ?_
    rintro _ ⟨ψ, rfl⟩
    change physFourierₗᵢ d (rotL2Vecₗᵢ ℂ R (ψ.toLp 2 volume)) =
      rotL2Vecₗᵢ ℂ R (physFourierₗᵢ d (ψ.toLp 2 volume))
    let g : Vec d → ℂ := fun x => ψ (orthVecEquiv R⁻¹ x)
    have hg1 : Integrable g volume :=
      (orthVecEquiv R⁻¹).measurePreserving.integrable_comp_emb
        (orthVecEquiv R⁻¹).toHomeomorph.measurableEmbedding |>.mpr ψ.integrable
    have hg2 : MemLp g 2 volume := memLp_rotVec R (ψ.memLp 2 volume)
    have hrot_eq : rotL2Vecₗᵢ ℂ R (ψ.toLp 2 volume) = hg2.toLp g := by
      apply Lp.ext
      have hq := (orthVecEquiv R⁻¹).measurePreserving.quasiMeasurePreserving
      filter_upwards [rotL2Vecₗᵢ_coeFn_ae R (ψ.toLp 2 volume), hq.ae (ψ.coeFn_toLp 2 volume),
        hg2.coeFn_toLp] with x h1 h2 h3
      rw [h1, h2, h3]
    have hint_eq : ∀ P : Vec d, physFourierInt g P = physFourierInt (ψ : Vec d → ℂ) (orthVecEquiv R⁻¹ P) := fun P => by
      dsimp only [physFourierInt, g]
      have hrew : (fun x : Vec d => Complex.exp (-Complex.I * (⟪P, x⟫_ℝ : ℂ)) * ψ (orthVecEquiv R⁻¹ x)) =
          (fun y : Vec d => Complex.exp (-Complex.I * (⟪orthVecEquiv R⁻¹ P, y⟫_ℝ : ℂ)) * ψ y) ∘
            (orthVecEquiv R⁻¹) := by
        ext x
        simp only [Function.comp_apply]
        rw [((orthVecEquiv R⁻¹).inner_map_map P x).symm]
      rw [hrew]
      exact (orthVecEquiv R⁻¹).measurePreserving.integral_comp
        (orthVecEquiv R⁻¹).toHomeomorph.measurableEmbedding
        (fun y : Vec d => Complex.exp (-Complex.I * (⟪orthVecEquiv R⁻¹ P, y⟫_ℝ : ℂ)) * ψ y)
    apply Lp.ext
    have hq := (orthVecEquiv R⁻¹).measurePreserving.quasiMeasurePreserving
    have hψ_toLp : ψ.toLp 2 volume = (ψ.memLp 2 volume).toLp (ψ : Vec d → ℂ) := by
      apply Lp.ext
      filter_upwards [ψ.coeFn_toLp 2 volume, (ψ.memLp 2 volume).coeFn_toLp] with x h1 h2
      rw [h1, h2]
    rw [hrot_eq, hψ_toLp]
    filter_upwards [physFourierₗᵢ_eq_physFourierInt_ae hg1 hg2,
      rotL2Vecₗᵢ_coeFn_ae R (physFourierₗᵢ d ((ψ.memLp 2 volume).toLp (ψ : Vec d → ℂ))),
      hq.ae (physFourierₗᵢ_eq_physFourierInt_ae ψ.integrable (ψ.memLp 2 volume))] with P h1 h2 h3
    rw [h1, h2, h3, hint_eq P]
  exact congrFun heq φ

private lemma physFourierVecₗᵢ_rotL2Vecₗᵢ {d : ℕ} {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (R : Matrix.orthogonalGroup (Fin d) ℝ)
    (Φ : Lp K 2 (volume : Measure (Vec d))) :
    physFourierVecₗᵢ d K (rotL2Vecₗᵢ K R Φ) = rotL2Vecₗᵢ K R (physFourierVecₗᵢ d K Φ) := by
  have heq : (fun f : Lp K 2 volume => physFourierVecₗᵢ d K (rotL2Vecₗᵢ K R f)) =
      fun f => rotL2Vecₗᵢ K R (physFourierVecₗᵢ d K f) := by
    refine Continuous.ext_on (dense_span_lpSmulVec d K)
      ((physFourierVecₗᵢ d K).continuous.comp (rotL2Vecₗᵢ K R).continuous)
      ((rotL2Vecₗᵢ K R).continuous.comp (physFourierVecₗᵢ d K).continuous) fun f hf => ?_
    refine Submodule.span_induction
      (p := fun x _ => physFourierVecₗᵢ d K (rotL2Vecₗᵢ K R x) = rotL2Vecₗᵢ K R (physFourierVecₗᵢ d K x))
      ?_ (by simp) (fun x y _ _ hx hy => by simp [hx, hy]) (fun a x _ hx => by simp [hx]) hf
    rintro _ ⟨φ, v, rfl⟩
    rw [rotL2Vecₗᵢ_lpSmulVec, physFourierVecₗᵢ_lpSmulVec, physFourierVecₗᵢ_lpSmulVec,
      rotL2Vecₗᵢ_lpSmulVec, physFourierₗᵢ_rotL2Vecₗᵢ]
  exact congrFun heq Φ

private lemma physFourierₗᵢ_dilateL2ₗᵢ {d : ℕ} {a : ℝ} (ha : 0 < a)
    (φ : Lp ℂ 2 (volume : Measure (Vec d))) :
    physFourierₗᵢ d (dilateL2ₗᵢ (inv_pos.mpr ha) φ) = dilateL2ₗᵢ ha (physFourierₗᵢ d φ) := by
  have heq : (fun f : Lp ℂ 2 volume => physFourierₗᵢ d (dilateL2ₗᵢ (inv_pos.mpr ha) f)) =
      fun f => dilateL2ₗᵢ ha (physFourierₗᵢ d f) := by
    refine Continuous.ext_on (SchwartzMap.denseRange_toLpCLM (E := Vec d) (F := ℂ)
      (p := 2) (μ := volume) ENNReal.ofNat_ne_top)
      ((physFourierₗᵢ d).continuous.comp (dilateL2ₗᵢ (inv_pos.mpr ha)).continuous)
      ((dilateL2ₗᵢ ha).continuous.comp (physFourierₗᵢ d).continuous) ?_
    rintro _ ⟨ψ, rfl⟩
    change physFourierₗᵢ d (dilateL2ₗᵢ (inv_pos.mpr ha) (ψ.toLp 2 volume)) =
      dilateL2ₗᵢ ha (physFourierₗᵢ d (ψ.toLp 2 volume))
    let c : ℝ := a⁻¹ ^ ((d : ℝ) / 2)
    let g : Vec d → ℂ := fun x => (c : ℂ) * ψ (a⁻¹ • x)
    have hq_inv := Measure.quasiMeasurePreserving_smul (volume : Measure (Vec d)) (inv_ne_zero ha.ne')
    have hg1 : Integrable g volume :=
      (ψ.integrable.comp_smul (inv_ne_zero ha.ne')).const_mul (c : ℂ)
    have hg2 : MemLp g 2 volume := by
      have h1 : MemLp (fun x : Vec d => ((a⁻¹ ^ ((d : ℝ) / 2) : ℝ) : ℂ) • (ψ.toLp 2 volume : Vec d → ℂ) (a⁻¹ • x)) 2 volume :=
        (Lp.memLp (dilateL2ₗᵢ (inv_pos.mpr ha) (ψ.toLp 2 volume))).ae_eq (dilateL2ₗᵢ_coe_ae (inv_pos.mpr ha) _)
      refine h1.ae_eq ?_
      filter_upwards [hq_inv.ae (ψ.coeFn_toLp 2 volume)] with x hx
      simp only [g, c, smul_eq_mul, hx]
    have hdil_eq : dilateL2ₗᵢ (inv_pos.mpr ha) (ψ.toLp 2 volume) = hg2.toLp g := by
      apply Lp.ext
      filter_upwards [dilateL2ₗᵢ_coe_ae (inv_pos.mpr ha) (ψ.toLp 2 volume),
        hq_inv.ae (ψ.coeFn_toLp 2 volume), hg2.coeFn_toLp] with x h1 h2 h3
      rw [h1, h2, h3]
    have hint_eq : ∀ P : Vec d, physFourierInt g P =
        ((a ^ ((d : ℝ) / 2) : ℝ) : ℂ) * physFourierInt (ψ : Vec d → ℂ) (a • P) := fun P => by
      dsimp only [physFourierInt, g]
      have hpull : (fun x : Vec d => Complex.exp (-Complex.I * (⟪P, x⟫_ℝ : ℂ)) * ((c : ℂ) * ψ (a⁻¹ • x))) =
          fun x => (c : ℂ) * (Complex.exp (-Complex.I * (⟪a • P, a⁻¹ • x⟫_ℝ : ℂ)) * ψ (a⁻¹ • x)) := by
        ext x
        have hinn : ⟪a • P, a⁻¹ • x⟫_ℝ = ⟪P, x⟫_ℝ := by
          rw [inner_smul_left, inner_smul_right]
          simp [← mul_assoc, mul_inv_cancel₀ ha.ne']
        rw [hinn]; ring
      rw [hpull, integral_const_mul]
      have hchg := Measure.integral_comp_smul (volume : Measure (Vec d)) (fun y : Vec d =>
        Complex.exp (-Complex.I * (⟪a • P, y⟫_ℝ : ℂ)) * ψ y) a⁻¹
      have hdim : Module.finrank ℝ (Vec d) = d := by rw [finrank_euclideanSpace, Fintype.card_fin]
      rw [hdim, inv_pow, inv_inv, abs_of_pos (pow_pos ha d)] at hchg
      rw [hchg, Complex.real_smul, ← mul_assoc]
      congr 1
      rw [← Complex.ofReal_mul]
      congr 1
      dsimp only [c]
      rw [Real.inv_rpow ha.le, ← Real.rpow_neg ha.le, ← Real.rpow_natCast a d, ← Real.rpow_add ha]
      congr 1; ring
    apply Lp.ext
    have hq_a := Measure.quasiMeasurePreserving_smul (volume : Measure (Vec d)) ha.ne'
    have hψ_toLp : ψ.toLp 2 volume = (ψ.memLp 2 volume).toLp (ψ : Vec d → ℂ) := by
      apply Lp.ext
      filter_upwards [ψ.coeFn_toLp 2 volume, (ψ.memLp 2 volume).coeFn_toLp] with x h1 h2
      rw [h1, h2]
    rw [hdil_eq, hψ_toLp]
    filter_upwards [physFourierₗᵢ_eq_physFourierInt_ae hg1 hg2,
      dilateL2ₗᵢ_coe_ae ha (physFourierₗᵢ d ((ψ.memLp 2 volume).toLp (ψ : Vec d → ℂ))),
      hq_a.ae (physFourierₗᵢ_eq_physFourierInt_ae ψ.integrable (ψ.memLp 2 volume))] with P h1 h2 h3
    rw [h1, h2, h3, hint_eq P]; ring
  exact congrFun heq φ

private lemma physFourierVecₗᵢ_dilateL2Vecₗᵢ {d : ℕ} {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {a : ℝ} (ha : 0 < a)
    (Φ : Lp K 2 (volume : Measure (Vec d))) :
    physFourierVecₗᵢ d K (dilateL2Vecₗᵢ K (inv_pos.mpr ha) Φ) =
      dilateL2Vecₗᵢ K ha (physFourierVecₗᵢ d K Φ) := by
  have heq : (fun f : Lp K 2 volume => physFourierVecₗᵢ d K (dilateL2Vecₗᵢ K (inv_pos.mpr ha) f)) =
      fun f => dilateL2Vecₗᵢ K ha (physFourierVecₗᵢ d K f) := by
    refine Continuous.ext_on (dense_span_lpSmulVec d K)
      ((physFourierVecₗᵢ d K).continuous.comp (dilateL2Vecₗᵢ K (inv_pos.mpr ha)).continuous)
      ((dilateL2Vecₗᵢ K ha).continuous.comp (physFourierVecₗᵢ d K).continuous) fun f hf => ?_
    refine Submodule.span_induction
      (p := fun x _ => physFourierVecₗᵢ d K (dilateL2Vecₗᵢ K (inv_pos.mpr ha) x) =
        dilateL2Vecₗᵢ K ha (physFourierVecₗᵢ d K x))
      ?_ (by simp) (fun x y _ _ hx hy => by simp [hx, hy]) (fun c x _ hx => by simp [hx]) hf
    rintro _ ⟨φ, v, rfl⟩
    rw [dilateL2Vecₗᵢ_lpSmulVec, physFourierVecₗᵢ_lpSmulVec, physFourierVecₗᵢ_lpSmulVec,
      dilateL2Vecₗᵢ_lpSmulVec, physFourierₗᵢ_dilateL2ₗᵢ ha]
  exact congrFun heq Φ

private lemma directIntegralOp_conj_changeOfVar_smul {d : ℕ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (U_var : Lp K 2 (volume : Measure (Vec d)) ≃ₗᵢ[ℂ] Lp K 2 (volume : Measure (Vec d)))
    (U₀ : K ≃ₗᵢ[ℂ] K) (τ : Vec d → Vec d) (hτ_qmp : QuasiMeasurePreserving τ volume volume)
    (α : ℝ)
    (hU_var_ae : ∀ f : Lp K 2 (volume : Measure (Vec d)),
      (U_var f : Vec d → K) =ᵐ[volume] fun P => (α : ℂ) • (f : Vec d → K) (τ P))
    {s : ℝ} (hs : 0 < s)
    (A B : Vec d → SelfAdjointOperator K)
    (hA : IsMeasurableOperatorFamily (volume : Measure (Vec d)) A)
    (hB : IsMeasurableOperatorFamily (volume : Measure (Vec d)) B)
    (hfib : ∀ P : Vec d, (A (τ P)).conjUnitary U₀ = smulRealSelfAdjoint s hs (B P)) :
    (directIntegralOp (volume : Measure (Vec d)) A hA).conjUnitary
        (U_var.trans (decomposableUnitary (volume : Measure (Vec d)) (fun _ : Vec d => U₀)
          (fun _ => aestronglyMeasurable_const) (fun _ => aestronglyMeasurable_const))) =
      smulRealSelfAdjoint s hs (directIntegralOp (volume : Measure (Vec d)) B hB) := by
  classical
  let W := U_var.trans (decomposableUnitary (volume : Measure (Vec d)) (fun _ : Vec d => U₀)
    (fun _ => aestronglyMeasurable_const) (fun _ => aestronglyMeasurable_const))
  have hW_ae : ∀ f : Lp K 2 (volume : Measure (Vec d)),
      (W f : Vec d → K) =ᵐ[volume] fun P => (α : ℂ) • U₀ ((f : Vec d → K) (τ P)) := fun f => by
    filter_upwards [decomposableUnitary_coeFn (fun _ : Vec d => U₀)
      (fun _ => aestronglyMeasurable_const) (fun _ => aestronglyMeasurable_const) (U_var f),
      hU_var_ae f] with P h1 h2
    dsimp only [W, LinearIsometryEquiv.trans_apply]
    rw [h1, h2, map_smul]
  have hle : ((directIntegralOp volume A hA).conjUnitary W).toPMap ≤
      (smulRealSelfAdjoint s hs (directIntegralOp volume B hB)).toPMap := by
    have hmem_act : ∀ g : ((directIntegralOp volume A hA).conjUnitary W).toPMap.domain,
        ∃ hd : g.1 ∈ (smulRealSelfAdjoint s hs (directIntegralOp volume B hB)).toPMap.domain,
          (smulRealSelfAdjoint s hs (directIntegralOp volume B hB)).toPMap ⟨g.1, hd⟩ =
            ((directIntegralOp volume A hA).conjUnitary W).toPMap g := by
      intro g
      have hf_mem : W.symm g.1 ∈ (directIntegralOp volume A hA).toPMap.domain :=
        (mem_conjUnitary_iff W (directIntegralOp volume A hA) g.1).mp g.2
      let f : (directIntegralOp volume A hA).toPMap.domain := ⟨W.symm g.1, hf_mem⟩
      have hWf : W f.1 = g.1 := W.apply_symm_apply g.1
      have hconj_g : ((directIntegralOp volume A hA).conjUnitary W).toPMap g =
          W ((directIntegralOp volume A hA).toPMap f) :=
        conjUnitary_apply_of_mem W (directIntegralOp volume A hA) g.2 hf_mem
      have hfib_dom : ∀ᵐ P : Vec d ∂volume, (g.1 : Vec d → K) P ∈ (B P).toPMap.domain := by
        filter_upwards [hW_ae f.1, hτ_qmp.ae f.2.1] with P hWP hfP
        rw [hWf] at hWP
        rw [hWP]
        have hU0 := (conjUnitary_smul_mem_and_apply' U₀ hs (hfib P)).1 (U₀ ((f.1 : Vec d → K) (τ P)))
        have hmemU : U₀ ((f.1 : Vec d → K) (τ P)) ∈ (B P).toPMap.domain :=
          hU0.mpr (by rwa [U₀.symm_apply_apply])
        exact Submodule.smul_mem _ (α : ℂ) hmemU
      have hfib_act : (fun P : Vec d => if h : (g.1 : Vec d → K) P ∈ (B P).toPMap.domain
            then (B P).toPMap ⟨(g.1 : Vec d → K) P, h⟩ else 0) =ᵐ[volume]
          fun P => ((s⁻¹ : ℝ) : ℂ) • (W ((directIntegralOp volume A hA).toPMap f) : Vec d → K) P := by
        filter_upwards [hW_ae f.1, hW_ae ((directIntegralOp volume A hA).toPMap f),
          hτ_qmp.ae (directIntegralPMap_coeFn A f), hτ_qmp.ae f.2.1, hfib_dom] with P hWP hWA hAf hfP hgP
        rw [hWf] at hWP
        rw [dite_eq_left hgP, hWA]
        change (B P).toPMap ⟨(g.1 : Vec d → K) P, hgP⟩ =
          ((s⁻¹ : ℝ) : ℂ) • (α : ℂ) • U₀ ((directIntegralPMap volume A f : Lp K 2 volume) (τ P))
        rw [hAf, dite_eq_left hfP]
        have hU0_mem : U₀ ((f.1 : Vec d → K) (τ P)) ∈ (B P).toPMap.domain :=
          ((conjUnitary_smul_mem_and_apply' U₀ hs (hfib P)).1 _).mpr (by rwa [U₀.symm_apply_apply])
        have hU0_act := (conjUnitary_smul_mem_and_apply' U₀ hs (hfib P)).2
          (U₀ ((f.1 : Vec d → K) (τ P))) hU0_mem (by rwa [U₀.symm_apply_apply])
        have hf_sub : (⟨U₀.symm (U₀ ((f.1 : Vec d → K) (τ P))), by rwa [U₀.symm_apply_apply]⟩ :
            (A (τ P)).toPMap.domain) = ⟨(f.1 : Vec d → K) (τ P), hfP⟩ :=
          Subtype.ext (U₀.symm_apply_apply _)
        rw [hf_sub] at hU0_act
        have hB_g : (B P).toPMap ⟨(g.1 : Vec d → K) P, hgP⟩ =
            (α : ℂ) • (B P).toPMap ⟨U₀ ((f.1 : Vec d → K) (τ P)), hU0_mem⟩ :=
          linearPMap_map_smul_of_eq (B P).toPMap (α : ℂ) hWP hU0_mem hgP
        rw [hB_g, hU0_act, smul_smul, smul_smul, mul_comm ((s⁻¹ : ℝ) : ℂ) (α : ℂ),
          mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hs.ne', Complex.ofReal_one, mul_one]
      have hmem_L2 : MemLp (fun P : Vec d => if h : (g.1 : Vec d → K) P ∈ (B P).toPMap.domain
            then (B P).toPMap ⟨(g.1 : Vec d → K) P, h⟩ else 0) 2 volume :=
        ((Lp.memLp (W ((directIntegralOp volume A hA).toPMap f))).const_smul ((s⁻¹ : ℝ) : ℂ)).ae_eq hfib_act.symm
      have hd : g.1 ∈ (smulRealSelfAdjoint s hs (directIntegralOp volume B hB)).toPMap.domain :=
        ⟨hfib_dom, hmem_L2⟩
      refine ⟨hd, ?_⟩
      rw [hconj_g]
      apply Lp.ext
      change ((s : ℂ) • directIntegralPMap volume B ⟨g.1, hd⟩ : Lp K 2 volume) =ᵐ[volume] _
      filter_upwards [Lp.coeFn_smul (s : ℂ) (directIntegralPMap volume B ⟨g.1, hd⟩),
        directIntegralPMap_coeFn B ⟨g.1, hd⟩, hfib_act] with P h1 h2 h3
      simp only [Pi.smul_apply] at h1
      rw [h1, h2, h3, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hs.ne',
        Complex.ofReal_one, one_smul]
    refine ⟨fun x hx => (hmem_act ⟨x, hx⟩).1, fun x y hxy => ?_⟩
    obtain ⟨hd, hact⟩ := hmem_act x
    have hy : y = ⟨x.1, hd⟩ := Subtype.ext hxy.symm
    rw [hy, hact]
  exact SelfAdjointOperator.ext
    (isSelfAdjoint_eq_of_isSelfAdjoint_of_le
      ((directIntegralOp volume A hA).conjUnitary W).isSelfAdjoint
      (smulRealSelfAdjoint s hs (directIntegralOp volume B hB)).isSelfAdjoint hle)

/-- Full-space orthogonal rotation unitary `(U_R^{full} Φ)(x) = Γ(U_R) (Φ (R⁻¹ x))` on
`L²(ℝ^d; FockSpace (TransversePhotonSpace d))`. -/
def fullRotUnitary {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ) :
    Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d)) ≃ₗᵢ[ℂ]
    Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d)) :=
  (rotL2Vecₗᵢ (FockSpace (TransversePhotonSpace d)) R).trans
    (decomposableUnitary (volume : Measure (Vec d))
      (fun _ : Vec d => secondQuantUnitary (rotUnitary R))
      (fun _ => aestronglyMeasurable_const)
      (fun _ => aestronglyMeasurable_const))

private lemma phaseShift_rotUnitary_comm {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) :
    (rotUnitary R).trans (phaseShiftUnitary x) =
      (phaseShiftUnitary (orthVecEquiv R⁻¹ x)).trans (rotUnitary R) :=
  LinearIsometryEquiv.ext fun f => by
    apply TransversePhotonSpace.ext_ae
    have hq := (orthVecEquiv R⁻¹).measurePreserving.quasiMeasurePreserving
    filter_upwards [phaseShiftUnitary_coeFn_ae x (rotUnitary R f),
      rotUnitary_coeFn_ae R f,
      rotUnitary_coeFn_ae R (phaseShiftUnitary (orthVecEquiv R⁻¹ x) f),
      hq.ae (phaseShiftUnitary_coeFn_ae (orthVecEquiv R⁻¹ x) f)] with k h1 h2 h3 h4
    change ((phaseShiftUnitary x (rotUnitary R f)).toLp : Vec d → VecC d) k =
      ((rotUnitary R (phaseShiftUnitary (orthVecEquiv R⁻¹ x) f)).toLp : Vec d → VecC d) k
    rw [h1, h2, h3, h4, map_smul, (orthVecEquiv R⁻¹).inner_map_map k x]

private lemma leeLowPinesUnitary_comm_fullRotUnitary {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ)
    (Φ : Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d))) :
    leeLowPinesUnitary d (fullRotUnitary R Φ) = fullRotUnitary R (leeLowPinesUnitary d Φ) := by
  apply Lp.ext
  have hq := (orthVecEquiv R⁻¹).measurePreserving.quasiMeasurePreserving
  filter_upwards [leeLowPinesUnitary_coeFn_ae (fullRotUnitary R Φ),
    decomposableUnitary_coeFn (fun _ : Vec d => secondQuantUnitary (rotUnitary R))
      (fun _ => aestronglyMeasurable_const) (fun _ => aestronglyMeasurable_const)
      (rotL2Vecₗᵢ _ R Φ),
    rotL2Vecₗᵢ_coeFn_ae R Φ,
    decomposableUnitary_coeFn (fun _ : Vec d => secondQuantUnitary (rotUnitary R))
      (fun _ => aestronglyMeasurable_const) (fun _ => aestronglyMeasurable_const)
      (rotL2Vecₗᵢ _ R (leeLowPinesUnitary d Φ)),
    rotL2Vecₗᵢ_coeFn_ae R (leeLowPinesUnitary d Φ),
    hq.ae (leeLowPinesUnitary_coeFn_ae Φ)] with x h1 h2 h3 h4 h5 h6
  rw [h1]; dsimp only [fullRotUnitary, LinearIsometryEquiv.trans_apply]
  rw [h2, h3, h4, h5, h6, secondQuantUnitary_comp_apply, secondQuantUnitary_comp_apply,
    phaseShift_rotUnitary_comm R x]

private lemma totalLLPUnitary_comm_fullRotUnitary {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ) :
    (fullRotUnitary R).trans (totalLLPUnitary d) =
      (totalLLPUnitary d).trans (fullRotUnitary R) :=
  LinearIsometryEquiv.ext fun Φ => by
    change physFourierVecₗᵢ d _ (leeLowPinesUnitary d (fullRotUnitary R Φ)) = _
    rw [leeLowPinesUnitary_comm_fullRotUnitary]
    dsimp only [fullRotUnitary, totalLLPUnitary, LinearIsometryEquiv.trans_apply]
    rw [physFourierVecₗᵢ_comm_decomposableUnitary_const, physFourierVecₗᵢ_rotL2Vecₗᵢ]

/-- **Orthogonal `O(d)` Rotation Invariance of the Full Pauli–Fierz Hamiltonian**:
for an `R`-invariant form factor, `fullRotUnitary R H (fullRotUnitary R)⁻¹ = H`. -/
theorem fullHamiltonian_rotUnitary {d : ℕ} (data : CouplingData d) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) (R : Matrix.orthogonalGroup (Fin d) ℝ)
    (hinv : ∀ᵐ k ∂(volume : Measure (Vec d)),
      data.formFactor (orthVecEquiv R⁻¹ k) = data.formFactor k) :
    SelfAdjointOperator.conjUnitary (fullRotUnitary R)
        (fullHamiltonian data c e κ hc hκ) =
      fullHamiltonian data c e κ hc hκ := by
  apply conjUnitary_injective (totalLLPUnitary d)
  rw [← conjUnitary_trans, totalLLPUnitary_comm_fullRotUnitary, conjUnitary_trans,
    fullHamiltonian_fiber_decomposition data c e κ hc hκ]
  have h := directIntegralOp_conj_changeOfVar_smul
    (rotL2Vecₗᵢ (FockSpace (TransversePhotonSpace d)) R)
    (secondQuantUnitary (rotUnitary R)) (orthVecEquiv R⁻¹)
    (orthVecEquiv R⁻¹).measurePreserving.quasiMeasurePreserving
    1 (fun f => by
      filter_upwards [rotL2Vecₗᵢ_coeFn_ae R f] with P hP; rw [hP]; simp)
    zero_lt_one
    (fiberHamiltonian data c e κ hc hκ) (fiberHamiltonian data c e κ hc hκ)
    (fiberHamiltonian_isMeasurableOperatorFamily data c e κ hc hκ)
    (fiberHamiltonian_isMeasurableOperatorFamily data c e κ hc hκ)
    fun P => by
      rw [smulRealSelfAdjoint_one, fiberHamiltonian_rotUnitary data c e κ hc hκ _ R hinv,
        orthVecEquiv_mul_inv]
  rwa [smulRealSelfAdjoint_one] at h

/-- Full-space dilation unitary `(U_a^{full} Φ)(x) = a^{-d/2} Γ(D_a) (Φ (a⁻¹ • x))` on
`L²(ℝ^d; FockSpace (TransversePhotonSpace d))`. -/
def fullDilateUnitary {d : ℕ} {a : ℝ} (ha : 0 < a) :
    Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d)) ≃ₗᵢ[ℂ]
    Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d)) :=
  (dilateL2Vecₗᵢ (FockSpace (TransversePhotonSpace d)) (inv_pos.mpr ha)).trans
    (decomposableUnitary (volume : Measure (Vec d))
      (fun _ : Vec d => secondQuantUnitary (dilateUnitary (d := d) ha))
      (fun _ => aestronglyMeasurable_const)
      (fun _ => aestronglyMeasurable_const))

private lemma phaseShift_dilateUnitary_comm {d : ℕ} {a : ℝ} (ha : 0 < a) (x : Vec d) :
    (dilateUnitary (d := d) ha).trans (phaseShiftUnitary x) =
      (phaseShiftUnitary (a⁻¹ • x)).trans (dilateUnitary (d := d) ha) :=
  LinearIsometryEquiv.ext fun f => by
    apply TransversePhotonSpace.ext_ae
    have hq := Measure.quasiMeasurePreserving_smul (volume : Measure (Vec d)) ha.ne'
    filter_upwards [phaseShiftUnitary_coeFn_ae x (dilateUnitary (d := d) ha f),
      dilateUnitary_coeFn_ae ha f,
      dilateUnitary_coeFn_ae ha (phaseShiftUnitary (a⁻¹ • x) f),
      hq.ae (phaseShiftUnitary_coeFn_ae (a⁻¹ • x) f)] with k h1 h2 h3 h4
    change ((phaseShiftUnitary x (dilateUnitary (d := d) ha f)).toLp : Vec d → VecC d) k =
      ((dilateUnitary (d := d) ha (phaseShiftUnitary (a⁻¹ • x) f)).toLp : Vec d → VecC d) k
    rw [h1, h2, h3, h4, smul_smul, smul_smul]
    congr 1
    have hinn : ⟪a • k, a⁻¹ • x⟫_ℝ = ⟪k, x⟫_ℝ := by
      rw [inner_smul_left, inner_smul_right]; simp [← mul_assoc, mul_inv_cancel₀ ha.ne']
    rw [hinn]; ring

private lemma leeLowPinesUnitary_comm_fullDilateUnitary {d : ℕ} {a : ℝ} (ha : 0 < a)
    (Φ : Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d))) :
    leeLowPinesUnitary d (fullDilateUnitary ha Φ) = fullDilateUnitary ha (leeLowPinesUnitary d Φ) := by
  apply Lp.ext
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure (Vec d)) (inv_ne_zero ha.ne')
  filter_upwards [leeLowPinesUnitary_coeFn_ae (fullDilateUnitary ha Φ),
    decomposableUnitary_coeFn (fun _ : Vec d => secondQuantUnitary (dilateUnitary (d := d) ha))
      (fun _ => aestronglyMeasurable_const) (fun _ => aestronglyMeasurable_const)
      (dilateL2Vecₗᵢ _ (inv_pos.mpr ha) Φ),
    dilateL2Vecₗᵢ_coe_ae (inv_pos.mpr ha) Φ,
    decomposableUnitary_coeFn (fun _ : Vec d => secondQuantUnitary (dilateUnitary (d := d) ha))
      (fun _ => aestronglyMeasurable_const) (fun _ => aestronglyMeasurable_const)
      (dilateL2Vecₗᵢ _ (inv_pos.mpr ha) (leeLowPinesUnitary d Φ)),
    dilateL2Vecₗᵢ_coe_ae (inv_pos.mpr ha) (leeLowPinesUnitary d Φ),
    hq.ae (leeLowPinesUnitary_coeFn_ae Φ)] with x h1 h2 h3 h4 h5 h6
  rw [h1]; dsimp only [fullDilateUnitary, LinearIsometryEquiv.trans_apply]
  rw [h2, h3, h4, h5, h6, map_smul, map_smul, map_smul,
    secondQuantUnitary_comp_apply, secondQuantUnitary_comp_apply,
    phaseShift_dilateUnitary_comm ha x]

private lemma totalLLPUnitary_fullDilateUnitary {d : ℕ} {a : ℝ} (ha : 0 < a) :
    (fullDilateUnitary ha).trans (totalLLPUnitary d) =
      (totalLLPUnitary d).trans
        ((dilateL2Vecₗᵢ (FockSpace (TransversePhotonSpace d)) ha).trans
          (decomposableUnitary (volume : Measure (Vec d))
            (fun _ : Vec d => secondQuantUnitary (dilateUnitary (d := d) ha))
            (fun _ => aestronglyMeasurable_const)
            (fun _ => aestronglyMeasurable_const))) :=
  LinearIsometryEquiv.ext fun Φ => by
    change physFourierVecₗᵢ d _ (leeLowPinesUnitary d (fullDilateUnitary ha Φ)) = _
    rw [leeLowPinesUnitary_comm_fullDilateUnitary ha]
    dsimp only [fullDilateUnitary, totalLLPUnitary, LinearIsometryEquiv.trans_apply]
    rw [physFourierVecₗᵢ_comm_decomposableUnitary_const, physFourierVecₗᵢ_dilateL2Vecₗᵢ ha]

/-- **Dilation Scaling Identity for the Full Pauli–Fierz Hamiltonian**: for every `a > 0`,
`fullDilateUnitary ha H(data, c, e, κ) (fullDilateUnitary ha)⁻¹ = a² • H(data.dilate ha, c, a⁻¹ e, κ / √a)`. -/
theorem fullHamiltonian_dilateUnitary {d : ℕ} (data : CouplingData d) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) {a : ℝ} (ha : 0 < a) :
    SelfAdjointOperator.conjUnitary (fullDilateUnitary ha)
        (fullHamiltonian data c e κ hc hκ) =
      smulRealSelfAdjoint (a ^ 2) (sq_pos_of_pos ha)
        (fullHamiltonian (data.dilate ha) c (a⁻¹ * e) (κ / Real.sqrt a)
          hc (div_pos hκ (Real.sqrt_pos.mpr ha))) := by
  apply conjUnitary_injective (totalLLPUnitary d)
  rw [← conjUnitary_trans, totalLLPUnitary_fullDilateUnitary ha, conjUnitary_trans,
    conjUnitary_smulRealSelfAdjoint,
    fullHamiltonian_fiber_decomposition data c e κ hc hκ,
    fullHamiltonian_fiber_decomposition (data.dilate ha) c (a⁻¹ * e) (κ / Real.sqrt a)
      hc (div_pos hκ (Real.sqrt_pos.mpr ha))]
  exact directIntegralOp_conj_changeOfVar_smul
    (dilateL2Vecₗᵢ (FockSpace (TransversePhotonSpace d)) ha)
    (secondQuantUnitary (dilateUnitary (d := d) ha)) (fun P : Vec d => a • P)
    (Measure.quasiMeasurePreserving_smul (volume : Measure (Vec d)) ha.ne')
    (a ^ ((d : ℝ) / 2))
    (fun f => dilateL2Vecₗᵢ_coe_ae ha f)
    (sq_pos_of_pos ha)
    (fiberHamiltonian data c e κ hc hκ)
    (fiberHamiltonian (data.dilate ha) c (a⁻¹ * e) (κ / Real.sqrt a)
      hc (div_pos hκ (Real.sqrt_pos.mpr ha)))
    (fiberHamiltonian_isMeasurableOperatorFamily data c e κ hc hκ)
    (fiberHamiltonian_isMeasurableOperatorFamily (data.dilate ha) c (a⁻¹ * e) (κ / Real.sqrt a)
      hc (div_pos hκ (Real.sqrt_pos.mpr ha)))
    fun P => by
      have h := fiberHamiltonian_dilateUnitary data c e κ hc hκ (a • P) ha
      rwa [smul_smul, inv_mul_cancel₀ ha.ne', one_smul] at h

/-- Full-space polarization-frame unitary `I ⊗ Γ(polEquiv pol)` mapping `L²(ℝ^d; FockSpace (PhotonSpace d))`
unitarily onto `L²(ℝ^d; FockSpace (TransversePhotonSpace d))`. -/
def fullPolEquiv {d : ℕ} (pol : PolarizationFrame d) :
    Lp (FockSpace (PhotonSpace d)) 2 (volume : Measure (Vec d)) ≃ₗᵢ[ℂ]
    Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d)) :=
  decomposableUnitary (volume : Measure (Vec d))
    (fun _ : Vec d => secondQuantUnitary (polEquiv pol))
    (fun _ => aestronglyMeasurable_const)
    (fun _ => aestronglyMeasurable_const)

/-- Polarized-frame full-space Pauli–Fierz Hamiltonian on `L²(ℝ^d; FockSpace (PhotonSpace d))`. -/
def fullHamiltonianPol {d : ℕ} (pol : PolarizationFrame d) (data : CouplingData d)
    (c e κ : ℝ) (hc : 0 < c) (hκ : 0 < κ) :
    SelfAdjointOperator (Lp (FockSpace (PhotonSpace d)) 2 (volume : Measure (Vec d))) :=
  (fullHamiltonian data c e κ hc hκ).conjUnitary (fullPolEquiv pol).symm

/-- Exact unitary equivalence between the polarized-frame full Hamiltonian and the
polarization-independent transverse full Hamiltonian for EVERY measurable `pol : PolarizationFrame d`. -/
theorem fullHamiltonian_polEquiv {d : ℕ} (pol : PolarizationFrame d) (data : CouplingData d)
    (c e κ : ℝ) (hc : 0 < c) (hκ : 0 < κ) :
    SelfAdjointOperator.conjUnitary (fullPolEquiv pol)
        (fullHamiltonianPol pol data c e κ hc hκ) =
      fullHamiltonian data c e κ hc hκ := by
  unfold fullHamiltonianPol
  rw [← conjUnitary_trans]
  have hid : (fullPolEquiv pol).symm.trans (fullPolEquiv pol) =
      LinearIsometryEquiv.refl ℂ _ := LinearIsometryEquiv.ext fun x => by simp
  rw [hid]
  apply SelfAdjointOperator.ext
  refine LinearPMap.ext ?_ ?_
  · ext x; rw [mem_conjUnitary_iff]; rfl
  · intro x hx1 hx2
    exact conjUnitary_apply_of_mem (LinearIsometryEquiv.refl ℂ _)
      (fullHamiltonian data c e κ hc hκ) hx1 hx2

end FullSymmetries

/-! ### 6. Vector-Valued Kato Diamagnetic Inequality and Potential Perturbations -/

section KatoDiamagneticAndPotentials

private structure SmoothTensorTerm (d : ℕ) where
  u : Vec d → ℂ
  v : ballCore d
  hcd : ContDiff ℝ ∞ u
  hcs : HasCompactSupport u

private noncomputable def SmoothTensorTerm.toLpVec {d : ℕ} (t : SmoothTensorTerm d) :
    Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d)) :=
  lpSmulVec ((t.hcd.continuous.memLp_of_hasCompactSupport t.hcs).toLp t.u) t.v.1

private lemma list_map_sum_eq_fin_sum {α M : Type*} [AddCommMonoid M]
    (l : List α) (f : α → M) :
    (l.map f).sum = ∑ i : Fin l.length, f (l.get i) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change f a + (l.map f).sum = ∑ i : Fin (l.length + 1), f ((a :: l).get i)
    rw [Fin.sum_univ_succ, ih]
    rfl

private lemma smul_list_map_sum {α M : Type*} [AddCommMonoid M] [DistribMulAction ℂ M]
    (c : ℂ) (l : List α) (f : α → M) :
    c • (l.map f).sum = (l.map (fun a => c • f a)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.sum_cons, smul_add, ih]; rfl

private lemma exists_fin_smooth_rep_of_mem_tensorCore {d : ℕ}
    {Φ : Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d))}
    (hΦ : Φ ∈ tensorCore d (ballCore d)) :
    ∃ (n : ℕ) (u : Fin n → Vec d → ℂ) (v : Fin n → ballCore d)
      (hu_cd : ∀ i, ContDiff ℝ ∞ (u i)) (hu_cs : ∀ i, HasCompactSupport (u i)),
      Φ = ∑ i : Fin n, lpSmulVec
        (((hu_cd i).continuous.memLp_of_hasCompactSupport (hu_cs i)).toLp (u i)) (v i).1 := by
  have hlist : ∃ l : List (SmoothTensorTerm d), Φ = (l.map SmoothTensorTerm.toLpVec).sum := by
    refine Submodule.span_induction
      (p := fun Ψ _ => ∃ l : List (SmoothTensorTerm d), Ψ = (l.map SmoothTensorTerm.toLpVec).sum)
      ?_ ?_ ?_ ?_ hΦ
    · rintro _ ⟨⟨_, u₀, hu_cd, hu_cs, rfl⟩, v₀, rfl⟩
      exact ⟨[⟨u₀, v₀, hu_cd, hu_cs⟩], by simp [SmoothTensorTerm.toLpVec]⟩
    · exact ⟨[], by simp⟩
    · rintro Ψ₁ Ψ₂ _ _ ⟨l₁, h₁⟩ ⟨l₂, h₂⟩
      exact ⟨l₁ ++ l₂, by rw [List.map_append, List.sum_append, h₁, h₂]⟩
    · rintro c Ψ _ ⟨l, hΨ⟩
      refine ⟨l.map (fun t : SmoothTensorTerm d =>
        (⟨fun x => c * t.u x, t.v, contDiff_const.mul t.hcd, t.hcs.mul_left⟩ : SmoothTensorTerm d)), ?_⟩
      rw [hΨ, smul_list_map_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      dsimp only [Function.comp_apply, SmoothTensorTerm.toLpVec]
      rw [← lpSmulVec_smul_left]
      congr 1
  obtain ⟨l, hl⟩ := hlist
  refine ⟨l.length, fun i => (l.get i).u, fun i => (l.get i).v,
    fun i => (l.get i).hcd, fun i => (l.get i).hcs, ?_⟩
  rw [hl, list_map_sum_eq_fin_sum]
  rfl

private lemma smooth_finSum_norm_sq_deriv {d n : ℕ} {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (u : Fin n → Vec d → ℂ) (v : Fin n → K)
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) :
    let F : Vec d → K := fun x => ∑ i : Fin n, u i x • v i
    ContDiff ℝ ∞ (fun x => ‖F x‖ ^ 2) ∧
    ∀ (x : Vec d) (μ : Fin d),
      fderiv ℝ (fun y => ‖F y‖ ^ 2) x (stdBasis μ) =
        2 * (⟪F x, ∑ i : Fin n, (fderiv ℝ (u i) x (stdBasis μ)) • v i⟫_ℂ).re := by
  intro F
  have hrew : (fun y : Vec d => ‖F y‖ ^ 2) =
      fun y => ∑ i : Fin n, ∑ j : Fin n, (starRingEnd ℂ (u i y) * u j y * ⟪v i, v j⟫_ℂ).re := by
    ext y
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (F y)]
    change (⟪F y, F y⟫_ℂ).re = _
    dsimp only [F]
    rw [sum_inner, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, inner_smul_right, mul_assoc]
  have hcd : ContDiff ℝ ∞ (fun y : Vec d => ‖F y‖ ^ 2) := by
    rw [hrew]
    refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
    have h1 : ContDiff ℝ ∞ (fun y : Vec d => starRingEnd ℂ (u i y)) :=
      Complex.conjCLE.contDiff.comp (hu i)
    exact Complex.reCLM.contDiff.comp ((h1.mul (hu j)).mul contDiff_const)
  refine ⟨hcd, fun x μ => ?_⟩
  have hpath : HasDerivAt (fun t : ℝ => x + t • stdBasis μ) (stdBasis μ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (stdBasis μ)).const_add x
  have hL : HasDerivAt (fun t : ℝ => ‖F (x + t • stdBasis μ)‖ ^ 2)
      (fderiv ℝ (fun y => ‖F y‖ ^ 2) x (stdBasis μ)) 0 := by
    have hf : HasFDerivAt (fun y : Vec d => ‖F y‖ ^ 2) (fderiv ℝ (fun y => ‖F y‖ ^ 2) x)
        (x + (0 : ℝ) • stdBasis μ) := by
      simpa using (hcd.differentiable (by simp) x).hasFDerivAt
    exact hf.comp_hasDerivAt 0 hpath
  have hu_d : ∀ i : Fin n, HasDerivAt (fun t : ℝ => u i (x + t • stdBasis μ))
      (fderiv ℝ (u i) x (stdBasis μ)) 0 := fun i => by
    have hf : HasFDerivAt (u i) (fderiv ℝ (u i) x) (x + (0 : ℝ) • stdBasis μ) := by
      simpa using ((hu i).differentiable (by simp) x).hasFDerivAt
    exact hf.comp_hasDerivAt 0 hpath
  have hR_sum : HasDerivAt
      (fun t : ℝ => ∑ i : Fin n, ∑ j : Fin n,
        (starRingEnd ℂ (u i (x + t • stdBasis μ)) * u j (x + t • stdBasis μ) * ⟪v i, v j⟫_ℂ).re)
      (∑ i : Fin n, ∑ j : Fin n,
        ((starRingEnd ℂ (fderiv ℝ (u i) x (stdBasis μ)) * u j x +
          starRingEnd ℂ (u i x) * fderiv ℝ (u j) x (stdBasis μ)) * ⟪v i, v j⟫_ℂ).re) 0 := by
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    have hc_i : HasDerivAt (fun t : ℝ => starRingEnd ℂ (u i (x + t • stdBasis μ)))
        (starRingEnd ℂ (fderiv ℝ (u i) x (stdBasis μ))) 0 :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 (hu_d i)
    have hmul := (hc_i.mul (hu_d j)).mul_const ⟪v i, v j⟫_ℂ
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hmul
    have hval : Complex.reCLM ((starRingEnd ℂ (fderiv ℝ (u i) x (stdBasis μ)) * u j (x + (0 : ℝ) • stdBasis μ) +
          starRingEnd ℂ (u i (x + (0 : ℝ) • stdBasis μ)) * fderiv ℝ (u j) x (stdBasis μ)) * ⟪v i, v j⟫_ℂ) =
        ((starRingEnd ℂ (fderiv ℝ (u i) x (stdBasis μ)) * u j x +
          starRingEnd ℂ (u i x) * fderiv ℝ (u j) x (stdBasis μ)) * ⟪v i, v j⟫_ℂ).re := by
      simp [Complex.reCLM_apply]
    change HasDerivAt (Complex.reCLM ∘ fun t =>
        starRingEnd ℂ (u i (x + t • stdBasis μ)) * u j (x + t • stdBasis μ) * ⟪v i, v j⟫_ℂ) _ 0
    rwa [← hval]
  have hR_val : (∑ i : Fin n, ∑ j : Fin n,
        ((starRingEnd ℂ (fderiv ℝ (u i) x (stdBasis μ)) * u j x +
          starRingEnd ℂ (u i x) * fderiv ℝ (u j) x (stdBasis μ)) * ⟪v i, v j⟫_ℂ).re) =
      2 * (⟪F x, ∑ i : Fin n, (fderiv ℝ (u i) x (stdBasis μ)) • v i⟫_ℂ).re := by
    have h1 : (⟪∑ i : Fin n, (fderiv ℝ (u i) x (stdBasis μ)) • v i, F x⟫_ℂ).re =
        ∑ i : Fin n, ∑ j : Fin n,
          (starRingEnd ℂ (fderiv ℝ (u i) x (stdBasis μ)) * u j x * ⟪v i, v j⟫_ℂ).re := by
      dsimp only [F]
      rw [sum_inner, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_left, inner_smul_right, mul_assoc]
    have h2 : (⟪F x, ∑ j : Fin n, (fderiv ℝ (u j) x (stdBasis μ)) • v j⟫_ℂ).re =
        ∑ i : Fin n, ∑ j : Fin n,
          (starRingEnd ℂ (u i x) * fderiv ℝ (u j) x (stdBasis μ) * ⟪v i, v j⟫_ℂ).re := by
      dsimp only [F]
      rw [sum_inner, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_left, inner_smul_right, mul_assoc]
    have hsym : (⟪∑ i : Fin n, (fderiv ℝ (u i) x (stdBasis μ)) • v i, F x⟫_ℂ).re =
        (⟪F x, ∑ j : Fin n, (fderiv ℝ (u j) x (stdBasis μ)) • v j⟫_ℂ).re := by
      rw [← inner_conj_symm, Complex.conj_re]
    have hsplit : (∑ i : Fin n, ∑ j : Fin n,
          ((starRingEnd ℂ (fderiv ℝ (u i) x (stdBasis μ)) * u j x +
            starRingEnd ℂ (u i x) * fderiv ℝ (u j) x (stdBasis μ)) * ⟪v i, v j⟫_ℂ).re) =
        (∑ i : Fin n, ∑ j : Fin n,
          (starRingEnd ℂ (fderiv ℝ (u i) x (stdBasis μ)) * u j x * ⟪v i, v j⟫_ℂ).re) +
        (∑ i : Fin n, ∑ j : Fin n,
          (starRingEnd ℂ (u i x) * fderiv ℝ (u j) x (stdBasis μ) * ⟪v i, v j⟫_ℂ).re) := by
      simp_rw [add_mul, Complex.add_re, Finset.sum_add_distrib]
    rw [hsplit, ← h1, ← h2, hsym]; ring
  rw [hR_val] at hR_sum
  have hfun_eq : (fun t : ℝ => ‖F (x + t • stdBasis μ)‖ ^ 2) =
      fun t => ∑ i : Fin n, ∑ j : Fin n,
        (starRingEnd ℂ (u i (x + t • stdBasis μ)) * u j (x + t • stdBasis μ) * ⟪v i, v j⟫_ℂ).re :=
    funext fun t => congrFun hrew (x + t • stdBasis μ)
  rw [hfun_eq] at hL
  exact hL.unique hR_sum

private lemma smooth_reg_norm_deriv {d n : ℕ} {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (u : Fin n → Vec d → ℂ) (v : Fin n → K)
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) {ε : ℝ} (hε : 0 < ε) :
    let F : Vec d → K := fun x => ∑ i : Fin n, u i x • v i
    let uε : Vec d → ℝ := fun x => Real.sqrt (‖F x‖ ^ 2 + ε ^ 2)
    ContDiff ℝ ∞ uε ∧
    (∀ x, ε ≤ uε x) ∧
    (∀ x, ‖F x‖ ≤ uε x) ∧
    ∀ (x : Vec d) (μ : Fin d),
      uε x * fderiv ℝ uε x (stdBasis μ) =
        (⟪F x, ∑ i : Fin n, (fderiv ℝ (u i) x (stdBasis μ)) • v i⟫_ℂ).re := by
  intro F uε
  obtain ⟨hnsq_cd, hnsq_d⟩ := smooth_finSum_norm_sq_deriv u v hu
  have hpos : ∀ x : Vec d, 0 < ‖F x‖ ^ 2 + ε ^ 2 := fun x => by positivity
  have huε_cd : ContDiff ℝ ∞ uε :=
    (hnsq_cd.add contDiff_const).sqrt fun x => (hpos x).ne'
  have hge_ε : ∀ x : Vec d, ε ≤ uε x := fun x => by
    calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε.le).symm
      _ ≤ Real.sqrt (‖F x‖ ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖F x‖])
  have hge_F : ∀ x : Vec d, ‖F x‖ ≤ uε x := fun x => by
    calc ‖F x‖ = Real.sqrt (‖F x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (‖F x‖ ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  refine ⟨huε_cd, hge_ε, hge_F, fun x μ => ?_⟩
  have hpath : HasDerivAt (fun t : ℝ => x + t • stdBasis μ) (stdBasis μ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (stdBasis μ)).const_add x
  have huε_d : HasDerivAt (fun t : ℝ => uε (x + t • stdBasis μ)) (fderiv ℝ uε x (stdBasis μ)) 0 := by
    have hf : HasFDerivAt uε (fderiv ℝ uε x) (x + (0 : ℝ) • stdBasis μ) := by
      simpa using (huε_cd.differentiable (by simp) x).hasFDerivAt
    exact hf.comp_hasDerivAt 0 hpath
  have hL : HasDerivAt (fun t : ℝ => uε (x + t • stdBasis μ) ^ 2)
      (2 * uε x * fderiv ℝ uε x (stdBasis μ)) 0 := by
    have h := huε_d.mul huε_d
    have hfn : ((fun t : ℝ => uε (x + t • stdBasis μ)) * fun t => uε (x + t • stdBasis μ)) =
        fun t => uε (x + t • stdBasis μ) ^ 2 := funext fun t => (sq _).symm
    rw [hfn] at h
    convert h using 1
    simp only [zero_smul, add_zero]; ring
  have hR : HasDerivAt (fun t : ℝ => ‖F (x + t • stdBasis μ)‖ ^ 2 + ε ^ 2)
      (2 * (⟪F x, ∑ i : Fin n, (fderiv ℝ (u i) x (stdBasis μ)) • v i⟫_ℂ).re) 0 := by
    have hf : HasFDerivAt (fun y : Vec d => ‖F y‖ ^ 2) (fderiv ℝ (fun y => ‖F y‖ ^ 2) x)
        (x + (0 : ℝ) • stdBasis μ) := by
      simpa using (hnsq_cd.differentiable (by simp) x).hasFDerivAt
    have h1 := (hf.comp_hasDerivAt 0 hpath).add_const (ε ^ 2)
    rwa [hnsq_d x μ] at h1
  have hsq_eq : (fun t : ℝ => uε (x + t • stdBasis μ) ^ 2) =
      fun t => ‖F (x + t • stdBasis μ)‖ ^ 2 + ε ^ 2 :=
    funext fun t => Real.sq_sqrt (hpos _).le
  rw [hsq_eq] at hL
  linarith [hL.unique hR]

private lemma integral_grad_mul_grad_eq_neg_laplacian {d : ℕ} {f g : Vec d → ℝ}
    (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f) (hg : ContDiff ℝ 1 g) :
    ∑ μ : Fin d, ∫ x : Vec d, fderiv ℝ f x (stdBasis μ) * fderiv ℝ g x (stdBasis μ) =
      ∫ x : Vec d, (-laplacianR f x) * g x := by
  have hterm : ∀ μ : Fin d,
      ∫ x : Vec d, fderiv ℝ f x (stdBasis μ) * fderiv ℝ g x (stdBasis μ) =
        ∫ x : Vec d, -(fderiv ℝ (fun y => fderiv ℝ f y (stdBasis μ)) x (stdBasis μ)) * g x := fun μ => by
    let fμ : Vec d → ℝ := fun y => fderiv ℝ f y (stdBasis μ)
    have hfμ_cd : ContDiff ℝ ∞ fμ :=
      (ContinuousLinearMap.apply ℝ ℝ (stdBasis μ)).contDiff.comp (hf.fderiv_right (m := ∞) (by simp))
    have hfμ_cs : HasCompactSupport fμ :=
      (hcs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℝ => L (stdBasis μ)) (by simp)
    have hdfμ_cont : Continuous (fun x => fderiv ℝ fμ x (stdBasis μ)) :=
      (hfμ_cd.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdfμ_cs : HasCompactSupport (fun x => fderiv ℝ fμ x (stdBasis μ)) :=
      (hfμ_cs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℝ => L (stdBasis μ)) (by simp)
    have hdg_cont : Continuous (fun x => fderiv ℝ g x (stdBasis μ)) :=
      (hg.continuous_fderiv (by simp)).clm_apply continuous_const
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fμ) (g := g) (v := stdBasis μ)
      ((hdfμ_cont.mul hg.continuous).integrable_of_hasCompactSupport hdfμ_cs.mul_right)
      ((hfμ_cd.continuous.mul hdg_cont).integrable_of_hasCompactSupport hfμ_cs.mul_right)
      ((hfμ_cd.continuous.mul hg.continuous).integrable_of_hasCompactSupport hfμ_cs.mul_right)
      (fun x _ => hfμ_cd.differentiable (by simp) x)
      (fun x _ => hg.differentiable (by simp) x)
    rw [hibp, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => by ring)
  have hint : ∀ μ : Fin d, Integrable (fun x : Vec d =>
      -(fderiv ℝ (fun y => fderiv ℝ f y (stdBasis μ)) x (stdBasis μ)) * g x) volume := fun μ => by
    let fμ : Vec d → ℝ := fun y => fderiv ℝ f y (stdBasis μ)
    have hfμ_cd : ContDiff ℝ ∞ fμ :=
      (ContinuousLinearMap.apply ℝ ℝ (stdBasis μ)).contDiff.comp (hf.fderiv_right (m := ∞) (by simp))
    have hfμ_cs : HasCompactSupport fμ :=
      (hcs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℝ => L (stdBasis μ)) (by simp)
    have hdfμ_cont : Continuous (fun x => fderiv ℝ fμ x (stdBasis μ)) :=
      (hfμ_cd.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdfμ_cs : HasCompactSupport (fun x => fderiv ℝ fμ x (stdBasis μ)) :=
      (hfμ_cs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℝ => L (stdBasis μ)) (by simp)
    exact (hdfμ_cont.neg.mul hg.continuous).integrable_of_hasCompactSupport hdfμ_cs.neg.mul_right
  simp_rw [hterm]
  rw [← integral_finsetSum Finset.univ fun μ _ => hint μ]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  unfold laplacianR
  rw [← Finset.sum_mul, Finset.sum_neg_distrib]

private lemma pointwise_diamagnetic_re_ge {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] {uε duε h dh f_deriv e : ℝ} {F dF AF : K}
    (hu_pos : 0 < uε) (hF_le : ‖F‖ ≤ uε) (hh_nn : 0 ≤ h)
    (hA_im : (⟪F, AF⟫_ℂ).im = 0)
    (hdu : uε * duε = (⟪F, dF⟫_ℂ).re)
    (hprod : dh * uε + h * duε = f_deriv) :
    let DΦ : K := (-Complex.I) • dF - (e : ℂ) • AF
    let DW : K := ((-Complex.I) * (dh : ℂ)) • F + (h : ℂ) • DΦ
    f_deriv * duε ≤ (⟪DW, DΦ⟫_ℂ).re := by
  intro DΦ DW
  have hI_re : (⟪(-Complex.I) • F, DΦ⟫_ℂ).re = uε * duε := by
    dsimp only [DΦ]
    rw [inner_sub_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      map_neg, Complex.conj_I, neg_neg, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul,
      Complex.sub_re]
    have him0 : (Complex.I * ((e : ℂ) * ⟪F, AF⟫_ℂ)).re = 0 := by
      rw [Complex.I_mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hA_im]
      ring
    linarith [hdu, him0]
  have hcs : |uε * duε| ≤ uε * ‖DΦ‖ := by
    rw [← hI_re]
    calc |(⟪(-Complex.I) • F, DΦ⟫_ℂ).re|
        ≤ ‖⟪(-Complex.I) • F, DΦ⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖(-Complex.I) • F‖ * ‖DΦ‖ := norm_inner_le_norm _ _
      _ = ‖F‖ * ‖DΦ‖ := by rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
      _ ≤ uε * ‖DΦ‖ := mul_le_mul_of_nonneg_right hF_le (norm_nonneg _)
  have hdu_le : |duε| ≤ ‖DΦ‖ := by
    rw [abs_mul, abs_of_pos hu_pos] at hcs
    exact le_of_mul_le_mul_left hcs hu_pos
  have hdu_sq : duε ^ 2 ≤ ‖DΦ‖ ^ 2 := by
    rw [← sq_abs duε]
    exact pow_le_pow_left₀ (abs_nonneg _) hdu_le 2
  have hDW_re : (⟪DW, DΦ⟫_ℂ).re = dh * (uε * duε) + h * ‖DΦ‖ ^ 2 := by
    dsimp only [DW]
    have hsm : ((-Complex.I) * (dh : ℂ)) • F = (dh : ℂ) • ((-Complex.I) • F) := by
      rw [mul_comm, mul_smul]
    have hself : (⟪DΦ, DΦ⟫_ℂ).re = ‖DΦ‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) DΦ
    have h1 : (⟪(dh : ℂ) • ((-Complex.I) • F), DΦ⟫_ℂ).re = dh * (uε * duε) := by
      rw [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, hI_re]
    have h2 : (⟪(h : ℂ) • DΦ, DΦ⟫_ℂ).re = h * ‖DΦ‖ ^ 2 := by
      rw [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, hself]
    rw [hsm, inner_add_left, Complex.add_re, h1, h2]
  rw [hDW_re, ← hprod]
  nlinarith [hdu_sq, hh_nn]

private lemma finSum_fieldOp_inner_im_zero {d n : ℕ} (data : CouplingData d) (x : Vec d) (μ : Fin d)
    (c : Fin n → ℂ) (v : Fin n → ballCore d) :
    (⟪∑ i : Fin n, c i • (v i).1,
      ∑ j : Fin n, c j • fieldOp (couplingVec data x μ)
        ⟨(v j).1, Hf_form_domain_le_createDomain_couplingVec data x μ
          (((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain (ballCore_le_Hf_domain d (v j).2))⟩⟫_ℂ).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  have hL : ⟪∑ i : Fin n, c i • (v i).1,
        ∑ j : Fin n, c j • fieldOp (couplingVec data x μ)
          ⟨(v j).1, Hf_form_domain_le_createDomain_couplingVec data x μ
            (((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain (ballCore_le_Hf_domain d (v j).2))⟩⟫_ℂ =
      ∑ i : Fin n, ∑ j : Fin n, starRingEnd ℂ (c i) * c j *
        ⟪(v i).1, fieldOp (couplingVec data x μ)
          ⟨(v j).1, Hf_form_domain_le_createDomain_couplingVec data x μ
            (((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain (ballCore_le_Hf_domain d (v j).2))⟩⟫_ℂ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, inner_smul_right, mul_assoc]
  rw [hL, map_sum]
  simp_rw [map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, inner_conj_symm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hsym : ⟪fieldOp (couplingVec data x μ)
      ⟨(v i).1, Hf_form_domain_le_createDomain_couplingVec data x μ
        (((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain (ballCore_le_Hf_domain d (v i).2))⟩,
      (v j).1⟫_ℂ =
    ⟪(v i).1, fieldOp (couplingVec data x μ)
      ⟨(v j).1, Hf_form_domain_le_createDomain_couplingVec data x μ
        (((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain (ballCore_le_Hf_domain d (v j).2))⟩⟫_ℂ :=
    fieldOp_isFormalAdjoint (couplingVec data x μ)
      ⟨(v i).1, Hf_form_domain_le_createDomain_couplingVec data x μ
        (((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain (ballCore_le_Hf_domain d (v i).2))⟩
      ⟨(v j).1, Hf_form_domain_le_createDomain_couplingVec data x μ
        (((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain (ballCore_le_Hf_domain d (v j).2))⟩
  rw [hsym]; ring

private lemma lpSmulVec_toLp_coeFn_ae {d : ℕ} {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] {f : Vec d → ℂ} (hf : MemLp f 2 (volume : Measure (Vec d))) (v : K) :
    (lpSmulVec (hf.toLp f) v : Vec d → K) =ᵐ[volume] fun x => f x • v := by
  filter_upwards [lpSmulVec_coeFn_ae (hf.toLp f) v, hf.coeFn_toLp] with x h1 h2
  rw [h1, h2]

private lemma memLp_realMul_complex {d : ℕ} {h : Vec d → ℝ} {u : Vec d → ℂ}
    (hh_cd : ContDiff ℝ ∞ h) (hh_cs : HasCompactSupport h) (hu_cd : ContDiff ℝ ∞ u) :
    MemLp (fun x : Vec d => (h x : ℂ) * u x) 2 (volume : Measure (Vec d)) := by
  have hcont : Continuous (fun x : Vec d => (h x : ℂ) * u x) :=
    (Complex.continuous_ofReal.comp hh_cd.continuous).mul hu_cd.continuous
  have hcs : HasCompactSupport (fun x : Vec d => (h x : ℂ) * u x) :=
    HasCompactSupport.of_support_subset_isCompact hh_cs fun x hx =>
      subset_tsupport h fun h0 => by simp [h0] at hx
  exact hcont.memLp_of_hasCompactSupport hcs

private lemma lp_coeFn_finset_sum' {d : ℕ} {K : Type*} [NormedAddCommGroup K] {ι : Type*}
    (s : Finset ι) (f : ι → Lp K 2 (volume : Measure (Vec d))) :
    ((∑ i ∈ s, f i : Lp K 2 (volume : Measure (Vec d))) : Vec d → K) =ᵐ[volume]
      fun x => ∑ i ∈ s, (f i : Vec d → K) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero K 2 (volume : Measure (Vec d))] with x hx
    exact hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x h1 h2
    simp only [Pi.add_apply] at h1
    rw [h1, h2, Finset.sum_insert ha]

private lemma fullKinMap_finSum_ae {d n : ℕ} (data : CouplingData d) (e : ℝ) (μ : Fin d)
    (u : Fin n → Vec d → ℂ) (v : Fin n → ballCore d)
    (hu_cd : ∀ i, ContDiff ℝ ∞ (u i)) (hu_cs : ∀ i, HasCompactSupport (u i))
    (Φ : Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d)))
    (hΦ_eq : Φ = ∑ i : Fin n, lpSmulVec
      (((hu_cd i).continuous.memLp_of_hasCompactSupport (hu_cs i)).toLp (u i)) (v i).1)
    (hΦ_dom : Φ ∈ fullFormDomain d) :
    (fullKinMap data e μ ⟨Φ, hΦ_dom⟩ : Vec d → FockSpace (TransversePhotonSpace d)) =ᵐ[volume]
      fun x => (-Complex.I) • (∑ i : Fin n, (fderiv ℝ (u i) x (stdBasis μ)) • (v i).1) -
        (e : ℂ) • (∑ i : Fin n, u i x • fieldOp (couplingVec data x μ)
          ⟨(v i).1, Hf_form_domain_le_createDomain_couplingVec data x μ
            (((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain (ballCore_le_Hf_domain d (v i).2))⟩) := by
  let term : Fin n → Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d)) :=
    fun i => lpSmulVec (((hu_cd i).continuous.memLp_of_hasCompactSupport (hu_cs i)).toLp (u i)) (v i).1
  have hterm_mom : ∀ i : Fin n, ∃ hd : term i ∈ (momOpTensor d μ).toPMap.domain,
      ((momOpTensor d μ).toPMap ⟨term i, hd⟩ : Vec d → FockSpace (TransversePhotonSpace d)) =ᵐ[volume]
        fun x => ((-Complex.I) * fderiv ℝ (u i) x (stdBasis μ)) • (v i).1 := fun i => by
    obtain ⟨hd, hact⟩ := momOpVec_apply_lpSmulVec ((hu_cd i).of_le (by simp)) (hu_cs i) μ (v i).1
    refine ⟨hd, ?_⟩
    change ((momOpVec d (FockSpace (TransversePhotonSpace d)) μ).toPMap ⟨lpSmulVec _ (v i).1, hd⟩ :
      Vec d → FockSpace (TransversePhotonSpace d)) =ᵐ[volume] _
    rw [hact]
    exact lpSmulVec_toLp_coeFn_ae _ (v i).1
  have hterm_A : ∀ i : Fin n, ∃ hd : term i ∈ ((HfTensor d).form (HfTensor_bddBelow d)).domain,
      (fullFieldMultOp data μ ⟨term i, hd⟩ : Vec d → FockSpace (TransversePhotonSpace d)) =ᵐ[volume]
        fun x => u i x • fieldOp (couplingVec data x μ)
          ⟨(v i).1, Hf_form_domain_le_createDomain_couplingVec data x μ
            (((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain (ballCore_le_Hf_domain d (v i).2))⟩ := fun i => by
    have hv_form : (v i).1 ∈ ((Hf d).form (Hf_bddBelow d)).domain :=
      ((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain (ballCore_le_Hf_domain d (v i).2)
    obtain ⟨hd, hact⟩ := fullFieldMultOp_lpSmulVec data μ
      (((hu_cd i).continuous.memLp_of_hasCompactSupport (hu_cs i)).toLp (u i)) ⟨(v i).1, hv_form⟩
    refine ⟨hd, ?_⟩
    filter_upwards [hact, ((hu_cd i).continuous.memLp_of_hasCompactSupport (hu_cs i)).coeFn_toLp] with x h1 h2
    rw [h1, h2]
  have hmom_sum : (momOpTensor d μ).toPMap ⟨Φ, (mem_iInf_submodule _ _).mp hΦ_dom.1 μ⟩ =
      ∑ i : Fin n, (momOpTensor d μ).toPMap ⟨term i, (hterm_mom i).1⟩ := by
    have hsub : (⟨Φ, (mem_iInf_submodule _ _).mp hΦ_dom.1 μ⟩ : (momOpTensor d μ).toPMap.domain) =
        ∑ i : Fin n, (⟨term i, (hterm_mom i).1⟩ : (momOpTensor d μ).toPMap.domain) :=
      Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum]; exact hΦ_eq)
    exact (congrArg (momOpTensor d μ).toPMap.toFun hsub).trans (map_sum (momOpTensor d μ).toPMap.toFun _ _)
  have hA_sum : fullFieldMultOp data μ ⟨Φ, hΦ_dom.2⟩ =
      ∑ i : Fin n, fullFieldMultOp data μ ⟨term i, (hterm_A i).1⟩ := by
    have hsub : (⟨Φ, hΦ_dom.2⟩ : ((HfTensor d).form (HfTensor_bddBelow d)).domain) =
        ∑ i : Fin n, (⟨term i, (hterm_A i).1⟩ : ((HfTensor d).form (HfTensor_bddBelow d)).domain) :=
      Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum]; exact hΦ_eq)
    exact (congrArg (fullFieldMultOp data μ) hsub).trans (map_sum (fullFieldMultOp data μ) _ _)
  have hmom_ae : ((momOpTensor d μ).toPMap ⟨Φ, (mem_iInf_submodule _ _).mp hΦ_dom.1 μ⟩ :
        Vec d → FockSpace (TransversePhotonSpace d)) =ᵐ[volume]
      fun x => (-Complex.I) • ∑ i : Fin n, (fderiv ℝ (u i) x (stdBasis μ)) • (v i).1 := by
    rw [hmom_sum]
    have hall := ae_all_iff.mpr fun i : Fin n => (hterm_mom i).2
    filter_upwards [lp_coeFn_finset_sum' Finset.univ (fun i => (momOpTensor d μ).toPMap ⟨term i, (hterm_mom i).1⟩),
      hall] with x h1 h2
    rw [h1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [h2 i, mul_smul]
  have hA_ae : (fullFieldMultOp data μ ⟨Φ, hΦ_dom.2⟩ : Vec d → FockSpace (TransversePhotonSpace d)) =ᵐ[volume]
      fun x => ∑ i : Fin n, u i x • fieldOp (couplingVec data x μ)
        ⟨(v i).1, Hf_form_domain_le_createDomain_couplingVec data x μ
          (((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain (ballCore_le_Hf_domain d (v i).2))⟩ := by
    rw [hA_sum]
    have hall := ae_all_iff.mpr fun i : Fin n => (hterm_A i).2
    filter_upwards [lp_coeFn_finset_sum' Finset.univ (fun i => fullFieldMultOp data μ ⟨term i, (hterm_A i).1⟩),
      hall] with x h1 h2
    rw [h1]
    exact Finset.sum_congr rfl fun i _ => h2 i
  rw [fullKinMap_apply]
  filter_upwards [Lp.coeFn_sub ((momOpTensor d μ).toPMap ⟨Φ, (mem_iInf_submodule _ _).mp hΦ_dom.1 μ⟩)
      ((e : ℂ) • fullFieldMultOp data μ ⟨Φ, hΦ_dom.2⟩),
    Lp.coeFn_smul (e : ℂ) (fullFieldMultOp data μ ⟨Φ, hΦ_dom.2⟩), hmom_ae, hA_ae] with x h1 h2 h3 h4
  simp only [Pi.sub_apply, Pi.smul_apply] at h1 h2
  rw [h1, h2, h3, h4]

private lemma HfTensor_finSum_sesq_re_nonneg {d n : ℕ}
    (u : Fin n → Vec d → ℂ) (v : Fin n → ballCore d)
    (hu_cd : ∀ i, ContDiff ℝ ∞ (u i)) (hu_cs : ∀ i, HasCompactSupport (u i))
    {h : Vec d → ℝ} (hh_cd : ContDiff ℝ ∞ h) (hh_cs : HasCompactSupport h) (hh_nn : ∀ x, 0 ≤ h x)
    (Φ W : Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d)))
    (hΦ_eq : Φ = ∑ i : Fin n, lpSmulVec
      (((hu_cd i).continuous.memLp_of_hasCompactSupport (hu_cs i)).toLp (u i)) (v i).1)
    (hW_eq : W = ∑ i : Fin n, lpSmulVec
      ((memLp_realMul_complex hh_cd hh_cs (hu_cd i)).toLp (fun x => (h x : ℂ) * u i x)) (v i).1)
    (hΦ_dom : Φ ∈ ((HfTensor d).form (HfTensor_bddBelow d)).domain)
    (hW_dom : W ∈ ((HfTensor d).form (HfTensor_bddBelow d)).domain) :
    0 ≤ (((HfTensor d).form (HfTensor_bddBelow d)).toSesq ⟨W, hW_dom⟩ ⟨Φ, hΦ_dom⟩).re := by
  let term : Fin n → Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d)) :=
    fun i => lpSmulVec (((hu_cd i).continuous.memLp_of_hasCompactSupport (hu_cs i)).toLp (u i)) (v i).1
  let termW : Fin n → Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d)) :=
    fun i => lpSmulVec
      ((memLp_realMul_complex hh_cd hh_cs (hu_cd i)).toLp (fun x => (h x : ℂ) * u i x)) (v i).1
  have hterm_Hf : ∀ i : Fin n, ∃ hd : term i ∈ (HfTensor d).toPMap.domain,
      ((HfTensor d).toPMap ⟨term i, hd⟩ : Vec d → FockSpace (TransversePhotonSpace d)) =ᵐ[volume]
        fun x => u i x • (Hf d).toPMap ⟨(v i).1, ballCore_le_Hf_domain d (v i).2⟩ := fun i => by
    obtain ⟨hd, hact⟩ := liftConstOp_apply_lpSmulVec (Hf d)
      (((hu_cd i).continuous.memLp_of_hasCompactSupport (hu_cs i)).toLp (u i))
      ⟨(v i).1, ballCore_le_Hf_domain d (v i).2⟩
    refine ⟨hd, ?_⟩
    change ((liftConstOp d (Hf d)).toPMap ⟨lpSmulVec _ (v i).1, hd⟩ :
      Vec d → FockSpace (TransversePhotonSpace d)) =ᵐ[volume] _
    rw [hact]
    exact lpSmulVec_toLp_coeFn_ae _ ((Hf d).toPMap ⟨(v i).1, ballCore_le_Hf_domain d (v i).2⟩)
  have hΦ_Hf_dom : Φ ∈ (HfTensor d).toPMap.domain := by
    rw [hΦ_eq]; exact Submodule.sum_mem _ fun i _ => (hterm_Hf i).1
  have hsesq := selfAdjoint_form_toSesq_eq_inner (HfTensor_bddBelow d) ⟨W, hW_dom⟩ ⟨Φ, hΦ_Hf_dom⟩
  have hsesq_re : (((HfTensor d).form (HfTensor_bddBelow d)).toSesq ⟨W, hW_dom⟩ ⟨Φ, hΦ_dom⟩).re =
      (⟪W, (HfTensor d).toPMap ⟨Φ, hΦ_Hf_dom⟩⟫_ℂ).re := congrArg Complex.re hsesq
  rw [hsesq_re, L2.inner_def, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (L2.integrable_inner W ((HfTensor d).toPMap ⟨Φ, hΦ_Hf_dom⟩))]
  have hHf_sum : (HfTensor d).toPMap ⟨Φ, hΦ_Hf_dom⟩ =
      ∑ i : Fin n, (HfTensor d).toPMap ⟨term i, (hterm_Hf i).1⟩ := by
    have hsub : (⟨Φ, hΦ_Hf_dom⟩ : (HfTensor d).toPMap.domain) =
        ∑ i : Fin n, (⟨term i, (hterm_Hf i).1⟩ : (HfTensor d).toPMap.domain) :=
      Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum]; exact hΦ_eq)
    exact (congrArg (HfTensor d).toPMap.toFun hsub).trans (map_sum (HfTensor d).toPMap.toFun _ _)
  have hHf_ae : ((HfTensor d).toPMap ⟨Φ, hΦ_Hf_dom⟩ : Vec d → FockSpace (TransversePhotonSpace d)) =ᵐ[volume]
      fun x => ∑ i : Fin n, u i x • (Hf d).toPMap ⟨(v i).1, ballCore_le_Hf_domain d (v i).2⟩ := by
    rw [hHf_sum]
    have hall := ae_all_iff.mpr fun i : Fin n => (hterm_Hf i).2
    filter_upwards [lp_coeFn_finset_sum' Finset.univ (fun i => (HfTensor d).toPMap ⟨term i, (hterm_Hf i).1⟩),
      hall] with x h1 h2
    rw [h1]
    exact Finset.sum_congr rfl fun i _ => h2 i
  have hW_ae : (W : Vec d → FockSpace (TransversePhotonSpace d)) =ᵐ[volume]
      fun x => (h x : ℂ) • ∑ i : Fin n, u i x • (v i).1 := by
    have hWeq' : W = ∑ i : Fin n, termW i := hW_eq
    rw [hWeq']
    have hterm_W : ∀ i : Fin n,
        (termW i : Vec d → FockSpace (TransversePhotonSpace d)) =ᵐ[volume]
          fun x => ((h x : ℂ) * u i x) • (v i).1 := fun i =>
      lpSmulVec_toLp_coeFn_ae (memLp_realMul_complex hh_cd hh_cs (hu_cd i)) (v i).1
    filter_upwards [lp_coeFn_finset_sum' Finset.univ termW, ae_all_iff.mpr hterm_W] with x h1 h2
    rw [h1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [h2 i, mul_smul]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hW_ae, hHf_ae] with x hWx hHfx
  change 0 ≤ (⟪(W : Vec d → _) x, ((HfTensor d).toPMap ⟨Φ, hΦ_Hf_dom⟩ : Vec d → _) x⟫_ℂ).re
  rw [hWx, hHfx, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
  have hdom_x : (∑ i : Fin n, u i x • (v i).1) ∈ (Hf d).toPMap.domain :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (ballCore_le_Hf_domain d (v i).2)
  have hact_x : ∑ i : Fin n, u i x • (Hf d).toPMap ⟨(v i).1, ballCore_le_Hf_domain d (v i).2⟩ =
      (Hf d).toPMap ⟨∑ i : Fin n, u i x • (v i).1, hdom_x⟩ := by
    have hsub : (⟨∑ i : Fin n, u i x • (v i).1, hdom_x⟩ : (Hf d).toPMap.domain) =
        ∑ i : Fin n, u i x • (⟨(v i).1, ballCore_le_Hf_domain d (v i).2⟩ : (Hf d).toPMap.domain) :=
      Subtype.ext (by simp)
    have h1 : (Hf d).toPMap ⟨∑ i : Fin n, u i x • (v i).1, hdom_x⟩ =
        ∑ i : Fin n, (Hf d).toPMap (u i x • ⟨(v i).1, ballCore_le_Hf_domain d (v i).2⟩) :=
      (congrArg (Hf d).toPMap.toFun hsub).trans (map_sum (Hf d).toPMap.toFun _ _)
    rw [h1]
    exact Finset.sum_congr rfl fun i _ => ((Hf d).toPMap.map_smul (u i x) _).symm
  rw [hact_x]
  have hnn_x : 0 ≤ (⟪∑ i : Fin n, u i x • (v i).1, (Hf d).toPMap ⟨∑ i : Fin n, u i x • (v i).1, hdom_x⟩⟫_ℂ).re := by
    simpa [zero_mul] using (Hf_isSemiboundedBelow_zero d).2 ⟨∑ i : Fin n, u i x • (v i).1, hdom_x⟩
  exact mul_nonneg (hh_nn x) hnn_x

private lemma fullHamiltonian_inner_eq_fullForm_toSesq {d : ℕ} (data : CouplingData d)
    (c e κ : ℝ) (hc : 0 < c) (hκ : 0 < κ)
    (W : (fullForm data c e κ hc hκ).domain)
    (Φ : (fullHamiltonian data c e κ hc hκ).toPMap.domain)
    (hΦ_q : Φ.1 ∈ (fullForm data c e κ hc hκ).domain) :
    ⟪W.1, (fullHamiltonian data c e κ hc hκ).toPMap Φ⟫_ℂ =
      (fullForm data c e κ hc hκ).toSesq W ⟨Φ.1, hΦ_q⟩ :=
  SemiboundedForm.associatedPMap_inner (fullForm data c e κ hc hκ)
    (fullForm_dense_domain data c e κ hc hκ) Φ W

private lemma re_linear_comb_three (a b c : ℝ) (z₁ z₂ z₃ : ℂ) :
    ((a : ℂ) * z₁ + (b : ℂ) * z₂ + (c : ℂ) * z₃).re = a * z₁.re + b * z₂.re + c * z₃.re := by
  rw [Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul]

private lemma fullHamiltonian_add_shift_inner_re {d : ℕ} (data : CouplingData d)
    (c e κ lam : ℝ) (hc : 0 < c) (hκ : 0 < κ)
    (W : (fullForm data c e κ hc hκ).domain)
    (Φ : (fullHamiltonian data c e κ hc hκ).toPMap.domain)
    (hΦ_q : Φ.1 ∈ (fullForm data c e κ hc hκ).domain) :
    (⟪W.1, (fullHamiltonian data c e κ hc hκ).toPMap Φ + (lam : ℂ) • Φ.1⟫_ℂ).re =
      (c / 2) * (∑ μ : Fin d, (⟪fullKinMap data e μ ⟨W.1, W.2.1⟩, fullKinMap data e μ ⟨Φ.1, hΦ_q.1⟩⟫_ℂ).re) +
      κ ^ 2 * (((HfTensor d).form (HfTensor_bddBelow d)).toSesq ⟨W.1, W.2.2⟩ ⟨Φ.1, hΦ_q.2⟩).re +
      lam * (⟪W.1, Φ.1⟫_ℂ).re := by
  have h1 : ⟪W.1, (fullHamiltonian data c e κ hc hκ).toPMap Φ + (lam : ℂ) • Φ.1⟫_ℂ =
      ((c / 2 : ℝ) : ℂ) * (∑ μ : Fin d,
        ⟪fullKinMap data e μ ⟨W.1, W.2.1⟩, fullKinMap data e μ ⟨Φ.1, hΦ_q.1⟩⟫_ℂ) +
      ((κ ^ 2 : ℝ) : ℂ) * ((HfTensor d).form (HfTensor_bddBelow d)).toSesq
        ⟨W.1, W.2.2⟩ ⟨Φ.1, hΦ_q.2⟩ +
      (lam : ℂ) * ⟪W.1, Φ.1⟫_ℂ := by
    calc ⟪W.1, (fullHamiltonian data c e κ hc hκ).toPMap Φ + (lam : ℂ) • Φ.1⟫_ℂ
        = ⟪W.1, (fullHamiltonian data c e κ hc hκ).toPMap Φ⟫_ℂ + (lam : ℂ) * ⟪W.1, Φ.1⟫_ℂ := by
            rw [inner_add_right, inner_smul_right]
      _ = (fullForm data c e κ hc hκ).toSesq W ⟨Φ.1, hΦ_q⟩ + (lam : ℂ) * ⟪W.1, Φ.1⟫_ℂ :=
            congrArg (· + (lam : ℂ) * ⟪W.1, Φ.1⟫_ℂ)
              (fullHamiltonian_inner_eq_fullForm_toSesq data c e κ hc hκ W Φ hΦ_q)
      _ = _ := congrArg (· + (lam : ℂ) * ⟪W.1, Φ.1⟫_ℂ)
            (fullForm_toSesq data c e κ hc hκ W ⟨Φ.1, hΦ_q⟩)
  have h2 := (congrArg Complex.re h1).trans (re_linear_comb_three (c / 2) (κ ^ 2) lam _ _ _)
  have h3 : (∑ μ : Fin d, ⟪fullKinMap data e μ ⟨W.1, W.2.1⟩, fullKinMap data e μ ⟨Φ.1, hΦ_q.1⟩⟫_ℂ).re =
      ∑ μ : Fin d, (⟪fullKinMap data e μ ⟨W.1, W.2.1⟩, fullKinMap data e μ ⟨Φ.1, hΦ_q.1⟩⟫_ℂ).re :=
    Complex.re_sum _ _
  exact h2.trans (congrArg (fun r => (c / 2) * r +
    κ ^ 2 * (((HfTensor d).form (HfTensor_bddBelow d)).toSesq ⟨W.1, W.2.2⟩ ⟨Φ.1, hΦ_q.2⟩).re +
    lam * (⟪W.1, Φ.1⟫_ℂ).re) h3)

private lemma contDiff_hasDerivAt_line {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Vec d → E} (hg : ContDiff ℝ ∞ g) (x : Vec d) (μ : Fin d) :
    HasDerivAt (fun t : ℝ => g (x + t • stdBasis μ)) (fderiv ℝ g x (stdBasis μ)) 0 := by
  have hpath : HasDerivAt (fun t : ℝ => x + t • stdBasis μ) (stdBasis μ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (stdBasis μ)).const_add x
  have hfg : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • stdBasis μ) := by
    simpa using (hg.differentiable (by simp) x).hasFDerivAt
  exact hfg.comp_hasDerivAt 0 hpath

private lemma kato_diamagnetic_kin_lower {d n : ℕ} (data : CouplingData d) (e : ℝ)
    (u : Fin n → Vec d → ℂ) (v : Fin n → ballCore d)
    (hu_cd : ∀ i, ContDiff ℝ ∞ (u i)) (hu_cs : ∀ i, HasCompactSupport (u i))
    {ε : ℝ} (hε : 0 < ε)
    {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f) (hf_nn : ∀ x, 0 ≤ f x)
    (Φ W : Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d)))
    (hΦ_eq : Φ = ∑ i : Fin n, lpSmulVec
      (((hu_cd i).continuous.memLp_of_hasCompactSupport (hu_cs i)).toLp (u i)) (v i).1)
    (hΦ_dom : Φ ∈ fullFormDomain d) (hW_dom : W ∈ fullFormDomain d)
    (hW_eq : ∀ (hh_cd : ContDiff ℝ ∞ (fun x => f x / Real.sqrt (‖∑ i : Fin n, u i x • (v i).1‖ ^ 2 + ε ^ 2)))
      (hh_cs : HasCompactSupport (fun x => f x / Real.sqrt (‖∑ i : Fin n, u i x • (v i).1‖ ^ 2 + ε ^ 2))),
      W = ∑ i : Fin n, lpSmulVec
        ((memLp_realMul_complex hh_cd hh_cs (hu_cd i)).toLp
          (fun x => ((f x / Real.sqrt (‖∑ i : Fin n, u i x • (v i).1‖ ^ 2 + ε ^ 2) : ℝ) : ℂ) * u i x)) (v i).1) :
    ∫ x : Vec d, (-laplacianR f x) * Real.sqrt (‖∑ i : Fin n, u i x • (v i).1‖ ^ 2 + ε ^ 2) ≤
      ∑ μ : Fin d, (⟪fullKinMap data e μ ⟨W, hW_dom⟩, fullKinMap data e μ ⟨Φ, hΦ_dom⟩⟫_ℂ).re := by
  let F : Vec d → FockSpace (TransversePhotonSpace d) := fun x => ∑ i : Fin n, u i x • (v i).1
  let dF : Fin d → Vec d → FockSpace (TransversePhotonSpace d) :=
    fun μ x => ∑ i : Fin n, (fderiv ℝ (u i) x (stdBasis μ)) • (v i).1
  let AF : Fin d → Vec d → FockSpace (TransversePhotonSpace d) :=
    fun μ x => ∑ i : Fin n, u i x • fieldOp (couplingVec data x μ)
      ⟨(v i).1, Hf_form_domain_le_createDomain_couplingVec data x μ
        (((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain (ballCore_le_Hf_domain d (v i).2))⟩
  let uε : Vec d → ℝ := fun x => Real.sqrt (‖F x‖ ^ 2 + ε ^ 2)
  obtain ⟨huε_cd, huε_ge_ε, huε_ge_F, huε_deriv⟩ := smooth_reg_norm_deriv u (fun i => (v i).1) hu_cd hε
  have huε_pos : ∀ x : Vec d, 0 < uε x := fun x => lt_of_lt_of_le hε (huε_ge_ε x)
  let h : Vec d → ℝ := fun x => f x / uε x
  have hh_cd : ContDiff ℝ ∞ h := hf.div huε_cd fun x => (huε_pos x).ne'
  have hh_cs : HasCompactSupport h :=
    HasCompactSupport.of_support_subset_isCompact hcs fun x hx =>
      subset_tsupport f fun h0 => by simp [h, h0] at hx
  have hh_nn : ∀ x : Vec d, 0 ≤ h x := fun x => div_nonneg (hf_nn x) (huε_pos x).le
  have hu_w_cd : ∀ i : Fin n, ContDiff ℝ ∞ (fun x => (h x : ℂ) * u i x) := fun i =>
    (Complex.ofRealCLM.contDiff.comp hh_cd).mul (hu_cd i)
  have hu_w_cs : ∀ i : Fin n, HasCompactSupport (fun x => (h x : ℂ) * u i x) := fun i =>
    HasCompactSupport.of_support_subset_isCompact hh_cs fun x hx =>
      subset_tsupport h fun h0 => by simp [h0] at hx
  rw [← integral_grad_mul_grad_eq_neg_laplacian hf hcs (huε_cd.of_le (by simp))]
  refine Finset.sum_le_sum fun μ _ => ?_
  have hDΦ := fullKinMap_finSum_ae data e μ u v hu_cd hu_cs Φ hΦ_eq hΦ_dom
  have hDW := fullKinMap_finSum_ae data e μ (fun i x => (h x : ℂ) * u i x) v hu_w_cd hu_w_cs
    W (hW_eq hh_cd hh_cs) hW_dom
  have hprod_f : ∀ x : Vec d, fderiv ℝ h x (stdBasis μ) * uε x + h x * fderiv ℝ uε x (stdBasis μ) =
      fderiv ℝ f x (stdBasis μ) := fun x => by
    have hd_h := contDiff_hasDerivAt_line hh_cd x μ
    have hd_u := contDiff_hasDerivAt_line huε_cd x μ
    have hd_f := contDiff_hasDerivAt_line hf x μ
    have hhu : ((fun t : ℝ => h (x + t • stdBasis μ)) * fun t => uε (x + t • stdBasis μ)) =
        fun t => f (x + t • stdBasis μ) := funext fun t => div_mul_cancel₀ _ (huε_pos _).ne'
    have hmul := hd_h.mul hd_u
    rw [hhu] at hmul
    simpa using hmul.unique hd_f
  have hDW_pt : ∀ x : Vec d,
      (-Complex.I) • (∑ i : Fin n, fderiv ℝ (fun y => (h y : ℂ) * u i y) x (stdBasis μ) • (v i).1) -
        (e : ℂ) • (∑ i : Fin n, ((h x : ℂ) * u i x) • fieldOp (couplingVec data x μ)
          ⟨(v i).1, Hf_form_domain_le_createDomain_couplingVec data x μ
            (((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain (ballCore_le_Hf_domain d (v i).2))⟩) =
      ((-Complex.I) * (fderiv ℝ h x (stdBasis μ) : ℂ)) • F x +
        (h x : ℂ) • ((-Complex.I) • dF μ x - (e : ℂ) • AF μ x) := fun x => by
    have hder_i : ∀ i : Fin n, fderiv ℝ (fun y => (h y : ℂ) * u i y) x (stdBasis μ) =
        (fderiv ℝ h x (stdBasis μ) : ℂ) * u i x + (h x : ℂ) * fderiv ℝ (u i) x (stdBasis μ) := fun i => by
      have hd_h : HasDerivAt (fun t : ℝ => (h (x + t • stdBasis μ) : ℂ))
          (fderiv ℝ h x (stdBasis μ) : ℂ) 0 := by
        exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (contDiff_hasDerivAt_line hh_cd x μ)
      have hd_u := contDiff_hasDerivAt_line (hu_cd i) x μ
      have hd_p := contDiff_hasDerivAt_line (hu_w_cd i) x μ
      simpa using hd_p.unique (hd_h.mul hd_u)
    have hsum1 : ∑ i : Fin n, fderiv ℝ (fun y => (h y : ℂ) * u i y) x (stdBasis μ) • (v i).1 =
        (fderiv ℝ h x (stdBasis μ) : ℂ) • F x + (h x : ℂ) • dF μ x := by
      dsimp only [F, dF]
      simp_rw [hder_i, add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul]
    have hsum2 : ∑ i : Fin n, ((h x : ℂ) * u i x) • fieldOp (couplingVec data x μ)
          ⟨(v i).1, Hf_form_domain_le_createDomain_couplingVec data x μ
            (((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain (ballCore_le_Hf_domain d (v i).2))⟩ =
        (h x : ℂ) • AF μ x := by
      dsimp only [AF]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => mul_smul _ _ _
    rw [hsum1, hsum2, smul_add, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul,
      mul_comm (-Complex.I) (h x : ℂ), mul_comm (e : ℂ) (h x : ℂ)]
    abel
  rw [L2.inner_def, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
  have hint_L : Integrable (fun x : Vec d => fderiv ℝ f x (stdBasis μ) * fderiv ℝ uε x (stdBasis μ)) volume := by
    have hc1 : Continuous (fun x => fderiv ℝ f x (stdBasis μ)) :=
      (hf.continuous_fderiv (by simp)).clm_apply continuous_const
    have hcs1 : HasCompactSupport (fun x => fderiv ℝ f x (stdBasis μ)) :=
      (hcs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℝ => L (stdBasis μ)) (by simp)
    have hc2 : Continuous (fun x => fderiv ℝ uε x (stdBasis μ)) :=
      (huε_cd.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (hc1.mul hc2).integrable_of_hasCompactSupport hcs1.mul_right
  refine integral_mono_ae hint_L (Complex.reCLM.integrable_comp (L2.integrable_inner _ _)) ?_
  filter_upwards [hDΦ, hDW] with x h1 h2
  change fderiv ℝ f x (stdBasis μ) * fderiv ℝ uε x (stdBasis μ) ≤
    (⟪(fullKinMap data e μ ⟨W, hW_dom⟩ : Vec d → _) x,
      (fullKinMap data e μ ⟨Φ, hΦ_dom⟩ : Vec d → _) x⟫_ℂ).re
  rw [h1, h2, hDW_pt x]
  exact pointwise_diamagnetic_re_ge (huε_pos x) (huε_ge_F x) (hh_nn x)
    (finSum_fieldOp_inner_im_zero data x μ (fun i => u i x) v)
    (huε_deriv x μ) (hprod_f x)

/-- **Vector-Valued Kato Diamagnetic Inequality for the Full Pauli–Fierz Hamiltonian**:
for every `λ > 0` and every `Ψ ∈ L²(ℝ^d; FockSpace (TransversePhotonSpace d))`,
`‖((H + λ)⁻¹ Ψ)(x)‖ ≤ (((c / 2)(-Δ) + λ)⁻¹ (‖Ψ(·)‖))(x)` a.e. -/
theorem kato_diamagnetic_resolvent {d : ℕ} (data : CouplingData d) (c e κ lam : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) (hlam : 0 < lam)
    (Ψ : Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d))) :
    ∀ᵐ x : Vec d ∂volume,
      ‖(shiftedResolvent (fullHamiltonian data c e κ hc hκ).toPMap lam Ψ :
          Vec d → FockSpace (TransversePhotonSpace d)) x‖ ≤
        (((shiftedResolvent (scaledNegLaplacian d (c / 2)).toPMap lam (normLp Ψ) :
            Lp ℂ 2 volume) : Vec d → ℂ) x).re := by
  refine kato_diamagnetic_of_core_ineq (a := c / 2) (by positivity) hlam
    (fullHamiltonian_isSemiboundedBelow_zero data c e κ hc hκ)
    (fullHamiltonian_hasCore data c e κ hc hκ) (fun Φ ε hε f hf hcs hf_nn => ?_) Ψ
  obtain ⟨n, u, v, hu_cd, hu_cs, hΦ_eq⟩ := exists_fin_smooth_rep_of_mem_tensorCore Φ.2
  let F : Vec d → FockSpace (TransversePhotonSpace d) := fun x => ∑ i : Fin n, u i x • (v i).1
  let uε : Vec d → ℝ := fun x => Real.sqrt (‖F x‖ ^ 2 + ε ^ 2)
  obtain ⟨huε_cd, huε_ge_ε, huε_ge_F, _⟩ := smooth_reg_norm_deriv u (fun i => (v i).1) hu_cd hε
  have huε_pos : ∀ x : Vec d, 0 < uε x := fun x => lt_of_lt_of_le hε (huε_ge_ε x)
  let h : Vec d → ℝ := fun x => f x / uε x
  have hh_cd : ContDiff ℝ ∞ h := hf.div huε_cd fun x => (huε_pos x).ne'
  have hh_cs : HasCompactSupport h :=
    HasCompactSupport.of_support_subset_isCompact hcs fun x hx =>
      subset_tsupport f fun h0 => by simp [h, h0] at hx
  have hh_nn : ∀ x : Vec d, 0 ≤ h x := fun x => div_nonneg (hf_nn x) (huε_pos x).le
  have hu_w_cd : ∀ i : Fin n, ContDiff ℝ ∞ (fun x => (h x : ℂ) * u i x) := fun i =>
    (Complex.ofRealCLM.contDiff.comp hh_cd).mul (hu_cd i)
  have hu_w_cs : ∀ i : Fin n, HasCompactSupport (fun x => (h x : ℂ) * u i x) := fun i =>
    HasCompactSupport.of_support_subset_isCompact hh_cs fun x hx =>
      subset_tsupport h fun h0 => by simp [h0] at hx
  let termW : Fin n → Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d)) :=
    fun i => lpSmulVec
      ((memLp_realMul_complex hh_cd hh_cs (hu_cd i)).toLp (fun x => (h x : ℂ) * u i x)) (v i).1
  let W : Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d)) := ∑ i : Fin n, termW i
  have hW_core : W ∈ tensorCore d (ballCore d) := by
    refine Submodule.sum_mem _ fun i _ => Submodule.subset_span ?_
    exact ⟨⟨_, _, hu_w_cd i, hu_w_cs i, rfl⟩, v i, rfl⟩
  have hΦ_q : Φ.1 ∈ (fullForm data c e κ hc hκ).domain := by
    rw [fullForm_domain_eq]; exact tensorCore_le_fullFormDomain d Φ.2
  have hW_q : W ∈ (fullForm data c e κ hc hκ).domain := by
    rw [fullForm_domain_eq]; exact tensorCore_le_fullFormDomain d hW_core
  have hΦ_ae : (Φ.1 : Vec d → FockSpace (TransversePhotonSpace d)) =ᵐ[volume] F := by
    let termΦ : Fin n → Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d)) :=
      fun i => lpSmulVec (((hu_cd i).continuous.memLp_of_hasCompactSupport (hu_cs i)).toLp (u i)) (v i).1
    have hΦ_eq' : Φ.1 = ∑ i : Fin n, termΦ i := hΦ_eq
    rw [hΦ_eq']
    have hterm : ∀ i : Fin n, (termΦ i : Vec d → FockSpace (TransversePhotonSpace d)) =ᵐ[volume]
        fun x => u i x • (v i).1 := fun i => lpSmulVec_toLp_coeFn_ae _ (v i).1
    filter_upwards [lp_coeFn_finset_sum' Finset.univ termΦ, ae_all_iff.mpr hterm] with x h1 h2
    rw [h1]; exact Finset.sum_congr rfl fun i _ => h2 i
  have hW_ae : (W : Vec d → FockSpace (TransversePhotonSpace d)) =ᵐ[volume] fun x => (h x : ℂ) • F x := by
    have hterm : ∀ i : Fin n, (termW i : Vec d → FockSpace (TransversePhotonSpace d)) =ᵐ[volume]
        fun x => ((h x : ℂ) * u i x) • (v i).1 := fun i =>
      lpSmulVec_toLp_coeFn_ae (memLp_realMul_complex hh_cd hh_cs (hu_cd i)) (v i).1
    filter_upwards [lp_coeFn_finset_sum' Finset.univ termW, ae_all_iff.mpr hterm] with x h1 h2
    rw [h1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [h2 i, mul_smul]
  have hΦ_H : Φ.1 ∈ (fullHamiltonian data c e κ hc hκ).toPMap.domain :=
    (fullHamiltonian_hasCore data c e κ hc hκ).1 Φ.2
  have hform_id := fullHamiltonian_add_shift_inner_re data c e κ lam hc hκ ⟨W, hW_q⟩ ⟨Φ.1, hΦ_H⟩ hΦ_q
  have hupper : (⟪W, (fullHamiltonian data c e κ hc hκ).toPMap ⟨Φ.1, hΦ_H⟩ + (lam : ℂ) • Φ.1⟫_ℂ).re ≤
      ∫ x : Vec d, f x * ‖(((fullHamiltonian data c e κ hc hκ).toPMap ⟨Φ.1, hΦ_H⟩ + (lam : ℂ) • Φ.1 :
        Lp _ 2 volume) : Vec d → FockSpace (TransversePhotonSpace d)) x‖ := by
    let Y := (fullHamiltonian data c e κ hc hκ).toPMap ⟨Φ.1, hΦ_H⟩ + (lam : ℂ) • Φ.1
    rw [L2.inner_def, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (L2.integrable_inner W Y)]
    have hY_int : Integrable (fun x : Vec d => f x * ‖(Y : Vec d → _) x‖) volume :=
      (hf.continuous.memLp_of_hasCompactSupport (p := 2) hcs).integrable_mul (Lp.memLp Y).norm
    refine integral_mono_ae (Complex.reCLM.integrable_comp (L2.integrable_inner W Y)) hY_int ?_
    filter_upwards [hW_ae] with x hWx
    change (⟪(W : Vec d → _) x, (Y : Vec d → _) x⟫_ℂ).re ≤ f x * ‖(Y : Vec d → _) x‖
    rw [hWx]
    calc (⟪(h x : ℂ) • F x, (Y : Vec d → _) x⟫_ℂ).re
        ≤ ‖⟪(h x : ℂ) • F x, (Y : Vec d → _) x⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖(h x : ℂ) • F x‖ * ‖(Y : Vec d → _) x‖ := norm_inner_le_norm _ _
      _ = h x * ‖F x‖ * ‖(Y : Vec d → _) x‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hh_nn x)]
      _ ≤ f x * ‖(Y : Vec d → _) x‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have h1 : h x * ‖F x‖ ≤ h x * uε x := mul_le_mul_of_nonneg_left (huε_ge_F x) (hh_nn x)
          have h2 : h x * uε x = f x := div_mul_cancel₀ (f x) (huε_pos x).ne'
          linarith
  have hkin_lower : ∫ x : Vec d, (-laplacianR f x) * uε x ≤
      ∑ μ : Fin d, (⟪fullKinMap data e μ ⟨W, hW_q.1⟩, fullKinMap data e μ ⟨Φ.1, hΦ_q.1⟩⟫_ℂ).re :=
    kato_diamagnetic_kin_lower data e u v hu_cd hu_cs hε hf hcs hf_nn Φ.1 W hΦ_eq hΦ_q.1 hW_q.1
      (fun _ _ => rfl)
  have hfld_nn : 0 ≤ (((HfTensor d).form (HfTensor_bddBelow d)).toSesq ⟨W, hW_q.2⟩ ⟨Φ.1, hΦ_q.2⟩).re :=
    HfTensor_finSum_sesq_re_nonneg u v hu_cd hu_cs hh_cd hh_cs hh_nn Φ.1 W hΦ_eq rfl hΦ_q.2 hW_q.2
  have hshift_lower : (∫ x : Vec d, f x * uε x) - ε * ∫ x : Vec d, f x ≤ (⟪W, Φ.1⟫_ℂ).re := by
    rw [L2.inner_def, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (L2.integrable_inner W Φ.1)]
    have hf_uε_int : Integrable (fun x : Vec d => f x * uε x) volume :=
      (hf.continuous.mul huε_cd.continuous).integrable_of_hasCompactSupport hcs.mul_right
    have hf_int : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hcs
    rw [← integral_const_mul, ← integral_sub hf_uε_int (hf_int.const_mul ε)]
    refine integral_mono_ae (hf_uε_int.sub (hf_int.const_mul ε))
      (Complex.reCLM.integrable_comp (L2.integrable_inner W Φ.1)) ?_
    filter_upwards [hW_ae, hΦ_ae] with x hWx hΦx
    change f x * uε x - ε * f x ≤ (⟪(W : Vec d → _) x, (Φ.1 : Vec d → _) x⟫_ℂ).re
    have hself : (⟪F x, F x⟫_ℂ).re = ‖F x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (F x)
    rw [hWx, hΦx, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, hself]
    have hsq : ‖F x‖ ^ 2 = uε x ^ 2 - ε ^ 2 := by
      have : uε x ^ 2 = ‖F x‖ ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
      linarith
    have h1 : h x * ‖F x‖ ^ 2 = f x * uε x - f x * (ε ^ 2 / uε x) := by
      dsimp only [h]; rw [hsq]; field_simp [(huε_pos x).ne']
    have h2 : ε ^ 2 / uε x ≤ ε := by
      rw [div_le_iff₀ (huε_pos x)]
      nlinarith [huε_ge_ε x, hε]
    have h3 : f x * (ε ^ 2 / uε x) ≤ f x * ε := mul_le_mul_of_nonneg_left h2 (hf_nn x)
    linarith
  have hLHS_eq : ∫ x : Vec d, ((c / 2) * (-laplacianR f x) + lam * f x) *
        Real.sqrt (‖(Φ.1 : Vec d → FockSpace (TransversePhotonSpace d)) x‖ ^ 2 + ε ^ 2) =
      (c / 2) * (∫ x : Vec d, (-laplacianR f x) * uε x) + lam * ∫ x : Vec d, f x * uε x := by
    have hcongr : ∫ x : Vec d, ((c / 2) * (-laplacianR f x) + lam * f x) *
          Real.sqrt (‖(Φ.1 : Vec d → FockSpace (TransversePhotonSpace d)) x‖ ^ 2 + ε ^ 2) =
        ∫ x : Vec d, ((c / 2) * ((-laplacianR f x) * uε x) + lam * (f x * uε x)) := by
      refine integral_congr_ae ?_
      filter_upwards [hΦ_ae] with x hx
      rw [hx]; dsimp only [uε]; ring
    have hlap_cont : Continuous (laplacianR f) := by
      unfold laplacianR
      refine continuous_finsetSum Finset.univ fun μ _ => ?_
      exact (((ContinuousLinearMap.apply ℝ ℝ (stdBasis μ)).contDiff.comp
        (hf.fderiv_right (m := ∞) (by simp))).continuous_fderiv (by simp)).clm_apply continuous_const
    have hlap_cs : HasCompactSupport (laplacianR f) := by
      refine HasCompactSupport.of_support_subset_isCompact (hcs.fderiv (𝕜 := ℝ)) fun x hx => ?_
      rw [Function.mem_support] at hx
      by_contra hnot; apply hx; unfold laplacianR
      refine Finset.sum_eq_zero fun μ _ => ?_
      have hi : x ∉ tsupport (fun y => fderiv ℝ f y (stdBasis μ)) := fun hm =>
        hnot ((tsupport_comp_subset (g := fun L : Vec d →L[ℝ] ℝ => L (stdBasis μ)) (by simp) (fderiv ℝ f)) hm)
      have h0 := image_eq_zero_of_notMem_tsupport (f := fderiv ℝ (fun y => fderiv ℝ f y (stdBasis μ)))
        (fun hm => hi (tsupport_fderiv_subset ℝ hm))
      simp [h0]
    have hi1 : Integrable (fun x : Vec d => (-laplacianR f x) * uε x) volume :=
      (hlap_cont.neg.mul huε_cd.continuous).integrable_of_hasCompactSupport hlap_cs.neg.mul_right
    have hi2 : Integrable (fun x : Vec d => f x * uε x) volume :=
      (hf.continuous.mul huε_cd.continuous).integrable_of_hasCompactSupport hcs.mul_right
    rw [hcongr, integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul]
  rw [hLHS_eq]
  have h1 := mul_le_mul_of_nonneg_left hkin_lower (by positivity : 0 ≤ c / 2)
  have h2 : 0 ≤ κ ^ 2 * (((HfTensor d).form (HfTensor_bddBelow d)).toSesq ⟨W, hW_q.2⟩ ⟨Φ.1, hΦ_q.2⟩).re :=
    mul_nonneg (sq_nonneg κ) hfld_nn
  have h3 := mul_le_mul_of_nonneg_left hshift_lower hlam.le
  linarith [hform_id, hupper, h1, h2, h3]

private lemma norm_shiftedResolvent_bounds_of_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : SelfAdjointOperator H)
    (hT0 : T.toPMap.IsSemiboundedBelow 0) {lam : ℝ} (hlam : 0 < lam) (Ψ : H) :
    let hres : (-(lam : ℂ)) ∈ operatorResolventSet T.toPMap := by
      simpa using (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint hT0 (neg_lt_zero.mpr hlam)).1
    let f : H := shiftedResolvent T.toPMap lam Ψ
    have hf : f ∈ T.toPMap.domain := resolvent_mem_domain hres Ψ
    ‖T.toPMap ⟨f, hf⟩‖ ≤ ‖Ψ‖ ∧ ‖f‖ ≤ lam⁻¹ * ‖Ψ‖ := by
  intro hres f hf
  have hTf_eq : T.toPMap ⟨f, hf⟩ + (lam : ℂ) • f = Ψ := by
    have h := subScalar_resolvent_apply hres Ψ
    simpa [f, shiftedResolvent, neg_smul, sub_neg_eq_add] using h
  have hnn : 0 ≤ (⟪T.toPMap ⟨f, hf⟩, f⟫_ℂ).re := by
    have h1 : 0 ≤ (⟪f, T.toPMap ⟨f, hf⟩⟫_ℂ).re := by
      simpa [zero_mul] using hT0.2 ⟨f, hf⟩
    rwa [← inner_conj_symm, Complex.conj_re] at h1
  have hsq : ‖T.toPMap ⟨f, hf⟩‖ ^ 2 + lam ^ 2 * ‖f‖ ^ 2 ≤ ‖Ψ‖ ^ 2 := by
    rw [← hTf_eq, ← inner_self_eq_norm_sq (𝕜 := ℂ) (T.toPMap ⟨f, hf⟩ + (lam : ℂ) • f)]
    change _ ≤ (⟪T.toPMap ⟨f, hf⟩ + (lam : ℂ) • f, T.toPMap ⟨f, hf⟩ + (lam : ℂ) • f⟫_ℂ).re
    have hselfT : (⟪T.toPMap ⟨f, hf⟩, T.toPMap ⟨f, hf⟩⟫_ℂ).re = ‖T.toPMap ⟨f, hf⟩‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) _
    have hself_f : (⟪f, f⟫_ℂ).re = ‖f‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) f
    rw [inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      Complex.add_re, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      hselfT]
    have hre_sym : (⟪f, T.toPMap ⟨f, hf⟩⟫_ℂ).re = (⟪T.toPMap ⟨f, hf⟩, f⟫_ℂ).re := by
      rw [← inner_conj_symm, Complex.conj_re]
    have hlam2 : ((lam : ℂ) * ((lam : ℂ) * (⟪f, f⟫_ℂ))).re = lam ^ 2 * ‖f‖ ^ 2 := by
      rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, hself_f]; ring
    rw [hre_sym, hlam2]
    nlinarith [hnn, hlam]
  constructor
  · have h1 : ‖T.toPMap ⟨f, hf⟩‖ ^ 2 ≤ ‖Ψ‖ ^ 2 := by nlinarith [sq_nonneg lam, sq_nonneg ‖f‖]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1
  · have h1 : (lam * ‖f‖) ^ 2 ≤ ‖Ψ‖ ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg ‖T.toPMap ⟨f, hf⟩‖]
    have h2 : lam * ‖f‖ ≤ ‖Ψ‖ := (sq_le_sq₀ (mul_nonneg hlam.le (norm_nonneg _)) (norm_nonneg _)).mp h1
    rw [inv_mul_eq_div, le_div_iff₀' hlam]
    exact h2

/-- **Self-Adjointness, Domain Stability, Core Preservation, and Semiboundedness of `H + V`**:
if `V : Vec d → ℝ` is relatively `((c / 2) (-Δ))`-bounded with relative bound `a < 1`, then
`fullHamiltonian data c e κ + V` is self-adjoint on `D(-Δ ⊗ I) ∩ D(I ⊗ H_f)`, has
`tensorCore d (ballCore d)` as an operator core, and is bounded below. -/
theorem fullHamiltonian_add_potential_selfAdjoint {d : ℕ} (data : CouplingData d)
    (c e κ : ℝ) (hc : 0 < c) (hκ : 0 < κ)
    (V : Vec d → ℝ) (hV : AEStronglyMeasurable V (volume : Measure (Vec d)))
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b)
    (hV_dom : (scaledNegLaplacian d (c / 2)).toPMap.domain ≤ (scalarMultOpVec ℂ V hV).toPMap.domain)
    (hV_bd : ∀ φ : (scaledNegLaplacian d (c / 2)).toPMap.domain,
      ‖(scalarMultOpVec ℂ V hV).toPMap ⟨φ.1, hV_dom φ.2⟩‖ ≤
        a * ‖(scaledNegLaplacian d (c / 2)).toPMap φ‖ + b * ‖φ.1‖) :
    let H := fullHamiltonian data c e κ hc hκ
    let Vop := scalarMultOpVec (FockSpace (TransversePhotonSpace d)) V hV
    IsSelfAdjoint (H.toPMap + Vop.toPMap) ∧
      (H.toPMap + Vop.toPMap).domain =
        (negLaplacianTensor d).toPMap.domain ⊓ (HfTensor d).toPMap.domain ∧
      (H.toPMap + Vop.toPMap).HasCore (tensorCore d (ballCore d)) ∧
      (H.toPMap + Vop.toPMap).BddBelow := by
  intro H Vop
  let H₀ := scaledNegLaplacian d (c / 2)
  let V₀ := scalarMultOpVec ℂ V hV
  let lam : ℝ := max 1 (2 * b / (1 - a) + 1)
  have hlam : 0 < lam := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let a' : ℝ := a + b / lam
  have ha'_nn : 0 ≤ a' := by dsimp only [a']; positivity
  have ha'_lt : a' < 1 := by
    have h1 : 2 * b / (1 - a) < lam := by linarith [le_max_right 1 (2 * b / (1 - a) + 1)]
    have h2 : b / lam < 1 - a := by
      rw [div_lt_iff₀ hlam]
      have h3 : 2 * b < lam * (1 - a) := by
        have := (div_lt_iff₀ (sub_pos.mpr ha1)).mp h1
        linarith
      linarith
    dsimp only [a']; linarith
  have hH_res : (-(lam : ℂ)) ∈ operatorResolventSet H.toPMap := by
    simpa using (mem_operatorResolventSet_of_lt_lowerBound H.isSelfAdjoint
      (fullHamiltonian_isSemiboundedBelow_zero data c e κ hc hκ) (neg_lt_zero.mpr hlam)).1
  have hH0_res : (-(lam : ℂ)) ∈ operatorResolventSet H₀.toPMap := by
    simpa using (mem_operatorResolventSet_of_lt_lowerBound H₀.isSelfAdjoint
      (scaledNegLaplacian_isSemiboundedBelow_zero d (by positivity)) (neg_lt_zero.mpr hlam)).1
  have hdom_and_bd : ∀ Φ : H.toPMap.domain,
      ∃ hΦV : Φ.1 ∈ Vop.toPMap.domain,
        ‖Vop.toPMap ⟨Φ.1, hΦV⟩‖ ≤ a' * ‖H.toPMap Φ‖ + (a' * lam) * ‖Φ.1‖ := fun Φ => by
    let Ψ := H.toPMap Φ + (lam : ℂ) • Φ.1
    have hΦ_eq : shiftedResolvent H.toPMap lam Ψ = Φ.1 := by
      have h := resolvent_subScalar_apply hH_res Φ
      simpa [Ψ, shiftedResolvent, neg_smul, sub_neg_eq_add] using h
    let f := shiftedResolvent H₀.toPMap lam (normLp Ψ)
    have hf_dom : f ∈ H₀.toPMap.domain := resolvent_mem_domain hH0_res (normLp Ψ)
    have hdiam := kato_diamagnetic_resolvent data c e κ lam hc hκ hlam Ψ
    rw [hΦ_eq] at hdiam
    have hnorm_Ψ : ‖normLp Ψ‖ = ‖Ψ‖ := by
      have hsq : ‖normLp Ψ‖ ^ 2 = ‖Ψ‖ ^ 2 := by
        rw [DirectIntegral.norm_sq_eq_integral, DirectIntegral.norm_sq_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [normLp_coeFn_ae Ψ] with x hx
        rw [hx, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hpt_le : ∀ᵐ x : Vec d ∂volume,
        ‖(V x : ℂ) • (Φ.1 : Vec d → FockSpace (TransversePhotonSpace d)) x‖ ≤
          ‖(V x : ℂ) • (f : Vec d → ℂ) x‖ := by
      filter_upwards [hdiam] with x hx
      rw [norm_smul, norm_smul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact hx.trans (Complex.re_le_norm _)
    have hf_V0 : MemLp (fun x : Vec d => (V x : ℂ) • (f : Vec d → ℂ) x) 2 volume :=
      (mem_scalarMultOpVec_domain_iff hV f).mp (hV_dom hf_dom)
    have hΦ_V_mem : MemLp (fun x : Vec d => (V x : ℂ) • (Φ.1 : Vec d → FockSpace (TransversePhotonSpace d)) x) 2 volume :=
      hf_V0.mono ((Complex.continuous_ofReal.comp_aestronglyMeasurable hV).smul (Lp.aestronglyMeasurable Φ.1)) hpt_le
    have hΦV : Φ.1 ∈ Vop.toPMap.domain := (mem_scalarMultOpVec_domain_iff hV Φ.1).mpr hΦ_V_mem
    refine ⟨hΦV, ?_⟩
    have hVop_le_V0 : ‖Vop.toPMap ⟨Φ.1, hΦV⟩‖ ≤ ‖V₀.toPMap ⟨f, hV_dom hf_dom⟩‖ := by
      have hsq : ‖Vop.toPMap ⟨Φ.1, hΦV⟩‖ ^ 2 ≤ ‖V₀.toPMap ⟨f, hV_dom hf_dom⟩‖ ^ 2 := by
        rw [DirectIntegral.norm_sq_eq_integral, DirectIntegral.norm_sq_eq_integral]
        refine integral_mono_ae (DirectIntegral.integrable_norm_sq _) (DirectIntegral.integrable_norm_sq _) ?_
        filter_upwards [scalarMultOpVec_coeFn_ae hV ⟨Φ.1, hΦV⟩,
          scalarMultOpVec_coeFn_ae hV ⟨f, hV_dom hf_dom⟩, hpt_le] with x h1 h2 h3
        rw [h1, h2]
        exact pow_le_pow_left₀ (norm_nonneg _) h3 2
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    obtain ⟨hH0_le, hf_le⟩ := norm_shiftedResolvent_bounds_of_nonneg H₀
      (scaledNegLaplacian_isSemiboundedBelow_zero d (by positivity)) hlam (normLp Ψ)
    rw [hnorm_Ψ] at hH0_le hf_le
    have hΨ_le : ‖Ψ‖ ≤ ‖H.toPMap Φ‖ + lam * ‖Φ.1‖ := by
      dsimp only [Ψ]
      calc ‖H.toPMap Φ + (lam : ℂ) • Φ.1‖
          ≤ ‖H.toPMap Φ‖ + ‖(lam : ℂ) • Φ.1‖ := norm_add_le _ _
        _ = ‖H.toPMap Φ‖ + lam * ‖Φ.1‖ := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
    calc ‖Vop.toPMap ⟨Φ.1, hΦV⟩‖
        ≤ ‖V₀.toPMap ⟨f, hV_dom hf_dom⟩‖ := hVop_le_V0
      _ ≤ a * ‖H₀.toPMap ⟨f, hf_dom⟩‖ + b * ‖f‖ := hV_bd ⟨f, hf_dom⟩
      _ ≤ a * ‖Ψ‖ + b * (lam⁻¹ * ‖Ψ‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hH0_le ha0) (mul_le_mul_of_nonneg_left hf_le hb)
      _ = a' * ‖Ψ‖ := by dsimp only [a']; rw [div_eq_mul_inv]; ring
      _ ≤ a' * (‖H.toPMap Φ‖ + lam * ‖Φ.1‖) := mul_le_mul_of_nonneg_left hΨ_le ha'_nn
      _ = a' * ‖H.toPMap Φ‖ + (a' * lam) * ‖Φ.1‖ := by ring
  have hdom_le : H.toPMap.domain ≤ Vop.toPMap.domain := fun x hx => (hdom_and_bd ⟨x, hx⟩).1
  have hrel : ∀ Φ : H.toPMap.domain,
      ‖Vop.toPMap ⟨Φ.1, hdom_le Φ.2⟩‖ ≤ a' * ‖H.toPMap Φ‖ + (a' * lam) * ‖Φ.1‖ :=
    fun Φ => (hdom_and_bd Φ).2
  obtain ⟨hSA, hdom_eq⟩ := katoRellich Vop.isSymmetric hdom_le ha'_nn ha'_lt (mul_nonneg ha'_nn hlam.le) hrel
  refine ⟨hSA, hdom_eq.trans (fullHamiltonian_domain_eq data c e κ hc hκ),
    katoRellich_hasCore Vop.isSymmetric hdom_le ha'_nn ha'_lt (mul_nonneg ha'_nn hlam.le) hrel
      (fullHamiltonian_hasCore data c e κ hc hκ),
    ⟨_, katoRellich_isSemiboundedBelow Vop.isSymmetric hdom_le
      (fullHamiltonian_isSemiboundedBelow_zero data c e κ hc hκ)
      ha'_nn ha'_lt (mul_nonneg ha'_nn hlam.le) hrel⟩⟩

end KatoDiamagneticAndPotentials

end PauliFierzUV.Foundations.MinimalCoupling
