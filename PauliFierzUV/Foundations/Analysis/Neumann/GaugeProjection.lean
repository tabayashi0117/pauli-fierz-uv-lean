import PauliFierzUV.Foundations.Analysis.Basic
import PauliFierzUV.Foundations.Analysis.Sobolev.WeakGrad
import PauliFierzUV.Foundations.Analysis.Sobolev.PoincareSobolev
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Cube Helmholtz / Gauge Projection (`P_{∇,Q}` and `P'_Q`)

For any open cube `Q = openCubeD c s` (`s > 0`) in `ℝ^d` (`Vec d`), we establish:

1. **Closedness of the gradient subspace `∇ H¹(Q)` in `L²(Q; ℂ^d)`**
   (`isClosed_gradSubspaceOn_openCubeD`): proved directly from the exact cube Neumann Poincaré
   inequality (`poincare_openCubeD`) and completeness of the graph of `∇`
   (`H1Space.isClosed_range_toProd`), without compactness or trace theorems.
2. **Orthogonal Helmholtz projections** `gradProjCube` (`P_{∇,Q}`) and `divFreeProjCube` (`P'_Q`):
   `P_{∇,Q} + P'_Q = 1`, Pythagorean identity `‖a‖² = ‖P_{∇,Q} a‖² + ‖P'_Q a‖²`,
   weak divergence-free and zero-normal-flux orthogonality `⟪P'_Q a, u.grad⟫ = 0` for all
   `u ∈ H¹(Q)`, gauge invariance `P'_Q(a - ∇χ) = P'_Q a`, and variational minimality
   `‖P'_Q a‖ = ⨅ χ : H¹(Q), ‖a - ∇χ‖`.
3. **Zero-mean gauge potential with Poincaré and 3D Sobolev–Poincaré bounds**
   (`exists_zeroMean_gauge_potential_openCubeD`, `exists_zeroMean_gauge_potential_L6_openCube`).
4. **Reality preservation under complex conjugation**
   (`gradProjCube_conj`, `divFreeProjCube_conj`, `exists_real_helmholtz_openCube`):
   real vector fields `a ∈ L²(Q; ℝ³)` decompose uniquely as `a = a' + ∇χ` with real `χ ∈ H¹(Q)`
   having zero mean and real `a' ∈ (∇H¹(Q))ᗮ ∩ L²(Q; ℝ³)`.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace PauliFierzUV.Foundations.Analysis.Neumann

open PauliFierzUV.Foundations.Analysis

/-! ### Section 1: Gradient Subspace and Closedness on Open Cubes -/

/-- Complex `L²` vector fields on `Ω ⊆ ℝ^d`. -/
noncomputable abbrev VecFieldL2 {d : ℕ} (Ω : Set (Vec d)) := Lp (VecC d) 2 (volume.restrict Ω)

/-- Linear gradient map `u ↦ u.grad` from `H¹(Ω)` into `L²(Ω; ℂ^d)`. -/
noncomputable def gradMapOn {d : ℕ} (Ω : Set (Vec d)) : H1Space Ω →ₗ[ℂ] VecFieldL2 Ω where
  toFun u := u.grad
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Gradient subspace `∇ H¹(Ω) ⊆ L²(Ω; ℂ^d)`. -/
noncomputable def gradSubspaceOn {d : ℕ} (Ω : Set (Vec d)) : Submodule ℂ (VecFieldL2 Ω) :=
  LinearMap.range (gradMapOn Ω)

lemma mem_gradSubspaceOn_iff {d : ℕ} {Ω : Set (Vec d)} (g : VecFieldL2 Ω) :
    g ∈ gradSubspaceOn Ω ↔ ∃ u : H1Space Ω, u.grad = g :=
  Iff.rfl

private lemma volume_openCubeD_eq {d : ℕ} (c : Vec d) {s : ℝ} (hs : 0 < s) :
    volume (openCubeD c s) = ENNReal.ofReal (s ^ d) := by
  have h1 := volume_openBox (a := fun i : Fin d => c i - s / 2) (b := fun i : Fin d => c i + s / 2)
  have hprod : ∏ _i : Fin d, ENNReal.ofReal ((c _i + s / 2) - (c _i - s / 2)) =
      ENNReal.ofReal (s ^ d) := by
    have hsub : ∀ i : Fin d, (c i + s / 2) - (c i - s / 2) = s := fun i => by ring
    simp_rw [hsub, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.ofReal_pow hs.le]
  simpa only [openCubeD, hprod] using h1

private lemma volume_openCubeD_lt_top {d : ℕ} (c : Vec d) {s : ℝ} (hs : 0 < s) :
    volume (openCubeD c s) < ⊤ := by
  rw [volume_openCubeD_eq c hs]
  exact ENNReal.ofReal_lt_top

private lemma norm_sq_Lp_eq_setIntegral {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Ω : Set (Vec d)} (f : Lp E 2 (volume.restrict Ω)) :
    ‖f‖ ^ 2 = ∫ x in Ω, ‖f x‖ ^ 2 := by
  have h1 : (‖f‖ ^ 2 : ℝ) = (⟪f, f⟫_ℂ).re :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) f).symm
  rw [h1, L2.inner_def]
  have hint : Integrable (fun x => ⟪f x, f x⟫_ℂ) (volume.restrict Ω) :=
    L2.integrable_inner f f
  have hre : (∫ x in Ω, ⟪f x, f x⟫_ℂ).re = ∫ x in Ω, (⟪f x, f x⟫_ℂ).re := by
    simpa only [Complex.reCLM_apply] using
      (ContinuousLinearMap.integral_comp_comm Complex.reCLM hint).symm
  rw [hre]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (f x)

/-- Shift an element of `H¹(openCubeD c s)` by its mean to obtain a zero-mean element with
the exact same weak gradient. -/
noncomputable def zeroMeanShiftCube {d : ℕ} (c : Vec d) {s : ℝ} (hs : 0 < s)
    (u : H1Space (openCubeD c s)) : H1Space (openCubeD c s) :=
  let Q := openCubeD c s
  let m : ℂ := ((s ^ d)⁻¹ : ℝ) • ∫ x in Q, (u.toLp : Vec d → ℂ) x
  have : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_openCubeD_lt_top c hs⟩
  have hmem : MemLp (fun x : Vec d => (u.toLp : Vec d → ℂ) x - m) 2 (volume.restrict Q) :=
    (Lp.memLp u.toLp).sub (memLp_const m)
  { toLp := hmem.toLp _
    grad := u.grad
    hasWeakGrad := (u.hasWeakGrad.sub_const_of_volume_lt_top
      (isOpen_openCubeD c s) (volume_openCubeD_lt_top c hs) m).congr_ae hmem.coeFn_toLp.symm EventuallyEq.rfl }

lemma zeroMeanShiftCube_grad {d : ℕ} (c : Vec d) {s : ℝ} (hs : 0 < s)
    (u : H1Space (openCubeD c s)) :
    (zeroMeanShiftCube c hs u).grad = u.grad := rfl

lemma zeroMeanShiftCube_integral_eq_zero {d : ℕ} (c : Vec d) {s : ℝ} (hs : 0 < s)
    (u : H1Space (openCubeD c s)) :
    ∫ x in openCubeD c s, ((zeroMeanShiftCube c hs u).toLp : Vec d → ℂ) x = 0 := by
  let Q := openCubeD c s
  let m : ℂ := ((s ^ d)⁻¹ : ℝ) • ∫ x in Q, (u.toLp : Vec d → ℂ) x
  have hfin : volume Q < ⊤ := volume_openCubeD_lt_top c hs
  have : IsFiniteMeasure (volume.restrict Q) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hmem : MemLp (fun x : Vec d => (u.toLp : Vec d → ℂ) x - m) 2 (volume.restrict Q) :=
    (Lp.memLp u.toLp).sub (memLp_const m)
  have hae : ((zeroMeanShiftCube c hs u).toLp : Vec d → ℂ) =ᵐ[volume.restrict Q]
      fun x => (u.toLp : Vec d → ℂ) x - m := hmem.coeFn_toLp
  rw [integral_congr_ae hae]
  have hu1 : IntegrableOn (u.toLp : Vec d → ℂ) Q volume :=
    memLp_one_iff_integrable.mp ((Lp.memLp u.toLp).mono_exponent one_le_two)
  rw [integral_sub hu1 (integrableOn_const (hs := hfin.ne)), setIntegral_const]
  have hvol : volume.real Q = s ^ d := by
    rw [Measure.real, volume_openCubeD_eq c hs, ENNReal.toReal_ofReal (pow_nonneg hs.le d)]
  rw [hvol]
  dsimp only [m]
  rw [smul_smul, mul_inv_cancel₀ (pow_pos hs d).ne', one_smul, sub_self]

lemma norm_zeroMeanShiftCube_le {d : ℕ} (c : Vec d) {s : ℝ} (hs : 0 < s)
    (u : H1Space (openCubeD c s)) :
    ‖(zeroMeanShiftCube c hs u).toLp‖ ≤ (s / Real.pi) * ‖u.grad‖ := by
  let Q := openCubeD c s
  let m : ℂ := ((s ^ d)⁻¹ : ℝ) • ∫ x in Q, (u.toLp : Vec d → ℂ) x
  have hfin : volume Q < ⊤ := volume_openCubeD_lt_top c hs
  have : IsFiniteMeasure (volume.restrict Q) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hmem : MemLp (fun x : Vec d => (u.toLp : Vec d → ℂ) x - m) 2 (volume.restrict Q) :=
    (Lp.memLp u.toLp).sub (memLp_const m)
  have hae : ((zeroMeanShiftCube c hs u).toLp : Vec d → ℂ) =ᵐ[volume.restrict Q]
      fun x => (u.toLp : Vec d → ℂ) x - m := hmem.coeFn_toLp
  have hpoinc := poincare_openCubeD hs u.hasWeakGrad
  dsimp only at hpoinc
  have hlhs : ‖(zeroMeanShiftCube c hs u).toLp‖ ^ 2 = ∫ x in Q, ‖(u.toLp : Vec d → ℂ) x - m‖ ^ 2 := by
    rw [norm_sq_Lp_eq_setIntegral]
    exact integral_congr_ae (hae.mono fun x hx => by simp only [hx])
  have hrhs : ‖u.grad‖ ^ 2 = ∫ x in Q, ‖(u.grad : Vec d → VecC d) x‖ ^ 2 :=
    norm_sq_Lp_eq_setIntegral u.grad
  have hsq : ‖(zeroMeanShiftCube c hs u).toLp‖ ^ 2 ≤ ((s / Real.pi) * ‖u.grad‖) ^ 2 := by
    rw [hlhs, mul_pow, hrhs]
    exact hpoinc
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hrt

/-- **Closedness of `∇ H¹(openCubeD c s)` in `L²(openCubeD c s; ℂ^d)`**:
follows directly from `poincare_openCubeD` and the closedness of the graph of `∇`
(`H1Space.isClosed_range_toProd`). -/
theorem isClosed_gradSubspaceOn_openCubeD {d : ℕ} (c : Vec d) {s : ℝ} (hs : 0 < s) :
    IsClosed (gradSubspaceOn (openCubeD c s) : Set (VecFieldL2 (openCubeD c s))) := by
  let Q := openCubeD c s
  rw [← isSeqClosed_iff_isClosed]
  intro gSeq g hgSeq hlim
  choose uSeq huSeq using hgSeq
  let vSeq : ℕ → H1Space Q := fun n => zeroMeanShiftCube c hs (uSeq n)
  have hvGrad : ∀ n, (vSeq n).grad = gSeq n := fun n => by
    rw [zeroMeanShiftCube_grad]; exact huSeq n
  have hvInt : ∀ n, ∫ x in Q, ((vSeq n).toLp : Vec d → ℂ) x = 0 := fun n =>
    zeroMeanShiftCube_integral_eq_zero c hs (uSeq n)
  -- Show `(vSeq n).toLp` is Cauchy in `L²(Q; ℂ)` via `poincare_openCubeD`.
  have hdiff_le : ∀ m n : ℕ, ‖(vSeq m).toLp - (vSeq n).toLp‖ ≤ (s / Real.pi) * ‖gSeq m - gSeq n‖ := by
    intro m n
    let w : H1Space Q := vSeq m - vSeq n
    have hw_mean : ∫ x in Q, (w.toLp : Vec d → ℂ) x = 0 := by
      have hfin : volume Q < ⊤ := volume_openCubeD_lt_top c hs
      have : IsFiniteMeasure (volume.restrict Q) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
      have hm1 : IntegrableOn ((vSeq m).toLp : Vec d → ℂ) Q volume :=
        memLp_one_iff_integrable.mp ((Lp.memLp _).mono_exponent one_le_two)
      have hn1 : IntegrableOn ((vSeq n).toLp : Vec d → ℂ) Q volume :=
        memLp_one_iff_integrable.mp ((Lp.memLp _).mono_exponent one_le_two)
      have hae : (w.toLp : Vec d → ℂ) =ᵐ[volume.restrict Q]
          fun x => ((vSeq m).toLp : Vec d → ℂ) x - ((vSeq n).toLp : Vec d → ℂ) x :=
        Lp.coeFn_sub (vSeq m).toLp (vSeq n).toLp
      rw [integral_congr_ae hae, integral_sub hm1 hn1, hvInt m, hvInt n, sub_self]
    have hpoinc := poincare_openCubeD hs w.hasWeakGrad
    dsimp only at hpoinc
    rw [hw_mean, smul_zero] at hpoinc
    simp_rw [sub_zero] at hpoinc
    have hlhs : ‖(vSeq m).toLp - (vSeq n).toLp‖ ^ 2 = ∫ x in Q, ‖(w.toLp : Vec d → ℂ) x‖ ^ 2 :=
      norm_sq_Lp_eq_setIntegral w.toLp
    have hrhs : ‖gSeq m - gSeq n‖ ^ 2 = ∫ x in Q, ‖(w.grad : Vec d → VecC d) x‖ ^ 2 := by
      have hg_eq : w.grad = gSeq m - gSeq n := by
        change (vSeq m).grad - (vSeq n).grad = gSeq m - gSeq n
        rw [hvGrad m, hvGrad n]
      rw [← hg_eq]
      exact norm_sq_Lp_eq_setIntegral w.grad
    have hsq : ‖(vSeq m).toLp - (vSeq n).toLp‖ ^ 2 ≤ ((s / Real.pi) * ‖gSeq m - gSeq n‖) ^ 2 := by
      rw [hlhs, mul_pow, hrhs]
      exact hpoinc
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hrt
  have hvCauchy : CauchySeq (fun n => (vSeq n).toLp) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hgCauchy : CauchySeq gSeq := hlim.cauchySeq
    have hCpos : 0 < s / Real.pi := div_pos hs Real.pi_pos
    rcases Metric.cauchySeq_iff.mp hgCauchy (ε / (s / Real.pi)) (div_pos hε hCpos) with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    calc ‖(vSeq m).toLp - (vSeq n).toLp‖ ≤ (s / Real.pi) * ‖gSeq m - gSeq n‖ := hdiff_le m n
      _ < (s / Real.pi) * (ε / (s / Real.pi)) := by
          refine mul_lt_mul_of_pos_left ?_ hCpos
          simpa [dist_eq_norm] using hN m hm n hn
      _ = ε := mul_div_cancel₀ ε hCpos.ne'
  obtain ⟨v, hvLim⟩ := cauchySeq_tendsto_of_complete hvCauchy
  -- Since `(vSeq n).toLp → v` and `(vSeq n).grad → g`, the closedness of `H1Space.toProd` yields `g ∈ ∇H¹(Q)`.
  have hprodLim : Tendsto (fun n => H1Space.toProd (vSeq n)) atTop
      (𝓝 (WithLp.toLp 2 (v, g))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_lim : Tendsto (fun n => ‖H1Space.toProd (vSeq n) - WithLp.toLp 2 (v, g)‖ ^ 2) atTop (𝓝 0) := by
      have heq : (fun n => ‖H1Space.toProd (vSeq n) - WithLp.toLp 2 (v, g)‖ ^ 2) =
          fun n => ‖(vSeq n).toLp - v‖ ^ 2 + ‖gSeq n - g‖ ^ 2 := by
        ext n
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp [H1Space.toProd, hvGrad n]
      rw [heq]
      have h1 : Tendsto (fun n => ‖(vSeq n).toLp - v‖ ^ 2) atTop (𝓝 0) := by
        simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hvLim).pow 2
      have h2 : Tendsto (fun n => ‖gSeq n - g‖ ^ 2) atTop (𝓝 0) := by
        simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hlim).pow 2
      simpa using h1.add h2
    have hrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    rw [Real.sqrt_zero] at hrt
    refine hrt.congr fun n => ?_
    exact Real.sqrt_sq (norm_nonneg _)
  have hmemRange : WithLp.toLp 2 (v, g) ∈ Set.range (H1Space.toProd (Ω := Q)) :=
    (H1Space.isClosed_range_toProd Q).mem_of_tendsto hprodLim
      (Eventually.of_forall fun n => ⟨vSeq n, rfl⟩)
  rcases hmemRange with ⟨u, hu⟩
  refine ⟨u, ?_⟩
  have := congrArg (fun z => (WithLp.ofLp z).2) hu
  exact this

/-- `gradSubspaceOn (openCubeD c s)` admits a Hilbert-space orthogonal projection. -/
lemma hasOrthogonalProjection_gradSubspaceOn_openCubeD {d : ℕ} (c : Vec d) {s : ℝ} (hs : 0 < s) :
    (gradSubspaceOn (openCubeD c s)).HasOrthogonalProjection := by
  have : CompleteSpace (gradSubspaceOn (openCubeD c s)) :=
    (isClosed_gradSubspaceOn_openCubeD c hs).completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-! ### Section 2: Orthogonal Helmholtz Projections `gradProjCube` (`P_{∇,Q}`) and `divFreeProjCube` (`P'_Q`) -/

/-- Orthogonal projection `P_{∇,Q} : L²(Q; ℂ^d) →L[ℂ] L²(Q; ℂ^d)` onto the gradient subspace
`∇ H¹(Q)` for an open cube `Q = openCubeD c s` (`s > 0`). -/
noncomputable def gradProjCube {d : ℕ} (c : Vec d) {s : ℝ} (hs : 0 < s) :
    VecFieldL2 (openCubeD c s) →L[ℂ] VecFieldL2 (openCubeD c s) :=
  letI := hasOrthogonalProjection_gradSubspaceOn_openCubeD c hs
  (gradSubspaceOn (openCubeD c s)).starProjection

/-- Orthogonal divergence-free (zero normal flux) projection
`P'_Q = 1 - P_{∇,Q} : L²(Q; ℂ^d) →L[ℂ] L²(Q; ℂ^d)` onto `(∇ H¹(Q))ᗮ`. -/
noncomputable def divFreeProjCube {d : ℕ} (c : Vec d) {s : ℝ} (hs : 0 < s) :
    VecFieldL2 (openCubeD c s) →L[ℂ] VecFieldL2 (openCubeD c s) :=
  letI := hasOrthogonalProjection_gradSubspaceOn_openCubeD c hs
  (gradSubspaceOn (openCubeD c s))ᗮ.starProjection

lemma divFreeProjCube_eq_one_sub {d : ℕ} (c : Vec d) {s : ℝ} (hs : 0 < s) :
    divFreeProjCube c hs = 1 - gradProjCube c hs := by
  have := hasOrthogonalProjection_gradSubspaceOn_openCubeD c hs
  exact Submodule.starProjection_orthogonal' (gradSubspaceOn (openCubeD c s))

lemma divFreeProjCube_apply {d : ℕ} (c : Vec d) {s : ℝ} (hs : 0 < s)
    (a : VecFieldL2 (openCubeD c s)) :
    divFreeProjCube c hs a = a - gradProjCube c hs a := by
  rw [divFreeProjCube_eq_one_sub]; rfl

lemma gradProjCube_add_divFreeProjCube {d : ℕ} (c : Vec d) {s : ℝ} (hs : 0 < s)
    (a : VecFieldL2 (openCubeD c s)) :
    gradProjCube c hs a + divFreeProjCube c hs a = a := by
  rw [divFreeProjCube_apply, add_sub_cancel]

lemma gradProjCube_mem {d : ℕ} (c : Vec d) {s : ℝ} (hs : 0 < s)
    (a : VecFieldL2 (openCubeD c s)) :
    gradProjCube c hs a ∈ gradSubspaceOn (openCubeD c s) := by
  have := hasOrthogonalProjection_gradSubspaceOn_openCubeD c hs
  exact Submodule.starProjection_apply_mem _ a

lemma divFreeProjCube_mem_orthogonal {d : ℕ} (c : Vec d) {s : ℝ} (hs : 0 < s)
    (a : VecFieldL2 (openCubeD c s)) :
    divFreeProjCube c hs a ∈ (gradSubspaceOn (openCubeD c s))ᗮ := by
  have := hasOrthogonalProjection_gradSubspaceOn_openCubeD c hs
  exact Submodule.starProjection_apply_mem _ a

/-- Weak divergence-free and zero-normal-flux orthogonality:
`⟪P'_Q a, u.grad⟫_ℂ = 0` for every `u ∈ H¹(openCubeD c s)`. -/
theorem inner_divFreeProjCube_grad {d : ℕ} (c : Vec d) {s : ℝ} (hs : 0 < s)
    (a : VecFieldL2 (openCubeD c s)) (u : H1Space (openCubeD c s)) :
    ⟪divFreeProjCube c hs a, u.grad⟫_ℂ = 0 := by
  have hmem : divFreeProjCube c hs a ∈ (gradSubspaceOn (openCubeD c s))ᗮ :=
    divFreeProjCube_mem_orthogonal c hs a
  exact inner_eq_zero_symm.mp (hmem u.grad ⟨u, rfl⟩)

/-- Integral form of weak divergence-free and zero-normal-flux orthogonality. -/
theorem integral_inner_divFreeProjCube_grad {d : ℕ} (c : Vec d) {s : ℝ} (hs : 0 < s)
    (a : VecFieldL2 (openCubeD c s)) {u : Vec d → ℂ} {g : Vec d → VecC d}
    (hu : HasWeakGradOn (openCubeD c s) u g) :
    ∫ x in openCubeD c s, ⟪(divFreeProjCube c hs a : Vec d → VecC d) x, g x⟫_ℂ = 0 := by
  let uH : H1Space (openCubeD c s) :=
    { toLp := hu.1.toLp u
      grad := hu.2.1.toLp g
      hasWeakGrad := hu.congr_ae hu.1.coeFn_toLp.symm hu.2.1.coeFn_toLp.symm }
  have h0 := inner_divFreeProjCube_grad c hs a uH
  rw [L2.inner_def] at h0
  rw [← h0]
  refine integral_congr_ae ?_
  filter_upwards [hu.2.1.coeFn_toLp] with x hx
  simp only [uH, hx]

/-- Pythagorean energy splitting `‖a‖² = ‖P_{∇,Q} a‖² + ‖P'_Q a‖²`. -/
theorem pythagoras_helmholtzCube {d : ℕ} (c : Vec d) {s : ℝ} (hs : 0 < s)
    (a : VecFieldL2 (openCubeD c s)) :
    ‖a‖ ^ 2 = ‖gradProjCube c hs a‖ ^ 2 + ‖divFreeProjCube c hs a‖ ^ 2 := by
  have horth : ⟪gradProjCube c hs a, divFreeProjCube c hs a⟫_ℂ = 0 := by
    have hmem1 := gradProjCube_mem c hs a
    have hmem2 := divFreeProjCube_mem_orthogonal c hs a
    exact hmem2 (gradProjCube c hs a) hmem1
  have hadd := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (gradProjCube c hs a) (divFreeProjCube c hs a) horth
  simp_rw [← sq] at hadd
  rwa [gradProjCube_add_divFreeProjCube] at hadd

lemma norm_gradProjCube_le {d : ℕ} (c : Vec d) {s : ℝ} (hs : 0 < s)
    (a : VecFieldL2 (openCubeD c s)) :
    ‖gradProjCube c hs a‖ ≤ ‖a‖ := by
  have h := pythagoras_helmholtzCube c hs a
  have hsq : ‖gradProjCube c hs a‖ ^ 2 ≤ ‖a‖ ^ 2 := by nlinarith [sq_nonneg ‖divFreeProjCube c hs a‖]
  nlinarith [norm_nonneg a, norm_nonneg (gradProjCube c hs a)]

lemma norm_divFreeProjCube_le {d : ℕ} (c : Vec d) {s : ℝ} (hs : 0 < s)
    (a : VecFieldL2 (openCubeD c s)) :
    ‖divFreeProjCube c hs a‖ ≤ ‖a‖ := by
  have h := pythagoras_helmholtzCube c hs a
  have hsq : ‖divFreeProjCube c hs a‖ ^ 2 ≤ ‖a‖ ^ 2 := by nlinarith [sq_nonneg ‖gradProjCube c hs a‖]
  nlinarith [norm_nonneg a, norm_nonneg (divFreeProjCube c hs a)]

/-- Gauge invariance of `P'_Q`: subtracting any `u.grad` leaves `divFreeProjCube` unchanged. -/
theorem divFreeProjCube_gauge_invariant {d : ℕ} (c : Vec d) {s : ℝ} (hs : 0 < s)
    (a : VecFieldL2 (openCubeD c s)) (u : H1Space (openCubeD c s)) :
    divFreeProjCube c hs (a - u.grad) = divFreeProjCube c hs a := by
  rw [map_sub]
  have hzero : divFreeProjCube c hs u.grad = 0 := by
    rw [divFreeProjCube_apply]
    have hself : gradProjCube c hs u.grad = u.grad := by
      have := hasOrthogonalProjection_gradSubspaceOn_openCubeD c hs
      unfold gradProjCube
      exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero
        (K := gradSubspaceOn (openCubeD c s)) ⟨u, rfl⟩ (by simp)
    rw [hself, sub_self]
  rw [hzero, sub_zero]

/-- Variational minimality: `‖P'_Q a‖² ≤ ‖a - u.grad‖²` for every `u ∈ H¹(Q)`. -/
theorem divFreeProjCube_norm_sq_le_sub_grad {d : ℕ} (c : Vec d) {s : ℝ} (hs : 0 < s)
    (a : VecFieldL2 (openCubeD c s)) (u : H1Space (openCubeD c s)) :
    ‖divFreeProjCube c hs a‖ ^ 2 ≤ ‖a - u.grad‖ ^ 2 := by
  rw [← divFreeProjCube_gauge_invariant c hs a u]
  have h := pythagoras_helmholtzCube c hs (a - u.grad)
  nlinarith [sq_nonneg ‖gradProjCube c hs (a - u.grad)‖]

/-- Exact infimum characterization `‖P'_Q a‖ = ⨅ g : ∇H¹(Q), ‖a - g‖`. -/
theorem norm_divFreeProjCube_eq_iInf {d : ℕ} (c : Vec d) {s : ℝ} (hs : 0 < s)
    (a : VecFieldL2 (openCubeD c s)) :
    ‖divFreeProjCube c hs a‖ = ⨅ g : gradSubspaceOn (openCubeD c s), ‖a - (g : VecFieldL2 (openCubeD c s))‖ := by
  have := hasOrthogonalProjection_gradSubspaceOn_openCubeD c hs
  rw [divFreeProjCube_apply]
  exact Submodule.starProjection_minimal a

/-- Existence of a zero-mean gauge potential `χ ∈ H¹(openCubeD c s)` with `∇χ = P_{∇,Q} a`
and Poincaré bound `‖χ‖_{L²(Q)} ≤ (s / π) ‖P_{∇,Q} a‖`. -/
theorem exists_zeroMean_gauge_potential_openCubeD {d : ℕ} (c : Vec d) {s : ℝ} (hs : 0 < s)
    (a : VecFieldL2 (openCubeD c s)) :
    ∃ χ : H1Space (openCubeD c s),
      χ.grad = gradProjCube c hs a ∧
      (∫ x in openCubeD c s, (χ.toLp : Vec d → ℂ) x = 0) ∧
      ‖χ.toLp‖ ≤ (s / Real.pi) * ‖gradProjCube c hs a‖ := by
  rcases gradProjCube_mem c hs a with ⟨u, hu⟩
  have hu' : u.grad = gradProjCube c hs a := hu
  refine ⟨zeroMeanShiftCube c hs u, ?_, zeroMeanShiftCube_integral_eq_zero c hs u, ?_⟩
  · rw [zeroMeanShiftCube_grad, hu']
  · rw [← hu']; exact norm_zeroMeanShiftCube_le c hs u

/-- 3D Sobolev–Poincaré `L⁶` bound on the zero-mean gauge potential `χ ∈ H¹(openCube c s)`. -/
theorem exists_zeroMean_gauge_potential_L6_openCube (c : Vec3) {s : ℝ} (hs : 0 < s)
    (a : VecFieldL2 (openCube c s)) :
    ∃ χ : H1Space (openCube c s),
      χ.grad = gradProjCube c hs a ∧
      (∫ x in openCube c s, (χ.toLp : Vec3 → ℂ) x = 0) ∧
      MemLp (χ.toLp : Vec3 → ℂ) 6 (volume.restrict (openCube c s)) ∧
      (∫ x in openCube c s, ‖(χ.toLp : Vec3 → ℂ) x‖ ^ 6) ^ ((1 : ℝ) / 6) ≤
        cubeSobolevPoincareConst * ‖gradProjCube c hs a‖ := by
  obtain ⟨χ, hgrad, hmean, _⟩ := exists_zeroMean_gauge_potential_openCubeD c hs a
  have hmean' : ∫ x in openCube c s, (χ.toLp : Vec3 → ℂ) x = 0 := hmean
  have hsp := sobolev_poincare_openCube hs χ.hasWeakGrad
  dsimp only at hsp
  rw [hmean', smul_zero] at hsp
  simp_rw [sub_zero] at hsp
  refine ⟨χ, hgrad, hmean, hsp.1, ?_⟩
  have hgnorm : Real.sqrt (∫ x in openCubeD c s, ‖(χ.grad : Vec3 → Vec3C) x‖ ^ 2) =
      ‖gradProjCube c hs a‖ := by
    rw [← norm_sq_Lp_eq_setIntegral χ.grad, Real.sqrt_sq (norm_nonneg _), hgrad]
  change (∫ x in openCubeD c s, ‖(χ.toLp : Vec3 → ℂ) x‖ ^ 6) ^ ((1 : ℝ) / 6) ≤
    cubeSobolevPoincareConst * ‖gradProjCube c hs a‖
  rw [← hgnorm]
  exact hsp.2

/-! ### Section 3: Complex Conjugation Symmetry and Real Helmholtz Decomposition on Cubes -/

/-- Coordinatewise complex conjugation on `VecC d`. -/
noncomputable def conjVecC {d : ℕ} (v : VecC d) : VecC d :=
  (WithLp.equiv 2 (Fin d → ℂ)).symm fun i => starRingEnd ℂ (v i)

@[simp] lemma conjVecC_apply {d : ℕ} (v : VecC d) (i : Fin d) :
    conjVecC v i = starRingEnd ℂ (v i) := rfl

lemma conjVecC_involutive {d : ℕ} (v : VecC d) : conjVecC (conjVecC v) = v := by
  ext i; simp

lemma conjVecC_add {d : ℕ} (u v : VecC d) : conjVecC (u + v) = conjVecC u + conjVecC v := by
  ext i; simp

lemma conjVecC_smul {d : ℕ} (c : ℂ) (v : VecC d) :
    conjVecC (c • v) = starRingEnd ℂ c • conjVecC v := by
  ext i; simp

lemma norm_conjVecC {d : ℕ} (v : VecC d) : ‖conjVecC v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_vecC, norm_sq_vecC]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

lemma inner_conjVecC {d : ℕ} (u v : VecC d) :
    ⟪conjVecC u, conjVecC v⟫_ℂ = starRingEnd ℂ ⟪u, v⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, map_sum, map_mul, conjVecC_apply]
  refine Finset.sum_congr rfl fun i _ => by simp

lemma continuous_conjVecC (d : ℕ) : Continuous (conjVecC (d := d)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d => ℂ)).comp ?_
  refine continuous_pi fun i => ?_
  exact Complex.continuous_conj.comp (EuclideanSpace.proj (𝕜 := ℂ) i).continuous

/-- Complex conjugation preserves `HasWeakGradOn`. -/
theorem hasWeakGradOn_conj {d : ℕ} {Ω : Set (Vec d)} {u : Vec d → ℂ} {g : Vec d → VecC d}
    (h : HasWeakGradOn Ω u g) :
    HasWeakGradOn Ω (fun x => starRingEnd ℂ (u x)) (fun x => conjVecC (g x)) := by
  refine ⟨?_, ?_, fun φ hφ hc hsupp i => ?_⟩
  · refine MemLp.of_le_mul h.1 (Complex.continuous_conj.comp_aestronglyMeasurable h.1.aestronglyMeasurable) (c := 1) ?_
    exact Eventually.of_forall fun x => by simp
  · refine MemLp.of_le_mul h.2.1 ((continuous_conjVecC d).comp_aestronglyMeasurable h.2.1.aestronglyMeasurable) (c := 1) ?_
    exact Eventually.of_forall fun x => by simp [norm_conjVecC]
  · have hstep := congrArg (starRingEnd ℂ) (h.2.2 φ hφ hc hsupp i)
    rw [map_neg] at hstep
    have hL : starRingEnd ℂ (∫ x in Ω, (fderiv ℝ φ x (stdBasis i) : ℂ) * u x) =
        ∫ x in Ω, (fderiv ℝ φ x (stdBasis i) : ℂ) * starRingEnd ℂ (u x) := by
      rw [← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp
    have hR : starRingEnd ℂ (∫ x in Ω, (φ x : ℂ) * g x i) =
        ∫ x in Ω, (φ x : ℂ) * conjVecC (g x) i := by
      rw [← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp
    rw [hL, hR] at hstep
    exact hstep

/-- Antilinear isometric conjugation on `VecFieldL2 Ω`. -/
noncomputable def conjVecFieldL2 {d : ℕ} {Ω : Set (Vec d)} (a : VecFieldL2 Ω) : VecFieldL2 Ω :=
  (MemLp.of_le_mul (Lp.memLp a)
    ((continuous_conjVecC d).comp_aestronglyMeasurable (Lp.memLp a).aestronglyMeasurable)
    (c := 1) (Eventually.of_forall fun x => by simp [norm_conjVecC])).toLp (fun x => conjVecC (a x))

lemma conjVecFieldL2_coeFn {d : ℕ} {Ω : Set (Vec d)} (a : VecFieldL2 Ω) :
    (conjVecFieldL2 a : Vec d → VecC d) =ᵐ[volume.restrict Ω] fun x => conjVecC (a x) :=
  MemLp.coeFn_toLp _

lemma conjVecFieldL2_involutive {d : ℕ} {Ω : Set (Vec d)} (a : VecFieldL2 Ω) :
    conjVecFieldL2 (conjVecFieldL2 a) = a := by
  apply Lp.ext
  filter_upwards [conjVecFieldL2_coeFn (conjVecFieldL2 a), conjVecFieldL2_coeFn a] with x hx1 hx2
  rw [hx1, hx2, conjVecC_involutive]

lemma conjVecFieldL2_sub {d : ℕ} {Ω : Set (Vec d)} (a b : VecFieldL2 Ω) :
    conjVecFieldL2 (a - b) = conjVecFieldL2 a - conjVecFieldL2 b := by
  apply Lp.ext
  filter_upwards [conjVecFieldL2_coeFn (a - b), Lp.coeFn_sub a b,
    Lp.coeFn_sub (conjVecFieldL2 a) (conjVecFieldL2 b),
    conjVecFieldL2_coeFn a, conjVecFieldL2_coeFn b] with x h1 h2 h3 ha hb
  rw [h1, h2, h3, Pi.sub_apply, Pi.sub_apply, ha, hb]
  ext i; simp

lemma inner_conjVecFieldL2 {d : ℕ} {Ω : Set (Vec d)} (a b : VecFieldL2 Ω) :
    ⟪conjVecFieldL2 a, conjVecFieldL2 b⟫_ℂ = starRingEnd ℂ ⟪a, b⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [conjVecFieldL2_coeFn a, conjVecFieldL2_coeFn b] with x ha hb
  rw [ha, hb, inner_conjVecC]

lemma conjVecFieldL2_mem_gradSubspaceOn {d : ℕ} {Ω : Set (Vec d)} {g : VecFieldL2 Ω}
    (hg : g ∈ gradSubspaceOn Ω) :
    conjVecFieldL2 g ∈ gradSubspaceOn Ω := by
  rcases hg with ⟨u, rfl⟩
  have hconj := hasWeakGradOn_conj u.hasWeakGrad
  refine ⟨{
    toLp := hconj.1.toLp _
    grad := conjVecFieldL2 u.grad
    hasWeakGrad := hconj.congr_ae hconj.1.coeFn_toLp.symm (conjVecFieldL2_coeFn u.grad).symm }, rfl⟩

/-- `gradProjCube` commutes with complex conjugation. -/
theorem gradProjCube_conj {d : ℕ} (c : Vec d) {s : ℝ} (hs : 0 < s)
    (a : VecFieldL2 (openCubeD c s)) :
    gradProjCube c hs (conjVecFieldL2 a) = conjVecFieldL2 (gradProjCube c hs a) := by
  have := hasOrthogonalProjection_gradSubspaceOn_openCubeD c hs
  unfold gradProjCube
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (K := gradSubspaceOn (openCubeD c s))
    (conjVecFieldL2_mem_gradSubspaceOn (gradProjCube_mem c hs a)) fun w hw => ?_
  have hw_conj : conjVecFieldL2 w ∈ gradSubspaceOn (openCubeD c s) :=
    conjVecFieldL2_mem_gradSubspaceOn hw
  rw [← conjVecFieldL2_sub, ← conjVecFieldL2_involutive w, inner_conjVecFieldL2]
  have h0 : ⟪a - (gradSubspaceOn (openCubeD c s)).starProjection a, conjVecFieldL2 w⟫_ℂ = 0 :=
    Submodule.starProjection_inner_eq_zero a (conjVecFieldL2 w) hw_conj
  rw [h0, map_zero]

/-- `divFreeProjCube` commutes with complex conjugation. -/
theorem divFreeProjCube_conj {d : ℕ} (c : Vec d) {s : ℝ} (hs : 0 < s)
    (a : VecFieldL2 (openCubeD c s)) :
    divFreeProjCube c hs (conjVecFieldL2 a) = conjVecFieldL2 (divFreeProjCube c hs a) := by
  rw [divFreeProjCube_apply, divFreeProjCube_apply, gradProjCube_conj, conjVecFieldL2_sub]

/-- A real vector field `a` (`conjVecFieldL2 a = a`) has real projections `P_{∇,Q} a` and `P'_Q a`. -/
lemma isReal_gradProjCube_of_conj_eq {d : ℕ} (c : Vec d) {s : ℝ} (hs : 0 < s)
    {a : VecFieldL2 (openCubeD c s)} (ha : conjVecFieldL2 a = a) :
    conjVecFieldL2 (gradProjCube c hs a) = gradProjCube c hs a := by
  rw [← gradProjCube_conj, ha]

lemma isReal_divFreeProjCube_of_conj_eq {d : ℕ} (c : Vec d) {s : ℝ} (hs : 0 < s)
    {a : VecFieldL2 (openCubeD c s)} (ha : conjVecFieldL2 a = a) :
    conjVecFieldL2 (divFreeProjCube c hs a) = divFreeProjCube c hs a := by
  rw [← divFreeProjCube_conj, ha]

/-- Extract the real part of a complex vector in `VecC d`. -/
noncomputable def reVecC {d : ℕ} (v : VecC d) : Vec d :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i => (v i).re

@[simp] lemma reVecC_apply {d : ℕ} (v : VecC d) (i : Fin d) : reVecC v i = (v i).re := rfl

lemma continuous_reVecC (d : ℕ) : Continuous (reVecC (d := d)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp ?_
  refine continuous_pi fun i => ?_
  exact Complex.continuous_re.comp (EuclideanSpace.proj (𝕜 := ℂ) i).continuous

lemma norm_reVecC_le {d : ℕ} (v : VecC d) : ‖reVecC v‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_vec, norm_sq_vecC]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [reVecC_apply]
  have h := Complex.abs_re_le_norm (v i)
  nlinarith [sq_abs (v i).re, abs_nonneg (v i).re, norm_nonneg (v i)]

lemma vecToComplex_reVecC_of_conj_eq {d : ℕ} {v : VecC d} (hv : conjVecC v = v) :
    vecToComplex d (reVecC v) = v := by
  ext i
  have hi : starRingEnd ℂ (v i) = v i := congrArg (fun w : VecC d => w i) hv
  rw [vecToComplex_apply, reVecC_apply]
  exact Complex.conj_eq_iff_re.mp hi

/-- **Real Helmholtz / Gauge Decomposition on an Open Cube `openCube c s`**:
Every real vector field `a ∈ L²(openCube c s; ℝ³)` decomposes as `a = a' + ∇χ` a.e. on `Q`
with real `χ ∈ H¹(Q)` (zero mean), real `gχ = ∇χ ∈ L²(Q; ℝ³)`, and real `a' ∈ L²(Q; ℝ³)`
orthogonal to all `H¹(Q)` gradients, satisfying the exact Pythagorean identity
`∫_Q ‖a‖² = ∫_Q ‖a'‖² + ∫_Q ‖gχ‖²` and `∫_Q ‖a'‖² = ‖P'_Q a‖²`. -/
theorem exists_real_helmholtz_openCube (c : Vec3) {s : ℝ} (hs : 0 < s)
    {a : Vec3 → Vec3} (ha : MemLp a 2 (volume.restrict (openCube c s))) :
    ∃ (χ : Vec3 → ℝ) (gχ a' : Vec3 → Vec3),
      MemLp a' 2 (volume.restrict (openCube c s)) ∧
      MemLp gχ 2 (volume.restrict (openCube c s)) ∧
      HasWeakGradOn (openCube c s) (fun x => (χ x : ℂ)) (fun x => vecToComplex 3 (gχ x)) ∧
      (∫ x in openCube c s, χ x = 0) ∧
      (a =ᵐ[volume.restrict (openCube c s)] fun x => a' x + gχ x) ∧
      (∀ {u : Vec3 → ℂ} {gu : Vec3 → Vec3C},
        HasWeakGradOn (openCube c s) u gu →
        ∫ x in openCube c s, ∑ i : Fin 3, (a' x i : ℂ) * gu x i = 0) ∧
      (∫ x in openCube c s, ‖a x‖ ^ 2 =
        (∫ x in openCube c s, ‖a' x‖ ^ 2) + ∫ x in openCube c s, ‖gχ x‖ ^ 2) := by
  let Q := openCubeD c s
  have haC_mem : MemLp (fun x => vecToComplex 3 (a x)) 2 (volume.restrict Q) :=
    MemLp.of_le_mul ha ((vecToComplex 3).continuous.comp_aestronglyMeasurable ha.aestronglyMeasurable) (c := 1)
      (Eventually.of_forall fun x => by simp [(vecToComplex 3).norm_map])
  let aL2 : VecFieldL2 Q := haC_mem.toLp _
  have haL2_conj : conjVecFieldL2 aL2 = aL2 := by
    apply Lp.ext
    filter_upwards [conjVecFieldL2_coeFn aL2, haC_mem.coeFn_toLp] with x h1 h2
    rw [h1, h2]
    ext i; simp
  obtain ⟨χC, hχC_grad, hχC_mean, _⟩ := exists_zeroMean_gauge_potential_openCubeD c hs aL2
  let a'L2 : VecFieldL2 Q := divFreeProjCube c hs aL2
  have hgrad_real : conjVecFieldL2 χC.grad = χC.grad := by
    rw [hχC_grad]; exact isReal_gradProjCube_of_conj_eq c hs haL2_conj
  have ha'_real : conjVecFieldL2 a'L2 = a'L2 := isReal_divFreeProjCube_of_conj_eq c hs haL2_conj
  let χ : Vec3 → ℝ := fun x => ((χC.toLp : Vec3 → ℂ) x).re
  let gχ : Vec3 → Vec3 := fun x => reVecC ((χC.grad : Vec3 → Vec3C) x)
  let a' : Vec3 → Vec3 := fun x => reVecC ((a'L2 : Vec3 → Vec3C) x)
  have ha'_mem : MemLp a' 2 (volume.restrict Q) :=
    MemLp.of_le_mul (Lp.memLp a'L2)
      ((continuous_reVecC 3).comp_aestronglyMeasurable (Lp.memLp a'L2).aestronglyMeasurable)
      (c := 1) (Eventually.of_forall fun x => by simpa using norm_reVecC_le _)
  have hgχ_mem : MemLp gχ 2 (volume.restrict Q) :=
    MemLp.of_le_mul (Lp.memLp χC.grad)
      ((continuous_reVecC 3).comp_aestronglyMeasurable (Lp.memLp χC.grad).aestronglyMeasurable)
      (c := 1) (Eventually.of_forall fun x => by simpa using norm_reVecC_le _)
  have hgrad_ae : (fun x => vecToComplex 3 (gχ x)) =ᵐ[volume.restrict Q] (χC.grad : Vec3 → Vec3C) := by
    have hconj_ae : (fun x => conjVecC ((χC.grad : Vec3 → Vec3C) x)) =ᵐ[volume.restrict Q]
        (χC.grad : Vec3 → Vec3C) := by
      have h1 := conjVecFieldL2_coeFn χC.grad
      rw [hgrad_real] at h1
      exact h1.symm
    filter_upwards [hconj_ae] with x hx
    exact vecToComplex_reVecC_of_conj_eq hx
  have ha'_ae : (fun x => vecToComplex 3 (a' x)) =ᵐ[volume.restrict Q] (a'L2 : Vec3 → Vec3C) := by
    have hconj_ae : (fun x => conjVecC ((a'L2 : Vec3 → Vec3C) x)) =ᵐ[volume.restrict Q]
        (a'L2 : Vec3 → Vec3C) := by
      have h1 := conjVecFieldL2_coeFn a'L2
      rw [ha'_real] at h1
      exact h1.symm
    filter_upwards [hconj_ae] with x hx
    exact vecToComplex_reVecC_of_conj_eq hx
  -- Average `χC` with its conjugate to get `HasWeakGradOn Q (↑χ) (vecToComplex 3 ∘ gχ)`.
  have hχ_wg : HasWeakGradOn Q (fun x => (χ x : ℂ)) (fun x => vecToComplex 3 (gχ x)) := by
    have havg := (χC.hasWeakGrad.add (hasWeakGradOn_conj χC.hasWeakGrad)).smul ((2 : ℂ)⁻¹)
    refine havg.congr_ae ?_ ?_
    · refine Eventually.of_forall fun x => ?_
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, χ]
      rw [Complex.add_conj]
      push_cast
      field_simp [show (2 : ℂ) ≠ 0 by norm_num]
    · filter_upwards [hgrad_ae] with x hx
      ext i
      have hi : starRingEnd ℂ ((χC.grad : Vec3 → Vec3C) x i) = (χC.grad : Vec3 → Vec3C) x i := by
        have hv : vecToComplex 3 (gχ x) i = (χC.grad : Vec3 → Vec3C) x i := congrArg (fun v => v i) hx
        rw [← hv, vecToComplex_apply, Complex.conj_ofReal]
      simp only [Pi.smul_apply, Pi.add_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
        conjVecC_apply, hi]
      rw [← congrArg (fun v => v i) hx, vecToComplex_apply]
      field_simp [show (2 : ℂ) ≠ 0 by norm_num]
      ring
  have hχ_mean : ∫ x in Q, χ x = 0 := by
    have : IsFiniteMeasure (volume.restrict Q) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact volume_openCubeD_lt_top c hs⟩
    have hre := congrArg Complex.re hχC_mean
    rw [Complex.zero_re] at hre
    have hcomm : (∫ x in Q, (χC.toLp : Vec3 → ℂ) x).re = ∫ x in Q, χ x := by
      simpa only [χ, Complex.reCLM_apply] using
        (ContinuousLinearMap.integral_comp_comm Complex.reCLM
          (memLp_one_iff_integrable.mp ((Lp.memLp χC.toLp).mono_exponent one_le_two))).symm
    rw [← hcomm]; exact hre
  have ha_split : a =ᵐ[volume.restrict Q] fun x => a' x + gχ x := by
    have hsumL2 : χC.grad + a'L2 = aL2 := by
      rw [hχC_grad]; exact gradProjCube_add_divFreeProjCube c hs aL2
    have hsum_ae : (fun x => (χC.grad : Vec3 → Vec3C) x + (a'L2 : Vec3 → Vec3C) x) =ᵐ[volume.restrict Q]
        (aL2 : Vec3 → Vec3C) := by
      have h := Lp.coeFn_add χC.grad a'L2
      rw [hsumL2] at h
      exact h.symm
    filter_upwards [haC_mem.coeFn_toLp, hsum_ae, hgrad_ae, ha'_ae] with x h1 h2 h3 h4
    ext i
    have hi : ((a x i : ℂ)) = (a' x i : ℂ) + (gχ x i : ℂ) := by
      have hpt : vecToComplex 3 (a x) = vecToComplex 3 (gχ x) + vecToComplex 3 (a' x) := by
        rw [← h1, ← h2, h3, h4]
      have := congrArg (fun v : Vec3C => v i) hpt
      simp only [vecToComplex_apply, PiLp.add_apply] at this
      rw [this]; ring
    exact Complex.ofReal_injective (by simpa only [PiLp.add_apply, Complex.ofReal_add] using hi)
  have hortho : ∀ {u : Vec3 → ℂ} {gu : Vec3 → Vec3C},
      HasWeakGradOn Q u gu → ∫ x in Q, ∑ i : Fin 3, (a' x i : ℂ) * gu x i = 0 := by
    intro u gu hu
    have h0 := integral_inner_divFreeProjCube_grad c hs aL2 hu
    rw [← h0]
    refine integral_congr_ae ?_
    filter_upwards [ha'_ae] with x hx
    rw [← hx, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ((a' x i : ℂ)) * (gu x i) = (gu x i) * starRingEnd ℂ ((vecToComplex 3 (a' x)) i)
    rw [vecToComplex_apply, Complex.conj_ofReal]; ring
  have hpyth : ∫ x in Q, ‖a x‖ ^ 2 = (∫ x in Q, ‖a' x‖ ^ 2) + ∫ x in Q, ‖gχ x‖ ^ 2 := by
    have hP := pythagoras_helmholtzCube c hs aL2
    have hLa : ‖aL2‖ ^ 2 = ∫ x in Q, ‖a x‖ ^ 2 := by
      rw [norm_sq_Lp_eq_setIntegral]
      refine integral_congr_ae ?_
      filter_upwards [haC_mem.coeFn_toLp] with x hx
      rw [hx, (vecToComplex 3).norm_map]
    have hLg : ‖gradProjCube c hs aL2‖ ^ 2 = ∫ x in Q, ‖gχ x‖ ^ 2 := by
      rw [← hχC_grad, norm_sq_Lp_eq_setIntegral]
      refine integral_congr_ae ?_
      filter_upwards [hgrad_ae] with x hx
      rw [← hx, (vecToComplex 3).norm_map]
    have hLa' : ‖divFreeProjCube c hs aL2‖ ^ 2 = ∫ x in Q, ‖a' x‖ ^ 2 := by
      change ‖a'L2‖ ^ 2 = ∫ x in Q, ‖a' x‖ ^ 2
      rw [norm_sq_Lp_eq_setIntegral]
      refine integral_congr_ae ?_
      filter_upwards [ha'_ae] with x hx
      rw [← hx, (vecToComplex 3).norm_map]
    rw [hLa, hLg, hLa'] at hP
    linarith
  exact ⟨χ, gχ, a', ha'_mem, hgχ_mem, hχ_wg, hχ_mean, ha_split, hortho, hpyth⟩

end PauliFierzUV.Foundations.Analysis.Neumann
