import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PauliFierzUV.Foundations.Analysis.Basic
import PauliFierzUV.Foundations.Analysis.Sobolev.WeakGrad
import PauliFierzUV.Foundations.Analysis.Sobolev.CubeExtension
import PauliFierzUV.Foundations.Analysis.Neumann.GaugeProjection
import PauliFierzUV.PaperI.AgmonLattice
import PauliFierzUV.PaperI.GramTrace

/-!
# Paper I, Section 6.2: Neumann Cosine & Gradient Orthonormal Basis on Cubes

Paper I is arXiv:2610.34122. This module builds the Hilbert-space and Fourier basis infrastructure
required by Corollary 6.7 (`cor:hardy`) on open cubes `Q_s = openOriginCube s = (0, s)³`:

1. **Extension-by-zero & restriction operators** (`extZeroLp`, `restrictLp`) between `L²(Q; E)` and
   `L²(ℝ³; E)`, together with Bessel's inequality for general orthonormal families
   (`orthonormal_bessel_real`, `orthonormal_bessel_ennreal`, `tsum_norm_apply_orthonormal_le_opTrace`).
2. **Neumann cosine basis `φ_n`** (`neumannCos1D`, `neumannPhi`, `neumannPhiLp`) and **normalized
   Neumann gradient basis `μ_n^{-1/2} ∇φ_n`** (`neumannEig`, `neumannGradFun`, `neumannGradLp`)
   for `n ∈ ℕ³ \ {0}` on `openOriginCube s` (`s > 0`):
   - Exact orthonormality of `neumannPhiLp hs` and `neumannGradLp hs`, pointwise bound `|φ_n(x)|² ≤ 8 / s³`.
   - Membership `neumannGradLp hs n ∈ gradSubspaceOn (openOriginCube s)`.
3. **Completeness of `neumannGradLp hs` in `gradSubspaceOn (openOriginCube s)`**:
   proved via even reflection onto `UnitAddTorus (Fin 3)`, 1D FTC on `[0, 1]` and `[1, 2]`,
   `UnitAddTorus.hasSum_sq_mFourierCoeff`, and smooth density `exists_contDiff_approx_H1_openCubeD`.
   Packages `neumannGradBasis hs : HilbertBasis {n : Fin 3 → ℕ // n ≠ 0} ℂ (gradSubspaceOn (openOriginCube s))`
   and the exact trace identity `opTrace_comp_gradProjCube_eq_tsum_neumannGrad`.
-/

noncomputable section

open MeasureTheory Real Filter Topology Set
open scoped BigOperators ENNReal NNReal InnerProductSpace ComplexConjugate ContDiff Pointwise

namespace PauliFierzUV.PaperI

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Analysis.Neumann

/-! ### Section 1: Extension-by-Zero, Restriction, and Orthonormal Bessel Inequalities -/

section ExtZeroAndBessel

private lemma memLp_extZero_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Q : Set Vec3} (hQ : MeasurableSet Q) (f : Lp E 2 (volume.restrict Q)) :
    MemLp (Q.indicator (f : Vec3 → E)) 2 (volume : Measure Vec3) :=
  (memLp_indicator_iff_restrict hQ.nullMeasurableSet).2 (Lp.memLp f)

private lemma norm_toLp_indicator_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Q : Set Vec3} (hQ : MeasurableSet Q) (f : Lp E 2 (volume.restrict Q)) :
    ‖(memLp_extZero_aux hQ f).toLp (Q.indicator (f : Vec3 → E))‖ ≤ ‖f‖ := by
  rw [Lp.norm_toLp, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne ?_
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hQ.nullMeasurableSet]

private def extZeroLpLinearMap (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Q : Set Vec3) (hQ : MeasurableSet Q) :
    Lp E 2 (volume.restrict Q) →ₗ[ℂ] Lp E 2 (volume : Measure Vec3) where
  toFun f := (memLp_extZero_aux hQ f).toLp (Q.indicator (f : Vec3 → E))
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(memLp_extZero_aux hQ (f + g)).coeFn_toLp,
      Lp.coeFn_add ((memLp_extZero_aux hQ f).toLp _) ((memLp_extZero_aux hQ g).toLp _),
      (memLp_extZero_aux hQ f).coeFn_toLp, (memLp_extZero_aux hQ g).coeFn_toLp,
      (ae_restrict_iff' hQ).1 (Lp.coeFn_add f g)] with x h1 h2 h3 h4 hadd
    rw [h1, h2, Pi.add_apply, h3, h4]
    by_cases hx : x ∈ Q
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx, hadd hx, Pi.add_apply]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, add_zero]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(memLp_extZero_aux hQ (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_extZero_aux hQ f).toLp _),
      (memLp_extZero_aux hQ f).coeFn_toLp,
      (ae_restrict_iff' hQ).1 (Lp.coeFn_smul c f)] with x h1 h2 h3 hsm
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]
    by_cases hx : x ∈ Q
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hsm hx, Pi.smul_apply]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero]

/-- Extension by zero `E_Q : L²(Q; E) →L[ℂ] L²(ℝ³; E)` for a measurable set `Q ⊆ ℝ³`. -/
def extZeroLp (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Q : Set Vec3) (hQ : MeasurableSet Q) :
    Lp E 2 (volume.restrict Q) →L[ℂ] Lp E 2 (volume : Measure Vec3) :=
  (extZeroLpLinearMap E Q hQ).mkContinuous 1 fun f => by
    change ‖(memLp_extZero_aux hQ f).toLp (Q.indicator (f : Vec3 → E))‖ ≤ 1 * ‖f‖
    rw [one_mul]
    exact norm_toLp_indicator_le hQ f

lemma extZeroLp_coeFn_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Q : Set Vec3} (hQ : MeasurableSet Q) (f : Lp E 2 (volume.restrict Q)) :
    ((extZeroLp E Q hQ f : Lp E 2 volume) : Vec3 → E) =ᵐ[volume] Q.indicator (f : Vec3 → E) :=
  (memLp_extZero_aux hQ f).coeFn_toLp

lemma norm_extZeroLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Q : Set Vec3} (hQ : MeasurableSet Q) (f : Lp E 2 (volume.restrict Q)) :
    ‖extZeroLp E Q hQ f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (extZeroLp_coeFn_ae hQ f),
    eLpNorm_indicator_eq_eLpNorm_restrict hQ.nullMeasurableSet]

lemma inner_extZeroLp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Q : Set Vec3} (hQ : MeasurableSet Q) (f g : Lp E 2 (volume.restrict Q)) :
    ⟪extZeroLp E Q hQ f, extZeroLp E Q hQ g⟫_ℂ = ⟪f, g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  have hae : (fun x : Vec3 => ⟪(extZeroLp E Q hQ f : Vec3 → E) x, (extZeroLp E Q hQ g : Vec3 → E) x⟫_ℂ) =ᵐ[volume]
      Q.indicator (fun x => ⟪(f : Vec3 → E) x, (g : Vec3 → E) x⟫_ℂ) := by
    filter_upwards [extZeroLp_coeFn_ae hQ f, extZeroLp_coeFn_ae hQ g] with x hf hg
    rw [hf, hg]
    by_cases hx : x ∈ Q <;> simp [hx]
  rw [integral_congr_ae hae, integral_indicator hQ]

private lemma memLp_restrict_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Q : Set Vec3} (f : Lp E 2 (volume : Measure Vec3)) :
    MemLp (f : Vec3 → E) 2 (volume.restrict Q) :=
  (Lp.memLp f).restrict Q

private lemma norm_toLp_restrict_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Q : Set Vec3} (f : Lp E 2 (volume : Measure Vec3)) :
    ‖(memLp_restrict_aux (Q := Q) f).toLp (f : Vec3 → E)‖ ≤ ‖f‖ := by
  rw [Lp.norm_toLp, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne ?_
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

private def restrictLpLinearMap (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Q : Set Vec3) :
    Lp E 2 (volume : Measure Vec3) →ₗ[ℂ] Lp E 2 (volume.restrict Q) where
  toFun f := (memLp_restrict_aux (Q := Q) f).toLp (f : Vec3 → E)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(memLp_restrict_aux (Q := Q) (f + g)).coeFn_toLp,
      Lp.coeFn_add ((memLp_restrict_aux (Q := Q) f).toLp _) ((memLp_restrict_aux (Q := Q) g).toLp _),
      (memLp_restrict_aux (Q := Q) f).coeFn_toLp, (memLp_restrict_aux (Q := Q) g).coeFn_toLp,
      ae_restrict_of_ae (Lp.coeFn_add f g)] with x h1 h2 h3 h4 hadd
    rw [h1, h2, Pi.add_apply, h3, h4, hadd, Pi.add_apply]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(memLp_restrict_aux (Q := Q) (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_restrict_aux (Q := Q) f).toLp _),
      (memLp_restrict_aux (Q := Q) f).coeFn_toLp,
      ae_restrict_of_ae (Lp.coeFn_smul c f)] with x h1 h2 h3 hsm
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, hsm, Pi.smul_apply]

/-- Restriction operator `R_Q : L²(ℝ³; E) →L[ℂ] L²(Q; E)` for a measurable set `Q ⊆ ℝ³`. -/
def restrictLp (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Q : Set Vec3) (_hQ : MeasurableSet Q) :
    Lp E 2 (volume : Measure Vec3) →L[ℂ] Lp E 2 (volume.restrict Q) :=
  (restrictLpLinearMap E Q).mkContinuous 1 fun f => by
    change ‖(memLp_restrict_aux (Q := Q) f).toLp (f : Vec3 → E)‖ ≤ 1 * ‖f‖
    rw [one_mul]
    exact norm_toLp_restrict_le f

lemma restrictLp_coeFn_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Q : Set Vec3} (hQ : MeasurableSet Q) (f : Lp E 2 (volume : Measure Vec3)) :
    ((restrictLp E Q hQ f : Lp E 2 (volume.restrict Q)) : Vec3 → E) =ᵐ[volume.restrict Q] (f : Vec3 → E) :=
  (memLp_restrict_aux (Q := Q) f).coeFn_toLp

lemma extZeroLp_adjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {Q : Set Vec3} (hQ : MeasurableSet Q) :
    (extZeroLp E Q hQ).adjoint = restrictLp E Q hQ := by
  ext1 g
  apply ext_inner_left ℂ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, L2.inner_def]
  have hae : (fun x : Vec3 => ⟪(extZeroLp E Q hQ f : Vec3 → E) x, (g : Vec3 → E) x⟫_ℂ) =ᵐ[volume]
      Q.indicator (fun x => ⟪(f : Vec3 → E) x, (g : Vec3 → E) x⟫_ℂ) := by
    filter_upwards [extZeroLp_coeFn_ae hQ f] with x hf
    rw [hf]
    by_cases hx : x ∈ Q <;> simp [hx]
  rw [integral_congr_ae hae, integral_indicator hQ]
  refine integral_congr_ae ?_
  filter_upwards [restrictLp_coeFn_ae hQ g] with x hx
  rw [hx]

lemma restrictLp_adjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {Q : Set Vec3} (hQ : MeasurableSet Q) :
    (restrictLp E Q hQ).adjoint = extZeroLp E Q hQ := by
  rw [← extZeroLp_adjoint hQ, ContinuousLinearMap.adjoint_adjoint]

lemma restrictLp_comp_extZeroLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Q : Set Vec3} (hQ : MeasurableSet Q) :
    (restrictLp E Q hQ).comp (extZeroLp E Q hQ) = 1 := by
  ext1 f
  apply Lp.ext
  filter_upwards [restrictLp_coeFn_ae hQ (extZeroLp E Q hQ f),
    ae_restrict_of_ae (extZeroLp_coeFn_ae hQ f), ae_restrict_mem hQ] with x h1 h2 hx
  rw [ContinuousLinearMap.comp_apply, one_apply_eq_self, h1, h2, Set.indicator_of_mem hx]

lemma extZeroLp_comp_restrictLp_vec3C {Q : Set Vec3} (hQ : MeasurableSet Q) :
    (extZeroLp Vec3C Q hQ).comp (restrictLp Vec3C Q hQ) = indicatorMulOp Q hQ := by
  ext1 f
  apply Lp.ext
  filter_upwards [extZeroLp_coeFn_ae hQ (restrictLp Vec3C Q hQ f),
    (ae_restrict_iff' hQ).1 (restrictLp_coeFn_ae hQ f), indicatorMulOp_coeFn_ae hQ f] with x h1 h2 h3
  rw [ContinuousLinearMap.comp_apply, h1, h3]
  by_cases hx : x ∈ Q
  · simp [hx, h2 hx]
  · simp [hx]

/-- **Finite Bessel inequality** for any orthonormal family `v : ι → H` in a complex Hilbert space. -/
lemma orthonormal_finset_bessel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} [DecidableEq ι] {v : ι → H} (hv : Orthonormal ℂ v) (s : Finset ι) (x : H) :
    ∑ i ∈ s, ‖⟪v i, x⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  let p : H := ∑ i ∈ s, ⟪v i, x⟫_ℂ • v i
  have h0 : (0 : ℝ) ≤ ‖x - p‖ ^ 2 := sq_nonneg _
  have hnorm_sub : ‖x - p‖ ^ 2 = ‖x‖ ^ 2 - 2 * (⟪p, x⟫_ℂ).re + ‖p‖ ^ 2 := by
    have h := norm_sub_sq (𝕜 := ℂ) x p
    have hre : (⟪x, p⟫_ℂ).re = (⟪p, x⟫_ℂ).re := by rw [← inner_conj_symm, Complex.conj_re]
    simpa [RCLike.re_to_complex, hre] using h
  have hpx : ⟪p, x⟫_ℂ = ∑ i ∈ s, ((‖⟪v i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [p]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, Complex.conj_mul', Complex.ofReal_pow]
  have hpp : ⟪p, p⟫_ℂ = ∑ i ∈ s, ((‖⟪v i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [p]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_smul_left, inner_sum, Finset.sum_eq_single i]
    · have hvv : ⟪v i, v i⟫_ℂ = 1 := by simpa using (orthonormal_iff_ite.1 hv) i i
      rw [inner_smul_right, hvv, mul_one, Complex.conj_mul', Complex.ofReal_pow]
    · intro j _ hji; rw [inner_smul_right, hv.2 hji.symm, mul_zero]
    · intro hni; exact (hni hi).elim
  have hpx_re : (⟪p, x⟫_ℂ).re = ∑ i ∈ s, ‖⟪v i, x⟫_ℂ‖ ^ 2 := by
    rw [hpx, Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ => Complex.ofReal_re _
  have hpp_re : ‖p‖ ^ 2 = ∑ i ∈ s, ‖⟪v i, x⟫_ℂ‖ ^ 2 := by
    have h1 : ‖p‖ ^ 2 = (⟪p, p⟫_ℂ).re := by
      simpa [RCLike.re_to_complex] using (inner_self_eq_norm_sq (𝕜 := ℂ) p).symm
    rw [h1, hpp, Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ => Complex.ofReal_re _
  linarith

/-- **Bessel's inequality in `ℝ≥0∞`** for any orthonormal family `v : ι → H`. -/
lemma orthonormal_bessel_ennreal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} {v : ι → H} (hv : Orthonormal ℂ v) (x : H) :
    ∑' i : ι, ENNReal.ofReal (‖⟪v i, x⟫_ℂ‖ ^ 2) ≤ ENNReal.ofReal (‖x‖ ^ 2) := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  exact ENNReal.ofReal_le_ofReal (orthonormal_finset_bessel hv s x)

/-- **Bessel's inequality in `ℝ`** for any orthonormal family `v : ι → H`. -/
lemma orthonormal_bessel_real {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} {v : ι → H} (hv : Orthonormal ℂ v) (x : H) :
    Summable (fun i : ι => ‖⟪v i, x⟫_ℂ‖ ^ 2) ∧ ∑' i : ι, ‖⟪v i, x⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  classical
  have hsum : Summable (fun i : ι => ‖⟪v i, x⟫_ℂ‖ ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) fun s => orthonormal_finset_bessel hv s x
  exact ⟨hsum, hsum.tsum_le_of_sum_le fun s => orthonormal_finset_bessel hv s x⟩

/-- **Bessel trace domination**: for any bounded operator `T : H₁ →L[ℂ] H₂`, any orthonormal family
`v : ι₁ → H₁`, and any Hilbert basis `b : HilbertBasis ι₂ ℂ H₂`,
`∑'_i ‖T (v i)‖² ≤ ∑'_m ‖T^* (b m)‖²`. -/
lemma tsum_norm_apply_orthonormal_le_opTrace {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {ι₁ ι₂ : Type*} {v : ι₁ → H₁} (hv : Orthonormal ℂ v)
    (b : HilbertBasis ι₂ ℂ H₂) (T : H₁ →L[ℂ] H₂) :
    ∑' i : ι₁, ENNReal.ofReal (‖T (v i)‖ ^ 2) ≤ ∑' m : ι₂, ENNReal.ofReal (‖T.adjoint (b m)‖ ^ 2) := by
  have hpar : ∀ i : ι₁, ENNReal.ofReal (‖T (v i)‖ ^ 2) =
      ∑' m : ι₂, ENNReal.ofReal (‖⟪b m, T (v i)⟫_ℂ‖ ^ 2) := fun i => by
    rw [← parseval_ennreal b (T (v i))]
  simp_rw [hpar]
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun m => ?_
  have hrew : ∀ i : ι₁, ‖⟪b m, T (v i)⟫_ℂ‖ ^ 2 = ‖⟪v i, T.adjoint (b m)⟫_ℂ‖ ^ 2 := fun i => by
    rw [← ContinuousLinearMap.adjoint_inner_left T (v i) (b m), norm_inner_symm]
  simp_rw [hrew]
  exact orthonormal_bessel_ennreal hv (T.adjoint (b m))

end ExtZeroAndBessel

/-! ### Section 2: 1D & 3D Neumann Cosine and Gradient Basis on `(0, s)³` -/

section NeumannCosineBasis

/-- Any continuous function on `ℝ³` belongs to `L²((0, s)³)` for every `s : ℝ`. -/
lemma memLp_openOriginCube_of_continuous {E : Type*} [NormedAddCommGroup E]
    {f : Vec3 → E} (hf : Continuous f) (s : ℝ) :
    MemLp f 2 (volume.restrict (openOriginCube s)) := by
  have : IsFiniteMeasure (volume.restrict (openOriginCube s)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_openBox_lt_top _ _⟩
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBox (fun _ : Fin 3 => (0 : ℝ)) (fun _ => s)).exists_bound_of_continuousOn
      hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (measurableSet_openBox _ _)] with x hx
  exact hC x (openBox_subset_closedBox _ _ hx)

/-- 3D product-function integral on `openOriginCube s = (0, s)³`. -/
lemma setIntegral_openOriginCube_prod {s : ℝ} (hs : 0 ≤ s) (f : Fin 3 → ℝ → ℝ) :
    ∫ x in openOriginCube s, ∏ i : Fin 3, f i (x i) = ∏ i : Fin 3, ∫ t in (0 : ℝ)..s, f i t := by
  have heq : ∫ x in openOriginCube s, ∏ i : Fin 3, f i (x i) =
      ∫ y in Set.univ.pi (fun _ : Fin 3 => Ioo (0 : ℝ) s), ∏ i : Fin 3, f i (y i) := by
    have hpre : openOriginCube s = (vecMeasurableEquivPi 3) ⁻¹'
        Set.univ.pi (fun _ : Fin 3 => Ioo (0 : ℝ) s) := openBox_eq_preimage_pi _ _
    rw [hpre]
    exact (measurePreserving_vecMeasurableEquivPi 3).setIntegral_preimage_emb
      (vecMeasurableEquivPi 3).measurableEmbedding (fun y : Fin 3 → ℝ => ∏ i : Fin 3, f i (y i)) _
  rw [heq, ← integral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)]
  have hind : (Set.univ.pi (fun _ : Fin 3 => Ioo (0 : ℝ) s)).indicator
        (fun y : Fin 3 → ℝ => ∏ i : Fin 3, f i (y i)) =
      fun y => ∏ i : Fin 3, (Ioo (0 : ℝ) s).indicator (f i) (y i) := by
    funext y
    by_cases hy : y ∈ Set.univ.pi (fun _ : Fin 3 => Ioo (0 : ℝ) s)
    · rw [Set.indicator_of_mem hy]
      exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hy i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hy]
      simp only [Set.mem_univ_pi, not_forall] at hy
      rcases hy with ⟨i₀, hi₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
  rw [hind, integral_fintype_prod_volume_eq_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integral_indicator measurableSet_Ioo, intervalIntegral.integral_of_le hs, integral_Ioc_eq_integral_Ioo]

/-- 1D Neumann cosine eigenfunction on `(0, s)`: `s^{-1/2}` for `m = 0`,
`√(2/s) cos(π m t / s)` for `m ≥ 1`. -/
def neumannCos1D (s : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  if m = 0 then s ^ (-(1 / 2 : ℝ)) else Real.sqrt (2 / s) * Real.cos (π * (m : ℝ) * t / s)

/-- Exact derivative of `neumannCos1D s m` on `ℝ`. -/
def neumannCos1DDeriv (s : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  if m = 0 then 0 else -(Real.sqrt (2 / s) * (π * (m : ℝ) / s)) * Real.sin (π * (m : ℝ) * t / s)

lemma hasDerivAt_neumannCos1D {s : ℝ} (m : ℕ) (t : ℝ) :
    HasDerivAt (neumannCos1D s m) (neumannCos1DDeriv s m t) t := by
  unfold neumannCos1D neumannCos1DDeriv
  split_ifs with hm
  · exact hasDerivAt_const t _
  · have harg : HasDerivAt (fun y : ℝ => π * (m : ℝ) * y / s) (π * (m : ℝ) / s) t := by
      have h1 := ((hasDerivAt_id t).const_mul (π * (m : ℝ))).div_const s
      simpa [mul_one] using h1
    have hcos := (Real.hasDerivAt_cos (π * (m : ℝ) * t / s)).comp t harg
    have hmul := hcos.const_mul (Real.sqrt (2 / s))
    refine hmul.congr_deriv ?_; ring

lemma continuous_neumannCos1D (s : ℝ) (m : ℕ) : Continuous (neumannCos1D s m) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_neumannCos1D m t).continuousAt

lemma continuous_neumannCos1DDeriv (s : ℝ) (m : ℕ) : Continuous (neumannCos1DDeriv s m) := by
  unfold neumannCos1DDeriv
  split_ifs
  · exact continuous_const
  · exact continuous_const.mul (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const s))

lemma neumannCos1D_sq_le {s : ℝ} (hs : 0 < s) (m : ℕ) (t : ℝ) :
    (neumannCos1D s m t) ^ 2 ≤ 2 / s := by
  unfold neumannCos1D
  split_ifs
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le,
      show -(1 / 2 : ℝ) * (2 : ℕ) = -(1 : ℝ) by norm_num, Real.rpow_neg_one]
    rw [div_eq_mul_inv]; linarith [inv_pos.2 hs]
  · rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h1 : Real.cos (π * (m : ℝ) * t / s) ^ 2 ≤ 1 := Real.cos_sq_le_one _
    nlinarith [div_pos zero_lt_two hs]

private lemma integral_cos_int_mul_pi_div {s : ℝ} (hs : 0 < s) (k : ℤ) :
    ∫ t in (0 : ℝ)..s, Real.cos (π * (k : ℝ) * t / s) = if k = 0 then s else 0 := by
  split_ifs with hk
  · subst hk; simp
  · have hk_r : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk
    have hpi := pi_pos
    have hden : π * (k : ℝ) ≠ 0 := mul_ne_zero hpi.ne' hk_r
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => (s / (π * (k : ℝ))) * Real.sin (π * (k : ℝ) * t / s))
      (f' := fun t : ℝ => Real.cos (π * (k : ℝ) * t / s))
      (fun t _ => by
        have harg : HasDerivAt (fun y : ℝ => π * (k : ℝ) * y / s) (π * (k : ℝ) / s) t := by
          simpa [mul_one] using ((hasDerivAt_id t).const_mul (π * (k : ℝ))).div_const s
        refine ((Real.hasDerivAt_sin _).comp t harg |>.const_mul (s / (π * (k : ℝ)))).congr_deriv ?_
        field_simp [hs.ne', hden])
      ((Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const s)).intervalIntegrable 0 s)
    rw [hftc]
    have h1 : π * (k : ℝ) * s / s = (k : ℝ) * π := by field_simp [hs.ne']
    rw [h1, Real.sin_int_mul_pi, mul_zero, mul_zero, zero_div, Real.sin_zero, mul_zero, sub_zero]

lemma integral_neumannCos1D_mul {s : ℝ} (hs : 0 < s) (m n : ℕ) :
    ∫ t in (0 : ℝ)..s, neumannCos1D s m t * neumannCos1D s n t = if m = n then 1 else 0 := by
  have hpi := pi_pos
  by_cases hm : m = 0 <;> by_cases hn : n = 0
  · subst hm; subst hn
    simp only [neumannCos1D, ↓reduceIte, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul hs.le,
      show -(1 / 2 : ℝ) * (2 : ℕ) = -(1 : ℝ) by norm_num, Real.rpow_neg_one, mul_inv_cancel₀ hs.ne']
  · subst hm
    simp only [neumannCos1D, ↓reduceIte, hn]
    have hrew : (fun t : ℝ => s ^ (-(1 / 2 : ℝ)) * (Real.sqrt (2 / s) * Real.cos (π * (n : ℝ) * t / s))) =
        fun t => (s ^ (-(1 / 2 : ℝ)) * Real.sqrt (2 / s)) * Real.cos (π * ((n : ℤ) : ℝ) * t / s) := by
      funext t; push_cast; ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_cos_int_mul_pi_div hs (n : ℤ)]
    have h0n : (0 : ℕ) ≠ n := Ne.symm hn
    simp [hn, h0n]
  · subst hn
    simp only [neumannCos1D, ↓reduceIte, hm]
    have hrew : (fun t : ℝ => Real.sqrt (2 / s) * Real.cos (π * (m : ℝ) * t / s) * s ^ (-(1 / 2 : ℝ))) =
        fun t => (Real.sqrt (2 / s) * s ^ (-(1 / 2 : ℝ))) * Real.cos (π * ((m : ℤ) : ℝ) * t / s) := by
      funext t; push_cast; ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_cos_int_mul_pi_div hs (m : ℤ)]
    simp [hm]
  · simp only [neumannCos1D, hm, hn, ↓reduceIte]
    have hrew : (fun t : ℝ => (Real.sqrt (2 / s) * Real.cos (π * (m : ℝ) * t / s)) *
          (Real.sqrt (2 / s) * Real.cos (π * (n : ℝ) * t / s))) =
        fun t => (1 / s) * (Real.cos (π * (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t / s) +
          Real.cos (π * (((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * t / s)) := by
      funext t
      have hsq : Real.sqrt (2 / s) * Real.sqrt (2 / s) = 2 / s := Real.mul_self_sqrt (by positivity)
      have htrig : Real.cos (π * (m : ℝ) * t / s) * Real.cos (π * (n : ℝ) * t / s) =
          (Real.cos (π * (m : ℝ) * t / s - π * (n : ℝ) * t / s) +
            Real.cos (π * (m : ℝ) * t / s + π * (n : ℝ) * t / s)) / 2 := by
        rw [Real.cos_sub, Real.cos_add]; ring
      have hsub : π * (m : ℝ) * t / s - π * (n : ℝ) * t / s = π * (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t / s := by
        push_cast; ring
      have hadd : π * (m : ℝ) * t / s + π * (n : ℝ) * t / s = π * (((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * t / s := by
        push_cast; ring
      rw [hsub, hadd] at htrig
      calc (Real.sqrt (2 / s) * Real.cos (π * (m : ℝ) * t / s)) *
              (Real.sqrt (2 / s) * Real.cos (π * (n : ℝ) * t / s))
          = (Real.sqrt (2 / s) * Real.sqrt (2 / s)) *
              (Real.cos (π * (m : ℝ) * t / s) * Real.cos (π * (n : ℝ) * t / s)) := by ring
        _ = (2 / s) * ((Real.cos (π * (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t / s) +
              Real.cos (π * (((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * t / s)) / 2) := by rw [hsq, htrig]
        _ = _ := by ring
    have hc_sub : Continuous (fun t : ℝ => Real.cos (π * (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t / s)) :=
      Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const s)
    have hc_add : Continuous (fun t : ℝ => Real.cos (π * (((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * t / s)) :=
      Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const s)
    rw [hrew, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hc_sub.intervalIntegrable (μ := volume) 0 s)
        (hc_add.intervalIntegrable (μ := volume) 0 s),
      integral_cos_int_mul_pi_div hs ((m : ℤ) - (n : ℤ)),
      integral_cos_int_mul_pi_div hs ((m : ℤ) + (n : ℤ))]
    have hadd_ne : (m : ℤ) + (n : ℤ) ≠ 0 := by omega
    simp only [hadd_ne, ↓reduceIte, add_zero]
    by_cases hmn : m = n
    · subst hmn; simp [hs.ne']
    · have hsub_ne : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
      simp [hmn, hsub_ne]

lemma integral_neumannCos1DDeriv_mul {s : ℝ} (hs : 0 < s) (m n : ℕ) :
    ∫ t in (0 : ℝ)..s, neumannCos1DDeriv s m t * neumannCos1DDeriv s n t =
      if m = n then (π * (m : ℝ) / s) ^ 2 else 0 := by
  by_cases hm : m = 0
  · subst hm; simp [neumannCos1DDeriv]
  · by_cases hn : n = 0
    · subst hn; simp [neumannCos1DDeriv, hm]
    · simp only [neumannCos1DDeriv, hm, hn, ↓reduceIte]
      have hrew : (fun t : ℝ => (-(Real.sqrt (2 / s) * (π * (m : ℝ) / s)) * Real.sin (π * (m : ℝ) * t / s)) *
            (-(Real.sqrt (2 / s) * (π * (n : ℝ) / s)) * Real.sin (π * (n : ℝ) * t / s))) =
          fun t => ((1 / s) * (π * (m : ℝ) / s) * (π * (n : ℝ) / s)) *
            (Real.cos (π * (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t / s) -
              Real.cos (π * (((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * t / s)) := by
        funext t
        have hsq : Real.sqrt (2 / s) * Real.sqrt (2 / s) = 2 / s := Real.mul_self_sqrt (by positivity)
        have htrig : Real.sin (π * (m : ℝ) * t / s) * Real.sin (π * (n : ℝ) * t / s) =
            (Real.cos (π * (m : ℝ) * t / s - π * (n : ℝ) * t / s) -
              Real.cos (π * (m : ℝ) * t / s + π * (n : ℝ) * t / s)) / 2 := by
          rw [Real.cos_sub, Real.cos_add]; ring
        have hsub : π * (m : ℝ) * t / s - π * (n : ℝ) * t / s = π * (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t / s := by
          push_cast; ring
        have hadd : π * (m : ℝ) * t / s + π * (n : ℝ) * t / s = π * (((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * t / s := by
          push_cast; ring
        rw [hsub, hadd] at htrig
        calc (-(Real.sqrt (2 / s) * (π * (m : ℝ) / s)) * Real.sin (π * (m : ℝ) * t / s)) *
                (-(Real.sqrt (2 / s) * (π * (n : ℝ) / s)) * Real.sin (π * (n : ℝ) * t / s))
            = (Real.sqrt (2 / s) * Real.sqrt (2 / s)) * (π * (m : ℝ) / s) * (π * (n : ℝ) / s) *
                (Real.sin (π * (m : ℝ) * t / s) * Real.sin (π * (n : ℝ) * t / s)) := by ring
          _ = (2 / s) * (π * (m : ℝ) / s) * (π * (n : ℝ) / s) *
                ((Real.cos (π * (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t / s) -
                  Real.cos (π * (((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * t / s)) / 2) := by rw [hsq, htrig]
          _ = _ := by ring
      have hc_sub : Continuous (fun t : ℝ => Real.cos (π * (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t / s)) :=
        Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const s)
      have hc_add : Continuous (fun t : ℝ => Real.cos (π * (((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * t / s)) :=
        Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const s)
      rw [hrew, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (hc_sub.intervalIntegrable (μ := volume) 0 s)
          (hc_add.intervalIntegrable (μ := volume) 0 s),
        integral_cos_int_mul_pi_div hs ((m : ℤ) - (n : ℤ)),
        integral_cos_int_mul_pi_div hs ((m : ℤ) + (n : ℤ))]
      have hadd_ne : (m : ℤ) + (n : ℤ) ≠ 0 := by omega
      simp only [hadd_ne, ↓reduceIte, sub_zero]
      by_cases hmn : m = n
      · subst hmn; simp only [sub_self, ↓reduceIte]; field_simp [hs.ne']
      · have hsub_ne : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
        simp [hmn, hsub_ne]

/-- 3D Neumann cosine eigenfunction `φ_n(x) = ∏_i c_{n_i}(x_i)` on `(0, s)³`. -/
def neumannPhi (s : ℝ) (n : Fin 3 → ℕ) (x : Vec3) : ℝ :=
  ∏ i : Fin 3, neumannCos1D s (n i) (x i)

/-- Neumann eigenvalue `μ_n = (π/s)² |n|²` on `(0, s)³`. -/
def neumannEig (s : ℝ) (n : Fin 3 → ℕ) : ℝ :=
  (π / s) ^ 2 * (natSqNorm3 n : ℝ)

lemma neumannEig_pos {s : ℝ} (hs : 0 < s) {n : Fin 3 → ℕ} (hn : n ≠ 0) : 0 < neumannEig s n := by
  have hpi := pi_pos
  have hsq : 0 < natSqNorm3 n := by
    by_contra h0
    have h0' : ∑ i : Fin 3, n i ^ 2 = 0 := by
      have : natSqNorm3 n = 0 := by omega
      unfold natSqNorm3 at this; rw [Fin.sum_univ_three]; exact this
    apply hn; funext i
    have hi : n i ^ 2 = 0 := Finset.sum_eq_zero_iff.1 h0' i (Finset.mem_univ i)
    exact sq_eq_zero_iff.1 hi
  unfold neumannEig
  have : (0 : ℝ) < (natSqNorm3 n : ℝ) := by exact_mod_cast hsq
  positivity

lemma continuous_neumannPhi (s : ℝ) (n : Fin 3 → ℕ) : Continuous (neumannPhi s n) :=
  continuous_finsetProd Finset.univ fun i _ =>
    (continuous_neumannCos1D s (n i)).comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

lemma neumannPhi_sq_le {s : ℝ} (hs : 0 < s) (n : Fin 3 → ℕ) (x : Vec3) :
    (neumannPhi s n x) ^ 2 ≤ 8 / s ^ 3 := by
  unfold neumannPhi
  rw [← Finset.prod_pow, Fin.prod_univ_three]
  have h0 := neumannCos1D_sq_le hs (n 0) (x 0)
  have h1 := neumannCos1D_sq_le hs (n 1) (x 1)
  have h2 := neumannCos1D_sq_le hs (n 2) (x 2)
  have h01 : neumannCos1D s (n 0) (x 0) ^ 2 * neumannCos1D s (n 1) (x 1) ^ 2 ≤ (2 / s) * (2 / s) :=
    mul_le_mul h0 h1 (sq_nonneg _) (by positivity)
  have h012 : neumannCos1D s (n 0) (x 0) ^ 2 * neumannCos1D s (n 1) (x 1) ^ 2 *
      neumannCos1D s (n 2) (x 2) ^ 2 ≤ (2 / s) * (2 / s) * (2 / s) :=
    mul_le_mul h01 h2 (sq_nonneg _) (by positivity)
  calc _ ≤ (2 / s) * (2 / s) * (2 / s) := h012
    _ = 8 / s ^ 3 := by ring

/-- Pointwise gradient of `φ_n`: `(∇ φ_n(x))_j = c'_{n_j}(x_j) ∏_{i ≠ j} c_{n_i}(x_i)`. -/
def neumannPhiGrad (s : ℝ) (n : Fin 3 → ℕ) (x : Vec3) : Vec3C :=
  WithLp.toLp 2 fun j : Fin 3 =>
    ((neumannCos1DDeriv s (n j) (x j) * ∏ i ∈ Finset.univ.erase j, neumannCos1D s (n i) (x i) : ℝ) : ℂ)

/-- Normalized Neumann gradient basis function `μ_n^{-1/2} ∇ φ_n` on `(0, s)³`. -/
def neumannGradFun (s : ℝ) (n : Fin 3 → ℕ) (x : Vec3) : Vec3C :=
  (((neumannEig s n) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • neumannPhiGrad s n x

lemma continuous_neumannPhiGrad (s : ℝ) (n : Fin 3 → ℕ) : Continuous (neumannPhiGrad s n) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp (continuous_pi fun j => ?_)
  exact Complex.continuous_ofReal.comp
    (((continuous_neumannCos1DDeriv s (n j)).comp (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).mul
      (continuous_finsetProd _ fun i _ =>
        (continuous_neumannCos1D s (n i)).comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous))

lemma continuous_neumannGradFun (s : ℝ) (n : Fin 3 → ℕ) : Continuous (neumannGradFun s n) :=
  (continuous_neumannPhiGrad s n).const_smul (((neumannEig s n) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)

lemma contDiff_neumannPhi (s : ℝ) (n : Fin 3 → ℕ) : ContDiff ℝ 1 (neumannPhi s n) := by
  have h1d : ∀ i : Fin 3, ContDiff ℝ 1 (fun x : Vec3 => neumannCos1D s (n i) (x i)) := fun i => by
    have h1 : ContDiff ℝ 1 (neumannCos1D s (n i)) := by
      unfold neumannCos1D
      split_ifs
      · exact contDiff_const
      · exact contDiff_const.mul (Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).div_const s))
    exact h1.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hrew : neumannPhi s n = fun x : Vec3 =>
      neumannCos1D s (n 0) (x 0) * (neumannCos1D s (n 1) (x 1) * neumannCos1D s (n 2) (x 2)) := by
    funext x; unfold neumannPhi; rw [Fin.prod_univ_three]; ring
  rw [hrew]
  exact (h1d 0).mul ((h1d 1).mul (h1d 2))

lemma fderiv_neumannPhi_stdBasis (s : ℝ) (n : Fin 3 → ℕ) (x : Vec3) (j : Fin 3) :
    fderiv ℝ (neumannPhi s n) x (stdBasis j) =
      neumannCos1DDeriv s (n j) (x j) * ∏ i ∈ Finset.univ.erase j, neumannCos1D s (n i) (x i) := by
  have hd : HasDerivAt (fun t : ℝ => neumannPhi s n (x + t • stdBasis j))
      (neumannCos1DDeriv s (n j) (x j) * ∏ i ∈ Finset.univ.erase j, neumannCos1D s (n i) (x i)) 0 := by
    have hrew : (fun t : ℝ => neumannPhi s n (x + t • stdBasis j)) =
        fun t => neumannCos1D s (n j) (x j + t) * ∏ i ∈ Finset.univ.erase j, neumannCos1D s (n i) (x i) := by
      funext t
      unfold neumannPhi
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      congr 1
      · simp [PiLp.add_apply, PiLp.smul_apply, stdBasis_apply]
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hij : i ≠ j := (Finset.mem_erase.1 hi).1
        simp [PiLp.add_apply, PiLp.smul_apply, stdBasis_apply, hij]
    rw [hrew]
    have h1 : HasDerivAt (fun t : ℝ => neumannCos1D s (n j) (x j + t)) (neumannCos1DDeriv s (n j) (x j)) 0 := by
      have hc := (hasDerivAt_neumannCos1D (s := s) (n j) (x j + 0)).comp (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) (x j)).add (hasDerivAt_id 0))
      change HasDerivAt (neumannCos1D s (n j) ∘ fun t : ℝ => x j + t) (neumannCos1DDeriv s (n j) (x j)) 0
      simpa using hc
    exact h1.mul_const _
  have hline : HasDerivAt (fun t : ℝ => neumannPhi s n (x + t • stdBasis j))
      (fderiv ℝ (neumannPhi s n) x (stdBasis j)) 0 := by
    have hfd := ((contDiff_neumannPhi s n).differentiable (by norm_num) x).hasFDerivAt
    have hpath : HasDerivAt (fun t : ℝ => x + t • stdBasis j) (stdBasis j) (0 : ℝ) := by
      have h1 := ((hasDerivAt_id' (0 : ℝ)).smul_const (stdBasis j)).const_add x
      simpa only [one_smul] using h1
    have hfd0 : HasFDerivAt (neumannPhi s n) (fderiv ℝ (neumannPhi s n) x) (x + (0 : ℝ) • stdBasis j) := by
      simpa only [zero_smul, add_zero] using hfd
    have hc := hfd0.comp_hasDerivAt (0 : ℝ) hpath
    simpa [Function.comp_def] using hc
  exact hline.unique hd

/-- `neumannPhiLp hs n ∈ L²((0, s)³; ℂ)`. -/
def neumannPhiLp {s : ℝ} (_hs : 0 < s) (n : Fin 3 → ℕ) :
    Lp ℂ 2 (volume.restrict (openOriginCube s)) :=
  (memLp_openOriginCube_of_continuous (Complex.continuous_ofReal.comp (continuous_neumannPhi s n)) s).toLp _

/-- `neumannGradLp hs n ∈ L²((0, s)³; ℂ³)` for `n ∈ ℕ³ \ {0}`. -/
def neumannGradLp {s : ℝ} (_hs : 0 < s) (n : {n : Fin 3 → ℕ // n ≠ 0}) :
    VecFieldL2 (openOriginCube s) :=
  (memLp_openOriginCube_of_continuous (continuous_neumannGradFun s n.1) s).toLp _

lemma neumannPhiLp_coeFn_ae {s : ℝ} (hs : 0 < s) (n : Fin 3 → ℕ) :
    ((neumannPhiLp hs n : Lp ℂ 2 (volume.restrict (openOriginCube s))) : Vec3 → ℂ)
      =ᵐ[volume.restrict (openOriginCube s)] fun x => (neumannPhi s n x : ℂ) :=
  MemLp.coeFn_toLp _

lemma neumannGradLp_coeFn_ae {s : ℝ} (hs : 0 < s) (n : {n : Fin 3 → ℕ // n ≠ 0}) :
    ((neumannGradLp hs n : VecFieldL2 (openOriginCube s)) : Vec3 → Vec3C)
      =ᵐ[volume.restrict (openOriginCube s)] neumannGradFun s n.1 :=
  MemLp.coeFn_toLp _

lemma orthonormal_neumannPhiLp {s : ℝ} (hs : 0 < s) : Orthonormal ℂ (neumannPhiLp hs) := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [L2.inner_def]
  have hae : (fun x : Vec3 => ⟪(neumannPhiLp hs m : Vec3 → ℂ) x, (neumannPhiLp hs n : Vec3 → ℂ) x⟫_ℂ)
      =ᵐ[volume.restrict (openOriginCube s)]
        fun x => ((∏ i : Fin 3, (neumannCos1D s (m i) (x i) * neumannCos1D s (n i) (x i)) : ℝ) : ℂ) := by
    filter_upwards [neumannPhiLp_coeFn_ae hs m, neumannPhiLp_coeFn_ae hs n] with x hm hn
    rw [hm, hn, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1; unfold neumannPhi; rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ => mul_comm _ _
  rw [integral_congr_ae hae]
  have hint : IntegrableOn (fun x : Vec3 => ∏ i : Fin 3, (neumannCos1D s (m i) (x i) * neumannCos1D s (n i) (x i)))
      (openOriginCube s) volume :=
    ((continuous_finsetProd Finset.univ fun i _ =>
      ((continuous_neumannCos1D s (m i)).comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).mul
        ((continuous_neumannCos1D s (n i)).comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous)).continuousOn.integrableOn_compact
      (isCompact_closedBox _ _)).mono_set (openBox_subset_closedBox _ _)
  have hcomm := Complex.ofRealCLM.integral_comp_comm hint
  simp only [Complex.ofRealCLM_apply] at hcomm
  rw [hcomm, setIntegral_openOriginCube_prod hs.le (fun i t => neumannCos1D s (m i) t * neumannCos1D s (n i) t)]
  simp_rw [integral_neumannCos1D_mul hs]
  by_cases hmn : m = n
  · subst hmn; simp
  · simp only [hmn, ↓reduceIte]
    have hex : ∃ i : Fin 3, m i ≠ n i := by
      by_contra h; push Not at h; exact hmn (funext h)
    rcases hex with ⟨i, hi⟩
    have h0 : ∏ j : Fin 3, (if m j = n j then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [h0, Complex.ofReal_zero]

lemma orthonormal_neumannGradLp {s : ℝ} (hs : 0 < s) : Orthonormal ℂ (neumannGradLp hs) := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [L2.inner_def]
  have hae : (fun x : Vec3 => ⟪(neumannGradLp hs m : Vec3 → Vec3C) x, (neumannGradLp hs n : Vec3 → Vec3C) x⟫_ℂ)
      =ᵐ[volume.restrict (openOriginCube s)]
        fun x => (((neumannEig s m.1) ^ (-(1 / 2 : ℝ)) * (neumannEig s n.1) ^ (-(1 / 2 : ℝ)) *
          ∑ j : Fin 3, ∏ i : Fin 3,
            (if i = j then neumannCos1DDeriv s (m.1 i) (x i) * neumannCos1DDeriv s (n.1 i) (x i)
              else neumannCos1D s (m.1 i) (x i) * neumannCos1D s (n.1 i) (x i)) : ℝ) : ℂ) := by
    filter_upwards [neumannGradLp_coeFn_ae hs m, neumannGradLp_coeFn_ae hs n] with x hm hn
    rw [hm, hn]
    unfold neumannGradFun neumannPhiGrad
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, ← mul_assoc]
    simp only [Complex.ofReal_mul, Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.star_apply, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [↓reduceIte]
    have hprod : ∏ i ∈ Finset.univ.erase j,
        (if i = j then neumannCos1DDeriv s (m.1 i) (x i) * neumannCos1DDeriv s (n.1 i) (x i)
          else neumannCos1D s (m.1 i) (x i) * neumannCos1D s (n.1 i) (x i)) =
        (∏ i ∈ Finset.univ.erase j, neumannCos1D s (m.1 i) (x i)) *
          (∏ i ∈ Finset.univ.erase j, neumannCos1D s (n.1 i) (x i)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.1 hi).1]
    rw [hprod]; ring
  rw [integral_congr_ae hae]
  have hint_j : ∀ j : Fin 3, IntegrableOn (fun x : Vec3 =>
      ∏ i : Fin 3, (if i = j then neumannCos1DDeriv s (m.1 i) (x i) * neumannCos1DDeriv s (n.1 i) (x i)
        else neumannCos1D s (m.1 i) (x i) * neumannCos1D s (n.1 i) (x i))) (openOriginCube s) volume := fun j =>
    ((continuous_finsetProd Finset.univ fun i _ => by
      split_ifs
      · exact ((continuous_neumannCos1DDeriv s (m.1 i)).comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).mul
          ((continuous_neumannCos1DDeriv s (n.1 i)).comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous)
      · exact ((continuous_neumannCos1D s (m.1 i)).comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).mul
          ((continuous_neumannCos1D s (n.1 i)).comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous)).continuousOn.integrableOn_compact
      (isCompact_closedBox _ _)).mono_set (openBox_subset_closedBox _ _)
  have hint_tot := (integrable_finsetSum Finset.univ fun j _ => hint_j j).const_mul
    ((neumannEig s m.1) ^ (-(1 / 2 : ℝ)) * (neumannEig s n.1) ^ (-(1 / 2 : ℝ)))
  have hcomm := Complex.ofRealCLM.integral_comp_comm hint_tot
  simp only [Complex.ofRealCLM_apply] at hcomm
  rw [hcomm, integral_const_mul, integral_finsetSum Finset.univ fun j _ => hint_j j]
  have heval_j : ∀ j : Fin 3,
      ∫ x in openOriginCube s, ∏ i : Fin 3,
        (if i = j then neumannCos1DDeriv s (m.1 i) (x i) * neumannCos1DDeriv s (n.1 i) (x i)
          else neumannCos1D s (m.1 i) (x i) * neumannCos1D s (n.1 i) (x i)) =
        if m.1 = n.1 then (π * (m.1 j : ℝ) / s) ^ 2 else 0 := fun j => by
    have hprod := setIntegral_openOriginCube_prod hs.le
      (fun i t => if i = j then neumannCos1DDeriv s (m.1 i) t * neumannCos1DDeriv s (n.1 i) t
        else neumannCos1D s (m.1 i) t * neumannCos1D s (n.1 i) t)
    dsimp only at hprod
    rw [hprod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [↓reduceIte, integral_neumannCos1DDeriv_mul hs]
    have her : ∏ i ∈ Finset.univ.erase j,
        ∫ t in (0 : ℝ)..s, (if i = j then neumannCos1DDeriv s (m.1 i) t * neumannCos1DDeriv s (n.1 i) t
          else neumannCos1D s (m.1 i) t * neumannCos1D s (n.1 i) t) =
        ∏ i ∈ Finset.univ.erase j, (if m.1 i = n.1 i then (1 : ℝ) else 0) :=
      Finset.prod_congr rfl fun i hi => by
        simp only [(Finset.mem_erase.1 hi).1, ↓reduceIte, integral_neumannCos1D_mul hs]
    rw [her]
    by_cases hmn : m.1 = n.1
    · simp [hmn]
    · simp only [hmn, ↓reduceIte]
      have hex : ∃ i : Fin 3, m.1 i ≠ n.1 i := by
        by_contra h; push Not at h; exact hmn (funext h)
      rcases hex with ⟨i, hi⟩
      by_cases hij : i = j
      · subst hij; simp [hi]
      · have h0 : ∏ r ∈ Finset.univ.erase j, (if m.1 r = n.1 r then (1 : ℝ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩) (by simp [hi])
        rw [h0, mul_zero]
  simp_rw [heval_j]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte]
    have hsum : ∑ j : Fin 3, (π * (m.1 j : ℝ) / s) ^ 2 = neumannEig s m.1 := by
      unfold neumannEig natSqNorm3
      rw [Fin.sum_univ_three]; push_cast; ring
    rw [hsum]
    have hpos := neumannEig_pos hs m.2
    rw [← Real.rpow_add hpos, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -(1 : ℝ) by norm_num,
      Real.rpow_neg_one, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
  · have hmn1 : m.1 ≠ n.1 := fun h => hmn (Subtype.ext h)
    simp [hmn, hmn1]

lemma neumannGradLp_mem_gradSubspace {s : ℝ} (hs : 0 < s) (n : {n : Fin 3 → ℕ // n ≠ 0}) :
    neumannGradLp hs n ∈ gradSubspaceOn (openOriginCube s) := by
  let c : ℝ := (neumannEig s n.1) ^ (-(1 / 2 : ℝ))
  let ufun : Vec3 → ℂ := fun x => ((c * neumannPhi s n.1 x : ℝ) : ℂ)
  have hu_cd : ContDiff ℝ 1 ufun :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_neumannPhi s n.1))
  have hu_mem : MemLp ufun 2 (volume.restrict (openOriginCube s)) :=
    memLp_openOriginCube_of_continuous hu_cd.continuous s
  have hg_mem : MemLp (neumannGradFun s n.1) 2 (volume.restrict (openOriginCube s)) :=
    memLp_openOriginCube_of_continuous (continuous_neumannGradFun s n.1) s
  have hgrad_eq : (fun x : Vec3 => (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => fderiv ℝ ufun x (stdBasis j)) =
      neumannGradFun s n.1 := by
    funext x; ext j
    have hd1 : HasFDerivAt (fun y : Vec3 => c * neumannPhi s n.1 y)
        (c • fderiv ℝ (neumannPhi s n.1) x) x :=
      ((contDiff_neumannPhi s n.1).differentiable (by norm_num) x).hasFDerivAt.const_mul c
    have hd2 : HasFDerivAt ufun (Complex.ofRealCLM.comp (c • fderiv ℝ (neumannPhi s n.1) x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x hd1
    change fderiv ℝ ufun x (stdBasis j) = _
    rw [hd2.fderiv]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, Complex.ofRealCLM_apply,
      fderiv_neumannPhi_stdBasis, neumannGradFun, neumannPhiGrad, PiLp.smul_apply,
      Complex.ofReal_mul, c]
  have hwg0 : HasWeakGradOn (openOriginCube s) ufun
      (fun x => (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => fderiv ℝ ufun x (stdBasis j)) :=
    HasWeakGradOn.of_contDiff hu_cd hu_mem (by rwa [hgrad_eq])
  rw [hgrad_eq] at hwg0
  let uH1 : H1Space (openOriginCube s) :=
    { toLp := hu_mem.toLp ufun
      grad := neumannGradLp hs n
      hasWeakGrad := hwg0.congr_ae hu_mem.coeFn_toLp.symm (neumannGradLp_coeFn_ae hs n).symm }
  exact ⟨uH1, rfl⟩

end NeumannCosineBasis

/-! ### Section 3: Completeness of `neumannGradLp` in `gradSubspaceOn (openOriginCube s)` -/

section NeumannCompleteness

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private def torusToCube2Vec3 (z : UnitAddTorus (Fin 3)) : Vec3 :=
  (2 : ℝ) • WithLp.toLp 2 (fun j : Fin 3 => (AddCircle.equivIoc (1 : ℝ) 0 (z j) : ℝ))

private lemma measurable_torusToCube2Vec3 : Measurable torusToCube2Vec3 := by
  have heq : torusToCube2Vec3 = fun z =>
      (2 : ℝ) • (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
        (Subtype.val (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (0 : ℝ)) z)) := by
    ext z j; rfl
  rw [heq]
  exact (continuous_const_smul (2 : ℝ)).measurable.comp
    ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable.comp
      (measurable_subtype_coe.comp (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (0 : ℝ))).measurable))

private lemma torusToCube2Vec3_coe_apply {x : Fin 3 → ℝ} (hx : ∀ j, x j ∈ Ioc (0 : ℝ) 1) :
    torusToCube2Vec3 (fun j => (x j : UnitAddCircle)) = (2 : ℝ) • WithLp.toLp 2 x := by
  ext j
  simp only [torusToCube2Vec3, PiLp.smul_apply, smul_eq_mul]
  congr 1
  exact AddCircle.equivIoc_coe_of_mem (by simpa only [zero_add] using hx j)

private lemma map_torusToCube2Vec3 :
    Measure.map torusToCube2Vec3 (volume : Measure (UnitAddTorus (Fin 3))) =
      ENNReal.ofReal ((2⁻¹ : ℝ) ^ 3) • (volume.restrict (openOriginCube 2)) := by
  let S : Set (Fin 3 → ℝ) := {x : Fin 3 → ℝ | ∀ j, x j ∈ Ioc (0 : ℝ) 1}
  have hS_meas : MeasurableSet S := MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
  have hS_ae : S =ᵐ[volume] (Set.univ.pi fun _ : Fin 3 => Ioo (0 : ℝ) 1) := by
    rw [ae_eq_set]
    have hsub : (Set.univ.pi fun _ : Fin 3 => Ioo (0 : ℝ) 1) ⊆ S := fun x hx j =>
      ⟨(hx j (Set.mem_univ j)).1, (hx j (Set.mem_univ j)).2.le⟩
    refine ⟨?_, by rw [Set.sdiff_eq_empty.mpr hsub]; simp⟩
    have hnull_sub : S \ (Set.univ.pi fun _ : Fin 3 => Ioo (0 : ℝ) 1) ⊆
        ⋃ j : Fin 3, {x : Fin 3 → ℝ | x j = 1} := by
      intro x hx
      rw [Set.mem_sdiff] at hx
      by_contra hnot
      rw [Set.mem_iUnion] at hnot; push Not at hnot
      apply hx.2
      intro j _
      exact ⟨(hx.1 j).1, lt_of_le_of_ne (hx.1 j).2 (hnot j)⟩
    refine measure_mono_null hnull_sub ?_
    rw [measure_iUnion_null_iff]
    intro j
    have hset : ({x : Fin 3 → ℝ | x j = 1} : Set (Fin 3 → ℝ)) =
        Set.univ.pi (fun i : Fin 3 => if i = j then ({(1 : ℝ)} : Set ℝ) else Set.univ) := by
      ext y; simp only [mem_ofPred_eq, Set.mem_univ_pi]
      constructor
      · intro h i; split_ifs with hij
        · subst hij; exact h
        · trivial
      · intro h; simpa using h j
    rw [hset]
    change Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) _ = 0
    rw [Measure.pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  have hmap1 : Measure.map (Subtype.val ∘ UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (0 : ℝ)))
      (volume : Measure (UnitAddTorus (Fin 3))) = volume.restrict S := by
    rw [← Measure.map_map measurable_subtype_coe (UnitAddTorus.measurableEquivPiIoc _).measurable]
    have hmp := (UnitAddTorus.measurePreserving_equivPiIoc (fun _ : Fin 3 => (0 : ℝ))).map_eq
    have hS0_eq : {x : Fin 3 → ℝ | ∀ j, x j ∈ Ioc (0 : ℝ) (0 + 1)} = S := by simp [S]
    have hS0_meas : MeasurableSet {x : Fin 3 → ℝ | ∀ j, x j ∈ Ioc (0 : ℝ) (0 + 1)} := by rwa [hS0_eq]
    rw [hmp, ← hS0_eq]
    convert! map_comap_subtype_coe hS0_meas volume
  have hmap2 : Measure.map (fun z : UnitAddTorus (Fin 3) =>
      WithLp.toLp 2 (fun j : Fin 3 => (AddCircle.equivIoc (1 : ℝ) 0 (z j) : ℝ)))
      (volume : Measure (UnitAddTorus (Fin 3))) = volume.restrict (openOriginCube 1) := by
    have hcomp : (fun z : UnitAddTorus (Fin 3) =>
        WithLp.toLp 2 (fun j : Fin 3 => (AddCircle.equivIoc (1 : ℝ) 0 (z j) : ℝ))) =
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) ∘
          (Subtype.val ∘ UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (0 : ℝ))) := by
      ext z j; rfl
    rw [hcomp, ← Measure.map_map (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable
      (measurable_subtype_coe.comp (UnitAddTorus.measurableEquivPiIoc _).measurable), hmap1,
      Measure.restrict_congr_set hS_ae]
    ext A hA
    rw [Measure.map_apply (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable hA,
      Measure.restrict_apply (hA.preimage (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable),
      Measure.restrict_apply hA]
    have hpreA : (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) ⁻¹' A ∩ (Set.univ.pi fun _ : Fin 3 => Ioo (0 : ℝ) 1) =
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) ⁻¹' (A ∩ openOriginCube 1) := by
      ext y; simp [openOriginCube, openOriginCubeD, openBox]
    rw [hpreA]
    exact (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      (hA.inter (measurableSet_openBox _ _)).nullMeasurableSet
  have hcomp3 : torusToCube2Vec3 = (fun x : Vec3 => (2 : ℝ) • x) ∘
      (fun z : UnitAddTorus (Fin 3) =>
        WithLp.toLp 2 (fun j : Fin 3 => (AddCircle.equivIoc (1 : ℝ) 0 (z j) : ℝ))) := rfl
  have hm2 : Measurable (fun z : UnitAddTorus (Fin 3) =>
      WithLp.toLp 2 (fun j : Fin 3 => (AddCircle.equivIoc (1 : ℝ) 0 (z j) : ℝ))) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable.comp
      (measurable_subtype_coe.comp (UnitAddTorus.measurableEquivPiIoc _).measurable)
  rw [hcomp3, ← Measure.map_map (continuous_const_smul (2 : ℝ)).measurable hm2, hmap2]
  ext A hA
  rw [Measure.map_apply (continuous_const_smul (2 : ℝ)).measurable hA,
    Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hA,
    Measure.restrict_apply (hA.preimage (continuous_const_smul (2 : ℝ)).measurable)]
  have hpreA : (fun x : Vec3 => (2 : ℝ) • x) ⁻¹' A ∩ openOriginCube 1 =
      (2 : ℝ)⁻¹ • (A ∩ openOriginCube 2) := by
    ext y; simp only [mem_inter_iff, mem_preimage, mem_smul_set, openOriginCube, openOriginCubeD, openBox,
      mem_ofPred_eq]
    constructor
    · rintro ⟨hyA, hy1⟩
      refine ⟨(2 : ℝ) • y, ⟨hyA, fun j => ?_⟩, by rw [inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]⟩
      simp only [PiLp.smul_apply, smul_eq_mul]
      exact ⟨by linarith [(hy1 j).1], by linarith [(hy1 j).2]⟩
    · rintro ⟨x, ⟨hxA, hx2⟩, rfl⟩
      refine ⟨by rwa [smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0)], fun j => ?_⟩
      simp only [PiLp.smul_apply, smul_eq_mul]
      exact ⟨by linarith [(hx2 j).1], by linarith [(hx2 j).2]⟩
  rw [hpreA, Measure.addHaar_smul]
  simp

private lemma integral_torusToCube2Vec3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Vec3 → E) :
    ∫ z : UnitAddTorus (Fin 3), f (torusToCube2Vec3 z) =
      ((2⁻¹ : ℝ) ^ 3) • ∫ x in openOriginCube 2, f x := by
  have hpre := UnitAddTorus.integral_preimage (fun z => f (torusToCube2Vec3 z)) (fun _ : Fin 3 => (0 : ℝ))
  rw [hpre]
  let S : Set (Fin 3 → ℝ) := {x : Fin 3 → ℝ | ∀ j, x j ∈ Ioc (0 : ℝ) (0 + 1)}
  have hS_meas : MeasurableSet S := MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
  have hcongr : ∫ (x : Fin 3 → ℝ) in S, f (torusToCube2Vec3 (fun i => x i)) =
      ∫ (x : Fin 3 → ℝ) in S, f ((2 : ℝ) • WithLp.toLp 2 x) :=
    setIntegral_congr_fun hS_meas fun x hx => by
      rw [torusToCube2Vec3_coe_apply (fun j => by simpa only [zero_add] using hx j)]
  rw [hcongr]
  have hS_ae : S =ᵐ[volume] (Set.univ.pi fun _ : Fin 3 => Ioo (0 : ℝ) 1) := by
    rw [ae_eq_set]
    have hsub : (Set.univ.pi fun _ : Fin 3 => Ioo (0 : ℝ) 1) ⊆ S := fun x hx j => by
      simpa only [zero_add] using ⟨(hx j (Set.mem_univ j)).1, (hx j (Set.mem_univ j)).2.le⟩
    refine ⟨?_, by rw [Set.sdiff_eq_empty.mpr hsub]; simp⟩
    have hnull_sub : S \ (Set.univ.pi fun _ : Fin 3 => Ioo (0 : ℝ) 1) ⊆
        ⋃ j : Fin 3, {x : Fin 3 → ℝ | x j = 1} := by
      intro x hx
      rw [Set.mem_sdiff] at hx
      by_contra hnot
      rw [Set.mem_iUnion] at hnot; push Not at hnot
      apply hx.2; intro j _
      have hxj := hx.1 j; simp only [zero_add] at hxj
      exact ⟨hxj.1, lt_of_le_of_ne hxj.2 (hnot j)⟩
    refine measure_mono_null hnull_sub ?_
    rw [measure_iUnion_null_iff]
    intro j
    have hset : ({x : Fin 3 → ℝ | x j = 1} : Set (Fin 3 → ℝ)) =
        Set.univ.pi (fun i : Fin 3 => if i = j then ({(1 : ℝ)} : Set ℝ) else Set.univ) := by
      ext y; simp only [mem_ofPred_eq, Set.mem_univ_pi]
      constructor
      · intro h i; split_ifs with hij
        · subst hij; exact h
        · trivial
      · intro h; simpa using h j
    rw [hset]
    change Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) _ = 0
    rw [Measure.pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  rw [setIntegral_congr_set hS_ae]
  have hmp_pi : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
      (volume.restrict (Set.univ.pi fun _ : Fin 3 => Ioo (0 : ℝ) 1))
      (volume.restrict (openOriginCube 1)) := by
    have hpre1 : (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) ⁻¹' openOriginCube 1 =
        Set.univ.pi fun _ : Fin 3 => Ioo (0 : ℝ) 1 := by
      ext x; simp [openOriginCube, openOriginCubeD, openBox]
    rw [← hpre1]
    exact (PiLp.volume_preserving_toLp (Fin 3)).restrict_preimage (measurableSet_openBox _ _)
  have hstep1 : ∫ (x : Fin 3 → ℝ) in Set.univ.pi fun _ : Fin 3 => Ioo (0 : ℝ) 1,
        f ((2 : ℝ) • WithLp.toLp 2 x) =
      ∫ y in openOriginCube 1, f ((2 : ℝ) • y) :=
    hmp_pi.integral_comp (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding
      (fun y : Vec3 => f ((2 : ℝ) • y))
  rw [hstep1]
  have hmap2 : Measure.map (fun y : Vec3 => (2 : ℝ) • y) (volume.restrict (openOriginCube 1)) =
      ENNReal.ofReal ((2⁻¹ : ℝ) ^ 3) • (volume.restrict (openOriginCube 2)) := by
    ext A hA
    rw [Measure.map_apply (continuous_const_smul (2 : ℝ)).measurable hA,
      Measure.restrict_apply (hA.preimage (continuous_const_smul (2 : ℝ)).measurable),
      Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul]
    have hpreA : (fun y : Vec3 => (2 : ℝ) • y) ⁻¹' A ∩ openOriginCube 1 =
        (2 : ℝ)⁻¹ • (A ∩ openOriginCube 2) := by
      ext y; simp only [mem_inter_iff, mem_preimage, mem_smul_set, openOriginCube, openOriginCubeD, openBox,
        mem_ofPred_eq]
      constructor
      · rintro ⟨hyA, hy1⟩
        refine ⟨(2 : ℝ) • y, ⟨hyA, fun j => ?_⟩, by rw [inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]⟩
        simp only [PiLp.smul_apply, smul_eq_mul]
        exact ⟨by linarith [(hy1 j).1], by linarith [(hy1 j).2]⟩
      · rintro ⟨x, ⟨hxA, hx2⟩, rfl⟩
        refine ⟨by rwa [smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0)], fun j => ?_⟩
        simp only [PiLp.smul_apply, smul_eq_mul]
        exact ⟨by linarith [(hx2 j).1], by linarith [(hx2 j).2]⟩
    rw [hpreA, Measure.addHaar_smul]
    simp
  have h2 := integral_map_equiv (MeasurableEquiv.smul₀ (2 : ℝ) (by norm_num))
    (μ := volume.restrict (openOriginCube 1)) f
  change ∫ x, f x ∂(Measure.map (fun y : Vec3 => (2 : ℝ) • y) (volume.restrict (openOriginCube 1))) =
    ∫ y in openOriginCube 1, f ((2 : ℝ) • y) at h2
  rw [← h2, hmap2, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]

private lemma mFourier_neg_eq_exp_torusToCube2Vec3 (n : Fin 3 → ℤ) {x : Fin 3 → ℝ}
    (hx : ∀ j, x j ∈ Ioc (0 : ℝ) 1) :
    UnitAddTorus.mFourier (-n) (fun i => (x i : UnitAddCircle)) =
      Complex.exp (-Complex.I * (π : ℂ) * ∑ j : Fin 3, (n j : ℂ) * (torusToCube2Vec3 (fun i => (x i : UnitAddCircle)) j : ℂ)) := by
  rw [torusToCube2Vec3_coe_apply hx]
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply, fourier_coe_apply,
    Complex.ofReal_one, div_one, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [← Complex.exp_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

/-- 1D folding map `[0, 2] → [0, 1]`: `t` on `t ≤ 1`, `2 - t` on `t > 1`. -/
private def fold1D (t : ℝ) : ℝ := if t ≤ 1 then t else 2 - t

private lemma continuous_fold1D : Continuous fold1D := by
  unfold fold1D
  refine Continuous.if_le continuous_id (continuous_const.sub continuous_id) continuous_id continuous_const fun t ht => ?_
  linarith

/-- 3D coordinatewise folding map `(0, 2)³ → [0, 1]³`. -/
private def fold3D (x : Vec3) : Vec3 :=
  WithLp.toLp 2 fun j : Fin 3 => fold1D (x j)

private lemma continuous_fold3D : Continuous fold3D :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    (continuous_pi fun j => continuous_fold1D.comp (EuclideanSpace.proj (𝕜 := ℝ) j).continuous)

/-- 1D folding identity for `∫_0^2 e^{-i π m t} f(fold1D t) dt = 2 ∫_0^1 cos(π |m| t) f(t) dt`. -/
private lemma intervalIntegral_fold1D_cexp (m : ℤ) {f : ℝ → ℂ} (hf : Continuous f) :
    ∫ t in (0 : ℝ)..2, Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) * f (fold1D t) =
      2 * ∫ t in (0 : ℝ)..1, (Real.cos (π * ((m.natAbs : ℕ) : ℝ) * t) : ℂ) * f t := by
  have he_cont : Continuous (fun t : ℝ => Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hfg_cont : Continuous (fun t : ℝ => Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) * f (fold1D t)) :=
    he_cont.mul (hf.comp continuous_fold1D)
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hfg_cont.intervalIntegrable (μ := volume) 0 1)
    (hfg_cont.intervalIntegrable (μ := volume) 1 2)).symm
  rw [hsplit]
  have h1 : ∫ t in (0 : ℝ)..1, Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) * f (fold1D t) =
      ∫ t in (0 : ℝ)..1, Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) * f t :=
    intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      simp [fold1D, ht.2]
  have h2 : ∫ t in (1 : ℝ)..2, Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) * f (fold1D t) =
      ∫ t in (0 : ℝ)..1, Complex.exp (Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) * f t := by
    have hch := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ => Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * ((2 - u : ℝ) : ℂ)) * f (fold1D (2 - u))) (2 : ℝ)
      (a := (1 : ℝ)) (b := (2 : ℝ))
    have h2sub : (2 : ℝ) - 2 = 0 := by norm_num
    have h2sub1 : (2 : ℝ) - 1 = 1 := by norm_num
    rw [h2sub, h2sub1] at hch
    have heq : (fun t : ℝ => Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) * f (fold1D t)) =
        fun t => (fun u : ℝ => Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * ((2 - u : ℝ) : ℂ)) * f (fold1D (2 - u))) (2 - t) := by
      funext t; simp [sub_sub_cancel]
    rw [heq, hch]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hfold : fold1D (2 - t) = t := by
      unfold fold1D
      split_ifs with hle
      · linarith [ht.2]
      · ring
    rw [hfold]
    congr 1
    have hexp : -Complex.I * (π : ℂ) * (m : ℂ) * ((2 - t : ℝ) : ℂ) =
        Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ) + ((-m : ℤ) : ℂ) * (2 * π * Complex.I) := by
      push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hc1 : Continuous (fun t : ℝ => Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) * f t) :=
    he_cont.mul hf
  have hc2 : Continuous (fun t : ℝ => Complex.exp (Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) * f t) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul hf
  rw [h1, h2, ← intervalIntegral.integral_add (hc1.intervalIntegrable (μ := volume) 0 1)
    (hc2.intervalIntegrable (μ := volume) 0 1), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hcos : Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) +
      Complex.exp (Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) =
      2 * (Real.cos (π * ((m.natAbs : ℕ) : ℝ) * t) : ℂ) := by
    have h1 : Complex.exp (Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) =
        Complex.exp (((π * (m : ℝ) * t : ℝ) : ℂ) * Complex.I) := by congr 1; push_cast; ring
    have h2 : Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) =
        Complex.exp (((-(π * (m : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by congr 1; push_cast; ring
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]
    have habs : Real.cos (π * (m : ℝ) * t) = Real.cos (π * ((m.natAbs : ℕ) : ℝ) * t) := by
      rcases Int.natAbs_eq m with hpos | hneg
      · have hm : (m : ℝ) = ((m.natAbs : ℕ) : ℝ) := by rw [← Int.cast_natCast, ← hpos]
        rw [hm]
      · have hm : (m : ℝ) = -((m.natAbs : ℕ) : ℝ) := by rw [← Int.cast_natCast, ← Int.cast_neg, ← hneg]
        rw [hm, show π * -((m.natAbs : ℕ) : ℝ) * t = -(π * ((m.natAbs : ℕ) : ℝ) * t) by ring, Real.cos_neg]
    rw [habs]; ring
  calc Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) * f t +
          Complex.exp (Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) * f t
      = (Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) +
          Complex.exp (Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ))) * f t := by ring
    _ = 2 * ((Real.cos (π * ((m.natAbs : ℕ) : ℝ) * t) : ℂ) * f t) := by rw [hcos]; ring

/-- 1D Fourier IBP on `[0, 2]` for an even-reflected `C¹` function `t ↦ f(fold1D t)`. -/
private lemma intervalIntegral_fold1D_ibp (m : ℤ) {f f' : ℝ → ℂ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf'_cont : Continuous f') :
    ∫ t in (0 : ℝ)..2, Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) *
        ((if t ≤ 1 then (1 : ℂ) else -1) * f' (fold1D t)) =
      (Complex.I * (π : ℂ) * (m : ℂ)) *
        ∫ t in (0 : ℝ)..2, Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) * f (fold1D t) := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have he_cont : Continuous (fun t : ℝ => Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hf_fold_cont : Continuous (fun t : ℝ => Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) * f (fold1D t)) :=
    he_cont.mul (hf_cont.comp continuous_fold1D)
  have hintL1 : IntervalIntegrable (fun t : ℝ => Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) *
      ((if t ≤ 1 then (1 : ℂ) else -1) * f' (fold1D t))) volume 0 1 := by
    refine ((he_cont.mul hf'_cont).intervalIntegrable 0 1).congr fun t ht => ?_
    rw [uIoc_of_le zero_le_one] at ht
    simp [fold1D, ht.2]
  have hintL2 : IntervalIntegrable (fun t : ℝ => Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) *
      ((if t ≤ 1 then (1 : ℂ) else -1) * f' (fold1D t))) volume 1 2 := by
    have h2c : Continuous (fun t : ℝ => Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) *
        ((-1 : ℂ) * f' ((2 : ℝ) - t))) :=
      he_cont.mul ((continuous_const (y := (-1 : ℂ))).mul
        (hf'_cont.comp ((continuous_const (y := (2 : ℝ))).sub continuous_id)))
    refine (h2c.intervalIntegrable (μ := volume) 1 2).congr fun t ht => ?_
    rw [uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
    have hgt : ¬ (t ≤ 1) := by linarith [ht.1]
    simp [fold1D, hgt]
  rw [← intervalIntegral.integral_add_adjacent_intervals hintL1 hintL2,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hf_fold_cont.intervalIntegrable (μ := volume) 0 1)
      (hf_fold_cont.intervalIntegrable (μ := volume) 1 2)]
  -- FTC on `[0, 1]`
  have hpiece1 : ∫ t in (0 : ℝ)..1, Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) *
        ((if t ≤ 1 then (1 : ℂ) else -1) * f' (fold1D t)) =
      Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ)) * f 1 - f 0 +
      (Complex.I * (π : ℂ) * (m : ℂ)) *
        ∫ t in (0 : ℝ)..1, Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) * f (fold1D t) := by
    have h1a : Continuous (fun t : ℝ => (-Complex.I * (π : ℂ) * (m : ℂ)) *
        Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) * f t) :=
      (continuous_const.mul he_cont).mul hf_cont
    have h1b : Continuous (fun t : ℝ => Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) * f' t) :=
      he_cont.mul hf'_cont
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) * f t)
      (f' := fun t : ℝ => (-Complex.I * (π : ℂ) * (m : ℂ)) *
          Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) * f t +
          Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) * f' t)
      (fun t _ => by
        have h1 : HasDerivAt (fun y : ℝ => Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (y : ℂ)))
            (Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) * (-Complex.I * (π : ℂ) * (m : ℂ))) t := by
          have ha : HasDerivAt (fun y : ℝ => -Complex.I * (π : ℂ) * (m : ℂ) * (y : ℂ))
              (-Complex.I * (π : ℂ) * (m : ℂ)) t := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-Complex.I * (π : ℂ) * (m : ℂ))
          exact ha.cexp
        refine (h1.mul (hf t)).congr_deriv ?_; ring)
      ((h1a.add h1b).intervalIntegrable (μ := volume) 0 1)
    rw [intervalIntegral.integral_add (h1a.intervalIntegrable (μ := volume) 0 1)
      (h1b.intervalIntegrable (μ := volume) 0 1)] at hftc
    have hL : ∫ t in (0 : ℝ)..1, Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) *
          ((if t ≤ 1 then (1 : ℂ) else -1) * f' (fold1D t)) =
        ∫ t in (0 : ℝ)..1, Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) * f' t :=
      intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le zero_le_one] at ht; simp [fold1D, ht.2]
    have hR : ∫ t in (0 : ℝ)..1, Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) * f (fold1D t) =
        ∫ t in (0 : ℝ)..1, Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) * f t :=
      intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le zero_le_one] at ht; simp [fold1D, ht.2]
    have hmul : ∫ t in (0 : ℝ)..1, (-Complex.I * (π : ℂ) * (m : ℂ)) *
          Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) * f t =
        (-Complex.I * (π : ℂ) * (m : ℂ)) *
          ∫ t in (0 : ℝ)..1, Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) * f t := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ => by ring
    rw [hmul] at hftc
    simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hftc
    rw [hL, hR]
    linear_combination hftc
  -- FTC on `[1, 2]`
  have hpiece2 : ∫ t in (1 : ℝ)..2, Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) *
        ((if t ≤ 1 then (1 : ℂ) else -1) * f' (fold1D t)) =
      Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * 2) * f 0 -
        Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ)) * f 1 +
      (Complex.I * (π : ℂ) * (m : ℂ)) *
        ∫ t in (1 : ℝ)..2, Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) * f (fold1D t) := by
    have h2a : Continuous (fun t : ℝ => (-Complex.I * (π : ℂ) * (m : ℂ)) *
        Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) * f ((2 : ℝ) - t)) :=
      (continuous_const.mul he_cont).mul (hf_cont.comp ((continuous_const (y := (2 : ℝ))).sub continuous_id))
    have h2b : Continuous (fun t : ℝ => Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) *
        ((-1 : ℂ) * f' ((2 : ℝ) - t))) :=
      he_cont.mul ((continuous_const (y := (-1 : ℂ))).mul
        (hf'_cont.comp ((continuous_const (y := (2 : ℝ))).sub continuous_id)))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) * f (2 - t))
      (f' := fun t : ℝ => (-Complex.I * (π : ℂ) * (m : ℂ)) *
          Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) * f (2 - t) +
          Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) * (-1 * f' (2 - t)))
      (fun t _ => by
        have h1 : HasDerivAt (fun y : ℝ => Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (y : ℂ)))
            (Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) * (-Complex.I * (π : ℂ) * (m : ℂ))) t := by
          have ha : HasDerivAt (fun y : ℝ => -Complex.I * (π : ℂ) * (m : ℂ) * (y : ℂ))
              (-Complex.I * (π : ℂ) * (m : ℂ)) t := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-Complex.I * (π : ℂ) * (m : ℂ))
          exact ha.cexp
        have h2 : HasDerivAt (fun y : ℝ => f (2 - y)) (-1 * f' (2 - t)) t := by
          have hs : HasDerivAt (fun y : ℝ => (2 : ℝ) - y) (-1 : ℝ) t := by
            simpa using (hasDerivAt_id t).const_sub (2 : ℝ)
          simpa [Function.comp_def, Complex.real_smul] using (hf (2 - t)).scomp t hs
        refine (h1.mul h2).congr_deriv ?_; ring)
      ((h2a.add h2b).intervalIntegrable (μ := volume) 1 2)
    rw [intervalIntegral.integral_add (h2a.intervalIntegrable (μ := volume) 1 2)
      (h2b.intervalIntegrable (μ := volume) 1 2)] at hftc
    have hL : ∫ t in (1 : ℝ)..2, Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) *
          ((if t ≤ 1 then (1 : ℂ) else -1) * f' (fold1D t)) =
        ∫ t in (1 : ℝ)..2, Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) * (-1 * f' (2 - t)) :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => by
        rw [uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
        have hgt : ¬ (t ≤ 1) := by linarith [ht.1]
        simp [fold1D, hgt])
    have hR : ∫ t in (1 : ℝ)..2, Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) * f (fold1D t) =
        ∫ t in (1 : ℝ)..2, Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) * f (2 - t) :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => by
        rw [uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
        have hgt : ¬ (t ≤ 1) := by linarith [ht.1]
        simp [fold1D, hgt])
    have hmul : ∫ t in (1 : ℝ)..2, (-Complex.I * (π : ℂ) * (m : ℂ)) *
          Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) * f (2 - t) =
        (-Complex.I * (π : ℂ) * (m : ℂ)) *
          ∫ t in (1 : ℝ)..2, Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * (t : ℂ)) * f (2 - t) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ => by ring
    rw [hmul] at hftc
    simp only [Complex.ofReal_ofNat, Complex.ofReal_one, mul_one,
      show (2 : ℝ) - 2 = 0 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num] at hftc
    rw [hL, hR]
    linear_combination hftc
  have hexp2 : Complex.exp (-Complex.I * (π : ℂ) * (m : ℂ) * 2) = 1 := by
    have harg : -Complex.I * (π : ℂ) * (m : ℂ) * 2 = ((-m : ℤ) : ℂ) * (2 * π * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  rw [hpiece1, hpiece2, hexp2, one_mul]
  ring

/-- 1D Neumann IBP on `[0, 1]` for smooth `f` and `neumannCos1D 1 n`:
`∫_0^1 c'_n(t) f'(t) dt = (π n)² ∫_0^1 c_n(t) f(t) dt`. -/
private lemma intervalIntegral_neumannCos1DDeriv_ibp (n : ℕ) {f f' : ℝ → ℂ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf'_cont : Continuous f') :
    ∫ t in (0 : ℝ)..1, (neumannCos1DDeriv 1 n t : ℂ) * f' t =
      (((π * (n : ℝ)) ^ 2 : ℝ) : ℂ) * ∫ t in (0 : ℝ)..1, (neumannCos1D 1 n t : ℂ) * f t := by
  by_cases hn : n = 0
  · subst hn; simp [neumannCos1DDeriv]
  · have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
    have hderiv_c' : ∀ t : ℝ, HasDerivAt (fun y : ℝ => (neumannCos1DDeriv 1 n y : ℂ))
        (((-((π * (n : ℝ)) ^ 2) * neumannCos1D 1 n t : ℝ) : ℂ)) t := fun t => by
      have hr : HasDerivAt (neumannCos1DDeriv 1 n) (-((π * (n : ℝ)) ^ 2) * neumannCos1D 1 n t) t := by
        unfold neumannCos1DDeriv neumannCos1D
        simp only [hn, ↓reduceIte, div_one]
        have harg : HasDerivAt (fun y : ℝ => π * (n : ℝ) * y) (π * (n : ℝ)) t := by
          simpa using (hasDerivAt_id t).const_mul (π * (n : ℝ))
        refine (((Real.hasDerivAt_sin (π * (n : ℝ) * t)).comp t harg).const_mul
          (-(Real.sqrt 2 * (π * (n : ℝ))))).congr_deriv ?_
        ring
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hr
    have h1c : Continuous (fun t : ℝ => (((-((π * (n : ℝ)) ^ 2) * neumannCos1D 1 n t : ℝ) : ℂ) * f t)) :=
      (Complex.continuous_ofReal.comp (continuous_const.mul (continuous_neumannCos1D 1 n))).mul hf_cont
    have h2c : Continuous (fun t : ℝ => (neumannCos1DDeriv 1 n t : ℂ) * f' t) :=
      (Complex.continuous_ofReal.comp (continuous_neumannCos1DDeriv 1 n)).mul hf'_cont
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => (neumannCos1DDeriv 1 n t : ℂ) * f t)
      (f' := fun t : ℝ => (((-((π * (n : ℝ)) ^ 2) * neumannCos1D 1 n t : ℝ) : ℂ) * f t) +
          (neumannCos1DDeriv 1 n t : ℂ) * f' t)
      (fun t _ => (hderiv_c' t).mul (hf t))
      ((h1c.add h2c).intervalIntegrable (μ := volume) 0 1)
    rw [intervalIntegral.integral_add (h1c.intervalIntegrable (μ := volume) 0 1)
      (h2c.intervalIntegrable (μ := volume) 0 1)] at hftc
    have hb0 : neumannCos1DDeriv 1 n 0 = 0 := by simp [neumannCos1DDeriv, hn]
    have hb1 : neumannCos1DDeriv 1 n 1 = 0 := by
      simp only [neumannCos1DDeriv, hn, ↓reduceIte, div_one, mul_one]
      rw [show π * (n : ℝ) = (n : ℝ) * π by ring, Real.sin_nat_mul_pi, mul_zero]
    rw [hb0, hb1, Complex.ofReal_zero, zero_mul, zero_mul, sub_self] at hftc
    have hmul : ∫ t in (0 : ℝ)..1, (((-((π * (n : ℝ)) ^ 2) * neumannCos1D 1 n t : ℝ) : ℂ) * f t) =
        -(((π * (n : ℝ)) ^ 2 : ℝ) : ℂ) * ∫ t in (0 : ℝ)..1, (neumannCos1D 1 n t : ℂ) * f t := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ => by push_cast; ring
    rw [hmul] at hftc
    linear_combination hftc

/-- Coordinate slice Fubini on `openOriginCube s = (0, s)³`: splits coordinate `k : Fin 3` out. -/
private lemma setIntegral_openOriginCube_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℝ} (hs : 0 ≤ s) (k : Fin 3) {f : Vec3 → E} (hf : Continuous f) :
    ∫ x in openOriginCube s, f x =
      ∫ y in (Set.univ.pi fun _ : Fin 2 => Ioo (0 : ℝ) s),
        ∫ t in (0 : ℝ)..s, f (WithLp.toLp 2 (k.insertNth t y)) := by
  let e : (ℝ × (Fin 2 → ℝ)) ≃ᵐ Vec3 :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) k).symm.trans (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    (PiLp.volume_preserving_toLp (Fin 3)).comp
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) k).symm
  let Bperp : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 => Ioo (0 : ℝ) s
  have hpre : e ⁻¹' openOriginCube s = Ioo (0 : ℝ) s ×ˢ Bperp := by
    ext ⟨t, y⟩
    simp only [mem_preimage, openOriginCube, openOriginCubeD, openBox, mem_ofPred_eq, mem_prod,
      mem_Ioo, Bperp, Set.mem_univ_pi]
    constructor
    · intro h
      refine ⟨by simpa [e] using h k, fun r => by simpa [e] using h (k.succAbove r)⟩
    · rintro ⟨ht, hy⟩ j
      refine k.succAboveCases ?_ ?_ j
      · simpa [e] using ht
      · intro r; simpa [e] using hy r
  have hint : Integrable (fun p : ℝ × (Fin 2 → ℝ) => f (e p))
      ((volume.restrict (Ioo (0 : ℝ) s)).prod (volume.restrict Bperp)) := by
    rw [Measure.prod_restrict, ← hpre]
    have hbox : IntegrableOn f (openOriginCube s) volume :=
      (hf.continuousOn.integrableOn_compact (isCompact_closedBox _ _)).mono_set (openBox_subset_closedBox _ _)
    exact ((hmp.restrict_preimage (measurableSet_openBox _ _)).integrable_comp_emb e.measurableEmbedding).2 hbox
  rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding f (openOriginCube s), hpre,
    ← Measure.prod_restrict, integral_prod_symm _ hint]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioo) fun y _ => ?_
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hs]
  rfl

private lemma continuous_insertNth (k : Fin 3) (y : Fin 2 → ℝ) :
    Continuous (fun t : ℝ => WithLp.toLp 2 (k.insertNth (α := fun _ : Fin 3 => ℝ) t y)) := by
  have heq : (fun t : ℝ => WithLp.toLp 2 (k.insertNth (α := fun _ : Fin 3 => ℝ) t y)) =
      fun t => WithLp.toLp 2 (k.insertNth (α := fun _ : Fin 3 => ℝ) 0 y) + t • stdBasis k := by
    funext t; ext j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, stdBasis_apply]
    refine k.succAboveCases ?_ ?_ j
    · simp
    · intro i; simp [Fin.succAbove_ne k i]
  rw [heq]
  exact continuous_const.add (continuous_id.smul continuous_const)

/-- Coordinatewise `fderiv` helper for smooth `ψ : Vec3 → ℂ` along `t ↦ k.insertNth t y`. -/
private lemma hasDerivAt_insertNth_smooth {ψ : Vec3 → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (k : Fin 3) (y : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun r : ℝ => ψ (WithLp.toLp 2 (k.insertNth (α := fun _ : Fin 3 => ℝ) r y)))
      (gradCComplex ψ (WithLp.toLp 2 (k.insertNth (α := fun _ : Fin 3 => ℝ) t y)) k) t := by
  have hpath : HasDerivAt (fun r : ℝ => WithLp.toLp 2 (k.insertNth (α := fun _ : Fin 3 => ℝ) r y)) (stdBasis k) t := by
    have heq : (fun r : ℝ => WithLp.toLp 2 (k.insertNth (α := fun _ : Fin 3 => ℝ) r y)) =
        fun r => WithLp.toLp 2 (k.insertNth (α := fun _ : Fin 3 => ℝ) 0 y) + r • stdBasis k := by
      funext r; ext j
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, stdBasis_apply]
      refine k.succAboveCases ?_ ?_ j
      · simp
      · intro i; simp [Fin.succAbove_ne k i]
    rw [heq]
    have h1 := ((hasDerivAt_id' t).smul_const (stdBasis k)).const_add
      (WithLp.toLp 2 (k.insertNth (α := fun _ : Fin 3 => ℝ) 0 y))
    simpa only [one_smul] using h1
  have hfd := (hψ.differentiable (by simp) (WithLp.toLp 2 (k.insertNth (α := fun _ : Fin 3 => ℝ) t y))).hasFDerivAt
  have hc := hfd.comp_hasDerivAt t hpath
  simpa [Function.comp_def, gradCComplex_apply] using hc

/-- **Smooth Parseval identity on `(0, 1)³`** for the Neumann gradient basis:
for every `ψ ∈ C_c^∞(ℝ³; ℂ)`,
`HasSum (fun n : {n : Fin 3 → ℕ // n ≠ 0} => ‖⟪neumannGradLp one_pos n, gradPsiLp⟫_ℂ‖ ^ 2) (‖gradPsiLp‖ ^ 2)`. -/
private lemma hasSum_inner_neumannGradLp_unit_smooth {ψ : Vec3 → ℂ} (hψ : ContDiff ℝ ∞ ψ) :
    let hmem : MemLp (gradCComplex ψ) 2 (volume.restrict (openOriginCube 1)) :=
      memLp_openOriginCube_of_continuous ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp
        (continuous_pi fun k => (hψ.continuous_fderiv (by simp)).clm_apply continuous_const)) 1
    let gLp : VecFieldL2 (openOriginCube 1) := hmem.toLp (gradCComplex ψ)
    HasSum (fun n : {n : Fin 3 → ℕ // n ≠ 0} => ‖⟪neumannGradLp one_pos n, gLp⟫_ℂ‖ ^ 2) (‖gLp‖ ^ 2) := by
  intro hmem gLp
  have hgrad_cont : Continuous (gradCComplex ψ) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp
      (continuous_pi fun k => (hψ.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hg_cont : ∀ k : Fin 3, Continuous (fun x : Vec3 => gradCComplex ψ x k) := fun k =>
    (EuclideanSpace.proj (𝕜 := ℂ) k).continuous.comp hgrad_cont
  -- Step 1: Even-reflected `F(x) = ψ(fold3D x)` and `G_k(x) = foldSign(x_k) ∂_k ψ(fold3D x)` on `UnitAddTorus (Fin 3)`!
  let F_Q2 : Vec3 → ℂ := fun x => ψ (fold3D x)
  let G_Q2 : Fin 3 → Vec3 → ℂ := fun k x => (if x k ≤ 1 then (1 : ℂ) else -1) * gradCComplex ψ (fold3D x) k
  have hF_Q2_cont : Continuous F_Q2 := hψ.continuous.comp continuous_fold3D
  have hF_mem : MemLp (fun z : UnitAddTorus (Fin 3) => F_Q2 (torusToCube2Vec3 z)) 2 volume := by
    have h1 : MemLp F_Q2 2 (volume.restrict (openOriginCube 2)) :=
      memLp_openOriginCube_of_continuous hF_Q2_cont 2
    have hsm := h1.smul_measure (c := ENNReal.ofReal ((2⁻¹ : ℝ) ^ 3)) ENNReal.ofReal_ne_top
    rw [← map_torusToCube2Vec3] at hsm
    exact (memLp_map_measure_iff hsm.aestronglyMeasurable measurable_torusToCube2Vec3.aemeasurable).1 hsm
  have hG_Q2_mem : ∀ k : Fin 3, MemLp (G_Q2 k) 2 (volume.restrict (openOriginCube 2)) := fun k => by
    have h2 : MemLp (fun x : Vec3 => gradCComplex ψ (fold3D x) k) 2 (volume.restrict (openOriginCube 2)) :=
      memLp_openOriginCube_of_continuous ((hg_cont k).comp continuous_fold3D) 2
    have hm : AEStronglyMeasurable (G_Q2 k) (volume.restrict (openOriginCube 2)) :=
      ((Measurable.ite (measurableSet_le (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable measurable_const)
        measurable_const measurable_const).aestronglyMeasurable).mul h2.aestronglyMeasurable
    refine h2.mono hm (Eventually.of_forall fun x => ?_)
    dsimp only [G_Q2]
    split_ifs <;> simp
  have hG_mem : ∀ k : Fin 3, MemLp (fun z : UnitAddTorus (Fin 3) => G_Q2 k (torusToCube2Vec3 z)) 2 volume := fun k => by
    have hsm := (hG_Q2_mem k).smul_measure (c := ENNReal.ofReal ((2⁻¹ : ℝ) ^ 3)) ENNReal.ofReal_ne_top
    rw [← map_torusToCube2Vec3] at hsm
    exact (memLp_map_measure_iff hsm.aestronglyMeasurable measurable_torusToCube2Vec3.aemeasurable).1 hsm
  let F_Lp : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 3))) := hF_mem.toLp _
  let G_Lp : Fin 3 → Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 3))) := fun k => (hG_mem k).toLp _
  -- Step 2: Express `mFourierCoeff` via integrals over `openOriginCube 2`!
  have hcoeff_F : ∀ m : Fin 3 → ℤ,
      UnitAddTorus.mFourierCoeff F_Lp m =
        ((2⁻¹ : ℝ) ^ 3 : ℂ) * ∫ x in openOriginCube 2,
          Complex.exp (-Complex.I * (π : ℂ) * ∑ j : Fin 3, (m j : ℂ) * (x j : ℂ)) * F_Q2 x := fun m => by
    have h1 : UnitAddTorus.mFourierCoeff F_Lp m = UnitAddTorus.mFourierCoeff (fun z => F_Q2 (torusToCube2Vec3 z)) m := by
      unfold UnitAddTorus.mFourierCoeff
      exact integral_congr_ae (hF_mem.coeFn_toLp.mono fun z hz => by dsimp only; rw [hz])
    rw [h1, UnitAddTorus.mFourierCoeff_eq_integral _ m (fun _ => 0)]
    let S : Set (Fin 3 → ℝ) := {x : Fin 3 → ℝ | ∀ j, x j ∈ Ioc (0 : ℝ) (0 + 1)}
    have hS_meas : MeasurableSet S := MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
    have h2 : ∫ (x : Fin 3 → ℝ) in S, UnitAddTorus.mFourier (-m) (fun i => x i) • F_Q2 (torusToCube2Vec3 (fun i => x i)) =
        ∫ z : UnitAddTorus (Fin 3),
          (fun w : Vec3 => Complex.exp (-Complex.I * (π : ℂ) * ∑ j : Fin 3, (m j : ℂ) * (w j : ℂ)) * F_Q2 w)
            (torusToCube2Vec3 z) := by
      rw [UnitAddTorus.integral_preimage _ (fun _ => 0)]
      refine setIntegral_congr_fun hS_meas fun x hx => ?_
      have hx' : ∀ j, x j ∈ Ioc (0 : ℝ) 1 := fun j => by simpa only [zero_add] using hx j
      rw [smul_eq_mul, mFourier_neg_eq_exp_torusToCube2Vec3 m hx']
    rw [h2, integral_torusToCube2Vec3
      (fun w : Vec3 => Complex.exp (-Complex.I * (π : ℂ) * ∑ j : Fin 3, (m j : ℂ) * (w j : ℂ)) * F_Q2 w),
      Complex.real_smul]; push_cast; rfl
  have hcoeff_G : ∀ (k : Fin 3) (m : Fin 3 → ℤ),
      UnitAddTorus.mFourierCoeff (G_Lp k) m =
        ((2⁻¹ : ℝ) ^ 3 : ℂ) * ∫ x in openOriginCube 2,
          Complex.exp (-Complex.I * (π : ℂ) * ∑ j : Fin 3, (m j : ℂ) * (x j : ℂ)) * G_Q2 k x := fun k m => by
    have h1 : UnitAddTorus.mFourierCoeff (G_Lp k) m =
        UnitAddTorus.mFourierCoeff (fun z => G_Q2 k (torusToCube2Vec3 z)) m := by
      unfold UnitAddTorus.mFourierCoeff
      exact integral_congr_ae ((hG_mem k).coeFn_toLp.mono fun z hz => by dsimp only; rw [hz])
    rw [h1, UnitAddTorus.mFourierCoeff_eq_integral _ m (fun _ => 0)]
    let S : Set (Fin 3 → ℝ) := {x : Fin 3 → ℝ | ∀ j, x j ∈ Ioc (0 : ℝ) (0 + 1)}
    have hS_meas : MeasurableSet S := MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
    have h2 : ∫ (x : Fin 3 → ℝ) in S, UnitAddTorus.mFourier (-m) (fun i => x i) • G_Q2 k (torusToCube2Vec3 (fun i => x i)) =
        ∫ z : UnitAddTorus (Fin 3),
          (fun w : Vec3 => Complex.exp (-Complex.I * (π : ℂ) * ∑ j : Fin 3, (m j : ℂ) * (w j : ℂ)) * G_Q2 k w)
            (torusToCube2Vec3 z) := by
      rw [UnitAddTorus.integral_preimage _ (fun _ => 0)]
      refine setIntegral_congr_fun hS_meas fun x hx => ?_
      have hx' : ∀ j, x j ∈ Ioc (0 : ℝ) 1 := fun j => by simpa only [zero_add] using hx j
      rw [smul_eq_mul, mFourier_neg_eq_exp_torusToCube2Vec3 m hx']
    rw [h2, integral_torusToCube2Vec3
      (fun w : Vec3 => Complex.exp (-Complex.I * (π : ℂ) * ∑ j : Fin 3, (m j : ℂ) * (w j : ℂ)) * G_Q2 k w),
      Complex.real_smul]; push_cast; rfl
  -- Step 3: Exact Fourier derivative relation `Ĝ_k(m) = (I * π * m_k) F̂(m)` via 1D FTC on `[0, 1]` and `[1, 2]`!
  have hG_rel : ∀ (k : Fin 3) (m : Fin 3 → ℤ),
      UnitAddTorus.mFourierCoeff (G_Lp k) m =
        (Complex.I * (π : ℂ) * (m k : ℂ)) * UnitAddTorus.mFourierCoeff F_Lp m := fun k m => by
    rw [hcoeff_G k m, hcoeff_F m]
    have hgoal : ∫ x in openOriginCube 2,
          Complex.exp (-Complex.I * (π : ℂ) * ∑ j : Fin 3, (m j : ℂ) * (x j : ℂ)) * G_Q2 k x =
        (Complex.I * (π : ℂ) * (m k : ℂ)) * ∫ x in openOriginCube 2,
          Complex.exp (-Complex.I * (π : ℂ) * ∑ j : Fin 3, (m j : ℂ) * (x j : ℂ)) * F_Q2 x := by
      -- Split off coordinate `k` on `openOriginCube 2` via `piFinSuccAbove`!
      let e : (ℝ × (Fin 2 → ℝ)) ≃ᵐ Vec3 :=
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) k).symm.trans (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
      have hmp : MeasurePreserving e (volume.prod volume) volume :=
        (PiLp.volume_preserving_toLp (Fin 3)).comp
          (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) k).symm
      let Bperp : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 => Ioo (0 : ℝ) 2
      have hpre : e ⁻¹' openOriginCube 2 = Ioo (0 : ℝ) 2 ×ˢ Bperp := by
        ext ⟨t, y⟩
        simp only [mem_preimage, openOriginCube, openOriginCubeD, openBox, mem_ofPred_eq, mem_prod,
          mem_Ioo, Bperp, Set.mem_univ_pi]
        constructor
        · intro h; refine ⟨by simpa [e] using h k, fun r => by simpa [e] using h (k.succAbove r)⟩
        · rintro ⟨ht, hy⟩ j; refine k.succAboveCases ?_ ?_ j
          · simpa [e] using ht
          · intro r; simpa [e] using hy r
      have he_cont : Continuous (fun x : Vec3 => Complex.exp (-Complex.I * (π : ℂ) * ∑ j : Fin 3, (m j : ℂ) * (x j : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul (continuous_finsetSum Finset.univ fun j _ =>
          continuous_const.mul (Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) j).continuous)))
      have hintG : Integrable (fun p : ℝ × (Fin 2 → ℝ) =>
          Complex.exp (-Complex.I * (π : ℂ) * ∑ j : Fin 3, (m j : ℂ) * (e p j : ℂ)) * G_Q2 k (e p))
          ((volume.restrict (Ioo (0 : ℝ) 2)).prod (volume.restrict Bperp)) := by
        rw [Measure.prod_restrict, ← hpre]
        have h1 : IntegrableOn (fun x : Vec3 =>
            Complex.exp (-Complex.I * (π : ℂ) * ∑ j : Fin 3, (m j : ℂ) * (x j : ℂ)) * G_Q2 k x)
            (openOriginCube 2) volume := by
          have : IsFiniteMeasure (volume.restrict (openOriginCube 2)) :=
            ⟨by rw [Measure.restrict_apply_univ]; exact volume_openBox_lt_top _ _⟩
          have hL1 : IntegrableOn (G_Q2 k) (openOriginCube 2) volume :=
            memLp_one_iff_integrable.mp ((hG_Q2_mem k).mono_exponent one_le_two)
          refine hL1.norm.mono' (he_cont.aestronglyMeasurable.mul hL1.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
          rw [norm_mul, show -Complex.I * (π : ℂ) * ∑ j : Fin 3, (m j : ℂ) * (x j : ℂ) =
              ((-(π * ∑ j : Fin 3, (m j : ℝ) * x j) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul]
        exact ((hmp.restrict_preimage (measurableSet_openBox _ _)).integrable_comp_emb e.measurableEmbedding).2 h1
      have hEF_cont : Continuous (fun x : Vec3 =>
          Complex.exp (-Complex.I * (π : ℂ) * ∑ j : Fin 3, (m j : ℂ) * (x j : ℂ)) * F_Q2 x) :=
        he_cont.mul hF_Q2_cont
      rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding _ (openOriginCube 2), hpre,
        ← Measure.prod_restrict, integral_prod_symm _ hintG,
        setIntegral_openOriginCube_split (by norm_num : (0 : ℝ) ≤ 2) k hEF_cont,
        ← integral_const_mul]
      refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioo) fun y _ => ?_
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
      let c_perp : ℂ := Complex.exp (-Complex.I * (π : ℂ) * ∑ r : Fin 2, (m (k.succAbove r) : ℂ) * (y r : ℂ))
      let yfold : Fin 2 → ℝ := fun r => fold1D (y r)
      have hfactor_e : ∀ t : ℝ,
          Complex.exp (-Complex.I * (π : ℂ) * ∑ j : Fin 3, (m j : ℂ) * ((WithLp.toLp 2 (k.insertNth t y) : Vec3) j : ℂ)) =
            c_perp * Complex.exp (-Complex.I * (π : ℂ) * (m k : ℂ) * (t : ℂ)) := fun t => by
        dsimp only [c_perp]; rw [← Complex.exp_add]; congr 1
        rw [Fin.sum_univ_succAbove _ k]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        ring
      have hfold_ins : ∀ t : ℝ, fold3D (WithLp.toLp 2 (k.insertNth t y)) =
          WithLp.toLp 2 (k.insertNth (fold1D t) yfold) := fun t => by
        ext j; refine k.succAboveCases ?_ ?_ j
        · simp [fold3D]
        · intro r; simp [fold3D, yfold]
      have hLrew : (fun t : ℝ => Complex.exp (-Complex.I * (π : ℂ) * ∑ j : Fin 3, (m j : ℂ) * (e (t, y) j : ℂ)) *
            G_Q2 k (e (t, y))) =
          fun t : ℝ => c_perp * (Complex.exp (-Complex.I * (π : ℂ) * (m k : ℂ) * (t : ℂ)) *
            ((if t ≤ 1 then (1 : ℂ) else -1) * gradCComplex ψ (WithLp.toLp 2 (k.insertNth (fold1D t) yfold)) k)) := by
        funext t
        have he_val : e (t, y) = WithLp.toLp 2 (k.insertNth t y) := rfl
        rw [he_val, hfactor_e t]
        simp only [G_Q2, hfold_ins t, Fin.insertNth_apply_same]; ring
      have hRrew : (fun t : ℝ => Complex.exp (-Complex.I * (π : ℂ) * ∑ j : Fin 3, (m j : ℂ) *
            ((WithLp.toLp 2 (k.insertNth t y) : Vec3) j : ℂ)) * F_Q2 (WithLp.toLp 2 (k.insertNth t y))) =
          fun t : ℝ => c_perp * (Complex.exp (-Complex.I * (π : ℂ) * (m k : ℂ) * (t : ℂ)) *
            ψ (WithLp.toLp 2 (k.insertNth (fold1D t) yfold))) := by
        funext t; rw [hfactor_e t]; simp only [F_Q2, hfold_ins t]; ring
      rw [hLrew, hRrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hibp := intervalIntegral_fold1D_ibp (m k)
        (fun t => hasDerivAt_insertNth_smooth hψ k yfold t)
        ((hg_cont k).comp (continuous_insertNth k yfold))
      rw [hibp]; ring
    rw [hgoal]; ring
  -- Step 4: Evaluate `mFourierCoeff F_Lp m = ∫_{Q₁} (∏_j cos(π |m_j| x_j)) * ψ(x) dx`!
  have hF_cos : ∀ m : Fin 3 → ℤ,
      UnitAddTorus.mFourierCoeff F_Lp m =
        ∫ x in openOriginCube 1, ((∏ j : Fin 3, Real.cos (π * ((m j).natAbs : ℝ) * x j) : ℝ) : ℂ) * ψ x := fun m => by
    rw [hcoeff_F m]
    -- Apply 1D folding sequentially in coordinates `0`, `1`, `2` via `setIntegral_openOriginCube_split`!
    have hfold_coord : ∀ (f : Vec3 → ℂ), Continuous f →
        ∀ (k : Fin 3) (a : Fin 3 → ℝ), (∀ j, 0 ≤ a j) → a k = 2 →
          ∫ x in openBox (fun _ => 0) a,
            Complex.exp (-Complex.I * (π : ℂ) * (m k : ℂ) * (x k : ℂ)) *
              f (WithLp.toLp 2 (Function.update (fun j => x j) k (fold1D (x k)))) =
          2 * ∫ x in openBox (fun _ => 0) (Function.update a k 1),
            (Real.cos (π * ((m k).natAbs : ℝ) * x k) : ℂ) * f x := fun f hf k a ha hak => by
      let e : (ℝ × (Fin 2 → ℝ)) ≃ᵐ Vec3 :=
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) k).symm.trans (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
      have hmp : MeasurePreserving e (volume.prod volume) volume :=
        (PiLp.volume_preserving_toLp (Fin 3)).comp
          (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) k).symm
      let Bperp : Set (Fin 2 → ℝ) := Set.univ.pi fun r : Fin 2 => Ioo (0 : ℝ) (a (k.succAbove r))
      have hpre1 : e ⁻¹' openBox (fun _ => 0) a = Ioo (0 : ℝ) 2 ×ˢ Bperp := by
        ext ⟨t, y⟩; simp only [mem_preimage, openBox, mem_ofPred_eq, mem_prod, mem_Ioo, Bperp, Set.mem_univ_pi]
        constructor
        · intro h; refine ⟨by simpa [e, hak] using h k, fun r => by simpa [e] using h (k.succAbove r)⟩
        · rintro ⟨ht, hy⟩ j; refine k.succAboveCases ?_ ?_ j
          · simpa [e, hak] using ht
          · intro r; simpa [e] using hy r
      have hpre2 : e ⁻¹' openBox (fun _ => 0) (Function.update a k 1) = Ioo (0 : ℝ) 1 ×ˢ Bperp := by
        ext ⟨t, y⟩; simp only [mem_preimage, openBox, mem_ofPred_eq, mem_prod, mem_Ioo, Bperp, Set.mem_univ_pi]
        constructor
        · intro h; refine ⟨by simpa [e] using h k, fun r => by simpa [e, Function.update_of_ne (Fin.succAbove_ne k r)] using h (k.succAbove r)⟩
        · rintro ⟨ht, hy⟩ j; refine k.succAboveCases ?_ ?_ j
          · simpa [e] using ht
          · intro r; simpa [e, Function.update_of_ne (Fin.succAbove_ne k r)] using hy r
      have hcontL : Continuous (fun x : Vec3 => Complex.exp (-Complex.I * (π : ℂ) * (m k : ℂ) * (x k : ℂ)) *
          f (WithLp.toLp 2 (Function.update (fun j => x j) k (fold1D (x k))))) := by
        refine (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (EuclideanSpace.proj (𝕜 := ℝ) k).continuous))).mul (hf.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
            (continuous_pi fun j => ?_)))
        by_cases hjk : j = k
        · subst hjk; simp only [Function.update_self]
          exact continuous_fold1D.comp (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
        · simpa [Function.update_of_ne hjk] using (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
      have hcontR : Continuous (fun x : Vec3 => (Real.cos (π * ((m k).natAbs : ℝ) * x k) : ℂ) * f x) :=
        (Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul
          (EuclideanSpace.proj (𝕜 := ℝ) k).continuous))).mul hf
      have hint1 : Integrable (fun p : ℝ × (Fin 2 → ℝ) =>
          Complex.exp (-Complex.I * (π : ℂ) * (m k : ℂ) * (e p k : ℂ)) *
            f (WithLp.toLp 2 (Function.update (fun j => e p j) k (fold1D (e p k)))))
          ((volume.restrict (Ioo (0 : ℝ) 2)).prod (volume.restrict Bperp)) := by
        rw [Measure.prod_restrict, ← hpre1]
        have hbox : IntegrableOn (fun x : Vec3 => Complex.exp (-Complex.I * (π : ℂ) * (m k : ℂ) * (x k : ℂ)) *
            f (WithLp.toLp 2 (Function.update (fun j => x j) k (fold1D (x k)))))
            (openBox (fun _ => 0) a) volume :=
          (hcontL.continuousOn.integrableOn_compact
            (isCompact_closedBox (fun _ : Fin 3 => (0 : ℝ)) a)).mono_set (openBox_subset_closedBox _ _)
        exact ((hmp.restrict_preimage (measurableSet_openBox _ _)).integrable_comp_emb e.measurableEmbedding).2 hbox
      have hint2 : Integrable (fun p : ℝ × (Fin 2 → ℝ) =>
          (Real.cos (π * ((m k).natAbs : ℝ) * e p k) : ℂ) * f (e p))
          ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict Bperp)) := by
        rw [Measure.prod_restrict, ← hpre2]
        have hbox : IntegrableOn (fun x : Vec3 => (Real.cos (π * ((m k).natAbs : ℝ) * x k) : ℂ) * f x)
            (openBox (fun _ => 0) (Function.update a k 1)) volume :=
          (hcontR.continuousOn.integrableOn_compact
            (isCompact_closedBox (fun _ : Fin 3 => (0 : ℝ)) (Function.update a k 1))).mono_set (openBox_subset_closedBox _ _)
        exact ((hmp.restrict_preimage (measurableSet_openBox _ _)).integrable_comp_emb e.measurableEmbedding).2 hbox
      rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding _ (openBox _ a), hpre1,
        ← hmp.setIntegral_preimage_emb e.measurableEmbedding _ (openBox _ (Function.update a k 1)), hpre2,
        ← Measure.prod_restrict, ← Measure.prod_restrict, integral_prod_symm _ hint1, integral_prod_symm _ hint2,
        ← integral_const_mul]
      refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioo) fun y _ => ?_
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
        ← intervalIntegral.integral_of_le zero_le_one]
      have hupd : ∀ t : ℝ, WithLp.toLp 2 (Function.update (fun j => e (t, y) j) k (fold1D (e (t, y) k))) =
          WithLp.toLp 2 (k.insertNth (fold1D t) y) := fun t => by
        ext j; refine k.succAboveCases ?_ ?_ j
        · simp [e]
        · intro r; simp [e]
      have hL : (fun t : ℝ => Complex.exp (-Complex.I * (π : ℂ) * (m k : ℂ) * (e (t, y) k : ℂ)) *
            f (WithLp.toLp 2 (Function.update (fun j => e (t, y) j) k (fold1D (e (t, y) k))))) =
          fun t : ℝ => Complex.exp (-Complex.I * (π : ℂ) * (m k : ℂ) * (t : ℂ)) *
            (fun r : ℝ => f (WithLp.toLp 2 (k.insertNth r y))) (fold1D t) := by
        funext t; rw [hupd t]; dsimp only
        have hek : e (t, y) k = t := by simp [e]
        rw [hek]
      have hR : (fun t : ℝ => (Real.cos (π * ((m k).natAbs : ℝ) * e (t, y) k) : ℂ) * f (e (t, y))) =
          fun t : ℝ => (Real.cos (π * ((m k).natAbs : ℝ) * t) : ℂ) * (fun r : ℝ => f (WithLp.toLp 2 (k.insertNth r y))) t := by
        funext t; dsimp only
        have heval : e (t, y) = WithLp.toLp 2 (k.insertNth t y) := rfl
        have hek : e (t, y) k = t := by simp [e]
        rw [hek, heval]
      rw [hL, hR]
      exact intervalIntegral_fold1D_cexp (m k) (hf.comp (continuous_insertNth k y))
    -- Fold coordinates 0, 1, 2 in sequence!
    let a0 : Fin 3 → ℝ := fun _ => 2
    let a1 : Fin 3 → ℝ := Function.update a0 0 1
    let a2 : Fin 3 → ℝ := Function.update a1 1 1
    let a3 : Fin 3 → ℝ := Function.update a2 2 1
    have hstep0 := hfold_coord
      (fun x => Complex.exp (-Complex.I * (π : ℂ) * (m 1 : ℂ) * (x 1 : ℂ)) *
        Complex.exp (-Complex.I * (π : ℂ) * (m 2 : ℂ) * (x 2 : ℂ)) *
        ψ (WithLp.toLp 2 ![x 0, fold1D (x 1), fold1D (x 2)]))
      (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous))).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous)))).mul
        (hψ.continuous.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun j => by
          fin_cases j
          · exact (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
          · exact continuous_fold1D.comp (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
          · exact continuous_fold1D.comp (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous))))
      0 a0 (fun _ => by norm_num) rfl
    have hstep1 := hfold_coord
      (fun x => (Real.cos (π * ((m 0).natAbs : ℝ) * x 0) : ℂ) *
        Complex.exp (-Complex.I * (π : ℂ) * (m 2 : ℂ) * (x 2 : ℂ)) *
        ψ (WithLp.toLp 2 ![x 0, x 1, fold1D (x 2)]))
      (((Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous))).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous)))).mul
        (hψ.continuous.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun j => by
          fin_cases j
          · exact (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
          · exact (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
          · exact continuous_fold1D.comp (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous))))
      1 a1 (fun j => by fin_cases j <;> simp [a1, a0]) (by simp [a1, a0])
    have hstep2 := hfold_coord
      (fun x => (Real.cos (π * ((m 0).natAbs : ℝ) * x 0) : ℂ) *
        (Real.cos (π * ((m 1).natAbs : ℝ) * x 1) : ℂ) * ψ x)
      (((Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous))).mul
        (Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)))).mul hψ.continuous)
      2 a2 (fun j => by fin_cases j <;> simp [a2, a1, a0]) (by simp [a2, a1, a0])
    have ha3_eq : openBox (fun _ : Fin 3 => (0 : ℝ)) a3 = openOriginCube 1 := by
      ext x; simp only [openBox, openOriginCube, openOriginCubeD, mem_ofPred_eq]
      refine forall_congr' fun j => by fin_cases j <;> simp [a3, a2, a1, a0]
    have hrew0 : ∫ x in openOriginCube 2,
          Complex.exp (-Complex.I * (π : ℂ) * ∑ j : Fin 3, (m j : ℂ) * (x j : ℂ)) * F_Q2 x =
        ∫ x in openBox (fun _ => 0) a0,
          Complex.exp (-Complex.I * (π : ℂ) * (m 0 : ℂ) * (x 0 : ℂ)) *
            (Complex.exp (-Complex.I * (π : ℂ) * (m 1 : ℂ) * (x 1 : ℂ)) *
              Complex.exp (-Complex.I * (π : ℂ) * (m 2 : ℂ) * (x 2 : ℂ)) *
              ψ (WithLp.toLp 2 ![fold1D (x 0), fold1D (x 1), fold1D (x 2)])) := by
      refine setIntegral_congr_fun (measurableSet_openBox _ _) fun x _ => ?_
      have hvec : fold3D x = WithLp.toLp 2 ![fold1D (x 0), fold1D (x 1), fold1D (x 2)] := by
        ext j; fin_cases j <;> rfl
      rw [Fin.sum_univ_three, mul_add, mul_add, Complex.exp_add, Complex.exp_add]
      simp only [F_Q2, hvec, ← mul_assoc]
    have hrew0_eq : (fun x : Vec3 => Complex.exp (-Complex.I * (π : ℂ) * (m 0 : ℂ) * (x 0 : ℂ)) *
          (Complex.exp (-Complex.I * (π : ℂ) * (m 1 : ℂ) * (x 1 : ℂ)) *
            Complex.exp (-Complex.I * (π : ℂ) * (m 2 : ℂ) * (x 2 : ℂ)) *
            ψ (WithLp.toLp 2 ![fold1D (x 0), fold1D (x 1), fold1D (x 2)]))) =
        fun x => Complex.exp (-Complex.I * (π : ℂ) * (m 0 : ℂ) * (x 0 : ℂ)) *
          (fun y : Vec3 => Complex.exp (-Complex.I * (π : ℂ) * (m 1 : ℂ) * (y 1 : ℂ)) *
            Complex.exp (-Complex.I * (π : ℂ) * (m 2 : ℂ) * (y 2 : ℂ)) *
            ψ (WithLp.toLp 2 ![y 0, fold1D (y 1), fold1D (y 2)]))
            (WithLp.toLp 2 (Function.update (fun j => x j) 0 (fold1D (x 0)))) := by
      funext x; simp
    have hrew1 : (fun x : Vec3 => (Real.cos (π * ((m 0).natAbs : ℝ) * x 0) : ℂ) *
          (Complex.exp (-Complex.I * (π : ℂ) * (m 1 : ℂ) * (x 1 : ℂ)) *
            Complex.exp (-Complex.I * (π : ℂ) * (m 2 : ℂ) * (x 2 : ℂ)) *
            ψ (WithLp.toLp 2 ![x 0, fold1D (x 1), fold1D (x 2)]))) =
        fun x => Complex.exp (-Complex.I * (π : ℂ) * (m 1 : ℂ) * (x 1 : ℂ)) *
          (fun y : Vec3 => (Real.cos (π * ((m 0).natAbs : ℝ) * y 0) : ℂ) *
            Complex.exp (-Complex.I * (π : ℂ) * (m 2 : ℂ) * (y 2 : ℂ)) *
            ψ (WithLp.toLp 2 ![y 0, y 1, fold1D (y 2)]))
            (WithLp.toLp 2 (Function.update (fun j => x j) 1 (fold1D (x 1)))) := by
      funext x; simp; ring
    have hrew2 : (fun x : Vec3 => (Real.cos (π * ((m 1).natAbs : ℝ) * x 1) : ℂ) *
          ((Real.cos (π * ((m 0).natAbs : ℝ) * x 0) : ℂ) *
            Complex.exp (-Complex.I * (π : ℂ) * (m 2 : ℂ) * (x 2 : ℂ)) *
            ψ (WithLp.toLp 2 ![x 0, x 1, fold1D (x 2)]))) =
        fun x => Complex.exp (-Complex.I * (π : ℂ) * (m 2 : ℂ) * (x 2 : ℂ)) *
          (fun y : Vec3 => (Real.cos (π * ((m 0).natAbs : ℝ) * y 0) : ℂ) *
            (Real.cos (π * ((m 1).natAbs : ℝ) * y 1) : ℂ) * ψ y)
            (WithLp.toLp 2 (Function.update (fun j => x j) 2 (fold1D (x 2)))) := by
      funext x
      have hvec : WithLp.toLp 2 ![x 0, x 1, fold1D (x 2)] =
          WithLp.toLp 2 (Function.update (fun j => x j) 2 (fold1D (x 2))) := by
        ext j; fin_cases j <;> simp
      simp only [Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), ← hvec]
      ring
    have hrew3 : (fun x : Vec3 => (Real.cos (π * ((m 2).natAbs : ℝ) * x 2) : ℂ) *
          ((Real.cos (π * ((m 0).natAbs : ℝ) * x 0) : ℂ) *
            (Real.cos (π * ((m 1).natAbs : ℝ) * x 1) : ℂ) * ψ x)) =
        fun x => ((∏ j : Fin 3, Real.cos (π * ((m j).natAbs : ℝ) * x j) : ℝ) : ℂ) * ψ x := by
      funext x; rw [Fin.prod_univ_three]; push_cast; ring
    rw [hrew0, hrew0_eq, hstep0, hrew1, hstep1, hrew2, hstep2, ha3_eq, hrew3,
      ← mul_assoc, ← mul_assoc, ← mul_assoc]
    have h8 : ((2⁻¹ : ℝ) ^ 3 : ℂ) * 2 * 2 * 2 = 1 := by norm_num
    rw [h8, one_mul]
  -- Step 5: Compute `∑_k ∫_T ‖G_Lp k‖² = ‖gLp‖²`!
  have hnormG_eq : ∑ k : Fin 3, ∫ z : UnitAddTorus (Fin 3), ‖(G_Lp k : UnitAddTorus (Fin 3) → ℂ) z‖ ^ 2 =
      ‖gLp‖ ^ 2 := by
    have hnorm_k : ∀ k : Fin 3,
        ∫ z : UnitAddTorus (Fin 3), ‖(G_Lp k : UnitAddTorus (Fin 3) → ℂ) z‖ ^ 2 =
          ∫ x in openOriginCube 1, ‖gradCComplex ψ x k‖ ^ 2 := fun k => by
      have h1 : ∫ z : UnitAddTorus (Fin 3), ‖(G_Lp k : UnitAddTorus (Fin 3) → ℂ) z‖ ^ 2 =
          ∫ z : UnitAddTorus (Fin 3), ‖gradCComplex ψ (fold3D (torusToCube2Vec3 z)) k‖ ^ 2 := by
        refine integral_congr_ae ((hG_mem k).coeFn_toLp.mono fun z hz => ?_)
        dsimp only; rw [hz]; dsimp only [G_Q2]; split_ifs <;> simp
      rw [h1, integral_torusToCube2Vec3 (fun w : Vec3 => ‖gradCComplex ψ (fold3D w) k‖ ^ 2), smul_eq_mul]
      -- Fold the real integral `∫_{(0, 2)³} ‖∂_k ψ(fold3D x)‖² = 8 ∫_{(0, 1)³} ‖∂_k ψ(x)‖²`!
      have hfold_real : ∀ (f : Vec3 → ℝ), Continuous f →
          ∫ x in openOriginCube 2, f (fold3D x) = 8 * ∫ x in openOriginCube 1, f x := fun f hf => by
        have hstep : ∀ (g : Vec3 → ℝ), Continuous g →
            ∀ (r : Fin 3) (a : Fin 3 → ℝ), (∀ j, 0 ≤ a j) → a r = 2 →
              ∫ x in openBox (fun _ => 0) a, g (WithLp.toLp 2 (Function.update (fun j => x j) r (fold1D (x r)))) =
                2 * ∫ x in openBox (fun _ => 0) (Function.update a r 1), g x := fun g hg r a ha har => by
          have hC0 : ∫ x in openBox (fun _ => 0) a,
                ((g (WithLp.toLp 2 (Function.update (fun j => x j) r (fold1D (x r)))) : ℝ) : ℂ) =
              2 * ∫ x in openBox (fun _ => 0) (Function.update a r 1), ((g x : ℝ) : ℂ) := by
            let e : (ℝ × (Fin 2 → ℝ)) ≃ᵐ Vec3 :=
              (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) r).symm.trans (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
            have hmp : MeasurePreserving e (volume.prod volume) volume :=
              (PiLp.volume_preserving_toLp (Fin 3)).comp
                (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) r).symm
            let Bperp : Set (Fin 2 → ℝ) := Set.univ.pi fun i : Fin 2 => Ioo (0 : ℝ) (a (r.succAbove i))
            have hpre1 : e ⁻¹' openBox (fun _ => 0) a = Ioo (0 : ℝ) 2 ×ˢ Bperp := by
              ext ⟨t, y⟩; simp only [mem_preimage, openBox, mem_ofPred_eq, mem_prod, mem_Ioo, Bperp, Set.mem_univ_pi]
              constructor
              · intro h; refine ⟨by simpa [e, har] using h r, fun i => by simpa [e] using h (r.succAbove i)⟩
              · rintro ⟨ht, hy⟩ j; refine r.succAboveCases ?_ ?_ j
                · simpa [e, har] using ht
                · intro i; simpa [e] using hy i
            have hpre2 : e ⁻¹' openBox (fun _ => 0) (Function.update a r 1) = Ioo (0 : ℝ) 1 ×ˢ Bperp := by
              ext ⟨t, y⟩; simp only [mem_preimage, openBox, mem_ofPred_eq, mem_prod, mem_Ioo, Bperp, Set.mem_univ_pi]
              constructor
              · intro h; refine ⟨by simpa [e] using h r, fun i => by simpa [e, Function.update_of_ne (Fin.succAbove_ne r i)] using h (r.succAbove i)⟩
              · rintro ⟨ht, hy⟩ j; refine r.succAboveCases ?_ ?_ j
                · simpa [e] using ht
                · intro i; simpa [e, Function.update_of_ne (Fin.succAbove_ne r i)] using hy i
            have hcont1 : Continuous (fun x : Vec3 => (g (WithLp.toLp 2 (Function.update (fun j => x j) r (fold1D (x r)))) : ℂ)) :=
              Complex.continuous_ofReal.comp (hg.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
                (continuous_pi fun j => by
                  by_cases hjr : j = r
                  · subst hjr; simp only [Function.update_self]
                    exact continuous_fold1D.comp (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
                  · simpa [Function.update_of_ne hjr] using (EuclideanSpace.proj (𝕜 := ℝ) j).continuous)))
            have hint1 : Integrable (fun p : ℝ × (Fin 2 → ℝ) =>
                (g (WithLp.toLp 2 (Function.update (fun j => e p j) r (fold1D (e p r)))) : ℂ))
                ((volume.restrict (Ioo (0 : ℝ) 2)).prod (volume.restrict Bperp)) := by
              rw [Measure.prod_restrict, ← hpre1]
              exact ((hmp.restrict_preimage (measurableSet_openBox _ _)).integrable_comp_emb e.measurableEmbedding).2
                ((hcont1.continuousOn.integrableOn_compact (isCompact_closedBox _ _)).mono_set (openBox_subset_closedBox _ _))
            have hint2 : Integrable (fun p : ℝ × (Fin 2 → ℝ) => (g (e p) : ℂ))
                ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict Bperp)) := by
              rw [Measure.prod_restrict, ← hpre2]
              exact ((hmp.restrict_preimage (measurableSet_openBox _ _)).integrable_comp_emb e.measurableEmbedding).2
                (((Complex.continuous_ofReal.comp hg).continuousOn.integrableOn_compact (isCompact_closedBox _ _)).mono_set (openBox_subset_closedBox _ _))
            rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding _ (openBox _ a), hpre1,
              ← hmp.setIntegral_preimage_emb e.measurableEmbedding _ (openBox _ (Function.update a r 1)), hpre2,
              ← Measure.prod_restrict, ← Measure.prod_restrict, integral_prod_symm _ hint1, integral_prod_symm _ hint2,
              ← integral_const_mul]
            refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioo) fun y _ => ?_
            rw [setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc,
              ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
              ← intervalIntegral.integral_of_le zero_le_one]
            have h0 := intervalIntegral_fold1D_cexp 0
              ((Complex.continuous_ofReal.comp hg).comp (continuous_insertNth r y))
            simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul, Int.natAbs_zero,
              Nat.cast_zero, Real.cos_zero, Complex.ofReal_one] at h0
            have hupd : ∀ t : ℝ, WithLp.toLp 2 (Function.update (fun j => e (t, y) j) r (fold1D (e (t, y) r))) =
                WithLp.toLp 2 (r.insertNth (fold1D t) y) := fun t => by
              ext j; refine r.succAboveCases ?_ ?_ j
              · simp [e]
              · intro i; simp [e]
            have hL0 : (fun t : ℝ => (g (WithLp.toLp 2 (Function.update (fun j => e (t, y) j) r (fold1D (e (t, y) r)))) : ℂ)) =
                fun t : ℝ => (g (WithLp.toLp 2 (r.insertNth (fold1D t) y)) : ℂ) := by
              funext t; rw [hupd t]
            have hR0 : (fun t : ℝ => (g (e (t, y)) : ℂ)) =
                fun t : ℝ => (g (WithLp.toLp 2 (r.insertNth t y)) : ℂ) := rfl
            rw [hL0, hR0]
            exact h0
          have hcont1_r : Continuous (fun x : Vec3 =>
              g (WithLp.toLp 2 (Function.update (fun j => x j) r (fold1D (x r))))) :=
            hg.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun j => by
              by_cases hjr : j = r
              · subst hjr; simp only [Function.update_self]
                exact continuous_fold1D.comp (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
              · simpa [Function.update_of_ne hjr] using (EuclideanSpace.proj (𝕜 := ℝ) j).continuous))
          have hint1_r : IntegrableOn (fun x : Vec3 =>
              g (WithLp.toLp 2 (Function.update (fun j => x j) r (fold1D (x r)))))
              (openBox (fun _ => 0) a) volume :=
            (hcont1_r.continuousOn.integrableOn_compact
              (isCompact_closedBox (fun _ : Fin 3 => (0 : ℝ)) a)).mono_set (openBox_subset_closedBox _ _)
          have hint2_r : IntegrableOn g (openBox (fun _ => 0) (Function.update a r 1)) volume :=
            (hg.continuousOn.integrableOn_compact
              (isCompact_closedBox (fun _ : Fin 3 => (0 : ℝ)) (Function.update a r 1))).mono_set (openBox_subset_closedBox _ _)
          have hcomm1 := Complex.ofRealCLM.integral_comp_comm hint1_r
          have hcomm2 := Complex.ofRealCLM.integral_comp_comm hint2_r
          simp only [Complex.ofRealCLM_apply] at hcomm1 hcomm2
          rw [hcomm1, hcomm2, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul] at hC0
          exact Complex.ofReal_inj.1 hC0
        let a0 : Fin 3 → ℝ := fun _ => 2
        let a1 : Fin 3 → ℝ := Function.update a0 0 1
        let a2 : Fin 3 → ℝ := Function.update a1 1 1
        let a3 : Fin 3 → ℝ := Function.update a2 2 1
        have hs0 := hstep (fun x => f (WithLp.toLp 2 ![x 0, fold1D (x 1), fold1D (x 2)]))
          (hf.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun j => by
            fin_cases j
            · exact (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
            · exact continuous_fold1D.comp (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
            · exact continuous_fold1D.comp (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous)))
          0 a0 (fun _ => by norm_num) rfl
        have hs1 := hstep (fun x => f (WithLp.toLp 2 ![x 0, x 1, fold1D (x 2)]))
          (hf.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun j => by
            fin_cases j
            · exact (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
            · exact (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
            · exact continuous_fold1D.comp (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous)))
          1 a1 (fun j => by fin_cases j <;> simp [a1, a0]) (by simp [a1, a0])
        have hs2 := hstep f hf 2 a2 (fun j => by fin_cases j <;> simp [a2, a1, a0]) (by simp [a2, a1, a0])
        have ha3_eq : openBox (fun _ : Fin 3 => (0 : ℝ)) a3 = openOriginCube 1 := by
          ext x; simp only [openBox, openOriginCube, openOriginCubeD, mem_ofPred_eq]
          refine forall_congr' fun j => by fin_cases j <;> simp [a3, a2, a1, a0]
        have h0eq : (fun x : Vec3 => f (fold3D x)) =
            fun x => f (WithLp.toLp 2 ![(WithLp.toLp 2 (Function.update (fun j => x j) 0 (fold1D (x 0)))) 0,
              fold1D ((WithLp.toLp 2 (Function.update (fun j => x j) 0 (fold1D (x 0)))) 1),
              fold1D ((WithLp.toLp 2 (Function.update (fun j => x j) 0 (fold1D (x 0)))) 2)]) := by
          funext x; congr 1; ext j; fin_cases j <;> simp [fold3D]
        have h1eq : (fun x : Vec3 => f (WithLp.toLp 2 ![x 0, fold1D (x 1), fold1D (x 2)])) =
            fun x => f (WithLp.toLp 2 ![(WithLp.toLp 2 (Function.update (fun j => x j) 1 (fold1D (x 1)))) 0,
              (WithLp.toLp 2 (Function.update (fun j => x j) 1 (fold1D (x 1)))) 1,
              fold1D ((WithLp.toLp 2 (Function.update (fun j => x j) 1 (fold1D (x 1)))) 2)]) :=
          rfl
        have h2eq : (fun x : Vec3 => f (WithLp.toLp 2 ![x 0, x 1, fold1D (x 2)])) =
            fun x => f (WithLp.toLp 2 (Function.update (fun j => x j) 2 (fold1D (x 2)))) := by
          funext x; congr 1; ext j; fin_cases j <;> simp
        change ∫ x in openBox (fun _ => 0) a0, f (fold3D x) = _
        rw [h0eq, hs0, h1eq, hs1, h2eq, hs2, ha3_eq]
        ring
      rw [hfold_real (fun x => ‖gradCComplex ψ x k‖ ^ 2) ((hg_cont k).norm.pow 2)]
      ring
    simp_rw [hnorm_k]
    have hsum_int : ∀ k : Fin 3, IntegrableOn (fun x : Vec3 => ‖gradCComplex ψ x k‖ ^ 2) (openOriginCube 1) volume :=
      fun k => (((hg_cont k).norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBox _ _)).mono_set (openBox_subset_closedBox _ _)
    rw [← integral_finsetSum Finset.univ fun k _ => hsum_int k, lp_norm_sq_eq_integral']
    refine integral_congr_ae (hmem.coeFn_toLp.symm.mono fun x hx => ?_)
    dsimp only
    rw [← hx, norm_sq_vecC]
  -- Step 6: Relate `⟪neumannGradLp one_pos n, gLp⟫` to `∫_{Q₁} φ_n * ψ` via 1D IBP!
  have hinner_ibp : ∀ n : {n : Fin 3 → ℕ // n ≠ 0},
      ‖⟪neumannGradLp one_pos n, gLp⟫_ℂ‖ ^ 2 =
        neumannEig 1 n.1 * (∏ j : Fin 3, if n.1 j = 0 then (1 : ℝ) else 2) *
          ‖∫ x in openOriginCube 1, ((∏ j : Fin 3, Real.cos (π * (n.1 j : ℝ) * x j) : ℝ) : ℂ) * ψ x‖ ^ 2 := fun n => by
    rw [L2.inner_def]
    have hsplit_inner : ∫ x in openOriginCube 1, ⟪(neumannGradLp one_pos n : Vec3 → Vec3C) x, (gLp : Vec3 → Vec3C) x⟫_ℂ =
        (((neumannEig 1 n.1) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ∑ k : Fin 3, ∫ x in openOriginCube 1,
            ((neumannCos1DDeriv 1 (n.1 k) (x k) * ∏ i ∈ Finset.univ.erase k, neumannCos1D 1 (n.1 i) (x i) : ℝ) : ℂ) *
              gradCComplex ψ x k := by
      have hae : (fun x : Vec3 => ⟪(neumannGradLp one_pos n : Vec3 → Vec3C) x, (gLp : Vec3 → Vec3C) x⟫_ℂ)
          =ᵐ[volume.restrict (openOriginCube 1)] fun x =>
            (((neumannEig 1 n.1) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              ∑ k : Fin 3, ((neumannCos1DDeriv 1 (n.1 k) (x k) *
                ∏ i ∈ Finset.univ.erase k, neumannCos1D 1 (n.1 i) (x i) : ℝ) : ℂ) * gradCComplex ψ x k := by
        filter_upwards [neumannGradLp_coeFn_ae one_pos n, hmem.coeFn_toLp] with x h1 h2
        rw [h1, h2]
        unfold neumannGradFun neumannPhiGrad
        rw [inner_smul_left, Complex.conj_ofReal, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Pi.star_apply, RCLike.star_def, Complex.conj_ofReal, mul_comm]
      rw [integral_congr_ae hae, integral_const_mul, integral_finsetSum Finset.univ fun k _ => ?_]
      exact (((Complex.continuous_ofReal.comp
        (((continuous_neumannCos1DDeriv 1 (n.1 k)).comp (EuclideanSpace.proj (𝕜 := ℝ) k).continuous).mul
          (continuous_finsetProd _ fun i _ =>
            (continuous_neumannCos1D 1 (n.1 i)).comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous))).mul
        (hg_cont k)).continuousOn.integrableOn_compact (isCompact_closedBox _ _)).mono_set (openBox_subset_closedBox _ _)
    have hibp_k : ∀ k : Fin 3,
        ∫ x in openOriginCube 1,
          ((neumannCos1DDeriv 1 (n.1 k) (x k) * ∏ i ∈ Finset.univ.erase k, neumannCos1D 1 (n.1 i) (x i) : ℝ) : ℂ) *
            gradCComplex ψ x k =
        (((π * (n.1 k : ℝ)) ^ 2 : ℝ) : ℂ) * ∫ x in openOriginCube 1, (neumannPhi 1 n.1 x : ℂ) * ψ x := fun k => by
      have hcontL : Continuous (fun x : Vec3 =>
          ((neumannCos1DDeriv 1 (n.1 k) (x k) * ∏ i ∈ Finset.univ.erase k, neumannCos1D 1 (n.1 i) (x i) : ℝ) : ℂ) *
            gradCComplex ψ x k) :=
        (Complex.continuous_ofReal.comp (((continuous_neumannCos1DDeriv 1 (n.1 k)).comp
          (EuclideanSpace.proj (𝕜 := ℝ) k).continuous).mul (continuous_finsetProd _ fun i _ =>
            (continuous_neumannCos1D 1 (n.1 i)).comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous))).mul (hg_cont k)
      have hcontR : Continuous (fun x : Vec3 => (neumannPhi 1 n.1 x : ℂ) * ψ x) :=
        (Complex.continuous_ofReal.comp (continuous_neumannPhi 1 n.1)).mul hψ.continuous
      rw [setIntegral_openOriginCube_split zero_le_one k hcontL,
        setIntegral_openOriginCube_split zero_le_one k hcontR, ← integral_const_mul]
      refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioo) fun y _ => ?_
      let c_rest : ℂ := ((∏ r : Fin 2, neumannCos1D 1 (n.1 (k.succAbove r)) (y r) : ℝ) : ℂ)
      have hprod_rest : ∀ t : ℝ, ((∏ i ∈ Finset.univ.erase k, neumannCos1D 1 (n.1 i)
            ((WithLp.toLp 2 (k.insertNth t y) : Vec3) i) : ℝ) : ℂ) = c_rest := fun t => by
        dsimp only [c_rest]; congr 1
        refine (Finset.prod_bij (fun (r : Fin 2) _ => k.succAbove r)
          (fun r _ => Finset.mem_erase.2 ⟨Fin.succAbove_ne k r, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Fin.succAbove_right_injective h)
          (fun i hi => by
            obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.1 hi).1
            exact ⟨r, Finset.mem_univ r, rfl⟩)
          (fun r _ => by simp)).symm
      have hL : (fun t : ℝ => ((neumannCos1DDeriv 1 (n.1 k) ((WithLp.toLp 2 (k.insertNth t y) : Vec3) k) *
            ∏ i ∈ Finset.univ.erase k, neumannCos1D 1 (n.1 i) ((WithLp.toLp 2 (k.insertNth t y) : Vec3) i) : ℝ) : ℂ) *
            gradCComplex ψ (WithLp.toLp 2 (k.insertNth t y)) k) =
          fun t => c_rest * ((neumannCos1DDeriv 1 (n.1 k) t : ℂ) * gradCComplex ψ (WithLp.toLp 2 (k.insertNth t y)) k) := by
        funext t; rw [Complex.ofReal_mul, hprod_rest t]; simp; ring
      have hR : (fun t : ℝ => (neumannPhi 1 n.1 (WithLp.toLp 2 (k.insertNth t y)) : ℂ) *
            ψ (WithLp.toLp 2 (k.insertNth t y))) =
          fun t => c_rest * ((neumannCos1D 1 (n.1 k) t : ℂ) * ψ (WithLp.toLp 2 (k.insertNth t y))) := by
        funext t; unfold neumannPhi
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Complex.ofReal_mul, hprod_rest t]
        simp; ring
      rw [hL, hR, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral_neumannCos1DDeriv_ibp (n.1 k) (fun t => hasDerivAt_insertNth_smooth hψ k y t)
          ((hg_cont k).comp (continuous_insertNth k y))]
      ring
    rw [hsplit_inner]
    simp_rw [hibp_k, ← Finset.sum_mul, ← Complex.ofReal_sum]
    have hsum_eig : ∑ k : Fin 3, (π * (n.1 k : ℝ)) ^ 2 = neumannEig 1 n.1 := by
      unfold neumannEig natSqNorm3; rw [Fin.sum_univ_three]; push_cast; ring
    rw [hsum_eig]
    -- Factor out the normalization constant `∏_j (if n_j = 0 then 1 else √2)` from `neumannPhi 1 n`!
    have hphi_fac : ∀ x : Vec3, (neumannPhi 1 n.1 x : ℂ) =
        ((∏ j : Fin 3, if n.1 j = 0 then (1 : ℝ) else Real.sqrt 2 : ℝ) : ℂ) *
          ((∏ j : Fin 3, Real.cos (π * (n.1 j : ℝ) * x j) : ℝ) : ℂ) := fun x => by
      rw [← Complex.ofReal_mul]; congr 1
      unfold neumannPhi; rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      unfold neumannCos1D
      split_ifs with hj
      · simp [hj]
      · simp
    simp_rw [hphi_fac, mul_assoc, integral_const_mul]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, mul_pow]
    have heig_pos := neumannEig_pos one_pos n.2
    have hfac1 : |neumannEig 1 n.1 ^ (-(1 / 2 : ℝ))| ^ 2 * |neumannEig 1 n.1| ^ 2 = neumannEig 1 n.1 := by
      rw [abs_of_pos (Real.rpow_pos_of_pos heig_pos _), abs_of_pos heig_pos, ← Real.rpow_natCast (_ ^ _),
        ← Real.rpow_mul heig_pos.le, show -(1 / 2 : ℝ) * (2 : ℕ) = -(1 : ℝ) by norm_num,
        Real.rpow_neg_one, sq, ← mul_assoc, inv_mul_cancel₀ heig_pos.ne', one_mul]
    have hfac2 : |∏ j : Fin 3, if n.1 j = 0 then (1 : ℝ) else Real.sqrt 2| ^ 2 =
        ∏ j : Fin 3, if n.1 j = 0 then (1 : ℝ) else 2 := by
      rw [sq_abs, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j _ => by split_ifs <;> simp
    have hcos_eq : (fun x : Vec3 => ((∏ j : Fin 3, Real.cos (π * ((n.1 j : ℝ) * x j)) : ℝ) : ℂ) * ψ x) =
        fun x => ((∏ j : Fin 3, Real.cos (π * (n.1 j : ℝ) * x j) : ℝ) : ℂ) * ψ x := by
      funext x; congr 2; refine Finset.prod_congr rfl fun j _ => by rw [mul_assoc]
    rw [hcos_eq]
    calc |neumannEig 1 n.1 ^ (-(1 / 2 : ℝ))| ^ 2 * (|neumannEig 1 n.1| ^ 2 *
            (|∏ j : Fin 3, if n.1 j = 0 then (1 : ℝ) else Real.sqrt 2| ^ 2 *
              ‖∫ x in openOriginCube 1, ((∏ j : Fin 3, Real.cos (π * (n.1 j : ℝ) * x j) : ℝ) : ℂ) * ψ x‖ ^ 2))
        = (|neumannEig 1 n.1 ^ (-(1 / 2 : ℝ))| ^ 2 * |neumannEig 1 n.1| ^ 2) *
            |∏ j : Fin 3, if n.1 j = 0 then (1 : ℝ) else Real.sqrt 2| ^ 2 *
            ‖∫ x in openOriginCube 1, ((∏ j : Fin 3, Real.cos (π * (n.1 j : ℝ) * x j) : ℝ) : ℂ) * ψ x‖ ^ 2 := by ring
      _ = neumannEig 1 n.1 * (∏ j : Fin 3, if n.1 j = 0 then (1 : ℝ) else 2) *
            ‖∫ x in openOriginCube 1, ((∏ j : Fin 3, Real.cos (π * (n.1 j : ℝ) * x j) : ℝ) : ℂ) * ψ x‖ ^ 2 := by
          rw [hfac1, hfac2]
      _ = neumannEig 1 n.1 * ((∏ j : Fin 3, if n.1 j = 0 then (1 : ℝ) else 2) *
            ‖∫ x in openOriginCube 1, ((∏ j : Fin 3, Real.cos (π * (n.1 j : ℝ) * x j) : ℝ) : ℂ) * ψ x‖ ^ 2) := by
          ring
  -- Step 7: Apply `UnitAddTorus.hasSum_sq_mFourierCoeff` and group `m : Fin 3 → ℤ` by `abs3 m : Fin 3 → ℕ`!
  have hparseval_Z : HasSum (fun m : Fin 3 → ℤ =>
      neumannEig 1 (fun j => (m j).natAbs) *
        ‖∫ x in openOriginCube 1, ((∏ j : Fin 3, Real.cos (π * ((m j).natAbs : ℝ) * x j) : ℝ) : ℂ) * ψ x‖ ^ 2)
      (‖gLp‖ ^ 2) := by
    have hsum_k : HasSum (fun m : Fin 3 → ℤ => ∑ k : Fin 3, ‖UnitAddTorus.mFourierCoeff (G_Lp k) m‖ ^ 2)
        (∑ k : Fin 3, ∫ z : UnitAddTorus (Fin 3), ‖(G_Lp k : UnitAddTorus (Fin 3) → ℂ) z‖ ^ 2) :=
      hasSum_sum fun k _ => UnitAddTorus.hasSum_sq_mFourierCoeff (G_Lp k)
    rw [hnormG_eq] at hsum_k
    refine hsum_k.congr_fun fun m => ?_
    simp_rw [hG_rel _ m, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg pi_pos.le, Complex.norm_intCast, mul_pow, ← Finset.sum_mul, hF_cos m]
    congr 1
    unfold neumannEig natSqNorm3
    rw [Fin.sum_univ_three]
    have hab : ∀ z : ℤ, |(z : ℝ)| ^ 2 = ((z.natAbs : ℕ) : ℝ) ^ 2 := fun z => by
      rw [sq_abs]
      rcases Int.natAbs_eq z with h | h
      · rw [show (z : ℝ) = ((z.natAbs : ℕ) : ℝ) by rw [← Int.cast_natCast, ← h]]
      · rw [show (z : ℝ) = -((z.natAbs : ℕ) : ℝ) by rw [← Int.cast_natCast, ← Int.cast_neg, ← h]]; ring
    simp_rw [hab]; push_cast; ring
  -- Group `m : Fin 3 → ℤ` over fibers of `abs3 m := fun j => (m j).natAbs`!
  let abs3 : (Fin 3 → ℤ) → (Fin 3 → ℕ) := fun m j => (m j).natAbs
  let fiber : (Fin 3 → ℕ) → Finset (Fin 3 → ℤ) := fun n =>
    Fintype.piFinset fun j => if n j = 0 then {(0 : ℤ)} else {(n j : ℤ), -(n j : ℤ)}
  have hmem_fiber : ∀ (n : Fin 3 → ℕ) (m : Fin 3 → ℤ), m ∈ fiber n ↔ abs3 m = n := fun n m => by
    simp only [fiber, Fintype.mem_piFinset, abs3, funext_iff]
    refine forall_congr' fun j => ?_
    by_cases hnj : n j = 0
    · simp [hnj]
    · simp only [hnj, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h) <;> simp [h]
      · intro h; rcases Int.natAbs_eq (m j) with h1 | h1
        · left; omega
        · right; omega
  have hcard_fiber : ∀ n : Fin 3 → ℕ, ((fiber n).card : ℝ) = ∏ j : Fin 3, if n j = 0 then (1 : ℝ) else 2 := fun n => by
    simp only [fiber, Fintype.card_piFinset, Nat.cast_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hnj : n j = 0
    · simp [hnj]
    · have hne : (n j : ℤ) ≠ -(n j : ℤ) := by omega
      simp [hnj, hne]
  let fZ : (Fin 3 → ℤ) → ℝ := fun m =>
    neumannEig 1 (abs3 m) *
      ‖∫ x in openOriginCube 1, ((∏ j : Fin 3, Real.cos (π * ((abs3 m j : ℕ) : ℝ) * x j) : ℝ) : ℂ) * ψ x‖ ^ 2
  have hparseval_N : HasSum (fun n : Fin 3 → ℕ => ∑ m ∈ fiber n, fZ m) (‖gLp‖ ^ 2) := by
    let hequiv : (Σ n : Fin 3 → ℕ, {m : Fin 3 → ℤ // m ∈ fiber n}) ≃ (Fin 3 → ℤ) :=
      { toFun := fun p => p.2.1
        invFun := fun m => ⟨abs3 m, ⟨m, (hmem_fiber _ _).2 rfl⟩⟩
        left_inv := fun ⟨n, ⟨m, hm⟩⟩ => by
          have hn : abs3 m = n := (hmem_fiber n m).1 hm
          subst hn; rfl
        right_inv := fun _ => rfl }
    have hparseval_fZ : HasSum fZ (‖gLp‖ ^ 2) := hparseval_Z
    have hsig : HasSum (fZ ∘ hequiv) (‖gLp‖ ^ 2) := (hequiv.hasSum_iff).2 hparseval_fZ
    have hfin := hsig.sigma fun n => hasSum_fintype (fun m : {m : Fin 3 → ℤ // m ∈ fiber n} => (fZ ∘ hequiv) ⟨n, m⟩)
    refine hfin.congr_fun fun n => (Finset.sum_coe_sort (fiber n) fZ).symm
  have hfib_val : ∀ n : Fin 3 → ℕ, ∑ m ∈ fiber n, fZ m =
      neumannEig 1 n * (∏ j : Fin 3, if n j = 0 then (1 : ℝ) else 2) *
        ‖∫ x in openOriginCube 1, ((∏ j : Fin 3, Real.cos (π * (n j : ℝ) * x j) : ℝ) : ℂ) * ψ x‖ ^ 2 := fun n => by
    have hconst : ∀ m ∈ fiber n, fZ m =
        neumannEig 1 n * ‖∫ x in openOriginCube 1, ((∏ j : Fin 3, Real.cos (π * (n j : ℝ) * x j) : ℝ) : ℂ) * ψ x‖ ^ 2 :=
      fun m hm => by simp only [fZ, (hmem_fiber n m).1 hm]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard_fiber n]; ring
  have h0_val : ∑ m ∈ fiber 0, fZ m = 0 := by rw [hfib_val 0]; simp [neumannEig, natSqNorm3]
  have hsub_sum : HasSum (fun n : {n : Fin 3 → ℕ // n ≠ 0} => ∑ m ∈ fiber n.1, fZ m) (‖gLp‖ ^ 2) := by
    exact (hasSum_subtype_iff_of_support_subset (s := {n : Fin 3 → ℕ | n ≠ 0})
      (f := fun n : Fin 3 → ℕ => ∑ m ∈ fiber n, fZ m) fun n hn => by
        simp only [Function.mem_support, ne_eq] at hn
        intro h0; subst h0; exact hn h0_val).2 hparseval_N
  exact hsub_sum.congr_fun fun n => by rw [hfib_val n.1, ← hinner_ibp n]

/-- **Smooth Parseval identity on `(0, s)³`** (`s > 0`): rescaling from `(0, 1)³`. -/
private lemma hasSum_inner_neumannGradLp_smooth {s : ℝ} (hs : 0 < s) {φ : Vec3 → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    let hmem : MemLp (gradCComplex φ) 2 (volume.restrict (openOriginCube s)) :=
      memLp_openOriginCube_of_continuous ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp
        (continuous_pi fun k => (hφ.continuous_fderiv (by simp)).clm_apply continuous_const)) s
    let gLp : VecFieldL2 (openOriginCube s) := hmem.toLp (gradCComplex φ)
    HasSum (fun n : {n : Fin 3 → ℕ // n ≠ 0} => ‖⟪neumannGradLp hs n, gLp⟫_ℂ‖ ^ 2) (‖gLp‖ ^ 2) := by
  intro hmem gLp
  let ψ : Vec3 → ℂ := fun y => φ (s • y)
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_id.const_smul s)
  have hgrad_ψ : ∀ y : Vec3, gradCComplex ψ y = (s : ℂ) • gradCComplex φ (s • y) := fun y => by
    have h1 : HasFDerivAt (fun z : Vec3 => s • z) (s • ContinuousLinearMap.id ℝ Vec3) y :=
      (hasFDerivAt_id y).const_smul s
    have h2 : HasFDerivAt ψ ((fderiv ℝ φ (s • y)).comp (s • ContinuousLinearMap.id ℝ Vec3)) y :=
      ((hφ.differentiable (by simp) (s • y)).hasFDerivAt).comp y h1
    ext j
    simp only [gradCComplex_apply, PiLp.smul_apply, smul_eq_mul, h2.fderiv,
      ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul, Complex.real_smul]
  have hmem1 : MemLp (gradCComplex ψ) 2 (volume.restrict (openOriginCube 1)) :=
    memLp_openOriginCube_of_continuous ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp
      (continuous_pi fun k => (hψ.continuous_fderiv (by simp)).clm_apply continuous_const)) 1
  let g1Lp : VecFieldL2 (openOriginCube 1) := hmem1.toLp (gradCComplex ψ)
  have hbase := (hasSum_inner_neumannGradLp_unit_smooth hψ).mul_left s
  -- Change of variables `x = s • y` on `openOriginCube s`!
  have hch : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Vec3 → E),
      ∫ x in openOriginCube s, F x = (s ^ 3) • ∫ y in openOriginCube 1, F (s • y) := fun F => by
    have himg : (fun y : Vec3 => s • y) '' openOriginCube 1 = openOriginCube s := by
      ext x; simp only [mem_image, openOriginCube, openOriginCubeD, openBox, mem_ofPred_eq]
      constructor
      · rintro ⟨y, hy, rfl⟩ i
        have hi := hy i; simp only [PiLp.smul_apply, smul_eq_mul]
        exact ⟨mul_pos hs hi.1, by nlinarith [hi.2]⟩
      · intro hx
        refine ⟨s⁻¹ • x, fun i => ?_, by rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]⟩
        simp only [PiLp.smul_apply, smul_eq_mul]
        exact ⟨mul_pos (inv_pos.2 hs) (hx i).1, by rw [inv_mul_lt_iff₀ hs]; linarith [(hx i).2]⟩
    have hfd_smul : ∀ y ∈ openOriginCube 1,
        HasFDerivWithinAt (fun z : Vec3 => s • z) (s • ContinuousLinearMap.id ℝ Vec3) (openOriginCube 1) y :=
      fun y _ => ((hasFDerivAt_id y).const_smul s).hasFDerivWithinAt
    rw [← himg, MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
      (s := openOriginCube 1) (measurableSet_openBox _ _) hfd_smul
      (fun y₁ _ y₂ _ h => by
        have h' := congrArg (s⁻¹ • ·) h
        rwa [smul_smul, smul_smul, inv_mul_cancel₀ hs.ne', one_smul, one_smul] at h')]
    have hdet : |LinearMap.det ((s • ContinuousLinearMap.id ℝ Vec3 : Vec3 →L[ℝ] Vec3) : Vec3 →ₗ[ℝ] Vec3)| = s ^ 3 := by
      have hcoe : ((s • ContinuousLinearMap.id ℝ Vec3 : Vec3 →L[ℝ] Vec3) : Vec3 →ₗ[ℝ] Vec3) =
          s • (LinearMap.id : Vec3 →ₗ[ℝ] Vec3) := by ext x; rfl
      rw [hcoe, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
        abs_of_pos (pow_pos hs 3)]
    simp only [ContinuousLinearMap.det, hdet, integral_smul]
  have hnorm_sc : ‖gLp‖ ^ 2 = s * ‖g1Lp‖ ^ 2 := by
    rw [lp_norm_sq_eq_integral', lp_norm_sq_eq_integral',
      integral_congr_ae (hmem.coeFn_toLp.mono fun x hx => by change ‖(gLp : Vec3 → Vec3C) x‖ ^ 2 = _; rw [hx]),
      integral_congr_ae (hmem1.coeFn_toLp.mono fun y hy => by change ‖(g1Lp : Vec3 → Vec3C) y‖ ^ 2 = _; rw [hy]),
      hch (fun x => ‖gradCComplex φ x‖ ^ 2), smul_eq_mul]
    simp_rw [hgrad_ψ, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.le, mul_pow, integral_const_mul]
    ring
  have hinner_sc : ∀ n : {n : Fin 3 → ℕ // n ≠ 0},
      ‖⟪neumannGradLp hs n, gLp⟫_ℂ‖ ^ 2 = s * ‖⟪neumannGradLp one_pos n, g1Lp⟫_ℂ‖ ^ 2 := fun n => by
    have hscale_ng : ∀ y : Vec3, neumannGradFun s n.1 (s • y) = ((s ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) • neumannGradFun 1 n.1 y := fun y => by
      have hc1d : ∀ (m : ℕ) (t : ℝ), neumannCos1D s m (s * t) = s ^ (-(1 / 2 : ℝ)) * neumannCos1D 1 m t := fun m t => by
        unfold neumannCos1D; split_ifs
        · simp
        · rw [show π * (m : ℝ) * (s * t) / s = π * (m : ℝ) * t / 1 by field_simp [hs.ne']]
          rw [div_one, div_one, div_eq_mul_inv (2 : ℝ) s, Real.sqrt_mul zero_le_two,
            Real.sqrt_eq_rpow s⁻¹, Real.inv_rpow hs.le, ← Real.rpow_neg hs.le]; ring
      have hc1d' : ∀ (m : ℕ) (t : ℝ), neumannCos1DDeriv s m (s * t) = s ^ (-(3 / 2 : ℝ)) * neumannCos1DDeriv 1 m t := fun m t => by
        unfold neumannCos1DDeriv; split_ifs
        · simp
        · rw [show π * (m : ℝ) * (s * t) / s = π * (m : ℝ) * t / 1 by field_simp [hs.ne']]
          rw [div_one, div_one, div_one, div_eq_mul_inv (2 : ℝ) s, Real.sqrt_mul zero_le_two,
            Real.sqrt_eq_rpow s⁻¹, Real.inv_rpow hs.le, ← Real.rpow_neg hs.le]
          have hs3 : s ^ (-(1 / 2 : ℝ)) * s⁻¹ = s ^ (-(3 / 2 : ℝ)) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hs]; norm_num
          calc -(Real.sqrt 2 * s ^ (-(1 / 2 : ℝ)) * (π * (m : ℝ) / s)) * Real.sin (π * (m : ℝ) * t)
              = (s ^ (-(1 / 2 : ℝ)) * s⁻¹) * (-(Real.sqrt 2 * (π * (m : ℝ))) * Real.sin (π * (m : ℝ) * t)) := by ring
            _ = _ := by rw [hs3]
      have heig : (neumannEig s n.1) ^ (-(1 / 2 : ℝ)) = s * (neumannEig 1 n.1) ^ (-(1 / 2 : ℝ)) := by
        have h1 : neumannEig s n.1 = s ^ (-(2 : ℝ)) * neumannEig 1 n.1 := by
          unfold neumannEig; rw [Real.rpow_neg hs.le, Real.rpow_two, div_one]; ring
        rw [h1, Real.mul_rpow (Real.rpow_nonneg hs.le _) (neumannEig_pos one_pos n.2).le,
          ← Real.rpow_mul hs.le, show -(2 : ℝ) * -(1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
      ext j
      simp only [neumannGradFun, neumannPhiGrad, PiLp.smul_apply, smul_eq_mul,
        hc1d, hc1d', heig, ← Complex.ofReal_mul]
      congr 1
      have hprod : ∏ i ∈ Finset.univ.erase j, (s ^ (-(1 / 2 : ℝ)) * neumannCos1D 1 (n.1 i) (y i)) =
          s ^ (-(1 : ℝ)) * ∏ i ∈ Finset.univ.erase j, neumannCos1D 1 (n.1 i) (y i) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
          Finset.card_univ, Fintype.card_fin]
        norm_num
        rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num
      rw [hprod]
      have hss : s * s ^ (-(3 / 2 : ℝ)) * s ^ (-(1 : ℝ)) = s ^ (-(3 / 2 : ℝ)) := by
        rw [Real.rpow_neg_one]; field_simp [hs.ne']
      calc s * neumannEig 1 n.1 ^ (-(1 / 2 : ℝ)) *
              (s ^ (-(3 / 2 : ℝ)) * neumannCos1DDeriv 1 (n.1 j) (y j) *
                (s ^ (-(1 : ℝ)) * ∏ i ∈ Finset.univ.erase j, neumannCos1D 1 (n.1 i) (y i)))
          = (s * s ^ (-(3 / 2 : ℝ)) * s ^ (-(1 : ℝ))) *
              (neumannEig 1 n.1 ^ (-(1 / 2 : ℝ)) * (neumannCos1DDeriv 1 (n.1 j) (y j) *
                ∏ i ∈ Finset.univ.erase j, neumannCos1D 1 (n.1 i) (y i))) := by ring
        _ = _ := by rw [hss]
    rw [L2.inner_def, L2.inner_def]
    have hL : ∫ x in openOriginCube s, ⟪(neumannGradLp hs n : Vec3 → Vec3C) x, (gLp : Vec3 → Vec3C) x⟫_ℂ =
        ∫ x in openOriginCube s, ⟪neumannGradFun s n.1 x, gradCComplex φ x⟫_ℂ := by
      refine integral_congr_ae ?_
      filter_upwards [neumannGradLp_coeFn_ae hs n, hmem.coeFn_toLp] with x h1 h2; rw [h1, h2]
    have hR : ∫ y in openOriginCube 1, ⟪(neumannGradLp one_pos n : Vec3 → Vec3C) y, (g1Lp : Vec3 → Vec3C) y⟫_ℂ =
        ∫ y in openOriginCube 1, ⟪neumannGradFun 1 n.1 y, gradCComplex ψ y⟫_ℂ := by
      refine integral_congr_ae ?_
      filter_upwards [neumannGradLp_coeFn_ae one_pos n, hmem1.coeFn_toLp] with y h1 h2; rw [h1, h2]
    rw [hL, hR, hch (fun x => ⟪neumannGradFun s n.1 x, gradCComplex φ x⟫_ℂ), Complex.real_smul]
    have hpt : ∀ y : Vec3, ⟪neumannGradFun s n.1 (s • y), gradCComplex φ (s • y)⟫_ℂ =
        ((s ^ (-(5 / 2 : ℝ)) : ℝ) : ℂ) * ⟪neumannGradFun 1 n.1 y, gradCComplex ψ y⟫_ℂ := fun y => by
      rw [hscale_ng y, hgrad_ψ y, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      have h5 : s ^ (-(3 / 2 : ℝ)) = s ^ (-(5 / 2 : ℝ)) * s := by
        rw [← Real.rpow_add_one hs.ne']; norm_num
      rw [h5, Complex.ofReal_mul]; ring
    simp_rw [hpt, integral_const_mul, ← mul_assoc, ← Complex.ofReal_mul]
    have h35 : s ^ 3 * s ^ (-(5 / 2 : ℝ)) = s ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hs]; norm_num
    rw [h35, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hs.le _), mul_pow,
      ← Real.rpow_natCast, ← Real.rpow_mul hs.le, show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
  rw [hnorm_sc]
  exact hbase.congr_fun fun n => hinner_sc n

/-- **Completeness of `neumannGradLp hs` in `gradSubspaceOn (openOriginCube s)`**:
any `g ∈ ∇ H¹((0, s)³)` orthogonal to every `neumannGradLp hs n` (`n ≠ 0`) vanishes identically. -/
theorem neumannGradLp_complete {s : ℝ} (hs : 0 < s)
    {g : VecFieldL2 (openOriginCube s)} (hg : g ∈ gradSubspaceOn (openOriginCube s))
    (horth : ∀ n : {n : Fin 3 → ℕ // n ≠ 0}, ⟪neumannGradLp hs n, g⟫_ℂ = 0) :
    g = 0 := by
  rcases hg with ⟨u, rfl⟩
  have horth_u : ∀ n : {n : Fin 3 → ℕ // n ≠ 0}, ⟪neumannGradLp hs n, u.grad⟫_ℂ = 0 := horth
  have hQ_eq : openCubeD (WithLp.toLp 2 fun _ : Fin 3 => s / 2) s = openOriginCube s := by
    ext x; simp only [openCubeD, openOriginCube, openOriginCubeD, openBox, mem_ofPred_eq]
    refine forall_congr' fun j => ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
  have hnorm0 : ‖u.grad‖ = 0 := by
    refine le_antisymm ?_ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    have hwg : HasWeakGradOn (openCubeD (WithLp.toLp 2 fun _ : Fin 3 => s / 2) s)
        (u.toLp : Vec3 → ℂ) (u.grad : Vec3 → Vec3C) := by
      rw [hQ_eq]; exact u.hasWeakGrad
    obtain ⟨φ, hφ_cd, _, _, hgrad_err⟩ := exists_contDiff_approx_H1_openCubeD hs hwg (show 0 < (ε / 2) ^ 2 by positivity)
    rw [hQ_eq] at hgrad_err
    have hpar := hasSum_inner_neumannGradLp_smooth hs hφ_cd
    dsimp only at hpar
    set hmem : MemLp (gradCComplex φ) 2 (volume.restrict (openOriginCube s)) :=
      memLp_openOriginCube_of_continuous ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp
        (continuous_pi fun k => (hφ_cd.continuous_fderiv (by simp)).clm_apply continuous_const)) s
    set gφ : VecFieldL2 (openOriginCube s) := hmem.toLp (gradCComplex φ)
    have hdiff_lt : ‖gφ - u.grad‖ < ε / 2 := by
      have hsq : ‖gφ - u.grad‖ ^ 2 < (ε / 2) ^ 2 := by
        rw [lp_norm_sq_eq_integral']
        have hae : (fun x : Vec3 => ‖((gφ - u.grad : VecFieldL2 (openOriginCube s)) : Vec3 → Vec3C) x‖ ^ 2)
            =ᵐ[volume.restrict (openOriginCube s)]
            fun x => ‖gradCComplex φ x - (u.grad : Vec3 → Vec3C) x‖ ^ 2 := by
          filter_upwards [Lp.coeFn_sub gφ u.grad, hmem.coeFn_toLp] with x h1 h2
          rw [h1, Pi.sub_apply, h2]
        rwa [integral_congr_ae hae]
      have hrt := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hrt
    have hnorm_gφ_le : ‖gφ‖ ^ 2 ≤ ‖gφ - u.grad‖ ^ 2 := by
      have heq_in : ∀ n : {n : Fin 3 → ℕ // n ≠ 0},
          ‖⟪neumannGradLp hs n, gφ⟫_ℂ‖ ^ 2 = ‖⟪neumannGradLp hs n, gφ - u.grad⟫_ℂ‖ ^ 2 := fun n => by
        rw [inner_sub_right, horth_u n, sub_zero]
      rw [← hpar.tsum_eq]
      simp_rw [heq_in]
      exact (orthonormal_bessel_real (orthonormal_neumannGradLp hs) (gφ - u.grad)).2
    have hnorm_gφ : ‖gφ‖ ≤ ‖gφ - u.grad‖ := by
      have hrt := Real.sqrt_le_sqrt hnorm_gφ_le
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hrt
    have htri : ‖u.grad‖ ≤ ‖gφ - u.grad‖ + ‖gφ‖ := by
      have h := norm_sub_le gφ (gφ - u.grad)
      rw [sub_sub_cancel] at h
      linarith
    linarith
  exact norm_eq_zero.1 hnorm0

/-- Center `(s/2, s/2, s/2)` of `openOriginCube s`. -/
def originCubeCenter (s : ℝ) : Vec3 :=
  WithLp.toLp 2 fun _ : Fin 3 => s / 2

lemma openCube_originCubeCenter (s : ℝ) : openCube (originCubeCenter s) s = openOriginCube s := by
  ext x; simp only [openCube, openCubeD, openOriginCube, openOriginCubeD, openBox,
    originCubeCenter, mem_ofPred_eq]
  refine forall_congr' fun j => ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩

/-- **Orthonormal Hilbert basis of `gradSubspaceOn (openOriginCube s)`** (`∇ H¹((0, s)³)`)
given by `{μ_n^{-1/2} ∇ φ_n : n ∈ ℕ³ \ {0}}`. -/
def neumannGradBasis {s : ℝ} (hs : 0 < s) :
    HilbertBasis {n : Fin 3 → ℕ // n ≠ 0} ℂ (gradSubspaceOn (openOriginCube s)) := by
  have : CompleteSpace (gradSubspaceOn (openOriginCube s)) := by
    rw [← openCube_originCubeCenter s]
    exact (isClosed_gradSubspaceOn_openCubeD (originCubeCenter s) hs).completeSpace_coe
  let v : {n : Fin 3 → ℕ // n ≠ 0} → gradSubspaceOn (openOriginCube s) :=
    fun n => ⟨neumannGradLp hs n, neumannGradLp_mem_gradSubspace hs n⟩
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro m n
    exact (orthonormal_iff_ite.1 (orthonormal_neumannGradLp hs)) m n
  refine HilbertBasis.mkOfOrthogonalEqBot hv ?_
  rw [eq_bot_iff]
  rintro ⟨g, hg⟩ hmem
  rw [Submodule.mem_bot]
  apply Subtype.ext
  exact neumannGradLp_complete hs hg fun n => by
    have h0 := (Submodule.mem_orthogonal _ _).1 hmem (v n) (Submodule.subset_span ⟨n, rfl⟩)
    exact h0

lemma neumannGradBasis_coe {s : ℝ} (hs : 0 < s) (n : {n : Fin 3 → ℕ // n ≠ 0}) :
    ((neumannGradBasis hs n : gradSubspaceOn (openOriginCube s)) : VecFieldL2 (openOriginCube s)) =
      neumannGradLp hs n := by
  unfold neumannGradBasis
  simp

private lemma opTrace_comp_starProjection_eq_tsum_basis {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (K : Submodule ℂ H₁) [K.HasOrthogonalProjection] [CompleteSpace K]
    {ι₁ ιK : Type*} (b₁ : HilbertBasis ι₁ ℂ H₁) (bK : HilbertBasis ιK ℂ K)
    (T : H₁ →L[ℂ] H₂) :
    ∑' i : ι₁, ENNReal.ofReal (‖T (K.starProjection (b₁ i))‖ ^ 2) =
      ∑' n : ιK, ENNReal.ofReal (‖T (bK n : H₁)‖ ^ 2) := by
  let ιMap : K →L[ℂ] H₁ := K.subtypeL
  let pMap : H₁ →L[ℂ] K := K.orthogonalProjectionOnto
  have hp_adj : pMap.adjoint = ιMap := by
    ext1 u
    apply ext_inner_left ℂ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right u v
  have hp_ι : pMap.comp ιMap = 1 := by
    ext1 u; exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self u
  let S : H₁ →L[ℂ] H₂ := T.comp K.starProjection
  let R : K →L[ℂ] H₂ := T.comp ιMap
  have hSS : S.comp S.adjoint = R.comp R.adjoint := by
    have hS_eq : S = R.comp pMap := by ext1 v; rfl
    rw [hS_eq, ContinuousLinearMap.adjoint_comp, hp_adj]
    calc (R.comp pMap).comp (ιMap.comp R.adjoint)
        = R.comp ((pMap.comp ιMap).comp R.adjoint) := by ext1 v; rfl
      _ = R.comp R.adjoint := by rw [hp_ι]; ext1 v; rfl
  obtain ⟨ι₂, ⟨b₂⟩⟩ := exists_hilbertBasis ℂ H₂
  have h1 : ∑' i : ι₁, ENNReal.ofReal (‖T (K.starProjection (b₁ i))‖ ^ 2) = opTrace b₁ (S.adjoint.comp S) := by
    rw [opTrace_adjoint_comp_eq_tsum_norm_sq b₁ S]; rfl
  have h2 : ∑' n : ιK, ENNReal.ofReal (‖T (bK n : H₁)‖ ^ 2) = opTrace bK (R.adjoint.comp R) := by
    rw [opTrace_adjoint_comp_eq_tsum_norm_sq bK R]; rfl
  rw [h1, h2, opTrace_adjoint_mul_self_eq b₁ b₂ S, hSS, ← opTrace_adjoint_mul_self_eq bK b₂ R]

private lemma eqRec_starProjection {Q₁ Q₂ : Set Vec3} (hQ : Q₁ = Q₂)
    [h1 : (gradSubspaceOn Q₁).HasOrthogonalProjection]
    [h2 : (gradSubspaceOn Q₂).HasOrthogonalProjection] :
    (hQ ▸ ((gradSubspaceOn Q₁).starProjection : VecFieldL2 Q₁ →L[ℂ] VecFieldL2 Q₁)) =
      (gradSubspaceOn Q₂).starProjection := by
  subst hQ; rfl

/-- **Trace identity on `gradSubspaceOn (openOriginCube s)`**:
for any bounded operator `T : VecFieldL2 (openOriginCube s) →L[ℂ] H₂` and any Hilbert basis `bQ`
of `VecFieldL2 (openOriginCube s)`,
`Tr((T P_{∇,Q})^* (T P_{∇,Q})) = ∑'_{n ≠ 0} ‖T (neumannGradLp hs n)‖²`. -/
theorem opTrace_comp_gradProjCube_eq_tsum_neumannGrad {H₂ : Type*}
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {s : ℝ} (hs : 0 < s) {ι : Type*}
    (bQ : HilbertBasis ι ℂ (VecFieldL2 (openOriginCube s)))
    (T : VecFieldL2 (openOriginCube s) →L[ℂ] H₂) :
    let Pgrad : VecFieldL2 (openOriginCube s) →L[ℂ] VecFieldL2 (openOriginCube s) :=
      (openCube_originCubeCenter s) ▸ gradProjCube (originCubeCenter s) hs
    ∑' i : ι, ENNReal.ofReal (‖T (Pgrad (bQ i))‖ ^ 2) =
      ∑' n : {n : Fin 3 → ℕ // n ≠ 0}, ENNReal.ofReal (‖T (neumannGradLp hs n)‖ ^ 2) := by
  intro Pgrad
  have : (gradSubspaceOn (openOriginCube s)).HasOrthogonalProjection := by
    rw [← openCube_originCubeCenter s]
    exact hasOrthogonalProjection_gradSubspaceOn_openCubeD (originCubeCenter s) hs
  have : CompleteSpace (gradSubspaceOn (openOriginCube s)) := by
    rw [← openCube_originCubeCenter s]
    exact (isClosed_gradSubspaceOn_openCubeD (originCubeCenter s) hs).completeSpace_coe
  have hPgrad_eq : Pgrad = (gradSubspaceOn (openOriginCube s)).starProjection := by
    dsimp only [Pgrad, gradProjCube]
    exact @eqRec_starProjection (openCube (originCubeCenter s) s) (openOriginCube s)
      (openCube_originCubeCenter s)
      (hasOrthogonalProjection_gradSubspaceOn_openCubeD (originCubeCenter s) hs)
      inferInstance
  rw [hPgrad_eq, opTrace_comp_starProjection_eq_tsum_basis (gradSubspaceOn (openOriginCube s)) bQ
    (neumannGradBasis hs) T]
  exact tsum_congr fun n => by rw [neumannGradBasis_coe hs n]

end NeumannCompleteness

end PauliFierzUV.PaperI
