import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Integral.Prod
import PauliFierzUV.Foundations.Analysis.Basic
import PauliFierzUV.Foundations.Analysis.Cutoffs
import PauliFierzUV.Foundations.Analysis.Sobolev.WeakGrad
import PauliFierzUV.Foundations.Analysis.Sobolev.Density

/-!
# Even Reflection, Periodic Extension, Full-Space `H¹` Extension, and Smooth Density on Cubes

This module provides the geometric Sobolev infrastructure on axis-aligned boxes and cubes in `ℝ^d`:
1. Translation and dilation invariance of `HasWeakGradOn` (`comp_sub_const`, `comp_smul`),
   reducing any open cube `openCubeD c s` (`s > 0`) to the unit cube `openOriginCubeD 1`.
2. Hyperplane reflections `reflectCoord k c` (measure-preserving involutive isometries) and
   single-coordinate even reflections `HasWeakGradOn.evenReflect_lower` and
   `HasWeakGradOn.evenReflect_upper` across box faces, proved via smooth boundary cutoffs,
   the mean value theorem, and dominated convergence (zero trace theory required).
3. Iterated reflection of the unit cube `(0, 1)^d` to the `2`-periodic extension
   `cubePeriodicExtend u` on `(-1, 3)^d` (`hasWeakGradOn_cubePeriodicExtend`), with exact
   `L²`, `∇L²`, and integral scaling on `(0, 2)^d` and `(-1, 3)^d`.
4. Compactly supported cutoff extension `cubeFullExtend u` from `H¹((0, 1)^d)` to `H¹(ℝ^d)`
   with explicit `L²` and `∇L²` bounds (`hasWeakGradOn_cubeFullExtend`).
5. Density of `C_c^∞(ℝ^d; ℂ)` (hence `C^∞(Q̄; ℂ)`) in `H¹(Q)` for every open cube
   `Q = openCubeD c s` (`exists_contDiff_approx_H1_openCubeD`).
-/

noncomputable section

open MeasureTheory Filter Topology Real Complex Set PauliFierzUV.Foundations.Analysis.IMS
open scoped BigOperators InnerProductSpace ContDiff Pointwise

namespace PauliFierzUV.Foundations.Analysis

/-! ### 1. Affine Transformations and Coordinate Reflections -/

/-- Translation invariance of `HasWeakGradOn`: shifting `Ω` by `+ c` corresponds to
composing `(u, g)` with `x ↦ x - c`. -/
theorem HasWeakGradOn.comp_sub_const {d : ℕ} {Ω : Set (Vec d)} (hΩ : MeasurableSet Ω)
    {u : Vec d → ℂ} {g : Vec d → VecC d} (h : HasWeakGradOn Ω u g) (c : Vec d) :
    HasWeakGradOn ((fun y : Vec d => y + c) '' Ω) (fun x => u (x - c)) (fun x => g (x - c)) := by
  have hmp_sub : MeasurePreserving (fun x : Vec d => x - c) volume volume :=
    measurePreserving_sub_right volume c
  have hpre : (fun x : Vec d => x - c) ⁻¹' Ω = (fun y : Vec d => y + c) '' Ω := by
    ext x
    simp only [mem_preimage, mem_image]
    exact ⟨fun hx => ⟨x - c, hx, sub_add_cancel x c⟩, by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
  have hΩc : MeasurableSet ((fun y : Vec d => y + c) '' Ω) := by
    rw [← hpre]; exact hΩ.preimage (continuous_sub_right c).measurable
  have hmp_res : MeasurePreserving (fun x : Vec d => x - c)
      (volume.restrict ((fun y : Vec d => y + c) '' Ω)) (volume.restrict Ω) := by
    rw [← hpre]
    exact hmp_sub.restrict_preimage hΩ
  refine ⟨h.1.comp_measurePreserving hmp_res, h.2.1.comp_measurePreserving hmp_res, ?_⟩
  intro φ hφ hcs hsupp i
  let ψ : Vec d → ℝ := fun y => φ (y + c)
  have hψ_cd : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_id.add contDiff_const)
  have hψ_cs : HasCompactSupport ψ := by
    have hcomp := hcs.comp_homeomorph (Homeomorph.addRight c)
    simpa [ψ, Function.comp_def] using hcomp
  have hψ_supp : tsupport ψ ⊆ Ω := by
    have hts : tsupport ψ = (fun y : Vec d => y + c) ⁻¹' tsupport φ :=
      tsupport_comp_eq_preimage φ (Homeomorph.addRight c)
    rw [hts]
    intro y hy
    have hmem : y + c ∈ (fun z : Vec d => z + c) '' Ω := hsupp hy
    rcases hmem with ⟨z, hz, hzc⟩
    have : z = y := add_right_cancel hzc
    exact this ▸ hz
  have hdψ : ∀ y : Vec d, fderiv ℝ ψ y (stdBasis i) = fderiv ℝ φ (y + c) (stdBasis i) := fun y => by
    have h1 : HasFDerivAt (fun z : Vec d => z + c) (ContinuousLinearMap.id ℝ (Vec d)) y :=
      (hasFDerivAt_id y).add_const c
    have h2 : HasFDerivAt ψ ((fderiv ℝ φ (y + c)).comp (ContinuousLinearMap.id ℝ (Vec d))) y :=
      (hφ.differentiable (by simp) (y + c)).hasFDerivAt.comp y h1
    rw [h2.fderiv]
    simp
  have hL : ∫ x in (fun y : Vec d => y + c) '' Ω, (fderiv ℝ φ x (stdBasis i) : ℂ) * u (x - c) =
      ∫ y in Ω, (fderiv ℝ ψ y (stdBasis i) : ℂ) * u y := by
    have hch := hmp_res.integral_comp (Homeomorph.subRight c).measurableEmbedding
      (fun y : Vec d => (fderiv ℝ ψ y (stdBasis i) : ℂ) * u y)
    rw [← hch]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hdψ (x - c), sub_add_cancel]
  have hR : ∫ x in (fun y : Vec d => y + c) '' Ω, (φ x : ℂ) * g (x - c) i =
      ∫ y in Ω, (ψ y : ℂ) * g y i := by
    have hch := hmp_res.integral_comp (Homeomorph.subRight c).measurableEmbedding
      (fun y : Vec d => (ψ y : ℂ) * g y i)
    rw [← hch]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [ψ]
    rw [sub_add_cancel]
  rw [hL, hR]
  exact h.2.2 ψ hψ_cd hψ_cs hψ_supp i

/-- Translation equivalence between `openCubeD c s` and `openOriginCubeD s`. -/
lemma image_add_openOriginCubeD {d : ℕ} (c : Vec d) (s : ℝ) :
    (fun y : Vec d => y + WithLp.toLp 2 (fun i => c i - s / 2)) '' openOriginCubeD s =
      openCubeD c s := by
  ext x
  simp only [mem_image, openOriginCubeD, openCubeD, openBox, mem_ofPred_eq, mem_Ioo]
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    simp only [PiLp.add_apply]
    constructor <;> linarith [(hy i).1, (hy i).2]
  · intro hx
    refine ⟨x - WithLp.toLp 2 (fun i => c i - s / 2), fun i => ?_, sub_add_cancel _ _⟩
    simp only [PiLp.sub_apply]
    constructor <;> linarith [(hx i).1, (hx i).2]

/-- Scaling invariance of `HasWeakGradOn`: dilating `Ω` by `s > 0` scales the weak gradient
by `s`. -/
theorem HasWeakGradOn.comp_smul {d : ℕ} {Ω : Set (Vec d)} (hΩ : MeasurableSet Ω)
    {u : Vec d → ℂ} {g : Vec d → VecC d} (h : HasWeakGradOn Ω u g) {s : ℝ} (hs : 0 < s) :
    HasWeakGradOn (s⁻¹ • Ω) (fun y => u (s • y)) (fun y => (s : ℂ) • g (s • y)) := by
  have hpre : (fun y : Vec d => s • y) ⁻¹' Ω = s⁻¹ • Ω := by
    ext y
    simp only [mem_preimage, mem_smul_set]
    constructor
    · intro hy; exact ⟨s • y, hy, inv_smul_smul₀ hs.ne' y⟩
    · rintro ⟨x, hx, rfl⟩; rwa [smul_inv_smul₀ hs.ne']
  have hΩs : MeasurableSet (s⁻¹ • Ω) := by
    rw [← hpre]; exact hΩ.preimage (continuous_const_smul s).measurable
  -- Measure change under `y ↦ s • y`
  have hmap_res : Measure.map (fun y : Vec d => s • y) (volume.restrict (s⁻¹ • Ω)) =
      ENNReal.ofReal (s⁻¹ ^ d) • (volume.restrict Ω) := by
    ext A hA
    rw [Measure.map_apply (continuous_const_smul s).measurable hA, Measure.restrict_apply (hA.preimage (continuous_const_smul s).measurable),
      Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul]
    have hpreA : (fun y : Vec d => s • y) ⁻¹' A ∩ s⁻¹ • Ω = s⁻¹ • (A ∩ Ω) := by
      ext y; simp only [mem_inter_iff, mem_preimage, mem_smul_set]
      constructor
      · rintro ⟨hyA, x, hxΩ, rfl⟩; exact ⟨x, ⟨by rwa [smul_inv_smul₀ hs.ne'] at hyA, hxΩ⟩, rfl⟩
      · rintro ⟨x, ⟨hxA, hxΩ⟩, rfl⟩; exact ⟨by rwa [smul_inv_smul₀ hs.ne'], x, hxΩ, rfl⟩
    rw [hpreA, Measure.addHaar_smul]
    simp [abs_of_pos hs]
  have hmem_comp : ∀ {E : Type} [NormedAddCommGroup E] {f : Vec d → E},
      MemLp f 2 (volume.restrict Ω) → MemLp (fun y => f (s • y)) 2 (volume.restrict (s⁻¹ • Ω)) := by
    intro E _ f hf
    have hsm : MemLp f 2 (ENNReal.ofReal (s⁻¹ ^ d) • (volume.restrict Ω)) :=
      hf.smul_measure ENNReal.ofReal_ne_top
    rw [← hmap_res] at hsm
    exact (memLp_map_measure_iff hsm.aestronglyMeasurable
      (continuous_const_smul s).aemeasurable).mp hsm
  refine ⟨hmem_comp h.1, by simpa [Pi.smul_def] using (hmem_comp h.2.1).const_smul (s : ℂ), ?_⟩
  intro φ hφ hcs hsupp i
  let ψ : Vec d → ℝ := fun x => φ (s⁻¹ • x)
  have hψ_cd : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_id.const_smul s⁻¹)
  have hψ_cs : HasCompactSupport ψ := by
    have hcomp := hcs.comp_homeomorph (Homeomorph.smulOfNeZero s⁻¹ (inv_ne_zero hs.ne'))
    simpa [ψ, Function.comp_def] using hcomp
  have hψ_supp : tsupport ψ ⊆ Ω := by
    have hts : tsupport ψ = (fun x : Vec d => s⁻¹ • x) ⁻¹' tsupport φ :=
      tsupport_comp_eq_preimage φ (Homeomorph.smulOfNeZero s⁻¹ (inv_ne_zero hs.ne'))
    rw [hts]
    intro x hx
    have hmem : s⁻¹ • x ∈ s⁻¹ • Ω := hsupp hx
    rcases hmem with ⟨z, hz, hzx⟩
    have : z = x := smul_right_injective (Vec d) (inv_ne_zero hs.ne') hzx
    exact this ▸ hz
  have hdψ : ∀ x : Vec d, fderiv ℝ ψ x (stdBasis i) = s⁻¹ * fderiv ℝ φ (s⁻¹ • x) (stdBasis i) := fun x => by
    have h1 : HasFDerivAt (fun z : Vec d => s⁻¹ • z) (s⁻¹ • ContinuousLinearMap.id ℝ (Vec d)) x :=
      (hasFDerivAt_id x).const_smul s⁻¹
    have h2 : HasFDerivAt ψ ((fderiv ℝ φ (s⁻¹ • x)).comp (s⁻¹ • ContinuousLinearMap.id ℝ (Vec d))) x :=
      (hφ.differentiable (by simp) (s⁻¹ • x)).hasFDerivAt.comp x h1
    rw [h2.fderiv]
    simp [smul_eq_mul]
  have hint_ch : ∀ (F : Vec d → ℂ),
      ∫ y in s⁻¹ • Ω, F (s • y) = ((s⁻¹ ^ d : ℝ) : ℂ) * ∫ x in Ω, F x := fun F => by
    have h1 := integral_map_equiv (MeasurableEquiv.smul₀ s hs.ne') (μ := volume.restrict (s⁻¹ • Ω)) F
    change ∫ x, F x ∂(Measure.map (fun y : Vec d => s • y) (volume.restrict (s⁻¹ • Ω))) =
      ∫ y in s⁻¹ • Ω, F (s • y) at h1
    rw [← h1, hmap_res, integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr hs.le) d),
      Complex.real_smul]
  have hL : ∫ y in s⁻¹ • Ω, (fderiv ℝ φ y (stdBasis i) : ℂ) * u (s • y) =
      ((s⁻¹ ^ d : ℝ) : ℂ) * ((s : ℂ) * ∫ x in Ω, (fderiv ℝ ψ x (stdBasis i) : ℂ) * u x) := by
    let F : Vec d → ℂ := fun x => (s : ℂ) * ((fderiv ℝ ψ x (stdBasis i) : ℂ) * u x)
    have heq : (fun y : Vec d => (fderiv ℝ φ y (stdBasis i) : ℂ) * u (s • y)) = fun y => F (s • y) := by
      ext y
      simp only [F, hdψ (s • y), inv_smul_smul₀ hs.ne']
      rw [Complex.ofReal_mul, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hs.ne',
        Complex.ofReal_one, one_mul]
    rw [heq, hint_ch F]
    dsimp only [F]
    rw [integral_const_mul]
  have hR : ∫ y in s⁻¹ • Ω, (φ y : ℂ) * ((s : ℂ) • g (s • y)) i =
      ((s⁻¹ ^ d : ℝ) : ℂ) * ((s : ℂ) * ∫ x in Ω, (ψ x : ℂ) * g x i) := by
    let F : Vec d → ℂ := fun x => (s : ℂ) * ((ψ x : ℂ) * g x i)
    have heq : (fun y : Vec d => (φ y : ℂ) * ((s : ℂ) • g (s • y)) i) = fun y => F (s • y) := by
      ext y
      simp only [F, ψ, inv_smul_smul₀ hs.ne', PiLp.smul_apply, smul_eq_mul]
      ring
    rw [heq, hint_ch F]
    dsimp only [F]
    rw [integral_const_mul]
  rw [hL, hR, h.2.2 ψ hψ_cd hψ_cs hψ_supp i]
  ring

lemma smul_openOriginCubeD {d : ℕ} {s : ℝ} (hs : 0 < s) :
    s⁻¹ • openOriginCubeD (d := d) s = openOriginCubeD 1 := by
  ext y
  simp only [mem_smul_set, openOriginCubeD, openBox, mem_ofPred_eq, mem_Ioo]
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact ⟨mul_pos (inv_pos.mpr hs) (hx i).1, by rw [inv_mul_lt_iff₀ hs, mul_one]; exact (hx i).2⟩
  · intro hy
    refine ⟨s • y, fun i => ?_, inv_smul_smul₀ hs.ne' y⟩
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact ⟨mul_pos hs (hy i).1, by nlinarith [(hy i).2]⟩

/-- Affine reflection across the hyperplane `{x : Vec d | x k = c}`:
sends coordinate `k` to `2c - x k` and leaves all other coordinates fixed. -/
def reflectCoord {d : ℕ} (k : Fin d) (c : ℝ) (x : Vec d) : Vec d :=
  WithLp.toLp 2 (Function.update (WithLp.ofLp x) k (2 * c - x k))

@[simp]
lemma reflectCoord_apply_self {d : ℕ} (k : Fin d) (c : ℝ) (x : Vec d) :
    reflectCoord k c x k = 2 * c - x k := by
  simp [reflectCoord]

@[simp]
lemma reflectCoord_apply_ne {d : ℕ} {k j : Fin d} (hjk : j ≠ k) (c : ℝ) (x : Vec d) :
    reflectCoord k c x j = x j := by
  simp [reflectCoord, hjk]

@[simp]
lemma reflectCoord_involutive {d : ℕ} (k : Fin d) (c : ℝ) (x : Vec d) :
    reflectCoord k c (reflectCoord k c x) = x := by
  ext j
  by_cases hj : j = k
  · subst hj; simp
  · simp [hj]

/-- Linear reflection flipping the `k`-th coordinate. -/
def reflectCoordCLM {d : ℕ} (k : Fin d) : Vec d →L[ℝ] Vec d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun j => if j = k then -v j else v j)
      map_add' := fun u v => by ext j; by_cases hj : j = k <;> simp [hj]; ring
      map_smul' := fun a v => by ext j; by_cases hj : j = k <;> simp [hj] }

@[simp]
lemma reflectCoordCLM_apply {d : ℕ} (k : Fin d) (v : Vec d) (j : Fin d) :
    reflectCoordCLM k v j = if j = k then -v j else v j := rfl

lemma reflectCoord_eq_affine {d : ℕ} (k : Fin d) (c : ℝ) (x : Vec d) :
    reflectCoord k c x = reflectCoordCLM k x + (2 * c) • stdBasis k := by
  ext j
  by_cases hj : j = k
  · subst hj; simp [stdBasis_apply]; ring
  · simp [hj, stdBasis_apply]

lemma contDiff_reflectCoord {d : ℕ} (k : Fin d) (c : ℝ) :
    ContDiff ℝ ∞ (reflectCoord k c) := by
  have heq : reflectCoord k c = fun x => reflectCoordCLM k x + (2 * c) • stdBasis k :=
    funext (reflectCoord_eq_affine k c)
  rw [heq]
  exact (reflectCoordCLM k).contDiff.add contDiff_const

lemma hasFDerivAt_reflectCoord {d : ℕ} (k : Fin d) (c : ℝ) (x : Vec d) :
    HasFDerivAt (reflectCoord k c) (reflectCoordCLM k) x := by
  have heq : reflectCoord k c = fun y => reflectCoordCLM k y + (2 * c) • stdBasis k :=
    funext (reflectCoord_eq_affine k c)
  rw [heq]
  exact (reflectCoordCLM k).hasFDerivAt.add_const _

lemma continuous_reflectCoord {d : ℕ} (k : Fin d) (c : ℝ) : Continuous (reflectCoord k c) :=
  (contDiff_reflectCoord k c).continuous

/-- `reflectCoord k c` as a self-inverse homeomorphism of `Vec d`. -/
def reflectCoordHomeomorph {d : ℕ} (k : Fin d) (c : ℝ) : Vec d ≃ₜ Vec d where
  toFun := reflectCoord k c
  invFun := reflectCoord k c
  left_inv := reflectCoord_involutive k c
  right_inv := reflectCoord_involutive k c
  continuous_toFun := continuous_reflectCoord k c
  continuous_invFun := continuous_reflectCoord k c

lemma measurePreserving_reflectCoord {d : ℕ} (k : Fin d) (c : ℝ) :
    MeasurePreserving (reflectCoord k c) (volume : Measure (Vec d)) volume := by
  let f : (j : Fin d) → ℝ → ℝ := fun j t => if j = k then 2 * c - t else t
  have hf_mp : ∀ j : Fin d, MeasurePreserving (f j) volume volume := fun j => by
    by_cases hj : j = k
    · subst hj
      simpa [f] using Measure.measurePreserving_sub_left (volume : Measure ℝ) (2 * c)
    · have hf_id : f j = id := funext fun t => by simp [f, hj]
      rw [hf_id]
      exact MeasurePreserving.id (volume : Measure ℝ)
  have hpi : MeasurePreserving (fun (x : Fin d → ℝ) (j : Fin d) => f j (x j)) volume volume :=
    MeasureTheory.measurePreserving_pi _ _ hf_mp
  have hcomp := ((measurePreserving_vecMeasurableEquivPi_symm d).comp hpi).comp
    (measurePreserving_vecMeasurableEquivPi d)
  have heq : (fun x : Vec d => (vecMeasurableEquivPi d).symm
      (fun j => f j (vecMeasurableEquivPi d x j))) = reflectCoord k c := by
    ext x j
    change f j (x j) = reflectCoord k c x j
    by_cases hj : j = k
    · subst hj; simp [f, reflectCoord]
    · simp [f, hj, reflectCoord]
  simpa only [Function.comp_def, heq] using hcomp

/-- Every coordinate hyperplane `{x : Vec d | x k = c}` has Lebesgue measure zero. -/
lemma volume_hyperplane_eq_zero {d : ℕ} (k : Fin d) (c : ℝ) :
    (volume : Measure (Vec d)) {x : Vec d | x k = c} = 0 := by
  let S : Submodule ℝ (Vec d) := LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) k).toLinearMap
  have hS_ne : S ≠ ⊤ := by
    intro htop
    have hmem : stdBasis k ∈ S := htop.symm ▸ Submodule.mem_top
    have h0 : stdBasis k k = 0 := hmem
    simp at h0
  have hS0 : (volume : Measure (Vec d)) (S : Set (Vec d)) = 0 :=
    Measure.addHaar_submodule volume S hS_ne
  have hpre : (fun x : Vec d => x - c • stdBasis k) ⁻¹' (S : Set (Vec d)) = {x : Vec d | x k = c} := by
    ext x
    simp only [mem_preimage, SetLike.mem_coe, S, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      PiLp.proj_apply, PiLp.sub_apply, PiLp.smul_apply, stdBasis_self, smul_eq_mul,
      mul_one, sub_eq_zero, mem_ofPred_eq]
  rw [← hpre, (measurePreserving_sub_right volume (c • stdBasis k)).measure_preimage
    S.closed_of_finiteDimensional.measurableSet.nullMeasurableSet, hS0]

/-- Flipping the `k`-th component of a complex gradient vector `VecC d`. -/
def flipGradCoord {d : ℕ} (k : Fin d) (v : VecC d) : VecC d :=
  WithLp.toLp 2 (fun j => if j = k then -v j else v j)

@[simp]
lemma flipGradCoord_apply {d : ℕ} (k : Fin d) (v : VecC d) (j : Fin d) :
    flipGradCoord k v j = if j = k then -v j else v j := rfl

@[simp]
lemma norm_flipGradCoord {d : ℕ} (k : Fin d) (v : VecC d) :
    ‖flipGradCoord k v‖ = ‖v‖ := by
  have hsq : ‖flipGradCoord k v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = k <;> simp [hj]
  nlinarith [norm_nonneg (flipGradCoord k v), norm_nonneg v]

lemma continuous_flipGradCoord {d : ℕ} (k : Fin d) : Continuous (flipGradCoord (d := d) k) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin d => ℂ)).comp
    (continuous_pi fun j => by
      by_cases hj : j = k
      · subst hj
        simpa only [↓reduceIte, Function.comp_def, PiLp.proj_apply] using
          continuous_neg.comp (EuclideanSpace.proj (𝕜 := ℂ) j).continuous
      · simp only [hj, ↓reduceIte]; exact (EuclideanSpace.proj (𝕜 := ℂ) j).continuous)

/-- Reflecting `HasWeakGradOn` across a coordinate hyperplane `{x k = c}` transforms `g`
by `flipGradCoord k`. -/
theorem HasWeakGradOn.comp_reflectCoord {d : ℕ} {Ω : Set (Vec d)} (hΩ : MeasurableSet Ω)
    {u : Vec d → ℂ} {g : Vec d → VecC d} (h : HasWeakGradOn Ω u g) (k : Fin d) (c : ℝ) :
    HasWeakGradOn (reflectCoord k c '' Ω) (fun x => u (reflectCoord k c x))
      (fun x => flipGradCoord k (g (reflectCoord k c x))) := by
  have hpre : reflectCoord k c ⁻¹' Ω = reflectCoord k c '' Ω := by
    ext x
    simp only [mem_preimage, mem_image]
    exact ⟨fun hx => ⟨reflectCoord k c x, hx, reflectCoord_involutive k c x⟩,
      by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
  have hmp : MeasurePreserving (reflectCoord k c)
      (volume.restrict (reflectCoord k c '' Ω)) (volume.restrict Ω) := by
    rw [← hpre]
    exact (measurePreserving_reflectCoord k c).restrict_preimage hΩ
  have hg_mem : MemLp (fun x => flipGradCoord k (g (reflectCoord k c x))) 2
      (volume.restrict (reflectCoord k c '' Ω)) := by
    have hcomp := h.2.1.comp_measurePreserving hmp
    refine hcomp.norm.mono' ((continuous_flipGradCoord k).comp_aestronglyMeasurable hcomp.aestronglyMeasurable)
      (Eventually.of_forall fun x => by simp)
  refine ⟨h.1.comp_measurePreserving hmp, hg_mem, ?_⟩
  intro φ hφ hcs hsupp i
  let ψ : Vec d → ℝ := fun y => φ (reflectCoord k c y)
  have hψ_cd : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_reflectCoord k c)
  have hψ_cs : HasCompactSupport ψ := by
    have h1 := hcs.comp_homeomorph (reflectCoordHomeomorph k c)
    simpa [ψ, Function.comp_def, reflectCoordHomeomorph] using h1
  have hψ_supp : tsupport ψ ⊆ Ω := by
    have hts : tsupport ψ = reflectCoord k c ⁻¹' tsupport φ :=
      tsupport_comp_eq_preimage φ (reflectCoordHomeomorph k c)
    rw [hts]
    intro y hy
    have hmem : reflectCoord k c y ∈ reflectCoord k c '' Ω := hsupp hy
    rcases hmem with ⟨z, hz, hzy⟩
    have : z = y := by
      have := congrArg (reflectCoord k c) hzy
      simpa using this
    exact this ▸ hz
  have hdψ : ∀ y : Vec d, fderiv ℝ ψ y (stdBasis i) =
      (if i = k then -1 else 1) * fderiv ℝ φ (reflectCoord k c y) (stdBasis i) := fun y => by
    have h1 : HasFDerivAt ψ ((fderiv ℝ φ (reflectCoord k c y)).comp (reflectCoordCLM k)) y :=
      (hφ.differentiable (by simp) (reflectCoord k c y)).hasFDerivAt.comp y (hasFDerivAt_reflectCoord k c y)
    rw [h1.fderiv, ContinuousLinearMap.comp_apply]
    have hvec : reflectCoordCLM k (stdBasis i) = (if i = k then (-1 : ℝ) else 1) • stdBasis i := by
      ext j
      by_cases hij : j = i
      · subst hij; by_cases hik : j = k <;> simp [hik]
      · by_cases hjk : j = k
        · subst hjk; by_cases hik : i = j <;> simp [hij, hik]
        · by_cases hik : i = k <;> simp [hij, hjk, hik]
    rw [hvec, map_smul, smul_eq_mul]
  have hL : ∫ x in reflectCoord k c '' Ω, (fderiv ℝ φ x (stdBasis i) : ℂ) * u (reflectCoord k c x) =
      ((if i = k then (-1 : ℝ) else 1) : ℂ) * ∫ y in Ω, (fderiv ℝ ψ y (stdBasis i) : ℂ) * u y := by
    rw [← integral_const_mul]
    have hch := hmp.integral_comp (reflectCoordHomeomorph k c).measurableEmbedding
      (fun y : Vec d => ((if i = k then (-1 : ℝ) else 1) : ℂ) * ((fderiv ℝ ψ y (stdBasis i) : ℂ) * u y))
    rw [← hch]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hdψ (reflectCoord k c x), reflectCoord_involutive]
    by_cases hik : i = k <;> simp [hik]
  have hR : ∫ x in reflectCoord k c '' Ω, (φ x : ℂ) * flipGradCoord k (g (reflectCoord k c x)) i =
      ((if i = k then (-1 : ℝ) else 1) : ℂ) * ∫ y in Ω, (ψ y : ℂ) * g y i := by
    rw [← integral_const_mul]
    have hch := hmp.integral_comp (reflectCoordHomeomorph k c).measurableEmbedding
      (fun y : Vec d => ((if i = k then (-1 : ℝ) else 1) : ℂ) * ((ψ y : ℂ) * g y i))
    rw [← hch]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [ψ]
    rw [reflectCoord_involutive, flipGradCoord_apply]
    by_cases hik : i = k <;> simp [hik]
  rw [hL, hR, h.2.2 ψ hψ_cd hψ_cs hψ_supp i]
  ring

/-! ### 2. Single-Coordinate Even Reflection Across a Box Face -/

/-- Even reflection of `u` across `{x k = c}` from the upper half `{x k > c}` to `{x k < c}`. -/
def evenReflectLower {d : ℕ} (k : Fin d) (c : ℝ) (u : Vec d → ℂ) (x : Vec d) : ℂ :=
  if c < x k then u x else u (reflectCoord k c x)

/-- Corresponding reflected weak gradient for `evenReflectLower`. -/
def evenReflectLowerGrad {d : ℕ} (k : Fin d) (c : ℝ) (g : Vec d → VecC d) (x : Vec d) : VecC d :=
  if c < x k then g x else flipGradCoord k (g (reflectCoord k c x))

/-- Even reflection of `u` across `{x k = c}` from the lower half `{x k < c}` to `{x k > c}`. -/
def evenReflectUpper {d : ℕ} (k : Fin d) (c : ℝ) (u : Vec d → ℂ) (x : Vec d) : ℂ :=
  if x k < c then u x else u (reflectCoord k c x)

/-- Corresponding reflected weak gradient for `evenReflectUpper`. -/
def evenReflectUpperGrad {d : ℕ} (k : Fin d) (c : ℝ) (g : Vec d → VecC d) (x : Vec d) : VecC d :=
  if x k < c then g x else flipGradCoord k (g (reflectCoord k c x))

/-- Partition of the reflected open box `openBox (update a k (2*a k - b k)) b` into the upper box
`openBox a b`, the lower reflected box `reflectCoord k (a k) '' openBox a b`, and a null hyperplane. -/
private lemma openBox_reflect_lower_partition {d : ℕ} (a b : Fin d → ℝ) (k : Fin d) (hab : a k < b k) :
    let a' := Function.update a k (2 * a k - b k)
    let Ω := openBox a' b
    let Ωpos := openBox a b
    let Ωneg := reflectCoord k (a k) '' Ωpos
    (Ωpos = Ω ∩ {x : Vec d | a k < x k}) ∧
    (Ωneg = Ω ∩ {x : Vec d | x k < a k}) ∧
    Disjoint Ωpos Ωneg ∧
    (Ω \ (Ωpos ∪ Ωneg) ⊆ {x : Vec d | x k = a k}) := by
  intro a' Ω Ωpos Ωneg
  have hpos : Ωpos = Ω ∩ {x : Vec d | a k < x k} := by
    ext x
    simp only [Ωpos, Ω, openBox, mem_ofPred_eq, mem_Ioo, mem_inter_iff, a']
    constructor
    · intro hx
      refine ⟨fun j => ?_, (hx k).1⟩
      by_cases hj : j = k
      · subst hj; rw [Function.update_self]; exact ⟨by linarith [(hx j).1], (hx j).2⟩
      · rw [Function.update_of_ne hj]; exact hx j
    · rintro ⟨hx, hxk⟩ j
      by_cases hj : j = k
      · subst hj; exact ⟨hxk, (hx j).2⟩
      · have := hx j; rwa [Function.update_of_ne hj] at this
  have hneg : Ωneg = Ω ∩ {x : Vec d | x k < a k} := by
    ext x
    simp only [Ωneg, Ωpos, Ω, mem_image, openBox, mem_ofPred_eq, mem_Ioo, mem_inter_iff, a']
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨fun j => ?_, by simp; linarith [(hy k).1]⟩
      by_cases hj : j = k
      · subst hj
        rw [Function.update_self, reflectCoord_apply_self]
        exact ⟨by linarith [(hy j).2], by linarith [(hy j).1]⟩
      · rw [Function.update_of_ne hj, reflectCoord_apply_ne hj]; exact hy j
    · rintro ⟨hx, hxk⟩
      refine ⟨reflectCoord k (a k) x, fun j => ?_, reflectCoord_involutive k (a k) x⟩
      by_cases hj : j = k
      · subst hj
        have hxk' := hx j; rw [Function.update_self] at hxk'
        rw [reflectCoord_apply_self]
        exact ⟨by linarith, by linarith [hxk'.1]⟩
      · rw [reflectCoord_apply_ne hj]
        have := hx j; rwa [Function.update_of_ne hj] at this
  refine ⟨hpos, hneg, ?_, ?_⟩
  · rw [hpos, hneg, Set.disjoint_left]
    intro x hx1 hx2
    have h1 : a k < x k := hx1.2
    have h2 : x k < a k := hx2.2
    linarith
  · intro x hx
    simp only [Set.mem_sdiff, mem_union, not_or] at hx
    rw [hpos, hneg] at hx
    have h1 : ¬a k < x k := fun hlt => hx.2.1 ⟨hx.1, hlt⟩
    have h2 : ¬x k < a k := fun hlt => hx.2.2 ⟨hx.1, hlt⟩
    exact le_antisymm (not_lt.mp h1) (not_lt.mp h2)

/-- Helper: splitting a set integral over `Ω` into `Ωpos` and `Ωneg` when `Ω \ (Ωpos ∪ Ωneg)`
has measure zero. -/
private lemma setIntegral_reflect_split {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : Fin d → ℝ} {k : Fin d} (hab : a k < b k) {F : Vec d → E}
    (hpos_int : IntegrableOn F (openBox a b) volume)
    (hneg_int : IntegrableOn F (reflectCoord k (a k) '' openBox a b) volume) :
    ∫ x in openBox (Function.update a k (2 * a k - b k)) b, F x =
      (∫ x in openBox a b, F x) + ∫ x in reflectCoord k (a k) '' openBox a b, F x := by
  obtain ⟨hpos, hneg, hdisj, hnull⟩ := openBox_reflect_lower_partition a b k hab
  let a' := Function.update a k (2 * a k - b k)
  have hsub : openBox a b ∪ reflectCoord k (a k) '' openBox a b ⊆ openBox a' b := by
    rw [hneg, hpos]
    exact Set.union_subset Set.inter_subset_left Set.inter_subset_left
  have hae : (openBox a' b : Set (Vec d)) =ᵐ[volume]
      (openBox a b ∪ reflectCoord k (a k) '' openBox a b : Set (Vec d)) := by
    rw [ae_eq_set]
    refine ⟨?_, by rw [Set.sdiff_eq_empty.mpr hsub]; simp⟩
    exact measure_mono_null hnull (volume_hyperplane_eq_zero k (a k))
  have hm_neg : MeasurableSet (reflectCoord k (a k) '' openBox a b) := by
    rw [hneg]
    exact (measurableSet_openBox _ _).inter (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) k).continuous continuous_const).measurableSet
  rw [setIntegral_congr_set hae, setIntegral_union hdisj hm_neg hpos_int hneg_int]

set_option maxHeartbeats 600000 in
/-- **Single-Coordinate Even Reflection Across Lower Box Face**:
reflecting `u ∈ H¹(openBox a b)` evenly across `{x k = a k}` yields an `H¹` function on
`openBox (update a k (2 * a k - b k)) b` with doubled `L²` and `∇L²` norms. -/
theorem HasWeakGradOn.evenReflect_lower {d : ℕ} {a b : Fin d → ℝ} {k : Fin d} (hab : a k < b k)
    {u : Vec d → ℂ} {g : Vec d → VecC d} (h : HasWeakGradOn (openBox a b) u g) :
    let a' := Function.update a k (2 * a k - b k)
    HasWeakGradOn (openBox a' b) (evenReflectLower k (a k) u) (evenReflectLowerGrad k (a k) g) ∧
    (∫ x in openBox a' b, ‖evenReflectLower k (a k) u x‖ ^ 2 = 2 * ∫ x in openBox a b, ‖u x‖ ^ 2) ∧
    (∫ x in openBox a' b, ‖evenReflectLowerGrad k (a k) g x‖ ^ 2 = 2 * ∫ x in openBox a b, ‖g x‖ ^ 2) := by
  intro a'
  set c : ℝ := a k
  let Ω := openBox a' b
  let Ωpos := openBox a b
  let Ωneg := reflectCoord k c '' Ωpos
  obtain ⟨hpos_eq, hneg_eq, hdisj, hnull⟩ := openBox_reflect_lower_partition a b k hab
  have hΩpos_m : MeasurableSet Ωpos := measurableSet_openBox a b
  have hΩneg_m : MeasurableSet Ωneg := by
    change MeasurableSet (reflectCoord k (a k) '' openBox a b)
    rw [hneg_eq]
    exact (measurableSet_openBox a' b).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) k).continuous continuous_const).measurableSet
  have hae_union : (Ω : Set (Vec d)) =ᵐ[volume] (Ωpos ∪ Ωneg : Set (Vec d)) := by
    rw [ae_eq_set]
    have hsub : Ωpos ∪ Ωneg ⊆ Ω := by
      change openBox a b ∪ reflectCoord k (a k) '' openBox a b ⊆ openBox a' b
      rw [hneg_eq, hpos_eq]; exact Set.union_subset Set.inter_subset_left Set.inter_subset_left
    exact ⟨measure_mono_null hnull (volume_hyperplane_eq_zero k c),
      by rw [Set.sdiff_eq_empty.mpr hsub]; simp⟩
  have hpre_pos : reflectCoord k c ⁻¹' Ωpos = Ωneg := by
    ext x; simp only [mem_preimage, Ωneg, mem_image]
    exact ⟨fun hx => ⟨reflectCoord k c x, hx, reflectCoord_involutive k c x⟩,
      by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
  have hmp_neg : MeasurePreserving (reflectCoord k c) (volume.restrict Ωneg) (volume.restrict Ωpos) := by
    rw [← hpre_pos]
    exact (measurePreserving_reflectCoord k c).restrict_preimage hΩpos_m
  -- Reflected `u` and `g` on `Ωneg`
  have href := h.comp_reflectCoord hΩpos_m k c
  -- Agreement of `evenReflectLower` on `Ωpos` and `Ωneg`
  have hu_pos : ∀ x ∈ Ωpos, evenReflectLower k c u x = u x := fun x hx => by
    have hlt : c < x k := by change x ∈ openBox a b at hx; rw [hpos_eq] at hx; exact hx.2
    simp only [evenReflectLower, hlt, ↓reduceIte]
  have hu_neg : ∀ x ∈ Ωneg, evenReflectLower k c u x = u (reflectCoord k c x) := fun x hx => by
    have hnot : ¬c < x k := not_lt.mpr (by
      change x ∈ reflectCoord k (a k) '' openBox a b at hx; rw [hneg_eq] at hx; exact hx.2.le)
    simp only [evenReflectLower, hnot, ↓reduceIte]
  have hg_pos : ∀ x ∈ Ωpos, evenReflectLowerGrad k c g x = g x := fun x hx => by
    have hlt : c < x k := by change x ∈ openBox a b at hx; rw [hpos_eq] at hx; exact hx.2
    simp only [evenReflectLowerGrad, hlt, ↓reduceIte]
  have hg_neg : ∀ x ∈ Ωneg, evenReflectLowerGrad k c g x = flipGradCoord k (g (reflectCoord k c x)) := fun x hx => by
    have hnot : ¬c < x k := not_lt.mpr (by
      change x ∈ reflectCoord k (a k) '' openBox a b at hx; rw [hneg_eq] at hx; exact hx.2.le)
    simp only [evenReflectLowerGrad, hnot, ↓reduceIte]
  -- `MemLp` on `Ω` from union of `Ωpos` and `Ωneg`
  have hu_mem_pos : MemLp (evenReflectLower k c u) 2 (volume.restrict Ωpos) :=
    h.1.ae_eq ((ae_restrict_iff' hΩpos_m).mpr (Eventually.of_forall fun x hx => (hu_pos x hx).symm))
  have hu_mem_neg : MemLp (evenReflectLower k c u) 2 (volume.restrict Ωneg) :=
    href.1.ae_eq ((ae_restrict_iff' hΩneg_m).mpr (Eventually.of_forall fun x hx => (hu_neg x hx).symm))
  have hu_mem : MemLp (evenReflectLower k c u) 2 (volume.restrict Ω) := by
    rw [Measure.restrict_congr_set hae_union]
    exact (hu_mem_pos.add_measure hu_mem_neg).mono_measure (Measure.restrict_union_le Ωpos Ωneg)
  have hg_mem_pos : MemLp (evenReflectLowerGrad k c g) 2 (volume.restrict Ωpos) :=
    h.2.1.ae_eq ((ae_restrict_iff' hΩpos_m).mpr (Eventually.of_forall fun x hx => (hg_pos x hx).symm))
  have hg_mem_neg : MemLp (evenReflectLowerGrad k c g) 2 (volume.restrict Ωneg) :=
    href.2.1.ae_eq ((ae_restrict_iff' hΩneg_m).mpr (Eventually.of_forall fun x hx => (hg_neg x hx).symm))
  have hg_mem : MemLp (evenReflectLowerGrad k c g) 2 (volume.restrict Ω) := by
    rw [Measure.restrict_congr_set hae_union]
    exact (hg_mem_pos.add_measure hg_mem_neg).mono_measure (Measure.restrict_union_le Ωpos Ωneg)
  -- Norm doubling identities
  have hu_norm_eq : ∫ x in Ω, ‖evenReflectLower k c u x‖ ^ 2 = 2 * ∫ x in Ωpos, ‖u x‖ ^ 2 := by
    rw [setIntegral_reflect_split hab hu_mem_pos.norm.integrable_sq hu_mem_neg.norm.integrable_sq]
    have h1 : ∫ x in Ωpos, ‖evenReflectLower k c u x‖ ^ 2 = ∫ x in Ωpos, ‖u x‖ ^ 2 :=
      setIntegral_congr_fun hΩpos_m fun x hx => by rw [hu_pos x hx]
    have h2 : ∫ x in Ωneg, ‖evenReflectLower k c u x‖ ^ 2 = ∫ x in Ωpos, ‖u x‖ ^ 2 := by
      rw [setIntegral_congr_fun hΩneg_m fun x hx => by rw [hu_neg x hx]]
      exact hmp_neg.integral_comp (reflectCoordHomeomorph k c).measurableEmbedding (fun y => ‖u y‖ ^ 2)
    rw [h1, h2]; ring
  have hg_norm_eq : ∫ x in Ω, ‖evenReflectLowerGrad k c g x‖ ^ 2 = 2 * ∫ x in Ωpos, ‖g x‖ ^ 2 := by
    rw [setIntegral_reflect_split hab hg_mem_pos.norm.integrable_sq hg_mem_neg.norm.integrable_sq]
    have h1 : ∫ x in Ωpos, ‖evenReflectLowerGrad k c g x‖ ^ 2 = ∫ x in Ωpos, ‖g x‖ ^ 2 :=
      setIntegral_congr_fun hΩpos_m fun x hx => by rw [hg_pos x hx]
    have h2 : ∫ x in Ωneg, ‖evenReflectLowerGrad k c g x‖ ^ 2 = ∫ x in Ωpos, ‖g x‖ ^ 2 := by
      rw [setIntegral_congr_fun hΩneg_m fun x hx => by rw [hg_neg x hx, norm_flipGradCoord]]
      exact hmp_neg.integral_comp (reflectCoordHomeomorph k c).measurableEmbedding (fun y => ‖g y‖ ^ 2)
    rw [h1, h2]; ring
  -- Weak gradient identity on `Ω`!
  refine ⟨⟨hu_mem, hg_mem, ?_⟩, hu_norm_eq, hg_norm_eq⟩
  intro φ hφ hcs hsupp i
  -- Smooth boundary cutoff `χ_n(x) = smoothTransition((x k - c - ε_n) / ε_n)` for `ε_n = 1/(n+1)`
  let ε : ℕ → ℝ := fun n => (b k - c) / (4 * ((n : ℝ) + 1))
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n => div_pos (sub_pos.mpr hab) (by positivity)
  let χ : ℕ → Vec d → ℝ := fun n x => Real.smoothTransition ((x k - c - ε n) / ε n)
  have hχ_cd : ∀ n : ℕ, ContDiff ℝ ∞ (χ n) := fun n =>
    Real.smoothTransition.contDiff.comp
      ((((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.sub contDiff_const).sub contDiff_const).div_const (ε n))
  have hχ_01 : ∀ n x, 0 ≤ χ n x ∧ χ n x ≤ 1 := fun n x =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hχ_zero : ∀ n x, x k ≤ c + ε n → χ n x = 0 := fun n x hx => by
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (hε_pos n).le
  have hχ_one : ∀ n x, c + 2 * ε n ≤ x k → χ n x = 1 := fun n x hx => by
    apply Real.smoothTransition.one_of_one_le
    rw [one_le_div (hε_pos n)]; linarith
  have hχ_fd : ∀ n x (j : Fin d), fderiv ℝ (χ n) x (stdBasis j) =
      if j = k then (ε n)⁻¹ * deriv Real.smoothTransition ((x k - c - ε n) / ε n) else 0 := fun n x j => by
    let lin : Vec d → ℝ := fun y => (y k - c - ε n) / ε n
    have hlin : HasFDerivAt lin ((ε n)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) k) x := by
      have h1 : HasFDerivAt (fun y : Vec d => y k - c - ε n) (EuclideanSpace.proj (𝕜 := ℝ) k) x :=
        ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.sub_const c).sub_const (ε n)
      have h2 := h1.const_mul (ε n)⁻¹
      convert h2 using 1
      ext y; simp [lin, div_eq_mul_inv, mul_comm]
    have hcomp : HasFDerivAt (χ n)
        (deriv Real.smoothTransition (lin x) • ((ε n)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) k)) x :=
      ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp) (lin x)).hasDerivAt.comp_hasFDerivAt x hlin
    rw [hcomp.fderiv]
    simp only [smul_apply, PiLp.proj_apply, stdBasis_apply, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk; simp [lin]; ring
    · have hkj : k ≠ j := Ne.symm hjk
      simp [hjk, hkj]
  -- Define symmetrized / antisymmetrized test function `ψ(x) = φ(x) + s_i * φ(reflectCoord k c x)`
  -- where `s_i = 1` if `i ≠ k` and `s_i = -1` if `i = k`!
  let sgn : ℝ := if i = k then -1 else 1
  let ψ : Vec d → ℝ := fun x => φ x + sgn * φ (reflectCoord k c x)
  have hψ_cd : ContDiff ℝ ∞ ψ := hφ.add (contDiff_const.mul (hφ.comp (contDiff_reflectCoord k c)))
  have hψ_cs : HasCompactSupport ψ :=
    hcs.add ((by simpa [Function.comp_def, reflectCoordHomeomorph] using
      hcs.comp_homeomorph (reflectCoordHomeomorph k c) : HasCompactSupport (fun x => φ (reflectCoord k c x))).mul_left)
  have hψ_supp_Ω : tsupport ψ ⊆ Ω := by
    have h1 : tsupport (fun x => sgn * φ (reflectCoord k c x)) ⊆ reflectCoord k c ⁻¹' tsupport φ := by
      refine (tsupport_mul_subset_right (f := fun _ => sgn) (g := fun x => φ (reflectCoord k c x))).trans ?_
      change tsupport (φ ∘ reflectCoordHomeomorph k c) ⊆ _
      rw [tsupport_comp_eq_preimage φ (reflectCoordHomeomorph k c)]
      rfl
    have h2 : reflectCoord k c ⁻¹' Ω = Ω := by
      ext x
      simp only [mem_preimage, Ω, openBox, mem_ofPred_eq, mem_Ioo, a']
      constructor
      · intro hx j
        by_cases hj : j = k
        · subst hj
          have hxk := hx j; rw [Function.update_self, reflectCoord_apply_self] at hxk
          rw [Function.update_self]; constructor <;> linarith [hxk.1, hxk.2]
        · have := hx j; rw [reflectCoord_apply_ne hj] at this; exact this
      · intro hx j
        by_cases hj : j = k
        · subst hj
          have hxk := hx j; rw [Function.update_self] at hxk
          rw [Function.update_self, reflectCoord_apply_self]; constructor <;> linarith [hxk.1, hxk.2]
        · rw [reflectCoord_apply_ne hj]; exact hx j
    refine (tsupport_add (f := φ) (g := fun x => sgn * φ (reflectCoord k c x))).trans (Set.union_subset hsupp ?_)
    exact h1.trans ((Set.preimage_mono hsupp).trans h2.subset)
  -- `tsupport (χ n * ψ) ⊆ Ωpos` for every `n : ℕ`!
  have hχψ_supp : ∀ n : ℕ, tsupport (fun x => χ n x * ψ x) ⊆ Ωpos := fun n x hx => by
    have hmemΩ : x ∈ Ω := hψ_supp_Ω (tsupport_mul_subset_right hx)
    have hge : c + ε n ≤ x k := by
      by_contra hlt
      push Not at hlt
      have hev : (fun y : Vec d => χ n y * ψ y) =ᶠ[𝓝 x] 0 := by
        have hopen : IsOpen {y : Vec d | y k < c + ε n} :=
          isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) k).continuous continuous_const
        filter_upwards [hopen.mem_nhds hlt] with y hy
        simp [hχ_zero n y hy.le]
      have hx_not : x ∉ tsupport (fun y => χ n y * ψ y) := notMem_tsupport_iff_eventuallyEq.mpr hev
      exact hx_not hx
    change x ∈ openBox a b
    rw [hpos_eq]
    have hgt : a k < x k := by dsimp only [c] at hge; linarith [hε_pos n]
    exact ⟨hmemΩ, hgt⟩
  -- Compute `fderiv ℝ ψ x (stdBasis i)`
  have hdψ_eq : ∀ x : Vec d, fderiv ℝ ψ x (stdBasis i) =
      fderiv ℝ φ x (stdBasis i) + fderiv ℝ φ (reflectCoord k c x) (stdBasis i) := fun x => by
    have h1 : HasFDerivAt φ (fderiv ℝ φ x) x := (hφ.differentiable (by simp) x).hasFDerivAt
    have h2 : HasFDerivAt (fun y => φ (reflectCoord k c y))
        ((fderiv ℝ φ (reflectCoord k c x)).comp (reflectCoordCLM k)) x :=
      (hφ.differentiable (by simp) (reflectCoord k c x)).hasFDerivAt.comp x (hasFDerivAt_reflectCoord k c x)
    have hsum := h1.add (h2.const_mul sgn)
    change HasFDerivAt ψ _ x at hsum
    rw [hsum.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    have hvec : reflectCoordCLM k (stdBasis i) = sgn • stdBasis i := by
      ext j
      by_cases hij : j = i
      · subst hij; by_cases hik : j = k <;> simp [sgn, hik]
      · by_cases hjk : j = k
        · subst hjk; by_cases hik : i = j <;> simp [sgn, hij, hik]
        · by_cases hik : i = k <;> simp [sgn, hij, hjk, hik]
    rw [hvec, map_smul, smul_eq_mul]
    have hsgn2 : sgn * sgn = 1 := by by_cases hik : i = k <;> simp [sgn, hik]
    calc fderiv ℝ φ x (stdBasis i) + sgn * (sgn * fderiv ℝ φ (reflectCoord k c x) (stdBasis i))
        = fderiv ℝ φ x (stdBasis i) + (sgn * sgn) * fderiv ℝ φ (reflectCoord k c x) (stdBasis i) := by ring
      _ = fderiv ℝ φ x (stdBasis i) + fderiv ℝ φ (reflectCoord k c x) (stdBasis i) := by rw [hsgn2, one_mul]
  -- Apply `HasWeakGradOn Ωpos u g` to `χ n * ψ` for each `n`
  have hibp_n : ∀ n : ℕ,
      (∫ x in Ωpos, ((χ n x * fderiv ℝ ψ x (stdBasis i) : ℝ) : ℂ) * u x) +
      (∫ x in Ωpos, ((fderiv ℝ (χ n) x (stdBasis i) * ψ x : ℝ) : ℂ) * u x) =
        -∫ x in Ωpos, ((χ n x * ψ x : ℝ) : ℂ) * g x i := fun n => by
    have hprod_cd : ContDiff ℝ ∞ (fun x => χ n x * ψ x) := (hχ_cd n).mul hψ_cd
    have hprod_cs : HasCompactSupport (fun x => χ n x * ψ x) := hψ_cs.mul_left
    have hraw := h.2.2 (fun x => χ n x * ψ x) hprod_cd hprod_cs (hχψ_supp n) i
    have hdprod : ∀ x : Vec d, fderiv ℝ (fun y => χ n y * ψ y) x (stdBasis i) =
        χ n x * fderiv ℝ ψ x (stdBasis i) + fderiv ℝ (χ n) x (stdBasis i) * ψ x := fun x => by
      have hm := ((hχ_cd n).differentiable (by simp) x).hasFDerivAt.mul
        (hψ_cd.differentiable (by simp) x).hasFDerivAt
      change HasFDerivAt (fun y => χ n y * ψ y) _ x at hm
      rw [hm.fderiv]; simp [smul_eq_mul]; ring
    have hA_int : IntegrableOn (fun x => ((χ n x * fderiv ℝ ψ x (stdBasis i) : ℝ) : ℂ) * u x) Ωpos volume := by
      have hcont : Continuous (fun x => χ n x * fderiv ℝ ψ x (stdBasis i)) :=
        (hχ_cd n).continuous.mul ((hψ_cd.continuous_fderiv (by simp)).clm_apply continuous_const)
      have hcsA : HasCompactSupport (fun x => χ n x * fderiv ℝ ψ x (stdBasis i)) :=
        ((hψ_cs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℝ => L (stdBasis i)) (by simp)).mul_left
      exact integrable_contDiff_mul_memLp h.1 hcont hcsA
    have hB_int : IntegrableOn (fun x => ((fderiv ℝ (χ n) x (stdBasis i) * ψ x : ℝ) : ℂ) * u x) Ωpos volume := by
      have hcont : Continuous (fun x => fderiv ℝ (χ n) x (stdBasis i) * ψ x) :=
        (((hχ_cd n).continuous_fderiv (by simp)).clm_apply continuous_const).mul hψ_cd.continuous
      exact integrable_contDiff_mul_memLp h.1 hcont hψ_cs.mul_left
    have hsplit : ∫ x in Ωpos, (fderiv ℝ (fun y => χ n y * ψ y) x (stdBasis i) : ℂ) * u x =
        (∫ x in Ωpos, ((χ n x * fderiv ℝ ψ x (stdBasis i) : ℝ) : ℂ) * u x) +
        ∫ x in Ωpos, ((fderiv ℝ (χ n) x (stdBasis i) * ψ x : ℝ) : ℂ) * u x := by
      rw [← integral_add hA_int hB_int]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only; rw [hdprod x, Complex.ofReal_add, add_mul]
    rw [← hsplit, hraw]
  -- Bound `‖fderiv ℝ (χ n) x (stdBasis i) * ψ x‖` uniformly in `n`!
  -- Key: when `i ≠ k`, `fderiv ℝ (χ n) x (stdBasis i) = 0`;
  -- when `i = k`, `ψ x = φ x - φ (reflectCoord k c x)` vanishes on `{x k = c}`, so `|ψ x| ≤ 2 Mφ |x k - c|`!
  obtain ⟨Mφ, hMφ⟩ := (hφ.continuous_fderiv (by simp)).bounded_above_of_compact_support (hcs.fderiv (𝕜 := ℝ))
  have hbd_B : ∀ n x, ‖((fderiv ℝ (χ n) x (stdBasis i) * ψ x : ℝ) : ℂ)‖ ≤ 128 * max Mφ 0 := fun n x => by
    rw [Complex.norm_real, Real.norm_eq_abs, hχ_fd n x i]
    by_cases hik : i = k
    · subst hik
      simp only [↓reduceIte]
      by_cases hband : c + ε n < x i ∧ x i < c + 2 * ε n
      · have hder_le : |deriv Real.smoothTransition ((x i - c - ε n) / ε n)| ≤ 32 :=
          abs_deriv_smoothTransition_le _
        -- Mean Value Theorem for `ψ x = φ x - φ (reflectCoord i c x)`
        have hlip : LipschitzWith ⟨max Mφ 0, le_max_right _ _⟩ φ :=
          lipschitzWith_of_nnnorm_fderiv_le (hφ.differentiable (by simp)) fun z => by
            exact_mod_cast (hMφ z).trans (le_max_left _ _)
        have hψ_le : |ψ x| ≤ max Mφ 0 * (2 * (x i - c)) := by
          have h1 : ‖φ x - φ (reflectCoord i c x)‖ ≤ max Mφ 0 * ‖x - reflectCoord i c x‖ := by
            have hd := hlip.dist_le_mul x (reflectCoord i c x)
            rw [dist_eq_norm, dist_eq_norm] at hd
            exact hd
          have hdist : ‖x - reflectCoord i c x‖ = 2 * (x i - c) := by
            have hdiff : x - reflectCoord i c x = (2 * (x i - c)) • stdBasis i := by
              ext j
              by_cases hj : j = i
              · subst hj; simp [stdBasis_apply]; ring
              · simp [hj, stdBasis_apply]
            rw [hdiff, norm_smul, norm_stdBasis, mul_one, Real.norm_of_nonneg (by linarith [hband.1, hε_pos n])]
          have hψ_eq : ψ x = φ x - φ (reflectCoord i c x) := by simp [ψ, sgn, sub_eq_add_neg]
          rw [hψ_eq, ← Real.norm_eq_abs, ← hdist]
          exact h1
        have hψ_le' : |ψ x| ≤ 4 * max Mφ 0 * ε n := by
          have : 2 * (x i - c) ≤ 4 * ε n := by linarith [hband.2]
          exact hψ_le.trans (by nlinarith [le_max_right Mφ 0])
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (hε_pos n))]
        have hmul := mul_le_mul hder_le hψ_le' (abs_nonneg _) (by positivity)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (hε_pos n).le)
        calc (ε n)⁻¹ * |deriv Real.smoothTransition ((x i - c - ε n) / ε n)| * |ψ x|
            = (ε n)⁻¹ * (|deriv Real.smoothTransition ((x i - c - ε n) / ε n)| * |ψ x|) := by ring
          _ ≤ (ε n)⁻¹ * (32 * (4 * max Mφ 0 * ε n)) := hmul2
          _ = 128 * max Mφ 0 := by field_simp [(hε_pos n).ne']; ring
      · have hder0 : deriv Real.smoothTransition ((x i - c - ε n) / ε n) = 0 := by
          by_cases hle : x i ≤ c + ε n
          · exact deriv_smoothTransition_eq_zero_of_nonpos
              (div_nonpos_of_nonpos_of_nonneg (by linarith) (hε_pos n).le)
          · have hge : c + 2 * ε n ≤ x i := by
              push Not at hle; by_contra hlt; push Not at hlt; exact hband ⟨hle, hlt⟩
            exact deriv_smoothTransition_eq_zero_of_one_le
              ((one_le_div (hε_pos n)).mpr (by linarith))
        simp only [hder0, mul_zero, zero_mul, abs_zero]
        positivity
    · simp only [hik, ↓reduceIte, zero_mul, abs_zero]
      positivity
  -- Pass to the limit `n → ∞` in all three integrals of `hibp_n` via DCT!
  have h1_box : IntegrableOn (fun x => ‖u x‖) Ωpos volume := by
    have : IsFiniteMeasure (volume.restrict Ωpos) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact volume_openBox_lt_top a b⟩
    exact memLp_one_iff_integrable.mp (h.1.norm.mono_exponent one_le_two)
  have hgi_mem : MemLp (fun x => g x i) 2 (volume.restrict Ωpos) := hasWeakGradOn_coord_memLp h.2.1 i
  have hε_lim_c : Tendsto (fun n => c + 2 * ε n) atTop (𝓝 c) := by
    have h0 : Tendsto ε atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ((b k - c) / 4) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((b k - c) / 4)
      refine h1.congr fun n => by dsimp only [ε]; field_simp
    simpa using (tendsto_const_nhds (x := c)).add (h0.const_mul 2)
  have hA_lim : Tendsto (fun n => ∫ x in Ωpos, ((χ n x * fderiv ℝ ψ x (stdBasis i) : ℝ) : ℂ) * u x)
      atTop (𝓝 (∫ x in Ωpos, (fderiv ℝ ψ x (stdBasis i) : ℂ) * u x)) := by
    have hdψ_cont : Continuous (fun x => fderiv ℝ ψ x (stdBasis i)) :=
      (hψ_cd.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdψ_cs : HasCompactSupport (fun x => fderiv ℝ ψ x (stdBasis i)) :=
      (hψ_cs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℝ => L (stdBasis i)) (by simp)
    have hdom : IntegrableOn (fun x => ‖(fderiv ℝ ψ x (stdBasis i) : ℂ) * u x‖) Ωpos volume :=
      (integrable_contDiff_mul_memLp h.1 hdψ_cont hdψ_cs).norm
    refine tendsto_integral_of_dominated_convergence (fun x => ‖(fderiv ℝ ψ x (stdBasis i) : ℂ) * u x‖)
      (fun n => ((Complex.continuous_ofReal.comp ((hχ_cd n).continuous.mul hdψ_cont)).aestronglyMeasurable.mul
        h.1.aestronglyMeasurable))
      hdom (fun n => Eventually.of_forall fun x => by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_mul, abs_of_nonneg (hχ_01 n x).1]
        have := mul_le_mul_of_nonneg_right (hχ_01 n x).2 (abs_nonneg (fderiv ℝ ψ x (stdBasis i)))
        rw [one_mul] at this
        exact mul_le_mul_of_nonneg_right this (norm_nonneg _))
      ((ae_restrict_iff' hΩpos_m).mpr (Eventually.of_forall fun x hx => by
        have hxk : c < x k := (hx k).1
        have hev : ∀ᶠ n in atTop, c + 2 * ε n ≤ x k :=
          (hε_lim_c.eventually (gt_mem_nhds hxk)).mono fun n hn => hn.le
        exact tendsto_const_nhds.congr' (hev.mono fun n hn => by dsimp only; rw [hχ_one n x hn, one_mul])))
  have hB_lim : Tendsto (fun n => ∫ x in Ωpos, ((fderiv ℝ (χ n) x (stdBasis i) * ψ x : ℝ) : ℂ) * u x)
      atTop (𝓝 0) := by
    have h0 : (0 : ℂ) = ∫ _x in Ωpos, (0 : ℂ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun x => (128 * max Mφ 0) * ‖u x‖)
      (fun n => (Complex.continuous_ofReal.comp
        ((((hχ_cd n).continuous_fderiv (by simp)).clm_apply continuous_const).mul hψ_cd.continuous)).aestronglyMeasurable.mul
        h.1.aestronglyMeasurable)
      (h1_box.const_mul _)
      (fun n => Eventually.of_forall fun x => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hbd_B n x) (norm_nonneg _))
      ((ae_restrict_iff' hΩpos_m).mpr (Eventually.of_forall fun x hx => by
        have hxk : c < x k := (hx k).1
        have hev : ∀ᶠ n in atTop, c + 2 * ε n ≤ x k :=
          (hε_lim_c.eventually (gt_mem_nhds hxk)).mono fun n hn => hn.le
        exact tendsto_const_nhds.congr' (hev.mono fun n hn => by
          dsimp only
          rw [hχ_fd n x i]
          by_cases hik : i = k
          · subst hik
            simp only [↓reduceIte]
            have h1 : 1 ≤ (x i - c - ε n) / ε n := (one_le_div (hε_pos n)).mpr (by linarith)
            simp [deriv_smoothTransition_eq_zero_of_one_le h1]
          · simp [hik])))
  have hR_lim : Tendsto (fun n => -∫ x in Ωpos, ((χ n x * ψ x : ℝ) : ℂ) * g x i)
      atTop (𝓝 (-∫ x in Ωpos, (ψ x : ℂ) * g x i)) := by
    refine Tendsto.neg ?_
    have hdom : IntegrableOn (fun x => ‖(ψ x : ℂ) * g x i‖) Ωpos volume :=
      (integrable_contDiff_mul_memLp hgi_mem hψ_cd.continuous hψ_cs).norm
    refine tendsto_integral_of_dominated_convergence (fun x => ‖(ψ x : ℂ) * g x i‖)
      (fun n => (Complex.continuous_ofReal.comp ((hχ_cd n).continuous.mul hψ_cd.continuous)).aestronglyMeasurable.mul
        hgi_mem.aestronglyMeasurable)
      hdom (fun n => Eventually.of_forall fun x => by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_mul, abs_of_nonneg (hχ_01 n x).1]
        have := mul_le_mul_of_nonneg_right (hχ_01 n x).2 (abs_nonneg (ψ x))
        rw [one_mul] at this
        exact mul_le_mul_of_nonneg_right this (norm_nonneg _))
      ((ae_restrict_iff' hΩpos_m).mpr (Eventually.of_forall fun x hx => by
        have hxk : c < x k := (hx k).1
        have hev : ∀ᶠ n in atTop, c + 2 * ε n ≤ x k :=
          (hε_lim_c.eventually (gt_mem_nhds hxk)).mono fun n hn => hn.le
        exact tendsto_const_nhds.congr' (hev.mono fun n hn => by dsimp only; rw [hχ_one n x hn, one_mul])))
  have hlim_eq : ∫ x in Ωpos, (fderiv ℝ ψ x (stdBasis i) : ℂ) * u x =
      -∫ x in Ωpos, (ψ x : ℂ) * g x i := by
    have hL_sum : Tendsto (fun n =>
        (∫ x in Ωpos, ((χ n x * fderiv ℝ ψ x (stdBasis i) : ℝ) : ℂ) * u x) +
        (∫ x in Ωpos, ((fderiv ℝ (χ n) x (stdBasis i) * ψ x : ℝ) : ℂ) * u x))
        atTop (𝓝 (∫ x in Ωpos, (fderiv ℝ ψ x (stdBasis i) : ℂ) * u x)) := by
      simpa only [add_zero] using hA_lim.add hB_lim
    have hL_eq : (fun n =>
        (∫ x in Ωpos, ((χ n x * fderiv ℝ ψ x (stdBasis i) : ℝ) : ℂ) * u x) +
        (∫ x in Ωpos, ((fderiv ℝ (χ n) x (stdBasis i) * ψ x : ℝ) : ℂ) * u x)) =
        fun n => -∫ x in Ωpos, ((χ n x * ψ x : ℝ) : ℂ) * g x i := funext hibp_n
    rw [hL_eq] at hL_sum
    exact tendsto_nhds_unique hL_sum hR_lim
  -- Unfold `ψ` and `hdψ_eq` back to `Ω = Ωpos ∪ Ωneg`!
  have hdφ_cont : Continuous (fun x => fderiv ℝ φ x (stdBasis i)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφ_cs : HasCompactSupport (fun x => fderiv ℝ φ x (stdBasis i)) :=
    (hcs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℝ => L (stdBasis i)) (by simp)
  have hLHS_split : ∫ x in Ω, (fderiv ℝ φ x (stdBasis i) : ℂ) * evenReflectLower k c u x =
      ∫ x in Ωpos, (fderiv ℝ ψ x (stdBasis i) : ℂ) * u x := by
    have hiP : IntegrableOn (fun x => (fderiv ℝ φ x (stdBasis i) : ℂ) * evenReflectLower k c u x) Ωpos volume :=
      integrable_contDiff_mul_memLp hu_mem_pos hdφ_cont hdφ_cs
    have hiN : IntegrableOn (fun x => (fderiv ℝ φ x (stdBasis i) : ℂ) * evenReflectLower k c u x) Ωneg volume :=
      integrable_contDiff_mul_memLp hu_mem_neg hdφ_cont hdφ_cs
    rw [setIntegral_reflect_split hab hiP hiN]
    have h1 : ∫ x in Ωpos, (fderiv ℝ φ x (stdBasis i) : ℂ) * evenReflectLower k c u x =
        ∫ x in Ωpos, (fderiv ℝ φ x (stdBasis i) : ℂ) * u x :=
      setIntegral_congr_fun hΩpos_m fun x hx => by rw [hu_pos x hx]
    have h2 : ∫ x in Ωneg, (fderiv ℝ φ x (stdBasis i) : ℂ) * evenReflectLower k c u x =
        ∫ x in Ωpos, (fderiv ℝ φ (reflectCoord k c x) (stdBasis i) : ℂ) * u x := by
      rw [setIntegral_congr_fun hΩneg_m fun x hx => by rw [hu_neg x hx]]
      have hch := hmp_neg.integral_comp (reflectCoordHomeomorph k c).measurableEmbedding
        (fun y => (fderiv ℝ φ (reflectCoord k c y) (stdBasis i) : ℂ) * u y)
      rw [← hch]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only; rw [reflectCoord_involutive]
    have hi1 : IntegrableOn (fun x => (fderiv ℝ φ x (stdBasis i) : ℂ) * u x) Ωpos volume :=
      integrable_contDiff_mul_memLp h.1 hdφ_cont hdφ_cs
    have hi2 : IntegrableOn (fun x => (fderiv ℝ φ (reflectCoord k c x) (stdBasis i) : ℂ) * u x) Ωpos volume :=
      integrable_contDiff_mul_memLp h.1 (hdφ_cont.comp (continuous_reflectCoord k c))
        (by simpa [Function.comp_def, reflectCoordHomeomorph] using hdφ_cs.comp_homeomorph (reflectCoordHomeomorph k c))
    rw [h1, h2, ← integral_add hi1 hi2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only; rw [hdψ_eq x, Complex.ofReal_add, add_mul]
  have hRHS_split : ∫ x in Ω, (φ x : ℂ) * evenReflectLowerGrad k c g x i =
      ∫ x in Ωpos, (ψ x : ℂ) * g x i := by
    have hiP : IntegrableOn (fun x => (φ x : ℂ) * evenReflectLowerGrad k c g x i) Ωpos volume :=
      integrable_contDiff_mul_memLp (hasWeakGradOn_coord_memLp hg_mem_pos i) hφ.continuous hcs
    have hiN : IntegrableOn (fun x => (φ x : ℂ) * evenReflectLowerGrad k c g x i) Ωneg volume :=
      integrable_contDiff_mul_memLp (hasWeakGradOn_coord_memLp hg_mem_neg i) hφ.continuous hcs
    rw [setIntegral_reflect_split hab hiP hiN]
    have h1 : ∫ x in Ωpos, (φ x : ℂ) * evenReflectLowerGrad k c g x i =
        ∫ x in Ωpos, (φ x : ℂ) * g x i :=
      setIntegral_congr_fun hΩpos_m fun x hx => by rw [hg_pos x hx]
    have h2 : ∫ x in Ωneg, (φ x : ℂ) * evenReflectLowerGrad k c g x i =
        ∫ x in Ωpos, ((sgn * φ (reflectCoord k c x) : ℝ) : ℂ) * g x i := by
      rw [setIntegral_congr_fun hΩneg_m fun x hx => by rw [hg_neg x hx]]
      have hch := hmp_neg.integral_comp (reflectCoordHomeomorph k c).measurableEmbedding
        (fun y => ((sgn * φ (reflectCoord k c y) : ℝ) : ℂ) * g y i)
      rw [← hch]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [reflectCoord_involutive, flipGradCoord_apply]
      by_cases hik : i = k <;> simp [sgn, hik]
    have hi1 : IntegrableOn (fun x => (φ x : ℂ) * g x i) Ωpos volume :=
      integrable_contDiff_mul_memLp hgi_mem hφ.continuous hcs
    have hi2 : IntegrableOn (fun x => ((sgn * φ (reflectCoord k c x) : ℝ) : ℂ) * g x i) Ωpos volume :=
      integrable_contDiff_mul_memLp hgi_mem (continuous_const.mul (hφ.continuous.comp (continuous_reflectCoord k c)))
        ((by simpa [Function.comp_def, reflectCoordHomeomorph] using
          hcs.comp_homeomorph (reflectCoordHomeomorph k c) : HasCompactSupport (fun x => φ (reflectCoord k c x))).mul_left)
    rw [h1, h2, ← integral_add hi1 hi2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [ψ]; rw [Complex.ofReal_add, add_mul]
  rw [hLHS_split, hRHS_split, hlim_eq]

/-- **Single-Coordinate Even Reflection Across Upper Box Face**:
derived cleanly from `evenReflect_lower` by conjugating with `reflectCoord k 0`. -/
theorem HasWeakGradOn.evenReflect_upper {d : ℕ} {a b : Fin d → ℝ} {k : Fin d} (hab : a k < b k)
    {u : Vec d → ℂ} {g : Vec d → VecC d} (h : HasWeakGradOn (openBox a b) u g) :
    let b' := Function.update b k (2 * b k - a k)
    HasWeakGradOn (openBox a b') (evenReflectUpper k (b k) u) (evenReflectUpperGrad k (b k) g) ∧
    (∫ x in openBox a b', ‖evenReflectUpper k (b k) u x‖ ^ 2 = 2 * ∫ x in openBox a b, ‖u x‖ ^ 2) ∧
    (∫ x in openBox a b', ‖evenReflectUpperGrad k (b k) g x‖ ^ 2 = 2 * ∫ x in openBox a b, ‖g x‖ ^ 2) := by
  intro b'
  let a1 : Fin d → ℝ := Function.update a k (-b k)
  let b1 : Fin d → ℝ := Function.update b k (-a k)
  have hbox1 : reflectCoord k 0 '' openBox a b = openBox a1 b1 := by
    ext x
    simp only [mem_image, openBox, mem_ofPred_eq, mem_Ioo, a1, b1]
    constructor
    · rintro ⟨y, hy, rfl⟩ j
      by_cases hj : j = k
      · subst hj; rw [Function.update_self, Function.update_self, reflectCoord_apply_self]
        constructor <;> linarith [(hy j).1, (hy j).2]
      · rw [Function.update_of_ne hj, Function.update_of_ne hj, reflectCoord_apply_ne hj]; exact hy j
    · intro hx
      refine ⟨reflectCoord k 0 x, fun j => ?_, reflectCoord_involutive k 0 x⟩
      by_cases hj : j = k
      · subst hj
        have hxj := hx j; rw [Function.update_self, Function.update_self] at hxj
        rw [reflectCoord_apply_self]; constructor <;> linarith [hxj.1, hxj.2]
      · have hxj := hx j; rw [Function.update_of_ne hj, Function.update_of_ne hj] at hxj
        rwa [reflectCoord_apply_ne hj]
  have href1 : HasWeakGradOn (openBox a1 b1) (fun x => u (reflectCoord k 0 x))
      (fun x => flipGradCoord k (g (reflectCoord k 0 x))) := by
    rw [← hbox1]
    exact h.comp_reflectCoord (measurableSet_openBox a b) k 0
  have hab1 : a1 k < b1 k := by simp [a1, b1]; linarith
  obtain ⟨href2, hu2_norm, hg2_norm⟩ := href1.evenReflect_lower hab1
  have hbox2 : reflectCoord k 0 '' openBox (Function.update a1 k (2 * a1 k - b1 k)) b1 = openBox a b' := by
    ext x
    simp only [mem_image, openBox, mem_ofPred_eq, mem_Ioo, a1, b1, b']
    constructor
    · rintro ⟨y, hy, rfl⟩ j
      by_cases hj : j = k
      · subst hj
        have hyj := hy j
        simp only [Function.update_self] at hyj ⊢
        rw [reflectCoord_apply_self]
        constructor <;> linarith [hyj.1, hyj.2]
      · have hyj := hy j
        simp only [Function.update_of_ne hj] at hyj ⊢
        rwa [reflectCoord_apply_ne hj]
    · intro hx
      refine ⟨reflectCoord k 0 x, fun j => ?_, reflectCoord_involutive k 0 x⟩
      by_cases hj : j = k
      · subst hj
        have hxj := hx j
        simp only [Function.update_self] at hxj ⊢
        rw [reflectCoord_apply_self]
        constructor <;> linarith [hxj.1, hxj.2]
      · have hxj := hx j
        simp only [Function.update_of_ne hj] at hxj ⊢
        rwa [reflectCoord_apply_ne hj]
  have href3 := href2.comp_reflectCoord (measurableSet_openBox _ _) k 0
  rw [hbox2] at href3
  have hpt_u : (fun x => evenReflectLower k (a1 k) (fun y => u (reflectCoord k 0 y)) (reflectCoord k 0 x)) =
      evenReflectUpper k (b k) u := by
    ext x
    simp only [evenReflectLower, evenReflectUpper, a1, Function.update_self, reflectCoord_apply_self]
    have hcond : (-b k < 2 * 0 - x k) ↔ (x k < b k) := by constructor <;> intro hh <;> linarith
    by_cases hx : x k < b k
    · simp only [hcond.mpr hx, hx, ↓reduceIte, reflectCoord_involutive]
    · simp only [mt hcond.mp hx, hx, ↓reduceIte]
      congr 1
      ext j
      by_cases hj : j = k
      · subst hj; simp; ring
      · simp [hj]
  have hpt_g : (fun x => flipGradCoord k (evenReflectLowerGrad k (a1 k)
        (fun y => flipGradCoord k (g (reflectCoord k 0 y))) (reflectCoord k 0 x))) =
      evenReflectUpperGrad k (b k) g := by
    ext x j
    simp only [evenReflectLowerGrad, evenReflectUpperGrad, a1, Function.update_self, reflectCoord_apply_self]
    have hcond : (-b k < 2 * 0 - x k) ↔ (x k < b k) := by constructor <;> intro hh <;> linarith
    by_cases hx : x k < b k
    · simp only [hcond.mpr hx, hx, ↓reduceIte, reflectCoord_involutive]
      by_cases hj : j = k <;> simp [hj]
    · simp only [mt hcond.mp hx, hx, ↓reduceIte]
      have hcoord : reflectCoord k 0 (reflectCoord k (-b k) (reflectCoord k 0 x)) = reflectCoord k (b k) x := by
        ext m; by_cases hm : m = k
        · subst hm; simp; ring
        · simp [hm]
      rw [hcoord]
      by_cases hj : j = k <;> simp [hj]
  rw [hpt_u, hpt_g] at href3
  -- Transfer the norm identities through `reflectCoord k 0`
  have hmp1 : MeasurePreserving (reflectCoord k 0) (volume.restrict (openBox a1 b1)) (volume.restrict (openBox a b)) := by
    have hpre : reflectCoord k 0 ⁻¹' openBox a b = openBox a1 b1 := by
      rw [← hbox1]; ext x; simp only [mem_preimage, mem_image]
      exact ⟨fun hx => ⟨reflectCoord k 0 x, hx, reflectCoord_involutive k 0 x⟩,
        by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
    rw [← hpre]; exact (measurePreserving_reflectCoord k 0).restrict_preimage (measurableSet_openBox a b)
  have hmp2 : MeasurePreserving (reflectCoord k 0) (volume.restrict (openBox a b'))
      (volume.restrict (openBox (Function.update a1 k (2 * a1 k - b1 k)) b1)) := by
    have hpre : reflectCoord k 0 ⁻¹' openBox (Function.update a1 k (2 * a1 k - b1 k)) b1 = openBox a b' := by
      rw [← hbox2]; ext x; simp only [mem_preimage, mem_image]
      exact ⟨fun hx => ⟨reflectCoord k 0 x, hx, reflectCoord_involutive k 0 x⟩,
        by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
    rw [← hpre]; exact (measurePreserving_reflectCoord k 0).restrict_preimage (measurableSet_openBox _ _)
  refine ⟨href3, ?_, ?_⟩
  · have hL : ∫ x in openBox a b', ‖evenReflectUpper k (b k) u x‖ ^ 2 =
        ∫ y in openBox (Function.update a1 k (2 * a1 k - b1 k)) b1,
          ‖evenReflectLower k (a1 k) (fun z => u (reflectCoord k 0 z)) y‖ ^ 2 := by
      rw [← hpt_u]
      exact hmp2.integral_comp (reflectCoordHomeomorph k 0).measurableEmbedding
        (fun y => ‖evenReflectLower k (a1 k) (fun z => u (reflectCoord k 0 z)) y‖ ^ 2)
    have hR : ∫ y in openBox a1 b1, ‖u (reflectCoord k 0 y)‖ ^ 2 = ∫ x in openBox a b, ‖u x‖ ^ 2 :=
      hmp1.integral_comp (reflectCoordHomeomorph k 0).measurableEmbedding (fun x => ‖u x‖ ^ 2)
    rw [hL, hu2_norm, hR]
  · have hL : ∫ x in openBox a b', ‖evenReflectUpperGrad k (b k) g x‖ ^ 2 =
        ∫ y in openBox (Function.update a1 k (2 * a1 k - b1 k)) b1,
          ‖evenReflectLowerGrad k (a1 k) (fun z => flipGradCoord k (g (reflectCoord k 0 z))) y‖ ^ 2 := by
      rw [← hpt_g]
      have h1 : (fun x => ‖flipGradCoord k (evenReflectLowerGrad k (a1 k)
            (fun z => flipGradCoord k (g (reflectCoord k 0 z))) (reflectCoord k 0 x))‖ ^ 2) =
          fun x => ‖evenReflectLowerGrad k (a1 k)
            (fun z => flipGradCoord k (g (reflectCoord k 0 z))) (reflectCoord k 0 x)‖ ^ 2 := by
        ext x; rw [norm_flipGradCoord]
      rw [h1]
      exact hmp2.integral_comp (reflectCoordHomeomorph k 0).measurableEmbedding
        (fun y => ‖evenReflectLowerGrad k (a1 k) (fun z => flipGradCoord k (g (reflectCoord k 0 z))) y‖ ^ 2)
    have hR : ∫ y in openBox a1 b1, ‖flipGradCoord k (g (reflectCoord k 0 y))‖ ^ 2 =
        ∫ x in openBox a b, ‖g x‖ ^ 2 := by
      have h1 : (fun y => ‖flipGradCoord k (g (reflectCoord k 0 y))‖ ^ 2) = fun y => ‖g (reflectCoord k 0 y)‖ ^ 2 := by
        ext y; rw [norm_flipGradCoord]
      rw [h1]
      exact hmp1.integral_comp (reflectCoordHomeomorph k 0).measurableEmbedding (fun x => ‖g x‖ ^ 2)
    rw [hL, hg2_norm, hR]

/-! ### 3. Periodic Even Extension of the Unit Cube `(0, 1)^d → (-1, 3)^d` -/

/-- 1D folding map sending `(-1, 3)` onto `[0, 1]` with period `2` on `[-1, 1)`. -/
def foldUnit (t : ℝ) : ℝ :=
  if t < 1 then |t| else |2 - t|

/-- Derivative sign of `foldUnit` (a.e. equal to `foldUnit'`). -/
def foldUnitSign (t : ℝ) : ℝ :=
  if t < 1 then (if 0 < t then 1 else -1) else (if t < 2 then -1 else 1)

lemma foldUnit_of_mem_Ioo {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : foldUnit t = t := by
  simp [foldUnit, ht1, abs_of_pos ht0]

lemma foldUnitSign_of_mem_Ioo {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : foldUnitSign t = 1 := by
  simp [foldUnitSign, ht0, ht1]

lemma foldUnit_add_two {t : ℝ} (ht_lo : -1 ≤ t) (ht : t < 1) : foldUnit (t + 2) = foldUnit t := by
  have h1 : ¬(t + 2 < 1) := by linarith
  simp only [foldUnit, h1, ht, ↓reduceIte]
  have : 2 - (t + 2) = -t := by ring
  rw [this, abs_neg]

lemma foldUnitSign_add_two {t : ℝ} (ht_lo : -1 ≤ t) (ht0 : t ≠ 0) (ht1 : t < 1) :
    foldUnitSign (t + 2) = foldUnitSign t := by
  have h1 : ¬(t + 2 < 1) := by linarith
  simp only [foldUnitSign, h1, ht1, ↓reduceIte]
  rcases lt_or_gt_of_ne ht0 with hlt | hgt
  · have h2 : ¬(0 < t) := not_lt.mpr hlt.le
    have h3 : t + 2 < 2 := by linarith
    simp only [h2, h3, ↓reduceIte]
  · have h3 : ¬(t + 2 < 2) := by linarith
    simp only [hgt, h3, ↓reduceIte]

lemma foldUnit_two_sub {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : foldUnit (2 - t) = t := by
  have h1 : ¬(2 - t < 1) := by linarith
  simp only [foldUnit, h1, ↓reduceIte]
  have : 2 - (2 - t) = t := by ring
  rw [this, abs_of_pos ht0]

lemma foldUnitSign_two_sub {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : foldUnitSign (2 - t) = -1 := by
  have h1 : ¬(2 - t < 1) := by linarith
  have h2 : 2 - t < 2 := by linarith
  simp [foldUnitSign, h1, h2]

lemma foldUnitSign_sq (t : ℝ) : foldUnitSign t ^ 2 = 1 := by
  unfold foldUnitSign; split_ifs <;> norm_num

/-- Coordinatewise `2`-periodic even extension of `u` from `(0, 1)^d` to `(-1, 3)^d` (and `ℝ^d`). -/
def cubePeriodicExtend {d : ℕ} (u : Vec d → ℂ) (x : Vec d) : ℂ :=
  u (WithLp.toLp 2 fun j => foldUnit (x j))

/-- Corresponding weak gradient of `cubePeriodicExtend u`. -/
def cubePeriodicExtendGrad {d : ℕ} (g : Vec d → VecC d) (x : Vec d) : VecC d :=
  WithLp.toLp 2 fun j => (foldUnitSign (x j) : ℂ) * g (WithLp.toLp 2 fun i => foldUnit (x i)) j

lemma cubePeriodicExtend_eq_self {d : ℕ} (u : Vec d → ℂ) {x : Vec d}
    (hx : x ∈ openOriginCubeD 1) : cubePeriodicExtend u x = u x := by
  unfold cubePeriodicExtend
  congr 1; ext j
  exact foldUnit_of_mem_Ioo (hx j).1 (hx j).2

lemma cubePeriodicExtendGrad_eq_self {d : ℕ} (g : Vec d → VecC d) {x : Vec d}
    (hx : x ∈ openOriginCubeD 1) : cubePeriodicExtendGrad g x = g x := by
  ext j
  unfold cubePeriodicExtendGrad
  have hv : (WithLp.toLp 2 fun i => foldUnit (x i)) = x := by
    ext i; exact foldUnit_of_mem_Ioo (hx i).1 (hx i).2
  change (foldUnitSign (x j) : ℂ) * g (WithLp.toLp 2 fun i => foldUnit (x i)) j = g x j
  rw [foldUnitSign_of_mem_Ioo (hx j).1 (hx j).2, Complex.ofReal_one, one_mul, hv]

lemma cubePeriodicExtend_add_two_stdBasis {d : ℕ} (u : Vec d → ℂ) (k : Fin d) {x : Vec d}
    (hx_lo : -1 ≤ x k) (hx : x k < 1) :
    cubePeriodicExtend u (x + (2 : ℝ) • stdBasis k) = cubePeriodicExtend u x := by
  unfold cubePeriodicExtend
  congr 1; ext j
  by_cases hj : j = k
  · subst hj
    simp only [PiLp.add_apply, PiLp.smul_apply, stdBasis_self, smul_eq_mul, mul_one]
    exact foldUnit_add_two hx_lo hx
  · simp [hj, stdBasis_apply]

lemma cubePeriodicExtendGrad_add_two_stdBasis {d : ℕ} (g : Vec d → VecC d) (k : Fin d) {x : Vec d}
    (hx_lo : -1 ≤ x k) (hx0 : x k ≠ 0) (hx1 : x k < 1) :
    cubePeriodicExtendGrad g (x + (2 : ℝ) • stdBasis k) = cubePeriodicExtendGrad g x := by
  ext j
  unfold cubePeriodicExtendGrad
  change (foldUnitSign ((x + (2 : ℝ) • stdBasis k) j) : ℂ) *
      g (WithLp.toLp 2 fun i => foldUnit ((x + (2 : ℝ) • stdBasis k) i)) j =
    (foldUnitSign (x j) : ℂ) * g (WithLp.toLp 2 fun i => foldUnit (x i)) j
  have hfold : (WithLp.toLp 2 fun i : Fin d => foldUnit ((x + (2 : ℝ) • stdBasis k) i)) =
      WithLp.toLp 2 fun i : Fin d => foldUnit (x i) := by
    ext i
    by_cases hi : i = k
    · subst hi
      simp only [PiLp.add_apply, PiLp.smul_apply, stdBasis_self, smul_eq_mul, mul_one]
      exact foldUnit_add_two hx_lo hx1
    · simp [hi, stdBasis_apply]
  rw [hfold]
  congr 1
  by_cases hj : j = k
  · subst hj
    simp only [PiLp.add_apply, PiLp.smul_apply, stdBasis_self, smul_eq_mul, mul_one]
    rw [foldUnitSign_add_two hx_lo hx0 hx1]
  · simp [hj, stdBasis_apply]

/-- Partial folding of the first `m` coordinates (`j.1 < m`), leaving coordinates `≥ m` untouched. -/
private def partialExtend {d : ℕ} (m : ℕ) (u : Vec d → ℂ) (x : Vec d) : ℂ :=
  u (WithLp.toLp 2 fun j => if j.1 < m then foldUnit (x j) else x j)

private def partialExtendGrad {d : ℕ} (m : ℕ) (g : Vec d → VecC d) (x : Vec d) : VecC d :=
  WithLp.toLp 2 fun j =>
    (if j.1 < m then (foldUnitSign (x j) : ℂ) else 1) *
      g (WithLp.toLp 2 fun i => if i.1 < m then foldUnit (x i) else x i) j

/-- **Periodic Even Extension Theorem**: reflecting `u ∈ H¹((0, 1)^d)` across all `2d` faces
produces `cubePeriodicExtend u ∈ H¹((-1, 3)^d)` with exact `4^d` norm scaling on `(-1, 3)^d`
and exact `2^d` norm/integral scaling on `(0, 2)^d`. -/
theorem hasWeakGradOn_cubePeriodicExtend {d : ℕ} {u : Vec d → ℂ} {g : Vec d → VecC d}
    (h : HasWeakGradOn (openOriginCubeD 1) u g) :
    HasWeakGradOn (openBox (fun _ : Fin d => (-1 : ℝ)) (fun _ => 3))
      (cubePeriodicExtend u) (cubePeriodicExtendGrad g) ∧
    (∫ x in openBox (fun _ : Fin d => (-1 : ℝ)) (fun _ => 3), ‖cubePeriodicExtend u x‖ ^ 2 =
      (4 : ℝ) ^ d * ∫ x in openOriginCubeD 1, ‖u x‖ ^ 2) ∧
    (∫ x in openBox (fun _ : Fin d => (-1 : ℝ)) (fun _ => 3), ‖cubePeriodicExtendGrad g x‖ ^ 2 =
      (4 : ℝ) ^ d * ∫ x in openOriginCubeD 1, ‖g x‖ ^ 2) := by
  -- Induction on `m ≤ d` reflecting coordinates `0, ..., m - 1` across `0` then across `1`!
  have hind : ∀ m : ℕ, m ≤ d →
      let am : Fin d → ℝ := fun j => if j.1 < m then -1 else 0
      let bm : Fin d → ℝ := fun j => if j.1 < m then 3 else 1
      HasWeakGradOn (openBox am bm) (partialExtend m u) (partialExtendGrad m g) ∧
      (∫ x in openBox am bm, ‖partialExtend m u x‖ ^ 2 = (4 : ℝ) ^ m * ∫ x in openOriginCubeD 1, ‖u x‖ ^ 2) ∧
      (∫ x in openBox am bm, ‖partialExtendGrad m g x‖ ^ 2 = (4 : ℝ) ^ m * ∫ x in openOriginCubeD 1, ‖g x‖ ^ 2) := by
    intro m
    induction m with
    | zero =>
      intro _
      have ha0 : (fun j : Fin d => if j.1 < 0 then (-1 : ℝ) else 0) = fun _ => 0 := by ext; simp
      have hb0 : (fun j : Fin d => if j.1 < 0 then (3 : ℝ) else 1) = fun _ => 1 := by ext; simp
      have hu0 : partialExtend 0 u = u := by ext x; simp [partialExtend]
      have hg0 : partialExtendGrad 0 g = g := by ext x j; simp [partialExtendGrad]
      simp only [ha0, hb0, hu0, hg0, pow_zero, one_mul]
      exact ⟨h, rfl, rfl⟩
    | succ m ih =>
      intro hmd
      obtain ⟨h_m, hu_m, hg_m⟩ := ih (Nat.le_of_succ_le hmd)
      let k : Fin d := ⟨m, hmd⟩
      let am : Fin d → ℝ := fun j => if j.1 < m then -1 else 0
      let bm : Fin d → ℝ := fun j => if j.1 < m then 3 else 1
      have hak : am k = 0 := by simp [am, k]
      have hbk : bm k = 1 := by simp [bm, k]
      have habk : am k < bm k := by rw [hak, hbk]; norm_num
      -- Step 1: lower reflection across `am k = 0`
      obtain ⟨h1, hu1, hg1⟩ := h_m.evenReflect_lower habk
      let am1 := Function.update am k (2 * am k - bm k)
      have ham1_k : am1 k = -1 := by simp [am1, hak, hbk]
      have hab1 : am1 k < bm k := by rw [ham1_k, hbk]; norm_num
      -- Step 2: upper reflection across `bm k = 1`
      obtain ⟨h2, hu2, hg2⟩ := h1.evenReflect_upper hab1
      let bm1 := Function.update bm k (2 * bm k - am1 k)
      have ha_eq : am1 = fun j : Fin d => if j.1 < m + 1 then -1 else 0 := by
        ext j
        by_cases hj : j = k
        · subst hj; simp [am1, hak, hbk, k]
        · have hjne : j.1 ≠ m := fun h' => hj (Fin.ext h')
          have hlt_iff : j.1 < m + 1 ↔ j.1 < m := by omega
          simp [am1, am, hj, hlt_iff]
      have hb_eq : bm1 = fun j : Fin d => if j.1 < m + 1 then 3 else 1 := by
        ext j
        by_cases hj : j = k
        · subst hj; simp [bm1, ham1_k, hbk, k]; norm_num
        · have hjne : j.1 ≠ m := fun h' => hj (Fin.ext h')
          have hlt_iff : j.1 < m + 1 ↔ j.1 < m := by omega
          simp [bm1, bm, hj, hlt_iff]
      -- Check pointwise equality of the two-step reflection with `partialExtend (m + 1)`!
      have hpt_u : evenReflectUpper k (bm k) (evenReflectLower k (am k) (partialExtend m u)) =
          partialExtend (m + 1) u := by
        ext x
        simp only [evenReflectUpper, evenReflectLower, hak, hbk, partialExtend]
        have harg : ∀ (t : ℝ),
            (WithLp.toLp 2 fun j : Fin d => if j.1 < m then foldUnit (Function.update (WithLp.ofLp x) k t j)
              else Function.update (WithLp.ofLp x) k t j) =
            WithLp.toLp 2 fun j : Fin d => if j.1 < m then foldUnit (x j) else if j = k then t else x j := by
          intro t; ext j
          by_cases hjm : j.1 < m
          · have hjk : j ≠ k := fun h' => by subst h'; exact Nat.lt_irrefl m hjm
            simp [hjm, hjk]
          · by_cases hjk : j = k
            · subst hjk; simp [hjm]
            · simp [hjm, hjk]
        by_cases hx1 : x k < 1
        · simp only [hx1, ↓reduceIte]
          by_cases hx0 : 0 < x k
          · simp only [hx0, ↓reduceIte]
            congr 1; ext j
            by_cases hjm : j.1 < m
            · have hjm1 : j.1 < m + 1 := Nat.lt_succ_of_lt hjm
              simp [hjm, hjm1]
            · by_cases hjk : j = k
              · subst hjk; simp [k, foldUnit, hx1, abs_of_pos hx0]
              · have hjm1 : ¬j.1 < m + 1 := by
                  have : j.1 ≠ m := fun h' => hjk (Fin.ext h')
                  omega
                simp [hjm, hjm1]
          · simp only [hx0, ↓reduceIte]
            simp only [reflectCoord]
            have h0 : 2 * 0 - x k = -x k := by ring
            rw [h0, harg (-x k)]
            congr 1; ext j
            by_cases hjm : j.1 < m
            · have hjm1 : j.1 < m + 1 := Nat.lt_succ_of_lt hjm
              simp [hjm, hjm1]
            · by_cases hjk : j = k
              · subst hjk; simp [k, foldUnit, hx1, abs_of_nonpos (not_lt.mp hx0)]
              · have hjm1 : ¬j.1 < m + 1 := by
                  have : j.1 ≠ m := fun h' => hjk (Fin.ext h')
                  omega
                simp [hjm, hjm1, hjk]
        · simp only [hx1, ↓reduceIte]
          simp only [reflectCoord_apply_self]
          by_cases hx2 : 0 < 2 * 1 - x k
          · simp only [hx2, ↓reduceIte]
            simp only [reflectCoord]
            rw [harg (2 * 1 - x k)]
            congr 1; ext j
            by_cases hjm : j.1 < m
            · have hjm1 : j.1 < m + 1 := Nat.lt_succ_of_lt hjm
              simp [hjm, hjm1]
            · by_cases hjk : j = k
              · subst hjk
                simp only [k, Nat.lt_irrefl, ↓reduceIte, Nat.lt_succ_self, foldUnit, hx1]
                have h2 : 2 * 1 - x ⟨m, hmd⟩ = 2 - x ⟨m, hmd⟩ := by ring
                rw [h2, abs_of_pos (by linarith)]
              · have hjm1 : ¬j.1 < m + 1 := by
                  have : j.1 ≠ m := fun h' => hjk (Fin.ext h')
                  omega
                simp [hjm, hjm1, hjk]
          · simp only [hx2, ↓reduceIte]
            have href_eq : reflectCoord k 0 (reflectCoord k 1 x) =
                WithLp.toLp 2 (Function.update (WithLp.ofLp x) k (x k - 2)) := by
              ext j; by_cases hj : j = k
              · subst hj; simp only [reflectCoord_apply_self, Function.update_self]; ring
              · simp [hj]
            rw [href_eq, harg (x k - 2)]
            congr 1; ext j
            by_cases hjm : j.1 < m
            · have hjm1 : j.1 < m + 1 := Nat.lt_succ_of_lt hjm
              simp [hjm, hjm1]
            · by_cases hjk : j = k
              · subst hjk
                simp only [k, Nat.lt_irrefl, ↓reduceIte, Nat.lt_succ_self, foldUnit, hx1]
                rw [abs_of_nonpos (by linarith)]; ring
              · have hjm1 : ¬j.1 < m + 1 := by
                  have : j.1 ≠ m := fun h' => hjk (Fin.ext h')
                  omega
                simp [hjm, hjm1, hjk]
      have hpt_g : evenReflectUpperGrad k (bm k) (evenReflectLowerGrad k (am k) (partialExtendGrad m g)) =
          partialExtendGrad (m + 1) g := by
        ext x j
        simp only [evenReflectUpperGrad, evenReflectLowerGrad, hak, hbk, partialExtendGrad]
        have harg : ∀ (t : ℝ),
            (WithLp.toLp 2 fun i : Fin d => if i.1 < m then foldUnit (Function.update (WithLp.ofLp x) k t i)
              else Function.update (WithLp.ofLp x) k t i) =
            WithLp.toLp 2 fun i : Fin d => if i.1 < m then foldUnit (x i) else if i = k then t else x i := by
          intro t; ext i
          by_cases him : i.1 < m
          · have hik : i ≠ k := fun h' => by subst h'; exact Nat.lt_irrefl m him
            simp [him, hik]
          · by_cases hik : i = k
            · subst hik; simp [him]
            · simp [him, hik]
        -- Helper: fold equality for the 4 cases of `x k`
        have hfold_case : ∀ (t : ℝ), t = foldUnit (x k) →
            (WithLp.toLp 2 fun i : Fin d => if i.1 < m then foldUnit (x i) else if i = k then t else x i) =
            WithLp.toLp 2 fun i : Fin d => if i.1 < m + 1 then foldUnit (x i) else x i := by
          intro t ht; ext i
          by_cases him : i.1 < m
          · have him1 : i.1 < m + 1 := Nat.lt_succ_of_lt him
            simp [him, him1]
          · by_cases hik : i = k
            · subst hik; simp [k, ht]
            · have him1 : ¬i.1 < m + 1 := by
                have : i.1 ≠ m := fun h' => hik (Fin.ext h')
                omega
              simp [him, him1, hik]
        by_cases hx1 : x k < 1
        · simp only [hx1, ↓reduceIte]
          by_cases hx0 : 0 < x k
          · simp only [hx0, ↓reduceIte]
            have hf0 : (WithLp.toLp 2 fun i : Fin d => if i.1 < m then foldUnit (x i) else x i) =
                WithLp.toLp 2 fun i : Fin d => if i.1 < m + 1 then foldUnit (x i) else x i := by
              ext i
              by_cases him : i.1 < m
              · simp [him, Nat.lt_succ_of_lt him]
              · by_cases hik : i = k
                · subst hik; simp [k, foldUnit, hx1, abs_of_pos hx0]
                · have him1 : ¬i.1 < m + 1 := by have : i.1 ≠ m := fun h' => hik (Fin.ext h'); omega
                  simp [him, him1]
            simp only [hf0]
            congr 1
            by_cases hjm : j.1 < m
            · have hjm1 : j.1 < m + 1 := Nat.lt_succ_of_lt hjm; simp [hjm, hjm1]
            · by_cases hjk : j = k
              · subst hjk; simp [k, foldUnitSign, hx1, hx0]
              · have hjm1 : ¬j.1 < m + 1 := by have : j.1 ≠ m := fun h' => hjk (Fin.ext h'); omega
                simp [hjm, hjm1]
          · simp only [hx0, ↓reduceIte]
            simp only [flipGradCoord_apply, reflectCoord]
            have h0 : 2 * 0 - x k = -x k := by ring
            rw [h0, harg (-x k), hfold_case (-x k) (by simp [foldUnit, hx1, abs_of_nonpos (not_lt.mp hx0)])]
            by_cases hjk : j = k
            · subst hjk; simp [k, foldUnitSign, hx1, hx0]
            · have hjm_iff : j.1 < m + 1 ↔ j.1 < m := by have : j.1 ≠ m := fun h' => hjk (Fin.ext h'); omega
              simp [hjk, hjm_iff]
        · simp only [hx1, ↓reduceIte]
          simp only [flipGradCoord_apply, reflectCoord_apply_self]
          by_cases hx2 : 0 < 2 * 1 - x k
          · simp only [hx2, ↓reduceIte]
            simp only [reflectCoord]
            rw [harg (2 * 1 - x k), hfold_case (2 * 1 - x k) (by
              simp only [foldUnit, hx1, ↓reduceIte]; rw [abs_of_pos (by linarith)]; ring)]
            by_cases hjk : j = k
            · subst hjk
              have hx2' : x ⟨m, hmd⟩ < 2 := by linarith
              simp [k, foldUnitSign, hx1, hx2']
            · have hjm_iff : j.1 < m + 1 ↔ j.1 < m := by have : j.1 ≠ m := fun h' => hjk (Fin.ext h'); omega
              simp [hjk, hjm_iff]
          · simp only [hx2, ↓reduceIte]
            simp only [flipGradCoord_apply]
            have href_eq : reflectCoord k 0 (reflectCoord k 1 x) =
                WithLp.toLp 2 (Function.update (WithLp.ofLp x) k (x k - 2)) := by
              ext i; by_cases hi : i = k
              · subst hi; simp only [reflectCoord_apply_self, Function.update_self]; ring
              · simp [hi]
            rw [href_eq, harg (x k - 2), hfold_case (x k - 2) (by
              simp only [foldUnit, hx1, ↓reduceIte]; rw [abs_of_nonpos (by linarith)]; ring)]
            by_cases hjk : j = k
            · subst hjk
              have hx2' : ¬x ⟨m, hmd⟩ < 2 := by linarith
              simp [k, foldUnitSign, hx1, hx2']
            · have hjm_iff : j.1 < m + 1 ↔ j.1 < m := by have : j.1 ≠ m := fun h' => hjk (Fin.ext h'); omega
              simp [hjk, hjm_iff]
      change HasWeakGradOn (openBox am1 bm1) _ _ at h2
      change ∫ x in openBox am1 bm1, _ = _ at hu2
      change ∫ x in openBox am1 bm1, _ = _ at hg2
      change ∫ x in openBox am1 bm, _ = _ at hu1
      change ∫ x in openBox am1 bm, _ = _ at hg1
      rw [hb_eq, ha_eq, hpt_u, hpt_g] at h2
      rw [hb_eq, ha_eq, hpt_u] at hu2
      rw [hb_eq, ha_eq, hpt_g] at hg2
      rw [ha_eq] at hu1 hg1
      refine ⟨h2, ?_, ?_⟩
      · rw [hu2, hu1, hu_m]; ring
      · rw [hg2, hg1, hg_m]; ring
  obtain ⟨hd_wg, hd_u, hd_g⟩ := hind d le_rfl
  have had : (fun j : Fin d => if j.1 < d then (-1 : ℝ) else 0) = fun _ => -1 := by
    ext j; simp [j.2]
  have hbd : (fun j : Fin d => if j.1 < d then (3 : ℝ) else 1) = fun _ => 3 := by
    ext j; simp [j.2]
  have hud : partialExtend d u = cubePeriodicExtend u := by
    ext x; unfold partialExtend cubePeriodicExtend; congr 1; ext j; simp [j.2]
  have hgd : partialExtendGrad d g = cubePeriodicExtendGrad g := by
    ext x j; unfold partialExtendGrad cubePeriodicExtendGrad; simp [j.2]
  rw [had, hbd, hud, hgd] at hd_wg
  rw [had, hbd, hud] at hd_u
  rw [had, hbd, hgd] at hd_g
  exact ⟨hd_wg, hd_u, hd_g⟩

/-- Integral scaling over `(0, 2)^d` for any function composed with coordinatewise `foldUnit`:
`∫ x in openOriginCubeD 2, F (fold x) = 2 ^ d * ∫ x in openOriginCubeD 1, F x`. -/
theorem setIntegral_foldUnit_openOriginCubeD_two {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : Vec d → E} (hF : IntegrableOn F (openOriginCubeD 1) volume) :
    ∫ x in openOriginCubeD 2, F (WithLp.toLp 2 fun j => foldUnit (x j)) =
      ((2 : ℝ) ^ d) • ∫ x in openOriginCubeD 1, F x := by
  -- Induction on `m ≤ d`, splitting `(0, 2)` into `(0, 1)` and `(1, 2)` via `reflectCoord k 1`!
  have hind : ∀ m : ℕ, m ≤ d →
      let bm : Fin d → ℝ := fun j => if j.1 < m then 2 else 1
      let Fm : Vec d → E := fun x => F (WithLp.toLp 2 fun j => if j.1 < m then foldUnit (x j) else x j)
      IntegrableOn Fm (openBox (fun _ => 0) bm) volume ∧
      ∫ x in openBox (fun _ => 0) bm, Fm x = ((2 : ℝ) ^ m) • ∫ x in openOriginCubeD 1, F x := by
    intro m
    induction m with
    | zero =>
      intro _
      have hb0 : (fun j : Fin d => if j.1 < 0 then (2 : ℝ) else 1) = fun _ => 1 := by ext; simp
      have hF0 : (fun x : Vec d => F (WithLp.toLp 2 fun j => if j.1 < 0 then foldUnit (x j) else x j)) = F := by
        ext x; simp
      simp only [hb0, hF0, pow_zero, one_smul]
      exact ⟨hF, rfl⟩
    | succ m ih =>
      intro hmd
      obtain ⟨hFm_int, hFm_eq⟩ := ih (Nat.le_of_succ_le hmd)
      let k : Fin d := ⟨m, hmd⟩
      let a0 : Fin d → ℝ := fun _ => 0
      let bm : Fin d → ℝ := fun j => if j.1 < m then 2 else 1
      let bm1 : Fin d → ℝ := fun j => if j.1 < m + 1 then 2 else 1
      let Fm : Vec d → E := fun x => F (WithLp.toLp 2 fun j => if j.1 < m then foldUnit (x j) else x j)
      let Fm1 : Vec d → E := fun x => F (WithLp.toLp 2 fun j => if j.1 < m + 1 then foldUnit (x j) else x j)
      have hbk : bm k = 1 := by simp [bm, k]
      have hbm1_eq : bm1 = Function.update bm k (2 * bm k - a0 k) := by
        ext j
        by_cases hj : j = k
        · subst hj; simp [bm1, hbk, a0, k]
        · have hlt : j.1 < m + 1 ↔ j.1 < m := by have : j.1 ≠ m := fun h' => hj (Fin.ext h'); omega
          rw [Function.update_of_ne hj]
          simp only [bm1, bm, hlt]
      -- Partition `openBox a0 bm1` into `Ωlow = openBox a0 bm` and `Ωhigh = reflectCoord k 1 '' openBox a0 bm`
      let Ωlow := openBox a0 bm
      let Ωhigh := reflectCoord k 1 '' Ωlow
      have hlow_eq : Ωlow = openBox a0 bm1 ∩ {x : Vec d | x k < 1} := by
        ext x; simp only [Ωlow, openBox, mem_ofPred_eq, mem_Ioo, mem_inter_iff, a0, bm, bm1]
        constructor
        · intro hx
          refine ⟨fun j => ?_, by have := hx k; simp [k] at this; exact this.2⟩
          by_cases hj : j = k
          · subst hj; have := hx k; simp [k] at this ⊢; exact ⟨this.1, by linarith [this.2]⟩
          · have hlt : j.1 < m + 1 ↔ j.1 < m := by have : j.1 ≠ m := fun h' => hj (Fin.ext h'); omega
            simpa [hlt] using hx j
        · rintro ⟨hx, hxk⟩ j
          by_cases hj : j = k
          · subst hj; have := hx k; simp [k] at this ⊢; exact ⟨this.1, hxk⟩
          · have hlt : j.1 < m + 1 ↔ j.1 < m := by have : j.1 ≠ m := fun h' => hj (Fin.ext h'); omega
            simpa [hlt] using hx j
      have hhigh_eq : Ωhigh = openBox a0 bm1 ∩ {x : Vec d | 1 < x k} := by
        ext x; simp only [Ωhigh, Ωlow, mem_image, openBox, mem_ofPred_eq, mem_Ioo, mem_inter_iff, a0, bm, bm1]
        constructor
        · rintro ⟨y, hy, rfl⟩
          refine ⟨fun j => ?_, by have := hy k; simp [k] at this ⊢; linarith [this.2]⟩
          by_cases hj : j = k
          · subst hj; have := hy k; simp [k] at this ⊢; exact ⟨by linarith [this.2], by linarith [this.1]⟩
          · have hlt : j.1 < m + 1 ↔ j.1 < m := by have : j.1 ≠ m := fun h' => hj (Fin.ext h'); omega
            rw [reflectCoord_apply_ne hj]; simpa [hlt] using hy j
        · rintro ⟨hx, hxk⟩
          refine ⟨reflectCoord k 1 x, fun j => ?_, reflectCoord_involutive k 1 x⟩
          by_cases hj : j = k
          · subst hj; have := hx k; simp [k] at this ⊢; exact ⟨by linarith [this.2], by linarith⟩
          · have hlt : j.1 < m + 1 ↔ j.1 < m := by have : j.1 ≠ m := fun h' => hj (Fin.ext h'); omega
            rw [reflectCoord_apply_ne hj]; simpa [hlt] using hx j
      have hdisj : Disjoint Ωlow Ωhigh := by
        rw [hlow_eq, hhigh_eq, Set.disjoint_left]
        intro x h1 h2
        have hx1 : x k < 1 := h1.2
        have hx2 : 1 < x k := h2.2
        linarith
      have hae_set : (openBox a0 bm1 : Set (Vec d)) =ᵐ[volume] (Ωlow ∪ Ωhigh : Set (Vec d)) := by
        rw [ae_eq_set]
        have hsub : Ωlow ∪ Ωhigh ⊆ openBox a0 bm1 := by
          rw [hlow_eq, hhigh_eq]; exact Set.union_subset Set.inter_subset_left Set.inter_subset_left
        refine ⟨measure_mono_null (fun x hx => ?_) (volume_hyperplane_eq_zero k 1),
          by rw [Set.sdiff_eq_empty.mpr hsub]; simp⟩
        simp only [Set.mem_sdiff, mem_union, not_or] at hx
        rw [hlow_eq, hhigh_eq] at hx
        exact le_antisymm (not_lt.mp fun hlt => hx.2.2 ⟨hx.1, hlt⟩) (not_lt.mp fun hlt => hx.2.1 ⟨hx.1, hlt⟩)
      have hlow_m : MeasurableSet Ωlow := measurableSet_openBox _ _
      have hhigh_m : MeasurableSet Ωhigh := by
        rw [hhigh_eq]
        exact (measurableSet_openBox _ _).inter
          (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) k).continuous).measurableSet
      have hmp : MeasurePreserving (reflectCoord k 1) (volume.restrict Ωhigh) (volume.restrict Ωlow) := by
        have hpre : reflectCoord k 1 ⁻¹' Ωlow = Ωhigh := by
          ext x; simp only [mem_preimage, Ωhigh, mem_image]
          exact ⟨fun hx => ⟨reflectCoord k 1 x, hx, reflectCoord_involutive k 1 x⟩,
            by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
        rw [← hpre]; exact (measurePreserving_reflectCoord k 1).restrict_preimage hlow_m
      have hFm1_low : ∀ x ∈ Ωlow, Fm1 x = Fm x := fun x hx => by
        dsimp only [Fm1, Fm]; congr 1; ext j
        by_cases hjm : j.1 < m
        · simp [hjm, Nat.lt_succ_of_lt hjm]
        · by_cases hjk : j = k
          · subst hjk
            have hxk := hx k; simp [a0, bm, k] at hxk
            simp [k, foldUnit_of_mem_Ioo hxk.1 hxk.2]
          · have hjm1 : ¬j.1 < m + 1 := by have : j.1 ≠ m := fun h' => hjk (Fin.ext h'); omega
            simp [hjm, hjm1]
      have hFm1_high : ∀ x ∈ Ωhigh, Fm1 x = Fm (reflectCoord k 1 x) := fun x hx => by
        dsimp only [Fm1, Fm]; congr 1; ext j
        by_cases hjm : j.1 < m
        · have hjk : j ≠ k := fun h' => by subst h'; exact Nat.lt_irrefl m hjm
          simp [hjm, Nat.lt_succ_of_lt hjm, hjk]
        · by_cases hjk : j = k
          · subst hjk
            have hx_pair : x ∈ openBox a0 bm1 ∩ {y | 1 < y k} := hhigh_eq ▸ hx
            have hxk1 : 1 < x k := hx_pair.2
            have hxk2 : x k < 2 := by have := hx_pair.1 k; simp [bm1, k] at this; exact this.2
            simp only [k, Nat.lt_succ_self, Nat.lt_irrefl, ↓reduceIte, reflectCoord_apply_self]
            have h21 : 2 * 1 - x ⟨m, hmd⟩ = 2 - x ⟨m, hmd⟩ := by ring
            have hnot1 : ¬(x ⟨m, hmd⟩ < 1) := not_lt.mpr hxk1.le
            rw [h21]
            simp only [foldUnit, hnot1, ↓reduceIte, abs_of_pos (by linarith : 0 < 2 - x ⟨m, hmd⟩)]
          · have hjm1 : ¬j.1 < m + 1 := by have : j.1 ≠ m := fun h' => hjk (Fin.ext h'); omega
            simp [hjm, hjm1, hjk]
      have hint_low : IntegrableOn Fm1 Ωlow volume :=
        hFm_int.congr_fun (fun x hx => (hFm1_low x hx).symm) hlow_m
      have hint_high : IntegrableOn Fm1 Ωhigh volume := by
        have hcomp : IntegrableOn (fun x => Fm (reflectCoord k 1 x)) Ωhigh volume :=
          memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hFm_int).comp_measurePreserving hmp)
        exact hcomp.congr_fun (fun x hx => (hFm1_high x hx).symm) hhigh_m
      have hint_all : IntegrableOn Fm1 (openBox a0 bm1) volume := by
        rw [IntegrableOn, Measure.restrict_congr_set hae_set]
        exact hint_low.union hint_high
      refine ⟨hint_all, ?_⟩
      rw [setIntegral_congr_set hae_set, setIntegral_union hdisj hhigh_m hint_low hint_high,
        setIntegral_congr_fun hlow_m hFm1_low, setIntegral_congr_fun hhigh_m hFm1_high,
        hmp.integral_comp (reflectCoordHomeomorph k 1).measurableEmbedding Fm, hFm_eq, ← two_smul ℝ, smul_smul, pow_succ']
  obtain ⟨_, hd_eq⟩ := hind d le_rfl
  have hbd : (fun j : Fin d => if j.1 < d then (2 : ℝ) else 1) = fun _ => 2 := by
    ext j; simp [j.2]
  have hFd : (fun x : Vec d => F (WithLp.toLp 2 fun j => if j.1 < d then foldUnit (x j) else x j)) =
      fun x => F (WithLp.toLp 2 fun j => foldUnit (x j)) := by
    ext x; congr 1; ext j; simp [j.2]
  rw [hbd, hFd] at hd_eq
  exact hd_eq

/-! ### 4. Full-Space `H¹(ℝ^d)` Extension and Smooth Density on Cubes -/

/-- Smooth 1D cutoff supported in `[-1/2, 3/2] ⊂ (-1, 3)` and identically `1` on `[0, 1]`. -/
def cubeCut1D (t : ℝ) : ℝ :=
  Real.smoothTransition (2 * t + 1) * (1 - Real.smoothTransition (2 * t - 2))

lemma contDiff_cubeCut1D : ContDiff ℝ ∞ cubeCut1D :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)))

lemma cubeCut1D_nonneg (t : ℝ) : 0 ≤ cubeCut1D t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr (Real.smoothTransition.le_one _))

lemma cubeCut1D_le_one (t : ℝ) : cubeCut1D t ≤ 1 := by
  unfold cubeCut1D
  have h1 := Real.smoothTransition.nonneg (2 * t + 1)
  have h2 := Real.smoothTransition.le_one (2 * t + 1)
  have h3 := Real.smoothTransition.nonneg (2 * t - 2)
  have h4 := Real.smoothTransition.le_one (2 * t - 2)
  nlinarith

lemma cubeCut1D_eq_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : cubeCut1D t = 1 := by
  unfold cubeCut1D
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

lemma cubeCut1D_eq_zero_of_le {t : ℝ} (ht : t ≤ -1 / 2) : cubeCut1D t = 0 := by
  unfold cubeCut1D
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

lemma cubeCut1D_eq_zero_of_ge {t : ℝ} (ht : 3 / 2 ≤ t) : cubeCut1D t = 0 := by
  unfold cubeCut1D
  rw [Real.smoothTransition.one_of_one_le (x := 2 * t - 2) (by linarith), sub_self, mul_zero]

lemma abs_deriv_cubeCut1D_le (t : ℝ) : |deriv cubeCut1D t| ≤ 128 := by
  have h1 : HasDerivAt (fun s : ℝ => Real.smoothTransition (2 * s + 1))
      (deriv Real.smoothTransition (2 * t + 1) * 2) t := by
    have ha : HasDerivAt (fun s : ℝ => 2 * s + 1) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).add_const 1
    exact ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp) (2 * t + 1)).hasDerivAt.comp t ha
  have h2 : HasDerivAt (fun s : ℝ => 1 - Real.smoothTransition (2 * s - 2))
      (-(deriv Real.smoothTransition (2 * t - 2) * 2)) t := by
    have ha : HasDerivAt (fun s : ℝ => 2 * s - 2) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).sub_const 2
    exact (((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp) (2 * t - 2)).hasDerivAt.comp t ha).const_sub 1
  have hm := h1.mul h2
  change HasDerivAt cubeCut1D _ t at hm
  rw [hm.deriv]
  have hd1 := abs_deriv_smoothTransition_le (2 * t + 1)
  have hd2 := abs_deriv_smoothTransition_le (2 * t - 2)
  have hv1 := Real.smoothTransition.nonneg (2 * t + 1)
  have hv2 := Real.smoothTransition.le_one (2 * t + 1)
  have hv3 := Real.smoothTransition.nonneg (2 * t - 2)
  have hv4 := Real.smoothTransition.le_one (2 * t - 2)
  calc |deriv Real.smoothTransition (2 * t + 1) * 2 * (1 - Real.smoothTransition (2 * t - 2)) +
          Real.smoothTransition (2 * t + 1) * -(deriv Real.smoothTransition (2 * t - 2) * 2)|
      ≤ |deriv Real.smoothTransition (2 * t + 1) * 2 * (1 - Real.smoothTransition (2 * t - 2))| +
          |Real.smoothTransition (2 * t + 1) * -(deriv Real.smoothTransition (2 * t - 2) * 2)| := abs_add_le _ _
    _ = |deriv Real.smoothTransition (2 * t + 1)| * 2 * (1 - Real.smoothTransition (2 * t - 2)) +
          Real.smoothTransition (2 * t + 1) * (|deriv Real.smoothTransition (2 * t - 2)| * 2) := by
          rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_nonneg (sub_nonneg.mpr hv4), abs_of_nonneg hv1]
    _ ≤ 32 * 2 * 1 + 1 * (32 * 2) := by nlinarith
    _ = 128 := by norm_num

private lemma prod_le_one_of_mem_Icc {ι : Type*} [DecidableEq ι] (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have hih := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have ha0 := h0 a (Finset.mem_insert_self a t)
    have ha1 := h1 a (Finset.mem_insert_self a t)
    exact (mul_le_mul_of_nonneg_left hih ha0).trans (by rw [mul_one]; exact ha1)

/-- Product cutoff `x ↦ ∏ j, cubeCut1D (x j)` on `Vec d`, equal to `1` on `[0, 1]^d` and
supported inside `[-1/2, 3/2]^d ⊂ (-1, 3)^d`. -/
def cubeCutD {d : ℕ} (x : Vec d) : ℝ :=
  ∏ j : Fin d, cubeCut1D (x j)

lemma contDiff_cubeCutD (d : ℕ) : ContDiff ℝ ∞ (cubeCutD (d := d)) :=
  contDiff_prod fun j _ => contDiff_cubeCut1D.comp (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff

lemma cubeCutD_nonneg {d : ℕ} (x : Vec d) : 0 ≤ cubeCutD x :=
  Finset.prod_nonneg fun j _ => cubeCut1D_nonneg (x j)

lemma cubeCutD_le_one {d : ℕ} (x : Vec d) : cubeCutD x ≤ 1 :=
  prod_le_one_of_mem_Icc Finset.univ (fun j _ => cubeCut1D_nonneg (x j)) (fun j _ => cubeCut1D_le_one (x j))

lemma cubeCutD_eq_one {d : ℕ} {x : Vec d} (hx : x ∈ closedBox (fun _ => 0) (fun _ => 1)) :
    cubeCutD x = 1 :=
  Finset.prod_eq_one fun j _ => cubeCut1D_eq_one (hx j).1 (hx j).2

lemma tsupport_cubeCutD_subset {d : ℕ} :
    tsupport (cubeCutD (d := d)) ⊆ closedBox (fun _ => (-1 / 2 : ℝ)) (fun _ => 3 / 2) := by
  refine closure_minimal (fun x hx => ?_) (isClosed_closedBox _ _)
  rw [Function.mem_support] at hx
  intro j
  constructor
  · by_contra hlt; push Not at hlt
    apply hx
    exact Finset.prod_eq_zero (Finset.mem_univ j) (cubeCut1D_eq_zero_of_le hlt.le)
  · by_contra hgt; push Not at hgt
    apply hx
    exact Finset.prod_eq_zero (Finset.mem_univ j) (cubeCut1D_eq_zero_of_ge hgt.le)

lemma tsupport_cubeCutD_subset_openBox {d : ℕ} :
    tsupport (cubeCutD (d := d)) ⊆ openBox (fun _ => (-1 : ℝ)) (fun _ => 3) :=
  tsupport_cubeCutD_subset.trans fun _ hx j => ⟨by linarith [(hx j).1], by linarith [(hx j).2]⟩

lemma hasCompactSupport_cubeCutD (d : ℕ) : HasCompactSupport (cubeCutD (d := d)) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBox _ _)
    (subset_closure.trans tsupport_cubeCutD_subset)

lemma abs_fderiv_cubeCutD_stdBasis_le {d : ℕ} (x : Vec d) (i : Fin d) :
    |fderiv ℝ (cubeCutD (d := d)) x (stdBasis i)| ≤ 128 := by
  let rest : ℝ := ∏ j ∈ Finset.univ.erase i, cubeCut1D (x j)
  have hfd_eq : fderiv ℝ (cubeCutD (d := d)) x (stdBasis i) = deriv cubeCut1D (x i) * rest := by
    have hcurve : HasDerivAt (fun t : ℝ => cubeCutD (x + t • stdBasis i)) (deriv cubeCut1D (x i) * rest) 0 := by
      have heq : (fun t : ℝ => cubeCutD (x + t • stdBasis i)) =
          fun t => cubeCut1D (x i + t) * rest := by
        ext t
        unfold cubeCutD
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        congr 1
        · simp
        · refine Finset.prod_congr rfl fun j hj => ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [stdBasis_apply, hji]
      rw [heq]
      have h1 : HasDerivAt (fun t : ℝ => cubeCut1D (x i + t)) (deriv cubeCut1D (x i)) 0 := by
        have ha : HasDerivAt (fun t : ℝ => x i + t) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add (x i)
        simpa only [Function.comp_def, add_zero, mul_one] using
          ((contDiff_cubeCut1D.differentiable (by simp) (x i + 0)).hasDerivAt).comp 0 ha
      exact h1.mul_const rest
    have hchain : HasDerivAt (fun t : ℝ => cubeCutD (x + t • stdBasis i))
        (fderiv ℝ (cubeCutD (d := d)) x (stdBasis i)) 0 := by
      have ha : HasDerivAt (fun t : ℝ => x + t • stdBasis i) (stdBasis i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (stdBasis i)).const_add x
      simpa only [Function.comp_def, zero_smul, add_zero] using
        ((contDiff_cubeCutD d).differentiable (by simp) (x + (0 : ℝ) • stdBasis i)).hasFDerivAt.comp_hasDerivAt 0 ha
    exact hchain.unique hcurve
  rw [hfd_eq, abs_mul]
  have hrest_nn : 0 ≤ rest := Finset.prod_nonneg fun j _ => cubeCut1D_nonneg (x j)
  have hrest_le : rest ≤ 1 :=
    prod_le_one_of_mem_Icc (Finset.univ.erase i) (fun j _ => cubeCut1D_nonneg (x j)) (fun j _ => cubeCut1D_le_one (x j))
  rw [abs_of_nonneg hrest_nn]
  exact (mul_le_mul_of_nonneg_left hrest_le (abs_nonneg _)).trans (by rw [mul_one]; exact abs_deriv_cubeCut1D_le (x i))

/-- Bounded linear extension operator `H¹((0, 1)^d) → H¹(ℝ^d)` via `cubeCutD · cubePeriodicExtend u`. -/
def cubeFullExtend {d : ℕ} (u : Vec d → ℂ) (x : Vec d) : ℂ :=
  (cubeCutD x : ℂ) * cubePeriodicExtend u x

/-- Weak gradient of `cubeFullExtend u` on `ℝ^d`. -/
def cubeFullExtendGrad {d : ℕ} (u : Vec d → ℂ) (g : Vec d → VecC d) (x : Vec d) : VecC d :=
  (cubeCutD x : ℂ) • cubePeriodicExtendGrad g x + cubePeriodicExtend u x • gradC cubeCutD x

/-- **Full-Space `H¹(ℝ^d)` Extension Theorem for the Unit Cube**:
every `u ∈ H¹((0, 1)^d)` extends to `cubeFullExtend u ∈ H¹(ℝ^d)` agreeing with `(u, g)` on
`(0, 1)^d`, with explicit `L²` and `∇L²` bounds. -/
theorem hasWeakGradOn_cubeFullExtend {d : ℕ} {u : Vec d → ℂ} {g : Vec d → VecC d}
    (h : HasWeakGradOn (openOriginCubeD 1) u g) :
    HasWeakGradOn Set.univ (cubeFullExtend u) (cubeFullExtendGrad u g) ∧
    (∀ x ∈ openOriginCubeD 1, cubeFullExtend u x = u x ∧ cubeFullExtendGrad u g x = g x) ∧
    (∫ x : Vec d, ‖cubeFullExtend u x‖ ^ 2 ≤ (4 : ℝ) ^ d * ∫ x in openOriginCubeD 1, ‖u x‖ ^ 2) ∧
    (∫ x : Vec d, ‖cubeFullExtendGrad u g x‖ ^ 2 ≤
      2 * (4 : ℝ) ^ d * (∫ x in openOriginCubeD 1, ‖g x‖ ^ 2) +
      2 * (d : ℝ) * 128 ^ 2 * (4 : ℝ) ^ d * (∫ x in openOriginCubeD 1, ‖u x‖ ^ 2)) := by
  let B : Set (Vec d) := openBox (fun _ => (-1 : ℝ)) (fun _ => 3)
  have hB_open : IsOpen B := isOpen_openBox _ _
  have hB_meas : MeasurableSet B := hB_open.measurableSet
  obtain ⟨hper, hper_u, hper_g⟩ := hasWeakGradOn_cubePeriodicExtend h
  -- Zero outside `B`!
  have hcut_zero_out : ∀ x : Vec d, x ∉ B → cubeCutD x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun hm => hx (tsupport_cubeCutD_subset_openBox hm)
  have hgrad_zero_out : ∀ x : Vec d, x ∉ B → gradC (cubeCutD (d := d)) x = 0 := fun x hx => by
    ext i
    simp only [gradC_apply, PiLp.zero_apply]
    have hm : x ∉ tsupport (fderiv ℝ (cubeCutD (d := d))) := fun h' =>
      hx (tsupport_cubeCutD_subset_openBox (tsupport_fderiv_subset ℝ h'))
    simp [image_eq_zero_of_notMem_tsupport hm]
  have hfu_ind : cubeFullExtend u = B.indicator (cubeFullExtend u) := by
    ext x; by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]; simp [cubeFullExtend, hcut_zero_out x hx]
  have hfg_ind : cubeFullExtendGrad u g = B.indicator (cubeFullExtendGrad u g) := by
    ext x; by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]; simp [cubeFullExtendGrad, hcut_zero_out x hx, hgrad_zero_out x hx]
  -- `MemLp` on `B`, hence on `Set.univ` via indicator!
  have hfu_memB : MemLp (cubeFullExtend u) 2 (volume.restrict B) := by
    refine hper.1.norm.mono'
      ((Complex.continuous_ofReal.comp (contDiff_cubeCutD d).continuous).aestronglyMeasurable.mul
        hper.1.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [cubeFullExtend, norm_mul, Complex.norm_real, Real.norm_of_nonneg (cubeCutD_nonneg x)]
    exact (mul_le_mul_of_nonneg_right (cubeCutD_le_one x) (norm_nonneg _)).trans (by rw [one_mul])
  have hgradC_bd : ∀ x : Vec d, ‖gradC (cubeCutD (d := d)) x‖ ^ 2 ≤ (d : ℝ) * 128 ^ 2 := fun x => by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin d, ‖gradC (cubeCutD (d := d)) x i‖ ^ 2
        ≤ ∑ _i : Fin d, (128 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [gradC_apply, Complex.norm_real, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_fderiv_cubeCutD_stdBasis_le x i) 2
      _ = (d : ℝ) * 128 ^ 2 := by simp
  have hfg_memB : MemLp (cubeFullExtendGrad u g) 2 (volume.restrict B) := by
    have h1 : MemLp (fun x => (cubeCutD x : ℂ) • cubePeriodicExtendGrad g x) 2 (volume.restrict B) := by
      refine hper.2.1.norm.mono'
        ((Complex.continuous_ofReal.comp (contDiff_cubeCutD d).continuous).aestronglyMeasurable.smul
          hper.2.1.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (cubeCutD_nonneg x)]
      exact (mul_le_mul_of_nonneg_right (cubeCutD_le_one x) (norm_nonneg _)).trans (by rw [one_mul])
    have h2 : MemLp (fun x => cubePeriodicExtend u x • gradC (cubeCutD (d := d)) x) 2 (volume.restrict B) := by
      have hgc_cont : Continuous (gradC (cubeCutD (d := d))) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin d => ℂ)).comp
          (continuous_pi fun i => Complex.continuous_ofReal.comp
            (((contDiff_cubeCutD d).continuous_fderiv (by simp)).clm_apply continuous_const))
      refine (hper.1.norm.const_mul (Real.sqrt ((d : ℝ) * 128 ^ 2))).mono'
        (hper.1.aestronglyMeasurable.smul hgc_cont.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
      rw [norm_smul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (hgradC_bd x)
    exact h1.add h2
  have hfu_mem : MemLp (cubeFullExtend u) 2 (volume.restrict Set.univ) := by
    rw [Measure.restrict_univ, hfu_ind]
    exact (memLp_indicator_iff_restrict hB_meas.nullMeasurableSet).mpr hfu_memB
  have hfg_mem : MemLp (cubeFullExtendGrad u g) 2 (volume.restrict Set.univ) := by
    rw [Measure.restrict_univ, hfg_ind]
    exact (memLp_indicator_iff_restrict hB_meas.nullMeasurableSet).mpr hfg_memB
  -- Weak gradient on `Set.univ` directly from `hper` on `B`!
  have hwg : HasWeakGradOn Set.univ (cubeFullExtend u) (cubeFullExtendGrad u g) := by
    refine ⟨hfu_mem, hfg_mem, fun φ hφ hcs _ i => ?_⟩
    simp only [Measure.restrict_univ]
    have hL_set : ∫ x : Vec d, (fderiv ℝ φ x (stdBasis i) : ℂ) * cubeFullExtend u x =
        ∫ x in B, (fderiv ℝ φ x (stdBasis i) : ℂ) * cubeFullExtend u x := by
      symm
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        simp [cubeFullExtend, hcut_zero_out x hx]
    have hR_set : ∫ x : Vec d, (φ x : ℂ) * cubeFullExtendGrad u g x i =
        ∫ x in B, (φ x : ℂ) * cubeFullExtendGrad u g x i := by
      symm
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        simp [cubeFullExtendGrad, hcut_zero_out x hx, hgrad_zero_out x hx]
    rw [hL_set, hR_set]
    have hprod_supp : tsupport (fun x => φ x * cubeCutD x) ⊆ B :=
      (tsupport_mul_subset_right (f := φ) (g := cubeCutD)).trans tsupport_cubeCutD_subset_openBox
    have hibp := hper.2.2 (fun x => φ x * cubeCutD x) (hφ.mul (contDiff_cubeCutD d))
      hcs.mul_right hprod_supp i
    have hdprod : ∀ x : Vec d, fderiv ℝ (fun y => φ y * cubeCutD y) x (stdBasis i) =
        fderiv ℝ φ x (stdBasis i) * cubeCutD x + φ x * fderiv ℝ (cubeCutD (d := d)) x (stdBasis i) := fun x => by
      have hm := (hφ.differentiable (by simp) x).hasFDerivAt.mul
        ((contDiff_cubeCutD d).differentiable (by simp) x).hasFDerivAt
      change HasFDerivAt (fun y => φ y * cubeCutD y) _ x at hm
      rw [hm.fderiv]; simp [smul_eq_mul]; ring
    have hi1 : IntegrableOn (fun x => (fderiv ℝ φ x (stdBasis i) : ℂ) * cubeFullExtend u x) B volume := by
      have hdφ_cont : Continuous (fun x => fderiv ℝ φ x (stdBasis i)) :=
        (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
      have hdφ_cs : HasCompactSupport (fun x => fderiv ℝ φ x (stdBasis i)) :=
        (hcs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℝ => L (stdBasis i)) (by simp)
      exact integrable_contDiff_mul_memLp hfu_memB hdφ_cont hdφ_cs
    have hi2 : IntegrableOn (fun x => ((φ x * fderiv ℝ (cubeCutD (d := d)) x (stdBasis i) : ℝ) : ℂ) *
        cubePeriodicExtend u x) B volume := by
      have hcont : Continuous (fun x => φ x * fderiv ℝ (cubeCutD (d := d)) x (stdBasis i)) :=
        hφ.continuous.mul (((contDiff_cubeCutD d).continuous_fderiv (by simp)).clm_apply continuous_const)
      exact integrable_contDiff_mul_memLp hper.1 hcont hcs.mul_right
    have hsplit : ∫ x in B, (fderiv ℝ (fun y => φ y * cubeCutD y) x (stdBasis i) : ℂ) * cubePeriodicExtend u x =
        (∫ x in B, (fderiv ℝ φ x (stdBasis i) : ℂ) * cubeFullExtend u x) +
        ∫ x in B, ((φ x * fderiv ℝ (cubeCutD (d := d)) x (stdBasis i) : ℝ) : ℂ) * cubePeriodicExtend u x := by
      rw [← integral_add hi1 hi2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only [cubeFullExtend]; rw [hdprod x, Complex.ofReal_add, Complex.ofReal_mul, add_mul]; ring
    have hR1 : IntegrableOn (fun x => ((φ x * cubeCutD x : ℝ) : ℂ) * cubePeriodicExtendGrad g x i) B volume :=
      integrable_contDiff_mul_memLp (hasWeakGradOn_coord_memLp hper.2.1 i)
        (hφ.continuous.mul (contDiff_cubeCutD d).continuous) hcs.mul_right
    have hR_split : ∫ x in B, (φ x : ℂ) * cubeFullExtendGrad u g x i =
        (∫ x in B, ((φ x * cubeCutD x : ℝ) : ℂ) * cubePeriodicExtendGrad g x i) +
        ∫ x in B, ((φ x * fderiv ℝ (cubeCutD (d := d)) x (stdBasis i) : ℝ) : ℂ) * cubePeriodicExtend u x := by
      rw [← integral_add hR1 hi2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only [cubeFullExtendGrad]
      simp only [PiLp.add_apply, PiLp.smul_apply, gradC_apply, smul_eq_mul, Complex.ofReal_mul]
      ring
    rw [hsplit] at hibp
    rw [hR_split]
    have hlin : ∀ a b c : ℂ, a + b = -c → a = -(c + b) := fun a b c h' => by
      have : a = -c - b := eq_sub_of_add_eq h'
      rw [this]; ring
    exact hlin _ _ _ hibp
  -- Agreement on `openOriginCubeD 1`
  have hagree : ∀ x ∈ openOriginCubeD 1, cubeFullExtend u x = u x ∧ cubeFullExtendGrad u g x = g x := fun x hx => by
    have hcl : x ∈ closedBox (fun _ => 0) (fun _ => 1) := openBox_subset_closedBox _ _ hx
    have hcut1 : cubeCutD x = 1 := cubeCutD_eq_one hcl
    have hgrad0 : gradC (cubeCutD (d := d)) x = 0 := by
      have hev : cubeCutD =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        filter_upwards [(isOpen_openOriginCubeD 1).mem_nhds hx] with y hy
        exact cubeCutD_eq_one (openBox_subset_closedBox _ _ hy)
      have hfd0 : fderiv ℝ (cubeCutD (d := d)) x = 0 := by
        rw [hev.fderiv_eq]; exact fderiv_const_apply (1 : ℝ)
      ext i; simp [gradC_apply, hfd0]
    refine ⟨?_, ?_⟩
    · simp [cubeFullExtend, hcut1, cubePeriodicExtend_eq_self u hx]
    · simp [cubeFullExtendGrad, hcut1, hgrad0, cubePeriodicExtendGrad_eq_self g hx]
  -- Explicit `L²` and `∇L²` bounds
  have hL2_bd : ∫ x : Vec d, ‖cubeFullExtend u x‖ ^ 2 ≤ (4 : ℝ) ^ d * ∫ x in openOriginCubeD 1, ‖u x‖ ^ 2 := by
    rw [← hper_u]
    have hset : ∫ x : Vec d, ‖cubeFullExtend u x‖ ^ 2 = ∫ x in B, ‖cubeFullExtend u x‖ ^ 2 := by
      symm; exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        simp [cubeFullExtend, hcut_zero_out x hx]
    rw [hset]
    refine integral_mono hfu_memB.norm.integrable_sq hper.1.norm.integrable_sq fun x => ?_
    rw [cubeFullExtend, norm_mul, Complex.norm_real, Real.norm_of_nonneg (cubeCutD_nonneg x), mul_pow]
    have h1 : cubeCutD x ^ 2 ≤ 1 := by nlinarith [cubeCutD_nonneg x, cubeCutD_le_one x]
    exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans (by rw [one_mul])
  have hG2_bd : ∫ x : Vec d, ‖cubeFullExtendGrad u g x‖ ^ 2 ≤
      2 * (4 : ℝ) ^ d * (∫ x in openOriginCubeD 1, ‖g x‖ ^ 2) +
      2 * (d : ℝ) * 128 ^ 2 * (4 : ℝ) ^ d * (∫ x in openOriginCubeD 1, ‖u x‖ ^ 2) := by
    have hset : ∫ x : Vec d, ‖cubeFullExtendGrad u g x‖ ^ 2 = ∫ x in B, ‖cubeFullExtendGrad u g x‖ ^ 2 := by
      symm; exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        simp [cubeFullExtendGrad, hcut_zero_out x hx, hgrad_zero_out x hx]
    rw [hset]
    have hmono : ∫ x in B, ‖cubeFullExtendGrad u g x‖ ^ 2 ≤
        ∫ x in B, (2 * ‖cubePeriodicExtendGrad g x‖ ^ 2 +
          (2 * (d : ℝ) * 128 ^ 2) * ‖cubePeriodicExtend u x‖ ^ 2) := by
      refine integral_mono hfg_memB.norm.integrable_sq
        ((hper.2.1.norm.integrable_sq.const_mul 2).add
          (hper.1.norm.integrable_sq.const_mul (2 * (d : ℝ) * 128 ^ 2))) fun x => ?_
      dsimp only [cubeFullExtendGrad]
      have htri : ‖(cubeCutD x : ℂ) • cubePeriodicExtendGrad g x +
            cubePeriodicExtend u x • gradC (cubeCutD (d := d)) x‖ ^ 2 ≤
          2 * ‖(cubeCutD x : ℂ) • cubePeriodicExtendGrad g x‖ ^ 2 +
          2 * ‖cubePeriodicExtend u x • gradC (cubeCutD (d := d)) x‖ ^ 2 := by
        have ht := norm_add_le ((cubeCutD x : ℂ) • cubePeriodicExtendGrad g x)
          (cubePeriodicExtend u x • gradC (cubeCutD (d := d)) x)
        nlinarith [sq_nonneg (‖(cubeCutD x : ℂ) • cubePeriodicExtendGrad g x‖ -
          ‖cubePeriodicExtend u x • gradC (cubeCutD (d := d)) x‖), norm_nonneg ((cubeCutD x : ℂ) • cubePeriodicExtendGrad g x +
          cubePeriodicExtend u x • gradC (cubeCutD (d := d)) x)]
      have h1 : ‖(cubeCutD x : ℂ) • cubePeriodicExtendGrad g x‖ ^ 2 ≤ ‖cubePeriodicExtendGrad g x‖ ^ 2 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (cubeCutD_nonneg x), mul_pow]
        have : cubeCutD x ^ 2 ≤ 1 := by nlinarith [cubeCutD_nonneg x, cubeCutD_le_one x]
        nlinarith [sq_nonneg ‖cubePeriodicExtendGrad g x‖]
      have h2 : ‖cubePeriodicExtend u x • gradC (cubeCutD (d := d)) x‖ ^ 2 ≤
          ((d : ℝ) * 128 ^ 2) * ‖cubePeriodicExtend u x‖ ^ 2 := by
        rw [norm_smul, mul_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right (hgradC_bd x) (sq_nonneg _)
      linarith
    refine hmono.trans_eq ?_
    rw [integral_add (hper.2.1.norm.integrable_sq.const_mul 2)
      (hper.1.norm.integrable_sq.const_mul _), integral_const_mul, integral_const_mul, hper_g, hper_u]
    ring
  exact ⟨hwg, hagree, hL2_bd, hG2_bd⟩

/-- **Smooth Density in `H¹(Q)` on Any Open Cube**:
for any `c : Vec d`, `s > 0`, `HasWeakGradOn (openCubeD c s) u g`, and `ε > 0`, there exists
`φ ∈ C_c^∞(ℝ^d; ℂ)` approximating `(u, g)` in `H¹(openCubeD c s)` to accuracy `< ε`. -/
theorem exists_contDiff_approx_H1_openCubeD {d : ℕ} {c : Vec d} {s : ℝ} (hs : 0 < s)
    {u : Vec d → ℂ} {g : Vec d → VecC d} (h : HasWeakGradOn (openCubeD c s) u g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : Vec d → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      ∫ x in openCubeD c s, ‖φ x - u x‖ ^ 2 < ε ∧
      ∫ x in openCubeD c s, ‖gradCComplex φ x - g x‖ ^ 2 < ε := by
  let shift : Vec d := WithLp.toLp 2 fun i => c i - s / 2
  -- Step 1: translate `openCubeD c s` to `openOriginCubeD s`
  have htr : HasWeakGradOn (openOriginCubeD s) (fun y => u (y + shift)) (fun y => g (y + shift)) := by
    have h1 := h.comp_sub_const (measurableSet_openBox _ _) (-shift)
    have himg : (fun y : Vec d => y + (-shift)) '' openCubeD c s = openOriginCubeD s := by
      rw [← image_add_openOriginCubeD c s]
      ext x; simp only [mem_image]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        have heq : y + (WithLp.toLp 2 fun i => c i - s / 2) + -shift = y := add_neg_cancel_right y shift
        rwa [heq]
      · intro hx; exact ⟨x + shift, ⟨x, hx, rfl⟩, by simp⟩
    change HasWeakGradOn ((fun y : Vec d => y + (-shift)) '' openCubeD c s) _ _ at h1
    rw [himg] at h1
    simpa only [sub_neg_eq_add] using h1
  -- Step 2: rescale `openOriginCubeD s` to `openOriginCubeD 1`
  have hsc : HasWeakGradOn (openOriginCubeD 1) (fun y => u (s • y + shift))
      (fun y => (s : ℂ) • g (s • y + shift)) := by
    have h1 := htr.comp_smul (measurableSet_openBox _ _) hs
    change HasWeakGradOn (s⁻¹ • openOriginCubeD s) _ _ at h1
    rwa [smul_openOriginCubeD hs] at h1
  -- Step 3: extend to `H¹(ℝ^d)` and approximate by `ψ ∈ C_c^∞(ℝ^d; ℂ)`!
  obtain ⟨hext, hagree, -, -⟩ := hasWeakGradOn_cubeFullExtend hsc
  let δ : ℝ := min (ε / (s ^ d + 1)) (ε * s ^ 2 / (s ^ d + 1))
  have hδ : 0 < δ := lt_min (div_pos hε (by positivity)) (div_pos (by positivity) (by positivity))
  obtain ⟨ψ, hψ_cd, hψ_cs, hψ_L2, hψ_G2⟩ := exists_contDiff_hasCompactSupport_approx_H1 hext hδ
  -- Step 4: pull `ψ` back via `φ x := ψ (s⁻¹ • (x - shift))`!
  let φ : Vec d → ℂ := fun x => ψ (s⁻¹ • (x - shift))
  have hφ_cd : ContDiff ℝ ∞ φ := hψ_cd.comp ((contDiff_id.sub contDiff_const).const_smul s⁻¹)
  have hφ_cs : HasCompactSupport φ := by
    let e : Vec d ≃ₜ Vec d := (Homeomorph.subRight shift).trans (Homeomorph.smulOfNeZero s⁻¹ (inv_ne_zero hs.ne'))
    have h1 := hψ_cs.comp_homeomorph e
    simpa [φ, e, Function.comp_def] using h1
  have hgrad_φ : ∀ x : Vec d, gradCComplex φ x = ((s⁻¹ : ℝ) : ℂ) • gradCComplex ψ (s⁻¹ • (x - shift)) := fun x => by
    have h1 : HasFDerivAt (fun y : Vec d => s⁻¹ • (y - shift))
        (s⁻¹ • ContinuousLinearMap.id ℝ (Vec d)) x :=
      ((hasFDerivAt_id x).sub_const shift).const_smul s⁻¹
    have h2 : HasFDerivAt φ ((fderiv ℝ ψ (s⁻¹ • (x - shift))).comp (s⁻¹ • ContinuousLinearMap.id ℝ (Vec d))) x :=
      (hψ_cd.differentiable (by simp) _).hasFDerivAt.comp x h1
    ext i
    simp only [gradCComplex_apply, PiLp.smul_apply, h2.fderiv, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, Complex.real_smul]
  -- Change of variables `y ↦ s • y + shift` from `openOriginCubeD 1` to `openCubeD c s`
  have hch_cube : ∀ (F : Vec d → ℝ),
      ∫ x in openCubeD c s, F x = s ^ d * ∫ y in openOriginCubeD 1, F (s • y + shift) := fun F => by
    have h1 : ∫ x in openCubeD c s, F x = ∫ z in openOriginCubeD s, F (z + shift) := by
      rw [← image_add_openOriginCubeD c s]
      have hpre : (fun x : Vec d => x - shift) ⁻¹' openOriginCubeD s =
          (fun y : Vec d => y + shift) '' openOriginCubeD s := by
        ext x; simp only [mem_preimage, mem_image]
        exact ⟨fun hx => ⟨x - shift, hx, sub_add_cancel x shift⟩, by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
      have hmp : MeasurePreserving (fun x : Vec d => x - shift)
          (volume.restrict ((fun y : Vec d => y + shift) '' openOriginCubeD s))
          (volume.restrict (openOriginCubeD s)) := by
        rw [← hpre]; exact (measurePreserving_sub_right volume shift).restrict_preimage (measurableSet_openBox _ _)
      have hc := hmp.integral_comp (Homeomorph.subRight shift).measurableEmbedding (fun z => F (z + shift))
      rw [← hc]
      refine integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [sub_add_cancel])
    rw [h1]
    -- Now rescale `openOriginCubeD s` by `s`
    have hmap_res : Measure.map (fun y : Vec d => s • y) (volume.restrict (openOriginCubeD 1)) =
        ENNReal.ofReal (s⁻¹ ^ d) • (volume.restrict (openOriginCubeD s)) := by
      ext A hA
      rw [Measure.map_apply (continuous_const_smul s).measurable hA,
        Measure.restrict_apply (hA.preimage (continuous_const_smul s).measurable),
        Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul]
      have hpreA : (fun y : Vec d => s • y) ⁻¹' A ∩ openOriginCubeD 1 = s⁻¹ • (A ∩ openOriginCubeD s) := by
        rw [← smul_openOriginCubeD hs]
        ext y; simp only [mem_inter_iff, mem_preimage, mem_smul_set]
        constructor
        · rintro ⟨hyA, x, hx, rfl⟩; exact ⟨x, ⟨by rwa [smul_inv_smul₀ hs.ne'] at hyA, hx⟩, rfl⟩
        · rintro ⟨x, ⟨hxA, hx⟩, rfl⟩; exact ⟨by rwa [smul_inv_smul₀ hs.ne'], x, hx, rfl⟩
      rw [hpreA, Measure.addHaar_smul]
      simp [abs_of_pos hs]
    have heq := integral_map_equiv (MeasurableEquiv.smul₀ s hs.ne') (μ := volume.restrict (openOriginCubeD 1))
      (fun z => F (z + shift))
    change ∫ z, F (z + shift) ∂(Measure.map (fun y : Vec d => s • y) (volume.restrict (openOriginCubeD 1))) =
      ∫ y in openOriginCubeD 1, F (s • y + shift) at heq
    rw [hmap_res, integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr hs.le) d),
      smul_eq_mul] at heq
    rw [← heq, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hs.ne', one_pow, one_mul]
  refine ⟨φ, hφ_cd, hφ_cs, ?_, ?_⟩
  · rw [hch_cube]
    have heq_in : ∫ y in openOriginCubeD 1, ‖φ (s • y + shift) - u (s • y + shift)‖ ^ 2 =
        ∫ y in openOriginCubeD 1, ‖ψ y - cubeFullExtend (fun z => u (s • z + shift)) y‖ ^ 2 := by
      refine setIntegral_congr_fun (measurableSet_openBox _ _) fun y hy => ?_
      rw [(hagree y hy).1]
      simp only [φ, add_sub_cancel_right, inv_smul_smul₀ hs.ne']
    rw [heq_in]
    have hle_univ : ∫ y in openOriginCubeD 1, ‖ψ y - cubeFullExtend (fun z => u (s • z + shift)) y‖ ^ 2 ≤
        ∫ y : Vec d, ‖ψ y - cubeFullExtend (fun z => u (s • z + shift)) y‖ ^ 2 := by
      have hint : Integrable (fun y : Vec d => ‖ψ y - cubeFullExtend (fun z => u (s • z + shift)) y‖ ^ 2) volume :=
        ((hψ_cd.continuous.memLp_of_hasCompactSupport hψ_cs).sub
          (by simpa [Measure.restrict_univ] using hext.1)).norm.integrable_sq
      exact setIntegral_le_integral hint (Eventually.of_forall fun _ => sq_nonneg _)
    have h1 : s ^ d * ∫ y in openOriginCubeD 1, ‖ψ y - cubeFullExtend (fun z => u (s • z + shift)) y‖ ^ 2 <
        s ^ d * δ := by
      have hlt : ∫ y in openOriginCubeD 1, ‖ψ y - cubeFullExtend (fun z => u (s • z + shift)) y‖ ^ 2 < δ :=
        lt_of_le_of_lt hle_univ hψ_L2
      exact mul_lt_mul_of_pos_left hlt (pow_pos hs d)
    have h2 : s ^ d * δ ≤ ε := by
      have hδ1 : δ ≤ ε / (s ^ d + 1) := min_le_left _ _
      calc s ^ d * δ ≤ s ^ d * (ε / (s ^ d + 1)) := mul_le_mul_of_nonneg_left hδ1 (pow_nonneg hs.le d)
        _ = ε * (s ^ d / (s ^ d + 1)) := by ring
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith)) hε.le
        _ = ε := mul_one ε
    exact lt_of_lt_of_le h1 h2
  · rw [hch_cube]
    have heq_in : ∫ y in openOriginCubeD 1, ‖gradCComplex φ (s • y + shift) - g (s • y + shift)‖ ^ 2 =
        (s⁻¹ ^ 2) * ∫ y in openOriginCubeD 1,
          ‖gradCComplex ψ y - cubeFullExtendGrad (fun z => u (s • z + shift)) (fun z => (s : ℂ) • g (s • z + shift)) y‖ ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_openBox _ _) fun y hy => ?_
      rw [(hagree y hy).2, hgrad_φ]
      simp only [add_sub_cancel_right, inv_smul_smul₀ hs.ne']
      have hfac : ((s⁻¹ : ℝ) : ℂ) • gradCComplex ψ y - g (s • y + shift) =
          ((s⁻¹ : ℝ) : ℂ) • (gradCComplex ψ y - (s : ℂ) • g (s • y + shift)) := by
        rw [smul_sub, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hs.ne', Complex.ofReal_one, one_smul]
      rw [hfac, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), mul_pow]
    rw [heq_in]
    have hle_univ : ∫ y in openOriginCubeD 1,
          ‖gradCComplex ψ y - cubeFullExtendGrad (fun z => u (s • z + shift)) (fun z => (s : ℂ) • g (s • z + shift)) y‖ ^ 2 ≤
        ∫ y : Vec d,
          ‖gradCComplex ψ y - cubeFullExtendGrad (fun z => u (s • z + shift)) (fun z => (s : ℂ) • g (s • z + shift)) y‖ ^ 2 := by
      have hgψ_cont : Continuous (gradCComplex ψ) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin d => ℂ)).comp
          (continuous_pi fun j => (hψ_cd.continuous_fderiv (by simp)).clm_apply continuous_const)
      have hgψ_cs : HasCompactSupport (gradCComplex ψ) := by
        refine HasCompactSupport.of_support_subset_isCompact (hψ_cs.fderiv (𝕜 := ℝ)) fun y hy => ?_
        rw [Function.mem_support] at hy
        refine subset_tsupport (fderiv ℝ ψ) fun h0 => hy ?_
        ext j; simp [gradCComplex_apply, h0]
      have hint : Integrable (fun y : Vec d =>
          ‖gradCComplex ψ y - cubeFullExtendGrad (fun z => u (s • z + shift)) (fun z => (s : ℂ) • g (s • z + shift)) y‖ ^ 2) volume :=
        ((hgψ_cont.memLp_of_hasCompactSupport hgψ_cs).sub
          (by simpa [Measure.restrict_univ] using hext.2.1)).norm.integrable_sq
      exact setIntegral_le_integral hint (Eventually.of_forall fun _ => sq_nonneg _)
    have h1 : s ^ d * (s⁻¹ ^ 2 * ∫ y in openOriginCubeD 1,
          ‖gradCComplex ψ y - cubeFullExtendGrad (fun z => u (s • z + shift)) (fun z => (s : ℂ) • g (s • z + shift)) y‖ ^ 2) <
        s ^ d * (s⁻¹ ^ 2 * δ) := by
      have hlt := lt_of_le_of_lt hle_univ hψ_G2
      exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlt (by positivity)) (pow_pos hs d)
    have h2 : s ^ d * (s⁻¹ ^ 2 * δ) ≤ ε := by
      have hδ2 : δ ≤ ε * s ^ 2 / (s ^ d + 1) := min_le_right _ _
      calc s ^ d * (s⁻¹ ^ 2 * δ)
          ≤ s ^ d * (s⁻¹ ^ 2 * (ε * s ^ 2 / (s ^ d + 1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ2 (by positivity)) (pow_nonneg hs.le d)
        _ = ε * (s ^ d / (s ^ d + 1)) := by field_simp [hs.ne']
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith)) hε.le
        _ = ε := mul_one ε
    exact lt_of_lt_of_le h1 h2

end PauliFierzUV.Foundations.Analysis
