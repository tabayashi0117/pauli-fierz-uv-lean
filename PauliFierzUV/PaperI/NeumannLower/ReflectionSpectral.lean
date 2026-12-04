import Mathlib.Analysis.Calculus.FDeriv.Symmetric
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
import PauliFierzUV.Foundations.Analysis.Sobolev.PoincareSobolev
import PauliFierzUV.Foundations.Analysis.Neumann.GaugeProjection
import PauliFierzUV.Foundations.Analysis.Neumann.ReflectionTorus
import PauliFierzUV.PaperI.AgmonDual

/-!
# Paper I, Lemmas 7.2 (`lem:reflection`), 7.4 (`lem:L6`), and Dual Field Curl Bridge

Paper I is arXiv:2610.34122. This module formalizes the reflection-torus Fourier spectral analysis
on `Q_s = (0, s)³` and its 8-fold reflected torus `T_s = (-s, s)³ = openCube 0 (2 * s)`, together
with translation wrappers to arbitrary open cubes `openCube c s`:

1. **Section 1 — 3D Reflection-Torus Parseval and `L²` Completeness**:
   via the measure-preserving map `torusToReflBox` from `UnitAddTorus (Fin 3)` onto `(-s, s)³`,
   we prove full `L²` Parseval identities (`hasSum_sq_reflFourierCoeff`, `hasSum_prod_reflFourierCoeff`)
   and `L²` convergence of cubic Fourier partial sums (`tendsto_reflFourierSum_scalar_L2`).
2. **Section 2 — Axial Reflection Quadratic Form `qInvAxial`, Spectral Gap `2 π² / s²`, and
   Dirichlet-Face Variational Cauchy–Schwarz**:
   defines `qInvAxial s i v = s³ ∑'_{n ≠ 0} |ṽ̂_n|² / |k_n|²` (representing `⟨v, L_i⁻¹ v⟩_{L²(Q_s)}`),
   proves the exact spectral gap `qInvAxial s i v ≤ (s² / (2 π²)) ‖v‖²_{L²(Q_s)}`, the triangle
   inequality in `L_i^{-1/2}`, and the variational Cauchy–Schwarz inequality
   `(∫_{Q_s} P w)² ≤ qInvAxial s i P * ∑_k ∫_{Q_s} (∂_k w)²` for every `C¹` function `w` vanishing
   on the four Dirichlet faces `x_j ∈ {0, s}` (`j ≠ i`).
3. **Section 3 — Lemma 7.2 (`lem:reflection`), Lemma 7.4 (`lem:L6`), and `lem:dual` Curl Bridge**:
   given a `C¹` real vector field `a` on `ℝ³` with curl `ϖ = curl a` and Helmholtz gauge projection
   `a = a' + ∇χ` on `Q_s`, proves:
   - exact divergence-free (`k_n · â_n = 0`) and curl (`i k_n × â_n = ϖ̂_n`) Fourier identities
     via `reflPolar_weakDivZero` and `green_curl_cube_of_contDiff_periodicAxial` (no trace theorems);
   - exact quadratic form identity `∑_i qInvAxial s i ϖ_i = ‖a'‖²_{L²(Q_s)}` and `‖a'‖₂ ≤ (s/(√2 π)) ‖ϖ‖₂`;
   - sharp vector `L⁶` and `L³` bounds (`paperI_lemma_7_4_L6_origin`):
     `‖a'‖_{L⁶(Q_s)} ≤ 2 S_* ‖ϖ‖_{L²(Q_s)}` and `‖a'‖_{L³(Q_s)}² ≤ ‖a'‖_{L²(Q_s)} ‖a'‖_{L⁶(Q_s)}`;
   - dual test field bridge (`paperI_dualField_bridge_origin`): `g = dualField s ahat` is real,
     continuous, `2s`-periodic axial, satisfies `‖g‖_∞² ≤ 8 C_A √N ‖ϖ‖₂`, lies in `H¹(Q_s)` with
     `‖∇g‖²_{L²(Q_s)} = N`, and satisfies `curl g = a'` a.e. on `Q_s`.
4. **Section 4 — Cube Translation Wrappers (`openCube c s` ↔ `openOriginCube s`)**:
   lifts all estimates to arbitrary open cubes `openCube c s`.
-/

open MeasureTheory Set Filter Topology Real
open scoped ContDiff InnerProductSpace ComplexConjugate ENNReal Pointwise

noncomputable section

namespace PauliFierzUV.PaperI.NeumannLower

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Analysis.Fourier
open PauliFierzUV.Foundations.Analysis.Neumann
open PauliFierzUV.PaperI

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨_ | _ | _ | _, h⟩
  · left; rfl
  · right; left; rfl
  · right; right; rfl
  · omega

/-! ### Section 1: 3D Reflection-Torus Fourier Coefficients, Parseval, and `L²` Completeness -/

section ReflectionTorusParseval

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The symmetric reflection-torus box `reflTorusBox s = (-s, s)³` coincides with `openCube 0 (2 * s)`. -/
lemma reflTorusBox_eq_openCube (s : ℝ) : reflTorusBox s = openCube 0 (2 * s) := by
  ext x
  simp only [reflTorusBox, openCube, openCubeD, openBox, mem_ofPred_eq, mem_Ioo,
    PiLp.zero_apply, zero_sub, zero_add]
  refine forall_congr' fun i => ?_
  have h : (2 * s) / 2 = s := by ring
  rw [h]

/-- Scalar reflection-torus Fourier coefficient on `(-s, s)³ = openCube 0 (2 * s)`:
`f̂_n = (8 s³)⁻¹ ∫_{(-s, s)³} conj(e_n(x)) f(x) dx`. -/
noncomputable def reflFourierCoeff (s : ℝ) (f : Vec3 → ℂ) (n : Fin 3 → ℤ) : ℂ :=
  ((8 * s ^ 3 : ℝ) : ℂ)⁻¹ * ∫ x in openCube 0 (2 * s), starRingEnd ℂ (reflMode s n x) * f x

/-- Vector-valued reflection-torus Fourier coefficient on `(-s, s)³`. -/
noncomputable def reflFourierCoeffVec (s : ℝ) (F : Vec3 → Vec3C) (n : Fin 3 → ℤ) : Vec3C :=
  (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun c => reflFourierCoeff s (fun x => F x c) n

@[simp] lemma reflFourierCoeffVec_apply (s : ℝ) (F : Vec3 → Vec3C) (n : Fin 3 → ℤ) (c : Fin 3) :
    reflFourierCoeffVec s F n c = reflFourierCoeff s (fun x => F x c) n := rfl

/-- Measurable map from `UnitAddTorus (Fin 3)` onto `(-s, s]³` via `x = (2 s) • u`, `u ∈ (-1/2, 1/2]³`. -/
private noncomputable def torusToReflBox (s : ℝ) (z : UnitAddTorus (Fin 3)) : Vec3 :=
  (2 * s) • WithLp.toLp 2 (fun j : Fin 3 => (AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ)) (z j) : ℝ))

private lemma measurable_torusToReflBox (s : ℝ) : Measurable (torusToReflBox s) := by
  have heq : torusToReflBox s = fun z =>
      (2 * s) • (vecMeasurableEquivPi 3).symm
        (Subtype.val (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-(1 / 2 : ℝ))) z)) := by
    ext z j; rfl
  rw [heq]
  exact (continuous_const_smul (2 * s)).measurable.comp
    ((vecMeasurableEquivPi 3).symm.measurable.comp
      (measurable_subtype_coe.comp
        (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-(1 / 2 : ℝ)))).measurable))

private lemma torusToReflBox_coe_apply (s : ℝ) {u : Fin 3 → ℝ}
    (hu : ∀ j, u j ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)) :
    torusToReflBox s (fun j => (u j : UnitAddCircle)) = (2 * s) • WithLp.toLp 2 u := by
  ext j
  simp only [torusToReflBox, PiLp.smul_apply, smul_eq_mul]
  congr 1
  exact AddCircle.equivIoc_coe_of_mem (hu j)

private lemma mFourier_eq_reflMode_torusToReflBox {s : ℝ} (hs : 0 < s) (n : Fin 3 → ℤ)
    (z : UnitAddTorus (Fin 3)) :
    UnitAddTorus.mFourier n z = reflMode s n (torusToReflBox s z) := by
  let u : Fin 3 → ℝ := fun j => (AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ)) (z j) : ℝ)
  have hzu : ∀ j : Fin 3, (u j : UnitAddCircle) = z j := fun j =>
    AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := -(1 / 2 : ℝ)) (y := z j)
  have hprod : UnitAddTorus.mFourier n z =
      ∏ j : Fin 3, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n j : ℂ) * (u j : ℂ) / (1 : ℝ)) := by
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← hzu j, fourier_coe_apply]
  rw [hprod, ← Complex.exp_sum]
  unfold reflMode
  congr 1
  rw [PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, reflWaveVec_apply, torusToReflBox,
    PiLp.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.ofReal_intCast, Complex.ofReal_one, div_one]
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  field_simp [hsc]
  ring

private lemma map_torusToReflBox {s : ℝ} (hs : 0 < s) :
    Measure.map (torusToReflBox s) (volume : Measure (UnitAddTorus (Fin 3))) =
      ENNReal.ofReal ((8 * s ^ 3)⁻¹) • (volume.restrict (openCube 0 (2 * s))) := by
  let a0 : ℝ := -(1 / 2 : ℝ)
  let S : Set (Fin 3 → ℝ) := {u : Fin 3 → ℝ | ∀ j, u j ∈ Ioc a0 (a0 + 1)}
  have hS_meas : MeasurableSet S := MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
  have hS_ae : S =ᵐ[volume] (Set.univ.pi fun _ : Fin 3 => Ioo a0 (a0 + 1)) := by
    rw [ae_eq_set]
    have hsub : (Set.univ.pi fun _ : Fin 3 => Ioo a0 (a0 + 1)) ⊆ S := fun u hu j =>
      ⟨(hu j (Set.mem_univ j)).1, (hu j (Set.mem_univ j)).2.le⟩
    refine ⟨?_, by rw [Set.sdiff_eq_empty.mpr hsub]; simp⟩
    have hnull_sub : S \ (Set.univ.pi fun _ : Fin 3 => Ioo a0 (a0 + 1)) ⊆
        ⋃ j : Fin 3, {u : Fin 3 → ℝ | u j = a0 + 1} := by
      intro u hu
      rw [Set.mem_sdiff] at hu
      by_contra hnot
      rw [Set.mem_iUnion] at hnot; push Not at hnot
      apply hu.2
      intro j _
      exact ⟨(hu.1 j).1, lt_of_le_of_ne (hu.1 j).2 (hnot j)⟩
    refine measure_mono_null hnull_sub ?_
    rw [measure_iUnion_null_iff]
    intro j
    have hpre : (vecMeasurableEquivPi 3) ⁻¹' {u : Fin 3 → ℝ | u j = a0 + 1} =
        {x : Vec3 | x j = a0 + 1} := by ext x; rfl
    have hmp := (measurePreserving_vecMeasurableEquivPi 3).measure_preimage
      (isClosed_eq (continuous_apply j) (continuous_const (y := a0 + 1))).measurableSet.nullMeasurableSet
    rw [hpre, volume_hyperplane_eq_zero j (a0 + 1)] at hmp
    exact hmp.symm
  have hmap1 : Measure.map (Subtype.val ∘ UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => a0))
      (volume : Measure (UnitAddTorus (Fin 3))) = volume.restrict S := by
    rw [← Measure.map_map measurable_subtype_coe (UnitAddTorus.measurableEquivPiIoc _).measurable]
    have hmp := (UnitAddTorus.measurePreserving_equivPiIoc (fun _ : Fin 3 => a0)).map_eq
    rw [hmp]
    convert! map_comap_subtype_coe hS_meas volume
  let halfCube : Set Vec3 := openBox (fun _ : Fin 3 => a0) (fun _ : Fin 3 => a0 + 1)
  have hmap2 : Measure.map (fun z : UnitAddTorus (Fin 3) =>
      WithLp.toLp 2 (fun j : Fin 3 => (AddCircle.equivIoc (1 : ℝ) a0 (z j) : ℝ)))
      (volume : Measure (UnitAddTorus (Fin 3))) = volume.restrict halfCube := by
    have hcomp : (fun z : UnitAddTorus (Fin 3) =>
        WithLp.toLp 2 (fun j : Fin 3 => (AddCircle.equivIoc (1 : ℝ) a0 (z j) : ℝ))) =
        (vecMeasurableEquivPi 3).symm ∘
          (Subtype.val ∘ UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => a0)) := by
      ext z j; rfl
    rw [hcomp, ← Measure.map_map (vecMeasurableEquivPi 3).symm.measurable
      (measurable_subtype_coe.comp (UnitAddTorus.measurableEquivPiIoc _).measurable), hmap1,
      Measure.restrict_congr_set hS_ae]
    ext A hA
    rw [Measure.map_apply (vecMeasurableEquivPi 3).symm.measurable hA,
      Measure.restrict_apply (hA.preimage (vecMeasurableEquivPi 3).symm.measurable),
      Measure.restrict_apply hA]
    have hpreA : (vecMeasurableEquivPi 3).symm ⁻¹' A ∩ (Set.univ.pi fun _ : Fin 3 => Ioo a0 (a0 + 1)) =
        (vecMeasurableEquivPi 3).symm ⁻¹' (A ∩ halfCube) := by
      ext y; simp [halfCube, openBox, vecMeasurableEquivPi, PiLp.homeomorph]
    rw [hpreA]
    exact (measurePreserving_vecMeasurableEquivPi_symm 3).measure_preimage
      (hA.inter (measurableSet_openBox _ _)).nullMeasurableSet
  have hcomp3 : torusToReflBox s = (fun x : Vec3 => (2 * s) • x) ∘
      (fun z : UnitAddTorus (Fin 3) =>
        WithLp.toLp 2 (fun j : Fin 3 => (AddCircle.equivIoc (1 : ℝ) a0 (z j) : ℝ))) := rfl
  have hm2 : Measurable (fun z : UnitAddTorus (Fin 3) =>
      WithLp.toLp 2 (fun j : Fin 3 => (AddCircle.equivIoc (1 : ℝ) a0 (z j) : ℝ))) :=
    (vecMeasurableEquivPi 3).symm.measurable.comp
      (measurable_subtype_coe.comp (UnitAddTorus.measurableEquivPiIoc _).measurable)
  rw [hcomp3, ← Measure.map_map (continuous_const_smul (2 * s)).measurable hm2, hmap2]
  ext A hA
  rw [Measure.map_apply (continuous_const_smul (2 * s)).measurable hA,
    Measure.restrict_apply (hA.preimage (continuous_const_smul (2 * s)).measurable),
    Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul]
  have h2s_pos : 0 < 2 * s := by positivity
  have hpre_cube : (2 * s)⁻¹ • openCube 0 (2 * s) = halfCube := by
    ext y
    simp only [mem_smul_set, halfCube, openCube, openCubeD, openBox, mem_ofPred_eq, mem_Ioo,
      PiLp.zero_apply, zero_sub, zero_add]
    constructor
    · rintro ⟨x, hx, rfl⟩ j
      have hj := hx j
      simp only [PiLp.smul_apply, smul_eq_mul, a0]
      constructor
      · rw [show -(1 / 2 : ℝ) = (2 * s)⁻¹ * (-((2 * s) / 2)) by field_simp [hs.ne']]
        exact mul_lt_mul_of_pos_left hj.1 (inv_pos.mpr h2s_pos)
      · rw [show -(1 / 2 : ℝ) + 1 = (2 * s)⁻¹ * ((2 * s) / 2) by field_simp [hs.ne']; ring]
        exact mul_lt_mul_of_pos_left hj.2 (inv_pos.mpr h2s_pos)
    · intro hy
      refine ⟨(2 * s) • y, fun j => ?_, inv_smul_smul₀ h2s_pos.ne' y⟩
      have hj := hy j
      simp only [PiLp.smul_apply, smul_eq_mul, a0] at hj ⊢
      constructor <;> nlinarith
  have hpreA : (fun x : Vec3 => (2 * s) • x) ⁻¹' A ∩ halfCube =
      (2 * s)⁻¹ • (A ∩ openCube 0 (2 * s)) := by
    rw [← hpre_cube]
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_smul_set]
    constructor
    · rintro ⟨hyA, x, hx, rfl⟩
      exact ⟨x, ⟨by rwa [smul_inv_smul₀ h2s_pos.ne'] at hyA, hx⟩, rfl⟩
    · rintro ⟨x, ⟨hxA, hx⟩, rfl⟩
      exact ⟨by rwa [smul_inv_smul₀ h2s_pos.ne'], x, hx, rfl⟩
  rw [hpreA, Measure.addHaar_smul]
  have hfin : Module.finrank ℝ Vec3 = 3 := by simp [Vec3]
  rw [hfin]
  congr 2
  rw [abs_of_pos (by positivity)]
  ring

private lemma integral_torusToReflBox {s : ℝ} (hs : 0 < s)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Vec3 → E} (hG : AEStronglyMeasurable G (volume.restrict (openCube 0 (2 * s)))) :
    ∫ z : UnitAddTorus (Fin 3), G (torusToReflBox s z) =
      (8 * s ^ 3)⁻¹ • ∫ x in openCube 0 (2 * s), G x := by
  have hmap := map_torusToReflBox hs
  have hG_map : AEStronglyMeasurable G (Measure.map (torusToReflBox s) volume) := by
    rw [hmap]
    exact hG.smul_measure _
  rw [← integral_map (measurable_torusToReflBox s).aemeasurable hG_map, hmap,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]

private lemma memLp_comp_torusToReflBox {s : ℝ} (hs : 0 < s) {f : Vec3 → ℂ}
    (hf : MemLp f 2 (volume.restrict (openCube 0 (2 * s)))) :
    MemLp (f ∘ torusToReflBox s) 2 (volume : Measure (UnitAddTorus (Fin 3))) := by
  have hmap := map_torusToReflBox hs
  have hf_map : MemLp f 2 (Measure.map (torusToReflBox s) volume) := by
    rw [hmap]
    exact hf.smul_measure (by simp)
  exact hf_map.comp_of_map (measurable_torusToReflBox s).aemeasurable

private lemma mFourierCoeff_comp_torusToReflBox {s : ℝ} (hs : 0 < s) {f : Vec3 → ℂ}
    (hf : MemLp f 2 (volume.restrict (openCube 0 (2 * s)))) (n : Fin 3 → ℤ) :
    UnitAddTorus.mFourierCoeff (f ∘ torusToReflBox s) n = reflFourierCoeff s f n := by
  unfold UnitAddTorus.mFourierCoeff reflFourierCoeff
  have hpt : (fun z : UnitAddTorus (Fin 3) => UnitAddTorus.mFourier (-n) z • (f ∘ torusToReflBox s) z) =
      fun z => (fun x => starRingEnd ℂ (reflMode s n x) * f x) (torusToReflBox s z) := by
    ext z
    simp only [UnitAddTorus.mFourier_neg, smul_eq_mul, Function.comp_apply,
      mFourier_eq_reflMode_torusToReflBox hs n z]
  rw [hpt]
  have hm : AEStronglyMeasurable (fun x => starRingEnd ℂ (reflMode s n x) * f x)
      (volume.restrict (openCube 0 (2 * s))) :=
    (Complex.continuous_conj.comp (continuous_reflMode s n)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable
  rw [integral_torusToReflBox hs hm, Complex.real_smul, Complex.ofReal_inv]

/-- **3D Reflection-Torus Parseval Identity for Norms (`L²((-s, s)³)`)**:
`HasSum (fun n => ‖reflFourierCoeff s f n‖²) ((8 s³)⁻¹ ∫_{(-s, s)³} ‖f‖²)`. -/
theorem hasSum_sq_reflFourierCoeff {s : ℝ} (hs : 0 < s) {f : Vec3 → ℂ}
    (hf : MemLp f 2 (volume.restrict (openCube 0 (2 * s)))) :
    HasSum (fun n => ‖reflFourierCoeff s f n‖ ^ 2)
      ((8 * s ^ 3)⁻¹ * ∫ x in openCube 0 (2 * s), ‖f x‖ ^ 2) := by
  have hft : MemLp (f ∘ torusToReflBox s) 2 (volume : Measure (UnitAddTorus (Fin 3))) :=
    memLp_comp_torusToReflBox hs hf
  let fLp : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 3))) := hft.toLp (f ∘ torusToReflBox s)
  have hparseval := UnitAddTorus.hasSum_sq_mFourierCoeff fLp
  have hcoeff : ∀ n : Fin 3 → ℤ,
      UnitAddTorus.mFourierCoeff fLp n = reflFourierCoeff s f n := fun n => by
    rw [← mFourierCoeff_comp_torusToReflBox hs hf n]
    unfold UnitAddTorus.mFourierCoeff
    refine integral_congr_ae ?_
    filter_upwards [hft.coeFn_toLp] with z hz
    rw [hz]
  have hint : ∫ z : UnitAddTorus (Fin 3), ‖(fLp : UnitAddTorus (Fin 3) → ℂ) z‖ ^ 2 =
      (8 * s ^ 3)⁻¹ * ∫ x in openCube 0 (2 * s), ‖f x‖ ^ 2 := by
    have h1 : ∫ z : UnitAddTorus (Fin 3), ‖(fLp : UnitAddTorus (Fin 3) → ℂ) z‖ ^ 2 =
        ∫ z : UnitAddTorus (Fin 3), (fun x => ‖f x‖ ^ 2) (torusToReflBox s z) := by
      refine integral_congr_ae ?_
      filter_upwards [hft.coeFn_toLp] with z hz
      rw [hz]; rfl
    have hm2 : AEStronglyMeasurable (fun x => ‖f x‖ ^ 2) (volume.restrict (openCube 0 (2 * s))) :=
      hf.norm.aestronglyMeasurable.pow 2
    rw [h1, integral_torusToReflBox hs hm2, smul_eq_mul]
  simpa only [hcoeff, hint] using hparseval

/-- Summability of `‖reflFourierCoeff s f n‖²` for every `f ∈ L²((-s, s)³)`. -/
lemma summable_norm_sq_reflFourierCoeff {s : ℝ} (hs : 0 < s) {f : Vec3 → ℂ}
    (hf : MemLp f 2 (volume.restrict (openCube 0 (2 * s)))) :
    Summable fun n => ‖reflFourierCoeff s f n‖ ^ 2 :=
  (hasSum_sq_reflFourierCoeff hs hf).summable

/-- Exact Parseval identity `∫_{(-s, s)³} ‖f‖² = 8 s³ ∑' n, ‖f̂_n‖²`. -/
theorem integral_norm_sq_eq_reflFourierCoeff {s : ℝ} (hs : 0 < s) {f : Vec3 → ℂ}
    (hf : MemLp f 2 (volume.restrict (openCube 0 (2 * s)))) :
    ∫ x in openCube 0 (2 * s), ‖f x‖ ^ 2 =
      8 * s ^ 3 * ∑' n, ‖reflFourierCoeff s f n‖ ^ 2 := by
  rw [(hasSum_sq_reflFourierCoeff hs hf).tsum_eq]
  have h8 : (8 * s ^ 3 : ℝ) ≠ 0 := by positivity
  field_simp [h8]

/-- **3D Reflection-Torus Parseval Identity for Inner Products (`L²((-s, s)³)`)**:
`HasSum (fun n => conj(f̂_n) ĝ_n) ((8 s³)⁻¹ ∫_{(-s, s)³} conj(f) g)`. -/
theorem hasSum_prod_reflFourierCoeff {s : ℝ} (hs : 0 < s) {f g : Vec3 → ℂ}
    (hf : MemLp f 2 (volume.restrict (openCube 0 (2 * s))))
    (hg : MemLp g 2 (volume.restrict (openCube 0 (2 * s)))) :
    HasSum (fun n => starRingEnd ℂ (reflFourierCoeff s f n) * reflFourierCoeff s g n)
      (((8 * s ^ 3 : ℝ)⁻¹ : ℂ) * ∫ x in openCube 0 (2 * s), starRingEnd ℂ (f x) * g x) := by
  have hft := memLp_comp_torusToReflBox hs hf
  have hgt := memLp_comp_torusToReflBox hs hg
  let fLp := hft.toLp (f ∘ torusToReflBox s)
  let gLp := hgt.toLp (g ∘ torusToReflBox s)
  have hparseval := UnitAddTorus.hasSum_prod_mFourierCoeff fLp gLp
  have hcf : ∀ n, UnitAddTorus.mFourierCoeff fLp n = reflFourierCoeff s f n := fun n => by
    rw [← mFourierCoeff_comp_torusToReflBox hs hf n]
    unfold UnitAddTorus.mFourierCoeff
    exact integral_congr_ae (hft.coeFn_toLp.mono fun z hz => by dsimp only; rw [hz])
  have hcg : ∀ n, UnitAddTorus.mFourierCoeff gLp n = reflFourierCoeff s g n := fun n => by
    rw [← mFourierCoeff_comp_torusToReflBox hs hg n]
    unfold UnitAddTorus.mFourierCoeff
    exact integral_congr_ae (hgt.coeFn_toLp.mono fun z hz => by dsimp only; rw [hz])
  have hint : ∫ z : UnitAddTorus (Fin 3), starRingEnd ℂ (fLp z) * gLp z =
      ((8 * s ^ 3 : ℝ)⁻¹ : ℂ) * ∫ x in openCube 0 (2 * s), starRingEnd ℂ (f x) * g x := by
    have h1 : ∫ z : UnitAddTorus (Fin 3), starRingEnd ℂ (fLp z) * gLp z =
        ∫ z : UnitAddTorus (Fin 3), (fun x => starRingEnd ℂ (f x) * g x) (torusToReflBox s z) := by
      refine integral_congr_ae ?_
      filter_upwards [hft.coeFn_toLp, hgt.coeFn_toLp] with z h1 h2
      rw [h1, h2]; rfl
    have hm : AEStronglyMeasurable (fun x => starRingEnd ℂ (f x) * g x)
        (volume.restrict (openCube 0 (2 * s))) :=
      (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable).mul
        hg.aestronglyMeasurable
    rw [h1, integral_torusToReflBox hs hm, Complex.real_smul, Complex.ofReal_inv]
  simpa only [hcf, hcg, hint] using hparseval

/-- Exact `L²((-s, s)³)` Fourier projection error identity for any finite mode set `F`:
`∫_{(-s, s)³} ‖(∑_{n ∈ F} e_n f̂_n) - f‖² = ∫_{(-s, s)³} ‖f‖² - 8 s³ ∑_{n ∈ F} ‖f̂_n‖²`. -/
lemma setIntegral_sub_reflFourierSum_norm_sq {s : ℝ} (hs : 0 < s) {f : Vec3 → ℂ}
    (hf : MemLp f 2 (volume.restrict (openCube 0 (2 * s)))) (F : Finset (Fin 3 → ℤ)) :
    ∫ x in openCube 0 (2 * s), ‖(∑ n ∈ F, reflMode s n x * reflFourierCoeff s f n) - f x‖ ^ 2 =
      (∫ x in openCube 0 (2 * s), ‖f x‖ ^ 2) - 8 * s ^ 3 * ∑ n ∈ F, ‖reflFourierCoeff s f n‖ ^ 2 := by
  let S : Vec3 → ℂ := fun x => ∑ n ∈ F, reflMode s n x * reflFourierCoeff s f n
  have hS_cont : Continuous S :=
    continuous_finsetSum F fun n _ => (continuous_reflMode s n).mul continuous_const
  have hsub_box : openCube 0 (2 * s) ⊆ closedBox (fun _ => -s) (fun _ => s) := fun x hx j => by
    have hj := hx j
    change x j ∈ Set.Ioo ((0 : Vec3) j - (2 * s) / 2) ((0 : Vec3) j + (2 * s) / 2) at hj
    simp only [PiLp.zero_apply, zero_sub, zero_add, Set.mem_Ioo] at hj
    exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
  have hS_mem : MemLp S 2 (volume.restrict (openCube 0 (2 * s))) := by
    obtain ⟨M, hM⟩ := (isCompact_closedBox (fun _ : Fin 3 => -s) (fun _ => s)).exists_bound_of_continuousOn
      hS_cont.continuousOn
    have : IsFiniteMeasure (volume.restrict (openCube 0 (2 * s))) :=
      ⟨by simp only [Measure.restrict_apply_univ]; exact volume_openCube_lt_top 0 (2 * s)⟩
    refine MemLp.of_bound hS_cont.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem (measurableSet_openCube 0 (2 * s))] with x hx
    exact hM x (hsub_box hx)
  have hexpand : ∀ x : Vec3, ‖S x - f x‖ ^ 2 =
      ‖S x‖ ^ 2 + ‖f x‖ ^ 2 - 2 * (starRingEnd ℂ (S x) * f x).re := fun x => by
    have h := congrArg Complex.re (show ((‖S x - f x‖ ^ 2 : ℝ) : ℂ) =
        ((‖S x‖ ^ 2 : ℝ) : ℂ) + ((‖f x‖ ^ 2 : ℝ) : ℂ) -
          (starRingEnd ℂ (S x) * f x + starRingEnd ℂ (f x) * S x) by
      rw [Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_pow,
        ← Complex.conj_mul', ← Complex.conj_mul', ← Complex.conj_mul']
      simp only [map_sub]; ring)
    simp only [Complex.ofReal_re, Complex.add_re, Complex.sub_re] at h
    have hconj : (starRingEnd ℂ (f x) * S x).re = (starRingEnd ℂ (S x) * f x).re := by
      have : starRingEnd ℂ (starRingEnd ℂ (S x) * f x) = starRingEnd ℂ (f x) * S x := by
        simp [mul_comm]
      rw [← this, Complex.conj_re]
    linarith
  have hcross_int : IntegrableOn (fun x => starRingEnd ℂ (S x) * f x) (openCube 0 (2 * s)) volume := by
    have hS_conj : MemLp (fun x => starRingEnd ℂ (S x)) 2 (volume.restrict (openCube 0 (2 * s))) :=
      MemLp.of_le_mul hS_mem (Complex.continuous_conj.comp_aestronglyMeasurable hS_mem.aestronglyMeasurable)
        (c := 1) (Eventually.of_forall fun _ => by simp)
    exact hS_conj.integrable_mul hf
  have hcross_val : ∫ x in openCube 0 (2 * s), starRingEnd ℂ (S x) * f x =
      ((8 * s ^ 3 * ∑ n ∈ F, ‖reflFourierCoeff s f n‖ ^ 2 : ℝ) : ℂ) := by
    have hterm_int : ∀ n : Fin 3 → ℤ, IntegrableOn
        (fun x => starRingEnd ℂ (reflFourierCoeff s f n) * (starRingEnd ℂ (reflMode s n x) * f x))
        (openCube 0 (2 * s)) volume := fun n => by
      have he_mem : MemLp (fun x => starRingEnd ℂ (reflMode s n x)) 2 (volume.restrict (openCube 0 (2 * s))) := by
        have : IsFiniteMeasure (volume.restrict (openCube 0 (2 * s))) :=
          ⟨by simp only [Measure.restrict_apply_univ]; exact volume_openCube_lt_top 0 (2 * s)⟩
        exact MemLp.of_bound (Complex.continuous_conj.comp (continuous_reflMode s n)).aestronglyMeasurable 1
          (Eventually.of_forall fun x => by simp [norm_reflMode])
      exact (he_mem.integrable_mul hf).const_mul _
    have hpt : (fun x => starRingEnd ℂ (S x) * f x) =
        fun x => ∑ n ∈ F, starRingEnd ℂ (reflFourierCoeff s f n) * (starRingEnd ℂ (reflMode s n x) * f x) := by
      ext x
      simp only [S, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => by rw [map_mul]; ring
    rw [hpt, integral_finsetSum F fun n _ => hterm_int n]
    have h8 : ((8 * s ^ 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
    have hterm : ∀ n ∈ F, ∫ x in openCube 0 (2 * s),
          starRingEnd ℂ (reflFourierCoeff s f n) * (starRingEnd ℂ (reflMode s n x) * f x) =
        ((8 * s ^ 3 : ℝ) : ℂ) * ((‖reflFourierCoeff s f n‖ ^ 2 : ℝ) : ℂ) := fun n _ => by
      rw [integral_const_mul]
      have hfc : ∫ x in openCube 0 (2 * s), starRingEnd ℂ (reflMode s n x) * f x =
          ((8 * s ^ 3 : ℝ) : ℂ) * reflFourierCoeff s f n := by
        unfold reflFourierCoeff
        rw [← mul_assoc, mul_inv_cancel₀ h8, one_mul]
      rw [hfc, Complex.ofReal_pow, ← Complex.conj_mul']
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    push_cast; rfl
  have hre_cross : ∫ x in openCube 0 (2 * s), (starRingEnd ℂ (S x) * f x).re =
      8 * s ^ 3 * ∑ n ∈ F, ‖reflFourierCoeff s f n‖ ^ 2 := by
    have hcomm := Complex.reCLM.integral_comp_comm hcross_int
    change ∫ x in openCube 0 (2 * s), (starRingEnd ℂ (S x) * f x).re =
      (∫ x in openCube 0 (2 * s), starRingEnd ℂ (S x) * f x).re at hcomm
    rw [hcomm, hcross_val, Complex.ofReal_re]
  change ∫ x in openCube 0 (2 * s), ‖S x - f x‖ ^ 2 = _
  simp_rw [hexpand]
  have hsum_int : Integrable (fun x => ‖S x‖ ^ 2 + ‖f x‖ ^ 2) (volume.restrict (openCube 0 (2 * s))) :=
    hS_mem.norm.integrable_sq.add hf.norm.integrable_sq
  have hre_int : Integrable (fun x => 2 * (starRingEnd ℂ (S x) * f x).re) (volume.restrict (openCube 0 (2 * s))) :=
    (Complex.reCLM.integrable_comp hcross_int).const_mul 2
  rw [integral_sub hsum_int hre_int,
    integral_add hS_mem.norm.integrable_sq hf.norm.integrable_sq,
    integral_const_mul, hre_cross,
    setIntegral_symmCube_scalarFourierSum_norm_sq hs F (reflFourierCoeff s f)]
  ring

/-- `L²((-s, s)³)` convergence of cubic Fourier partial sums `intBox3 N` to `f`. -/
theorem tendsto_reflFourierSum_scalar_L2 {s : ℝ} (hs : 0 < s) {f : Vec3 → ℂ}
    (hf : MemLp f 2 (volume.restrict (openCube 0 (2 * s)))) :
    Tendsto (fun N : ℕ => ∫ x in openCube 0 (2 * s),
        ‖(∑ n ∈ intBox3 N, reflMode s n x * reflFourierCoeff s f n) - f x‖ ^ 2)
      atTop (𝓝 0) := by
  have hsum_tend : Tendsto (fun N : ℕ => ∑ n ∈ intBox3 N, ‖reflFourierCoeff s f n‖ ^ 2)
      atTop (𝓝 (∑' n, ‖reflFourierCoeff s f n‖ ^ 2)) := by
    have hsumm := summable_norm_sq_reflFourierCoeff hs hf
    have hmono : Monotone fun N : ℕ => ∑ n ∈ intBox3 N, ‖reflFourierCoeff s f n‖ ^ 2 :=
      fun m n hmn => Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk => mem_intBox3_iff.2 ((mem_intBox3_iff.1 hk).trans hmn))
        (fun _ _ _ => sq_nonneg _)
    have hle : ∀ N, ∑ n ∈ intBox3 N, ‖reflFourierCoeff s f n‖ ^ 2 ≤ ∑' n, ‖reflFourierCoeff s f n‖ ^ 2 :=
      fun N => hsumm.sum_le_tsum (intBox3 N) fun _ _ => sq_nonneg _
    have hbdd : BddAbove (Set.range fun N : ℕ => ∑ n ∈ intBox3 N, ‖reflFourierCoeff s f n‖ ^ 2) :=
      ⟨∑' n, ‖reflFourierCoeff s f n‖ ^ 2, by rintro _ ⟨N, rfl⟩; exact hle N⟩
    have hsup : ⨆ N : ℕ, ∑ n ∈ intBox3 N, ‖reflFourierCoeff s f n‖ ^ 2 =
        ∑' n, ‖reflFourierCoeff s f n‖ ^ 2 := by
      refine le_antisymm (ciSup_le hle) (hsumm.tsum_le_of_sum_le fun F => ?_)
      let N := F.sup intLinfNorm3
      exact (Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk => mem_intBox3_iff.2 (Finset.le_sup (f := intLinfNorm3) hk))
        (fun _ _ _ => sq_nonneg _)).trans (le_ciSup hbdd N)
    rw [← hsup]
    exact tendsto_atTop_ciSup hmono hbdd
  have hlim : Tendsto (fun N : ℕ =>
      (∫ x in openCube 0 (2 * s), ‖f x‖ ^ 2) - 8 * s ^ 3 * ∑ n ∈ intBox3 N, ‖reflFourierCoeff s f n‖ ^ 2)
      atTop (𝓝 ((∫ x in openCube 0 (2 * s), ‖f x‖ ^ 2) - 8 * s ^ 3 * ∑' n, ‖reflFourierCoeff s f n‖ ^ 2)) :=
    tendsto_const_nhds.sub (hsum_tend.const_mul (8 * s ^ 3))
  have hzero : (∫ x in openCube 0 (2 * s), ‖f x‖ ^ 2) - 8 * s ^ 3 * ∑' n, ‖reflFourierCoeff s f n‖ ^ 2 = 0 := by
    rw [integral_norm_sq_eq_reflFourierCoeff hs hf, sub_self]
  rw [hzero] at hlim
  exact hlim.congr fun N => (setIntegral_sub_reflFourierSum_norm_sq hs hf (intBox3 N)).symm

/-- Vector Parseval summability on `(-s, s)³`. -/
lemma summable_norm_sq_reflFourierCoeffVec {s : ℝ} (hs : 0 < s) {F : Vec3 → Vec3C}
    (hF : MemLp F 2 (volume.restrict (openCube 0 (2 * s)))) :
    Summable fun n => ‖reflFourierCoeffVec s F n‖ ^ 2 := by
  have hc : ∀ c : Fin 3, Summable fun n => ‖reflFourierCoeff s (fun x => F x c) n‖ ^ 2 := fun c =>
    summable_norm_sq_reflFourierCoeff hs ((EuclideanSpace.proj (𝕜 := ℂ) c).comp_memLp' hF)
  have hsum : Summable fun n => ∑ c : Fin 3, ‖reflFourierCoeff s (fun x => F x c) n‖ ^ 2 := by
    have h3 := ((hc 0).add (hc 1)).add (hc 2)
    exact h3.congr fun n => by rw [Fin.sum_univ_three]
  refine hsum.congr fun n => ?_
  rw [norm_sq_vecC]; rfl

/-- Exact vector Parseval identity on `(-s, s)³`:
`∫_{(-s, s)³} ‖F‖² = 8 s³ ∑' n, ‖F̂_n‖²`. -/
theorem integral_norm_sq_eq_reflFourierCoeffVec {s : ℝ} (hs : 0 < s) {F : Vec3 → Vec3C}
    (hF : MemLp F 2 (volume.restrict (openCube 0 (2 * s)))) :
    ∫ x in openCube 0 (2 * s), ‖F x‖ ^ 2 =
      8 * s ^ 3 * ∑' n, ‖reflFourierCoeffVec s F n‖ ^ 2 := by
  have hc_mem : ∀ c : Fin 3, MemLp (fun x => F x c) 2 (volume.restrict (openCube 0 (2 * s))) :=
    fun c => (EuclideanSpace.proj (𝕜 := ℂ) c).comp_memLp' hF
  have hpt : (fun x => ‖F x‖ ^ 2) = fun x => ∑ c : Fin 3, ‖F x c‖ ^ 2 := by
    ext x; rw [norm_sq_vecC]
  rw [hpt, integral_finsetSum Finset.univ fun c _ => (hc_mem c).norm.integrable_sq]
  simp_rw [integral_norm_sq_eq_reflFourierCoeff hs (hc_mem _), ← Finset.mul_sum]
  congr 1
  rw [← Summable.tsum_finsetSum fun c _ => summable_norm_sq_reflFourierCoeff hs (hc_mem c)]
  refine tsum_congr fun n => ?_
  rw [norm_sq_vecC]; rfl

/-- Hermitian symmetry of `reflFourierCoeffVec` for real-valued vector fields (`im = 0`). -/
lemma reflFourierCoeffVec_neg_of_real (s : ℝ) {F : Vec3 → Vec3C}
    (hreal : ∀ x : Vec3, ∀ c : Fin 3, (F x c).im = 0) (n : Fin 3 → ℤ) :
    reflFourierCoeffVec s F (-n) = conjVec3C (reflFourierCoeffVec s F n) := by
  ext c
  simp only [reflFourierCoeffVec_apply, conjVec3C_apply, reflFourierCoeff, map_mul,
    map_inv₀, Complex.conj_ofReal]
  congr 1
  rw [← integral_conj]
  refine setIntegral_congr_fun (measurableSet_openCube 0 (2 * s)) fun x _ => ?_
  have hFc : starRingEnd ℂ (F x c) = F x c := Complex.conj_eq_iff_im.2 (hreal x c)
  rw [map_mul, Complex.conj_conj, hFc, ← reflMode_neg_conj, neg_neg]

end ReflectionTorusParseval

/-! ### Section 2: `i`-Axial Scalar Reflection, `qInvAxial`, Spectral Gap, and Variational CS -/

section AxialQuadraticForm

private lemma measurable_int_floor : Measurable (Int.floor : ℝ → ℤ) := by
  intro S _
  have hS : (Int.floor : ℝ → ℤ) ⁻¹' S = ⋃ n ∈ S, Set.Ico (n : ℝ) ((n : ℝ) + 1) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_Ico]
    exact ⟨fun hx => ⟨⌊x⌋, hx, Int.floor_le x, Int.lt_floor_add_one x⟩,
      fun ⟨n, hn, h1, h2⟩ => by rwa [Int.floor_eq_iff.mpr ⟨h1, h2⟩]⟩
  rw [hS]
  exact MeasurableSet.biUnion S.to_countable fun _ _ => measurableSet_Ico

private lemma measurable_foldCubeSign (s : ℝ) : Measurable (foldCubeSign s) := by
  unfold foldCubeSign
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_Ici.preimage ((measurable_id.div_const s).sub
    (measurable_const.mul ((measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp
      (measurable_int_floor.comp (((measurable_id.div_const s).add measurable_const).div_const 2)))))

private lemma norm_sq_L2_eq_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {μ : Measure Vec3} (f : Lp E 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h1 : ‖f‖ ^ 2 = (⟪f, f⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) f).symm
  rw [h1, L2.inner_def]
  change Complex.reCLM (∫ a, ⟪f a, f a⟫_ℂ ∂μ) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner f f)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (f x)

/-- Component `i` of the axial (`ℛ*`) reflection of a scalar field `v : Q_s → ℂ` onto `(-s, s)³`:
even in coordinate `i` and odd in the two coordinates `j ≠ i`. -/
noncomputable def reflAxialScalar (s : ℝ) (i : Fin 3) (v : Vec3 → ℂ) (x : Vec3) : ℂ :=
  ((foldCubeSign s (x 0) * foldCubeSign s (x 1) * foldCubeSign s (x 2) * foldCubeSign s (x i) : ℝ) : ℂ) *
    v (foldCubeVec s x)

lemma reflAxial_apply_eq_reflAxialScalar (s : ℝ) (B : Vec3 → Vec3C) (i : Fin 3) (x : Vec3) :
    reflAxial s B x i = reflAxialScalar s i (fun y => B y i) x := rfl

lemma reflAxialScalar_reflSignVec {s : ℝ} (hs : 0 < s) (i : Fin 3) (v : Vec3 → ℂ)
    (σ : SignTriple) {x : Vec3} (hx : x ∈ openOriginCube s) :
    reflAxialScalar s i v (reflSignVec σ x) =
      ((signDet σ * signVal (σ i) : ℝ) : ℂ) * v x := by
  simp only [reflAxialScalar, foldCubeSign_reflSignVec hs σ hx, foldCubeVec_reflSignVec hs σ hx,
    signDet]

lemma norm_reflAxialScalar (s : ℝ) (i : Fin 3) (v : Vec3 → ℂ) (x : Vec3) :
    ‖reflAxialScalar s i v x‖ = ‖v (foldCubeVec s x)‖ := by
  unfold reflAxialScalar
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
  have habs : ∀ t : ℝ, |foldCubeSign s t| = 1 := fun t => by
    unfold foldCubeSign; split_ifs <;> norm_num
  simp [habs]

lemma memLp_reflAxialScalar {s : ℝ} (hs : 0 < s) (i : Fin 3) {v : Vec3 → ℂ}
    (hv : MemLp v 2 (volume.restrict (openOriginCube s))) :
    MemLp (reflAxialScalar s i v) 2 (volume.restrict (openCube 0 (2 * s))) := by
  rw [← reflTorusBox_eq_openCube]
  have hU_sub : (⋃ σ : SignTriple, octantBox s σ) ⊆ reflTorusBox s :=
    iUnion_subset fun σ => octantBox_subset_reflTorusBox hs σ
  have hdiff_null : volume (reflTorusBox s \ ⋃ σ : SignTriple, octantBox s σ) = 0 := by
    have hsub_hyp : (reflTorusBox s \ ⋃ σ : SignTriple, octantBox s σ) ⊆
        ⋃ k : Fin 3, {x : Vec3 | x k = 0} := by
      intro x ⟨hxT, hxNotU⟩
      by_contra hnone
      simp only [mem_iUnion, mem_ofPred_eq, not_exists] at hnone
      let σ : SignTriple := fun j => decide (0 < x j)
      have hxσ : x ∈ octantBox s σ := fun j => by
        have hTj := hxT j
        have hne0 := hnone j
        dsimp only [σ]
        by_cases hpos : 0 < x j
        · simp only [decide_eq_true hpos, ↓reduceIte, mem_Ioo]; exact ⟨hpos, hTj.2⟩
        · have hneg : x j < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne0
          simp only [decide_eq_false hpos, Bool.false_eq_true, ↓reduceIte, mem_Ioo]
          exact ⟨hTj.1, hneg⟩
      exact hxNotU (mem_iUnion.mpr ⟨σ, hxσ⟩)
    exact measure_mono_null hsub_hyp (measure_iUnion_null_iff.mpr fun k => volume_hyperplane_eq_zero k 0)
  have hae : ∀ᵐ x ∂volume.restrict (reflTorusBox s), x ∈ ⋃ σ : SignTriple, octantBox s σ := by
    rw [ae_restrict_iff' (measurableSet_reflTorusBox s), ae_iff]
    have hsub : {x | ¬ (x ∈ reflTorusBox s → x ∈ ⋃ σ : SignTriple, octantBox s σ)} =
        reflTorusBox s \ ⋃ σ : SignTriple, octantBox s σ := by
      ext x; simp [not_imp]
    rw [hsub]; exact hdiff_null
  have hv_comp : ∀ σ : SignTriple,
      MemLp (fun x => ((signDet σ * signVal (σ i) : ℝ) : ℂ) * v (reflSignVec σ x)) 2
        (volume.restrict (octantBox s σ)) := fun σ => by
    have hmp := measurePreserving_reflSignVec σ
    have heq_set : octantBox s σ = reflSignVec σ ⁻¹' openOriginCube s := by
      ext x
      have h1 := Set.ext_iff.mp (reflSignVec_preimage_octantBox (s := s) σ) (reflSignVec σ x)
      simp only [mem_preimage, reflSignVec_involutive] at h1
      exact h1
    have h1 : MemLp (v ∘ reflSignVec σ) 2 (volume.restrict (reflSignVec σ ⁻¹' openOriginCube s)) := by
      have hmp_res : MeasurePreserving (reflSignVec σ)
          (volume.restrict (reflSignVec σ ⁻¹' openOriginCube s))
          (volume.restrict (openOriginCube s)) :=
        hmp.restrict_preimage_emb (reflSignMeasEquiv σ).measurableEmbedding (openOriginCube s)
      exact hv.comp_measurePreserving hmp_res
    rw [← heq_set] at h1
    exact h1.const_mul _
  have hsum_mem : MemLp (fun x => ∑ σ : SignTriple,
      (octantBox s σ).indicator (fun y => ((signDet σ * signVal (σ i) : ℝ) : ℂ) * v (reflSignVec σ y)) x)
      2 (volume.restrict (reflTorusBox s)) := by
    refine memLp_finsetSum Finset.univ fun σ _ => ?_
    rw [memLp_indicator_iff_restrict (measurableSet_octantBox s σ).nullMeasurableSet,
      Measure.restrict_restrict_of_subset (octantBox_subset_reflTorusBox hs σ)]
    exact hv_comp σ
  refine hsum_mem.ae_eq ?_
  filter_upwards [hae] with x hxU
  rcases mem_iUnion.mp hxU with ⟨σ₀, hxσ₀⟩
  rw [Finset.sum_eq_single σ₀]
  · rw [Set.indicator_of_mem hxσ₀]
    have hxQ : reflSignVec σ₀ x ∈ openOriginCube s := by
      have h1 := Set.ext_iff.mp (reflSignVec_preimage_octantBox (s := s) σ₀) (reflSignVec σ₀ x)
      simp only [mem_preimage, reflSignVec_involutive] at h1
      exact h1.mp hxσ₀
    have hval := reflAxialScalar_reflSignVec hs i v σ₀ hxQ
    rw [reflSignVec_involutive] at hval
    exact hval.symm
  · intro σ _ hne
    have hnot : x ∉ octantBox s σ := Set.disjoint_left.mp (pairwise_disjoint_octantBox s hne.symm) hxσ₀
    exact Set.indicator_of_notMem hnot _
  · intro h; exact (h (Finset.mem_univ σ₀)).elim

/-- Exact 8-fold `L²` norm identity for `reflAxialScalar s i v`. -/
lemma integral_reflAxialScalar_norm_sq {s : ℝ} (hs : 0 < s) (i : Fin 3) {v : Vec3 → ℂ}
    (hv : MemLp v 2 (volume.restrict (openOriginCube s))) :
    ∫ x in openCube 0 (2 * s), ‖reflAxialScalar s i v x‖ ^ 2 =
      8 * ∫ x in openOriginCube s, ‖v x‖ ^ 2 := by
  rw [← reflTorusBox_eq_openCube]
  have hint : IntegrableOn (fun x => ‖reflAxialScalar s i v x‖ ^ 2) (reflTorusBox s) volume := by
    rw [reflTorusBox_eq_openCube]
    exact (memLp_reflAxialScalar hs i hv).norm.integrable_sq
  have heven : ∀ σ : SignTriple, ∀ x ∈ openOriginCube s,
      ‖reflAxialScalar s i v (reflSignVec σ x)‖ ^ 2 = ‖reflAxialScalar s i v x‖ ^ 2 := fun σ x hx => by
    rw [norm_reflAxialScalar, norm_reflAxialScalar, foldCubeVec_reflSignVec hs σ hx]
    have h1 := foldCubeVec_reflSignVec hs (fun _ => true) hx
    have hx' : foldCubeVec s x = x := by simpa [reflSignVec] using h1
    rw [hx']
  have h8 := setIntegral_reflTorusBox_eq_eight_mul hs hint heven
  rw [smul_eq_mul] at h8
  rw [h8]
  congr 1
  refine setIntegral_congr_fun (measurableSet_openBox _ _) fun x hx => ?_
  rw [norm_reflAxialScalar]
  have h1 := foldCubeVec_reflSignVec hs (fun _ => true) hx
  have hx' : foldCubeVec s x = x := by simpa [reflSignVec] using h1
  rw [hx']

/-- Vanishing of `reflAxialScalar` Fourier coefficients on Dirichlet planes `n j = 0` (`j ≠ i`). -/
lemma reflFourierCoeff_reflAxialScalar_eq_zero_of_coord_zero {s : ℝ} (hs : 0 < s)
    {i j : Fin 3} (hji : j ≠ i) {v : Vec3 → ℂ}
    (_hv : MemLp v 2 (volume.restrict (openOriginCube s))) {n : Fin 3 → ℤ} (hnj : n j = 0) :
    reflFourierCoeff s (reflAxialScalar s i v) n = 0 := by
  let τ : SignTriple := fun k => decide (k ≠ j)
  have hτ_det : signDet τ = -1 := by
    unfold signDet
    fin_cases j <;> simp [τ, signVal]
  have hτ_i : signVal (τ i) = 1 := by
    have : τ i = true := by simp [τ, hji.symm]
    rw [this, signVal_true]
  -- Change of variables `y = reflSignVec τ x` flips the sign of `reflAxialScalar s i v`
  -- while leaving `reflMode s n` invariant since `n j = 0`.
  have hneg : ∫ x in openCube 0 (2 * s), starRingEnd ℂ (reflMode s n x) * reflAxialScalar s i v x =
      -(∫ x in openCube 0 (2 * s), starRingEnd ℂ (reflMode s n x) * reflAxialScalar s i v x) := by
    have hmp := measurePreserving_reflSignVec τ
    have hpre : reflSignVec τ ⁻¹' reflTorusBox s = reflTorusBox s := by
      ext x
      simp only [mem_preimage, reflTorusBox, openBox, mem_ofPred_eq, mem_Ioo, reflSignVec_apply]
      refine forall_congr' fun k => ?_
      cases τ k
      · simp only [signVal_false, neg_one_mul]; constructor <;> intro h <;> constructor <;> linarith
      · simp only [signVal_true, one_mul]
    rw [← reflTorusBox_eq_openCube]
    have hpull := hmp.setIntegral_preimage_emb (reflSignMeasEquiv τ).measurableEmbedding
      (fun y => starRingEnd ℂ (reflMode s n y) * reflAxialScalar s i v y) (reflTorusBox s)
    rw [hpre] at hpull
    conv_lhs => rw [← hpull]
    rw [← integral_neg]
    -- Both sides agree on every octant `octantBox s σ` (whose union is a.e. `reflTorusBox s`).
    have hU_sub : (⋃ σ : SignTriple, octantBox s σ) ⊆ reflTorusBox s :=
      iUnion_subset fun σ => octantBox_subset_reflTorusBox hs σ
    have hdiff_null : volume (reflTorusBox s \ ⋃ σ : SignTriple, octantBox s σ) = 0 := by
      have hsub_hyp : (reflTorusBox s \ ⋃ σ : SignTriple, octantBox s σ) ⊆
          ⋃ k : Fin 3, {x : Vec3 | x k = 0} := by
        intro x ⟨hxT, hxNotU⟩
        by_contra hnone
        simp only [mem_iUnion, mem_ofPred_eq, not_exists] at hnone
        let σ : SignTriple := fun k => decide (0 < x k)
        have hxσ : x ∈ octantBox s σ := fun k => by
          have hTk := hxT k
          have hne0 := hnone k
          dsimp only [σ]
          by_cases hpos : 0 < x k
          · simp only [decide_eq_true hpos, ↓reduceIte, mem_Ioo]; exact ⟨hpos, hTk.2⟩
          · have hneg' : x k < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne0
            simp only [decide_eq_false hpos, Bool.false_eq_true, ↓reduceIte, mem_Ioo]
            exact ⟨hTk.1, hneg'⟩
        exact hxNotU (mem_iUnion.mpr ⟨σ, hxσ⟩)
      exact measure_mono_null hsub_hyp (measure_iUnion_null_iff.mpr fun k => volume_hyperplane_eq_zero k 0)
    have hae : ∀ᵐ x ∂volume.restrict (reflTorusBox s), x ∈ ⋃ σ : SignTriple, octantBox s σ := by
      rw [ae_restrict_iff' (measurableSet_reflTorusBox s), ae_iff]
      have hsub : {x | ¬ (x ∈ reflTorusBox s → x ∈ ⋃ σ : SignTriple, octantBox s σ)} =
          reflTorusBox s \ ⋃ σ : SignTriple, octantBox s σ := by
        ext x; simp [not_imp]
      rw [hsub]; exact hdiff_null
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hxU
    rcases mem_iUnion.mp hxU with ⟨σ, hxσ⟩
    have hxQ : reflSignVec σ x ∈ openOriginCube s := by
      have h1 := Set.ext_iff.mp (reflSignVec_preimage_octantBox (s := s) σ) (reflSignVec σ x)
      simp only [mem_preimage, reflSignVec_involutive] at h1
      exact h1.mp hxσ
    have hmode : reflMode s n (reflSignVec τ x) = reflMode s n x := by
      unfold reflMode
      congr 2
      rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial, reflWaveVec_apply, reflSignVec_apply]
      have hterm : ∀ k : Fin 3, (signVal (τ k) * x k) * (Real.pi / s * (n k : ℝ)) =
          x k * (Real.pi / s * (n k : ℝ)) := fun k => by
        by_cases hkj : k = j
        · subst hkj; simp [hnj]
        · have : τ k = true := by simp [τ, hkj]
          rw [this, signVal_true, one_mul]
      rw [hterm 0, hterm 1, hterm 2]
    have hax : reflAxialScalar s i v (reflSignVec τ x) = -reflAxialScalar s i v x := by
      have h1 := reflAxialScalar_reflSignVec hs i v σ hxQ
      rw [reflSignVec_involutive] at h1
      have h2 := reflAxialScalar_reflSignVec hs i v (signMul τ σ) hxQ
      rw [← reflSignVec_comp, reflSignVec_involutive] at h2
      rw [h2, h1, signDet_signMul, signVal_signMul, hτ_det, hτ_i]
      push_cast; ring
    rw [hmode, hax]; ring
  unfold reflFourierCoeff
  have hz : ∫ x in openCube 0 (2 * s), starRingEnd ℂ (reflMode s n x) * reflAxialScalar s i v x = 0 := by
    have h2 : (2 : ℂ) * ∫ x in openCube 0 (2 * s), starRingEnd ℂ (reflMode s n x) * reflAxialScalar s i v x = 0 := by
      linear_combination hneg
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  rw [hz, mul_zero]

/-- On the support of `reflFourierCoeff s (reflAxialScalar s i v)`, at least two coordinates of `n`
are nonzero, giving the exact spectral gap `2 ≤ intSqNorm3 n` and `2 (π / s)² ≤ ‖k_n‖²`. -/
lemma two_le_intSqNorm3_of_reflAxialScalar_ne_zero {s : ℝ} (hs : 0 < s) (i : Fin 3)
    {v : Vec3 → ℂ} (hv : MemLp v 2 (volume.restrict (openOriginCube s)))
    {n : Fin 3 → ℤ} (hne : reflFourierCoeff s (reflAxialScalar s i v) n ≠ 0) :
    2 ≤ intSqNorm3 n ∧ 2 * (Real.pi / s) ^ 2 ≤ ‖reflWaveVec s n‖ ^ 2 := by
  have hnz : ∀ j : Fin 3, j ≠ i → n j ≠ 0 := fun j hji h0 =>
    hne (reflFourierCoeff_reflAxialScalar_eq_zero_of_coord_zero hs hji hv h0)
  have hsq1 : ∀ j : Fin 3, j ≠ i → (1 : ℝ) ≤ (n j : ℝ) ^ 2 := fun j hji => by
    have hne' : n j ≠ 0 := hnz j hji
    have h1 : (1 : ℤ) ≤ (n j) ^ 2 := by
      have : 1 ≤ |n j| := Int.one_le_abs hne'
      nlinarith [sq_abs (n j)]
    exact_mod_cast h1
  have h2 : 2 ≤ intSqNorm3 n := by
    unfold intSqNorm3
    fin_cases i
    · linarith [sq_nonneg (n 0 : ℝ), hsq1 1 (by decide), hsq1 2 (by decide)]
    · linarith [sq_nonneg (n 1 : ℝ), hsq1 0 (by decide), hsq1 2 (by decide)]
    · linarith [sq_nonneg (n 2 : ℝ), hsq1 0 (by decide), hsq1 1 (by decide)]
  refine ⟨h2, ?_⟩
  rw [norm_sq_reflWaveVec]
  nlinarith [sq_nonneg (Real.pi / s)]

/-- The inverse mixed-Laplacian quadratic form `⟨v, L_i⁻¹ v⟩_{L²(Q_s)}` defined spectrally on the
reflection torus: `qInvAxial s i v := s³ ∑'_{n ≠ 0} ‖ṽ̂_n‖² / ‖k_n‖²`. -/
noncomputable def qInvAxial (s : ℝ) (i : Fin 3) (v : Vec3 → ℂ) : ℝ :=
  s ^ 3 * ∑' n : Fin 3 → ℤ,
    if n = 0 then 0 else ‖reflFourierCoeff s (reflAxialScalar s i v) n‖ ^ 2 / ‖reflWaveVec s n‖ ^ 2

lemma qInvAxial_nonneg {s : ℝ} (hs : 0 < s) (i : Fin 3) (v : Vec3 → ℂ) :
    0 ≤ qInvAxial s i v := by
  unfold qInvAxial
  refine mul_nonneg (pow_nonneg hs.le 3) (tsum_nonneg fun n => ?_)
  split_ifs
  · exact le_rfl
  · positivity

lemma summable_qInvAxial_term {s : ℝ} (hs : 0 < s) (i : Fin 3) {v : Vec3 → ℂ}
    (hv : MemLp v 2 (volume.restrict (openOriginCube s))) :
    Summable fun n : Fin 3 → ℤ =>
      if n = 0 then (0 : ℝ)
      else ‖reflFourierCoeff s (reflAxialScalar s i v) n‖ ^ 2 / ‖reflWaveVec s n‖ ^ 2 := by
  have hsumm := summable_norm_sq_reflFourierCoeff hs (memLp_reflAxialScalar hs i hv)
  refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_)
    (hsumm.mul_left (s ^ 2 / (2 * Real.pi ^ 2)))
  by_cases hn0 : n = 0
  · simp only [hn0, ↓reduceIte]; positivity
  · simp only [hn0, ↓reduceIte]
    by_cases hcz : reflFourierCoeff s (reflAxialScalar s i v) n = 0
    · simp only [hcz, norm_zero, zero_pow two_ne_zero, zero_div, mul_zero, le_rfl]
    · have hgap := (two_le_intSqNorm3_of_reflAxialScalar_ne_zero hs i hv hcz).2
      have hpos : 0 < 2 * (Real.pi / s) ^ 2 := by positivity
      have hinv : (‖reflWaveVec s n‖ ^ 2)⁻¹ ≤ (2 * (Real.pi / s) ^ 2)⁻¹ :=
        inv_anti₀ hpos hgap
      have hinv_eq : (2 * (Real.pi / s) ^ 2)⁻¹ = s ^ 2 / (2 * Real.pi ^ 2) := by
        field_simp [hs.ne', Real.pi_pos.ne']
      rw [div_eq_inv_mul, ← hinv_eq]
      exact mul_le_mul_of_nonneg_right hinv (sq_nonneg _)

/-- **Exact Spectral Gap Bound (`L_i ≥ 2 π² / s²`)**:
`qInvAxial s i v ≤ (s² / (2 π²)) * ∫_{Q_s} ‖v‖²`. -/
theorem qInvAxial_le_spectral_gap {s : ℝ} (hs : 0 < s) (i : Fin 3) {v : Vec3 → ℂ}
    (hv : MemLp v 2 (volume.restrict (openOriginCube s))) :
    qInvAxial s i v ≤ (s ^ 2 / (2 * Real.pi ^ 2)) * ∫ x in openOriginCube s, ‖v x‖ ^ 2 := by
  have hv_ax := memLp_reflAxialScalar hs i hv
  have hsumm := summable_norm_sq_reflFourierCoeff hs hv_ax
  have hterm_le : ∀ n : Fin 3 → ℤ,
      (if n = 0 then (0 : ℝ)
        else ‖reflFourierCoeff s (reflAxialScalar s i v) n‖ ^ 2 / ‖reflWaveVec s n‖ ^ 2) ≤
      (s ^ 2 / (2 * Real.pi ^ 2)) * ‖reflFourierCoeff s (reflAxialScalar s i v) n‖ ^ 2 := fun n => by
    by_cases hn0 : n = 0
    · simp only [hn0, ↓reduceIte]; positivity
    · simp only [hn0, ↓reduceIte]
      by_cases hcz : reflFourierCoeff s (reflAxialScalar s i v) n = 0
      · simp only [hcz, norm_zero, zero_pow two_ne_zero, zero_div, mul_zero, le_rfl]
      · have hgap := (two_le_intSqNorm3_of_reflAxialScalar_ne_zero hs i hv hcz).2
        have hinv : (‖reflWaveVec s n‖ ^ 2)⁻¹ ≤ s ^ 2 / (2 * Real.pi ^ 2) := by
          have h1 := inv_anti₀ (by positivity : 0 < 2 * (Real.pi / s) ^ 2) hgap
          have h2 : (2 * (Real.pi / s) ^ 2)⁻¹ = s ^ 2 / (2 * Real.pi ^ 2) := by
            field_simp [hs.ne', Real.pi_pos.ne']
          rwa [h2] at h1
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
  have htsum_le := (summable_qInvAxial_term hs i hv).tsum_le_tsum hterm_le
    (hsumm.mul_left (s ^ 2 / (2 * Real.pi ^ 2)))
  rw [tsum_mul_left] at htsum_le
  have hparse := integral_norm_sq_eq_reflFourierCoeff hs hv_ax
  rw [integral_reflAxialScalar_norm_sq hs i hv] at hparse
  have hs3 : s ^ 3 * ∑' n, ‖reflFourierCoeff s (reflAxialScalar s i v) n‖ ^ 2 =
      ∫ x in openOriginCube s, ‖v x‖ ^ 2 := by linarith
  unfold qInvAxial
  calc s ^ 3 * ∑' n, (if n = 0 then (0 : ℝ)
          else ‖reflFourierCoeff s (reflAxialScalar s i v) n‖ ^ 2 / ‖reflWaveVec s n‖ ^ 2)
      ≤ s ^ 3 * ((s ^ 2 / (2 * Real.pi ^ 2)) * ∑' n, ‖reflFourierCoeff s (reflAxialScalar s i v) n‖ ^ 2) :=
        mul_le_mul_of_nonneg_left htsum_le (pow_nonneg hs.le 3)
    _ = (s ^ 2 / (2 * Real.pi ^ 2)) * (s ^ 3 * ∑' n, ‖reflFourierCoeff s (reflAxialScalar s i v) n‖ ^ 2) := by ring
    _ = (s ^ 2 / (2 * Real.pi ^ 2)) * ∫ x in openOriginCube s, ‖v x‖ ^ 2 := by rw [hs3]

/-- Helper: linearity of `reflFourierCoeff s (reflAxialScalar s i ·)` on `L²(Q_s)`. -/
private lemma reflFourierCoeff_reflAxialScalar_sub {s : ℝ} (hs : 0 < s) (i : Fin 3)
    {u v : Vec3 → ℂ} (hu : MemLp u 2 (volume.restrict (openOriginCube s)))
    (hv : MemLp v 2 (volume.restrict (openOriginCube s))) (n : Fin 3 → ℤ) :
    reflFourierCoeff s (reflAxialScalar s i (fun x => u x - v x)) n =
      reflFourierCoeff s (reflAxialScalar s i u) n -
        reflFourierCoeff s (reflAxialScalar s i v) n := by
  have : IsFiniteMeasure (volume.restrict (openCube 0 (2 * s))) :=
    ⟨by simp only [Measure.restrict_apply_univ]; exact volume_openCube_lt_top 0 (2 * s)⟩
  have he_mem : MemLp (fun x => starRingEnd ℂ (reflMode s n x)) 2 (volume.restrict (openCube 0 (2 * s))) :=
    MemLp.of_bound (Complex.continuous_conj.comp (continuous_reflMode s n)).aestronglyMeasurable 1
      (Eventually.of_forall fun x => by simp [norm_reflMode])
  have hi1 : Integrable (fun x => starRingEnd ℂ (reflMode s n x) * reflAxialScalar s i u x)
      (volume.restrict (openCube 0 (2 * s))) :=
    he_mem.integrable_mul (memLp_reflAxialScalar hs i hu)
  have hi2 : Integrable (fun x => starRingEnd ℂ (reflMode s n x) * reflAxialScalar s i v x)
      (volume.restrict (openCube 0 (2 * s))) :=
    he_mem.integrable_mul (memLp_reflAxialScalar hs i hv)
  unfold reflFourierCoeff
  rw [← mul_sub, ← integral_sub hi1 hi2]
  congr 1
  refine setIntegral_congr_fun (measurableSet_openCube 0 (2 * s)) fun x _ => ?_
  unfold reflAxialScalar; ring

/-- **Minkowski / Triangle Inequality in `L_i^{-1/2}` Norm for Vector Fields**:
`√(∑_i qInvAxial s i (P i)) ≤ √(∑_i qInvAxial s i (W i)) + (s / (√2 π)) √(∑_i ∫_{Q_s} ‖W i - P i‖²)`. -/
theorem qInvAxial_sub_sqrt_le {s : ℝ} (hs : 0 < s)
    {W P : Fin 3 → Vec3 → ℂ}
    (hW : ∀ i, MemLp (W i) 2 (volume.restrict (openOriginCube s)))
    (hP : ∀ i, MemLp (P i) 2 (volume.restrict (openOriginCube s))) :
    Real.sqrt (∑ i : Fin 3, qInvAxial s i (P i)) ≤
      Real.sqrt (∑ i : Fin 3, qInvAxial s i (W i)) +
        (s / (Real.sqrt 2 * Real.pi)) *
          Real.sqrt (∑ i : Fin 3, ∫ x in openOriginCube s, ‖W i x - P i x‖ ^ 2) := by
  -- First show `√(∑_i qInv(P_i)) ≤ √(∑_i qInv(W_i)) + √(∑_i qInv(W_i - P_i))` by `ℓ²` Minkowski.
  let Q1 := ∑ i : Fin 3, qInvAxial s i (W i)
  let Q2 := ∑ i : Fin 3, qInvAxial s i (fun x => W i x - P i x)
  let QP := ∑ i : Fin 3, qInvAxial s i (P i)
  have hQ1_nn : 0 ≤ Q1 := Finset.sum_nonneg fun i _ => qInvAxial_nonneg hs i (W i)
  have hQ2_nn : 0 ≤ Q2 := Finset.sum_nonneg fun i _ => qInvAxial_nonneg hs i _
  have hQP_nn : 0 ≤ QP := Finset.sum_nonneg fun i _ => qInvAxial_nonneg hs i (P i)
  have htri_sq : QP ≤ (Real.sqrt Q1 + Real.sqrt Q2) ^ 2 := by
    by_cases h1 : Q1 = 0
    · have hW0 : ∀ i n, n ≠ 0 → reflFourierCoeff s (reflAxialScalar s i (W i)) n = 0 := by
        intro i n hn
        have hi0 : qInvAxial s i (W i) = 0 :=
          le_antisymm ((Finset.single_le_sum (fun j _ => qInvAxial_nonneg hs j (W j)) (Finset.mem_univ i)).trans_eq h1)
            (qInvAxial_nonneg hs i (W i))
        have htsum0 : ∑' m : Fin 3 → ℤ,
            (if m = 0 then (0 : ℝ) else ‖reflFourierCoeff s (reflAxialScalar s i (W i)) m‖ ^ 2 / ‖reflWaveVec s m‖ ^ 2) = 0 := by
          unfold qInvAxial at hi0
          exact (mul_eq_zero.mp hi0).resolve_left (pow_pos hs 3).ne'
        have hterm0 : (if n = 0 then (0 : ℝ) else ‖reflFourierCoeff s (reflAxialScalar s i (W i)) n‖ ^ 2 / ‖reflWaveVec s n‖ ^ 2) = 0 := by
          have hle := (summable_qInvAxial_term hs i (hW i)).le_tsum n (fun m _ => by split_ifs <;> positivity)
          linarith [show (0 : ℝ) ≤ if n = 0 then 0 else ‖reflFourierCoeff s (reflAxialScalar s i (W i)) n‖ ^ 2 / ‖reflWaveVec s n‖ ^ 2 by split_ifs <;> positivity]
        simp only [hn, ↓reduceIte] at hterm0
        have hkn_pos : 0 < ‖reflWaveVec s n‖ ^ 2 := by
          rw [norm_sq_reflWaveVec]
          have hsq : 0 < intSqNorm3 n := by
            have := one_le_intNormSq_of_ne_zero hn
            have heq : intSqNorm3 n = intNormSq n := by unfold intSqNorm3 intNormSq; rw [Fin.sum_univ_three]
            linarith
          positivity
        have hnorm0 : ‖reflFourierCoeff s (reflAxialScalar s i (W i)) n‖ ^ 2 = 0 :=
          (div_eq_zero_iff.mp hterm0).resolve_right hkn_pos.ne'
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
      have hQP_eq : QP = Q2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold qInvAxial
        congr 1
        refine tsum_congr fun n => ?_
        by_cases hn : n = 0
        · simp [hn]
        · simp only [hn, ↓reduceIte, reflFourierCoeff_reflAxialScalar_sub hs i (hW i) (hP i),
            hW0 i n hn, zero_sub, norm_neg]
      rw [h1, Real.sqrt_zero, zero_add, Real.sq_sqrt hQ2_nn, hQP_eq]
    · by_cases h2 : Q2 = 0
      · have hD0 : ∀ i n, n ≠ 0 → reflFourierCoeff s (reflAxialScalar s i (fun x => W i x - P i x)) n = 0 := by
          intro i n hn
          have hi0 : qInvAxial s i (fun x => W i x - P i x) = 0 :=
            le_antisymm
              ((Finset.single_le_sum (f := fun j : Fin 3 => qInvAxial s j (fun x => W j x - P j x))
                (fun j _ => qInvAxial_nonneg hs j _) (Finset.mem_univ i)).trans_eq h2)
              (qInvAxial_nonneg hs i _)
          have htsum0 : ∑' m : Fin 3 → ℤ,
              (if m = 0 then (0 : ℝ) else ‖reflFourierCoeff s (reflAxialScalar s i (fun x => W i x - P i x)) m‖ ^ 2 / ‖reflWaveVec s m‖ ^ 2) = 0 := by
            unfold qInvAxial at hi0
            exact (mul_eq_zero.mp hi0).resolve_left (pow_pos hs 3).ne'
          have hterm0 : (if n = 0 then (0 : ℝ) else ‖reflFourierCoeff s (reflAxialScalar s i (fun x => W i x - P i x)) n‖ ^ 2 / ‖reflWaveVec s n‖ ^ 2) = 0 := by
            have hsumm : Summable fun m : Fin 3 → ℤ =>
                if m = 0 then (0 : ℝ) else ‖reflFourierCoeff s (reflAxialScalar s i (fun x => W i x - P i x)) m‖ ^ 2 / ‖reflWaveVec s m‖ ^ 2 :=
              summable_qInvAxial_term hs i ((hW i).sub (hP i))
            have hle := hsumm.le_tsum n (fun m _ => by split_ifs <;> positivity)
            linarith [show (0 : ℝ) ≤ if n = 0 then 0 else ‖reflFourierCoeff s (reflAxialScalar s i (fun x => W i x - P i x)) n‖ ^ 2 / ‖reflWaveVec s n‖ ^ 2 by split_ifs <;> positivity]
          simp only [hn, ↓reduceIte] at hterm0
          have hkn_pos : 0 < ‖reflWaveVec s n‖ ^ 2 := by
            rw [norm_sq_reflWaveVec]
            have hsq : 0 < intSqNorm3 n := by
              have := one_le_intNormSq_of_ne_zero hn
              have heq : intSqNorm3 n = intNormSq n := by unfold intSqNorm3 intNormSq; rw [Fin.sum_univ_three]
              linarith
            positivity
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hterm0).resolve_right hkn_pos.ne'))
        have hQP_eq : QP = Q1 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          unfold qInvAxial; congr 1
          refine tsum_congr fun n => ?_
          by_cases hn : n = 0
          · simp [hn]
          · have hsub := reflFourierCoeff_reflAxialScalar_sub hs i (hW i) (hP i) n
            rw [hD0 i n hn] at hsub
            have heq : reflFourierCoeff s (reflAxialScalar s i (P i)) n =
                reflFourierCoeff s (reflAxialScalar s i (W i)) n := (sub_eq_zero.mp hsub.symm).symm
            simp only [hn, ↓reduceIte, heq]
        rw [h2, Real.sqrt_zero, add_zero, Real.sq_sqrt hQ1_nn, hQP_eq]
      · -- Both `Q1 > 0` and `Q2 > 0`: use Young's inequality `(a + b)² ≤ (1 + t) a² + (1 + t⁻¹) b²` with `t = √Q2 / √Q1`!
        have hQ1_pos : 0 < Q1 := lt_of_le_of_ne hQ1_nn (Ne.symm h1)
        have hQ2_pos : 0 < Q2 := lt_of_le_of_ne hQ2_nn (Ne.symm h2)
        set t : ℝ := Real.sqrt Q2 / Real.sqrt Q1
        have ht_pos : 0 < t := div_pos (Real.sqrt_pos.mpr hQ2_pos) (Real.sqrt_pos.mpr hQ1_pos)
        have hpt : ∀ i : Fin 3, qInvAxial s i (P i) ≤
            (1 + t) * qInvAxial s i (W i) + (1 + t⁻¹) * qInvAxial s i (fun x => W i x - P i x) := fun i => by
          have hs1 := summable_qInvAxial_term hs i (hW i)
          have hs2 : Summable fun n : Fin 3 → ℤ =>
              if n = 0 then (0 : ℝ) else ‖reflFourierCoeff s (reflAxialScalar s i (fun x => W i x - P i x)) n‖ ^ 2 / ‖reflWaveVec s n‖ ^ 2 :=
            summable_qInvAxial_term hs i ((hW i).sub (hP i))
          have hsP := summable_qInvAxial_term hs i (hP i)
          have hle_n : ∀ n : Fin 3 → ℤ,
              (if n = 0 then (0 : ℝ) else ‖reflFourierCoeff s (reflAxialScalar s i (P i)) n‖ ^ 2 / ‖reflWaveVec s n‖ ^ 2) ≤
              (1 + t) * (if n = 0 then (0 : ℝ) else ‖reflFourierCoeff s (reflAxialScalar s i (W i)) n‖ ^ 2 / ‖reflWaveVec s n‖ ^ 2) +
              (1 + t⁻¹) * (if n = 0 then (0 : ℝ) else ‖reflFourierCoeff s (reflAxialScalar s i (fun x => W i x - P i x)) n‖ ^ 2 / ‖reflWaveVec s n‖ ^ 2) := fun n => by
            by_cases hn : n = 0
            · simp [hn]
            · simp only [hn, ↓reduceIte]
              have hPeq : reflFourierCoeff s (reflAxialScalar s i (P i)) n =
                  reflFourierCoeff s (reflAxialScalar s i (W i)) n -
                    reflFourierCoeff s (reflAxialScalar s i (fun x => W i x - P i x)) n := by
                rw [reflFourierCoeff_reflAxialScalar_sub hs i (hW i) (hP i)]; ring
              have htri : ‖reflFourierCoeff s (reflAxialScalar s i (P i)) n‖ ≤
                  ‖reflFourierCoeff s (reflAxialScalar s i (W i)) n‖ +
                    ‖reflFourierCoeff s (reflAxialScalar s i (fun x => W i x - P i x)) n‖ := by
                rw [hPeq]; exact norm_sub_le _ _
              have hsq : ‖reflFourierCoeff s (reflAxialScalar s i (P i)) n‖ ^ 2 ≤
                  (1 + t) * ‖reflFourierCoeff s (reflAxialScalar s i (W i)) n‖ ^ 2 +
                    (1 + t⁻¹) * ‖reflFourierCoeff s (reflAxialScalar s i (fun x => W i x - P i x)) n‖ ^ 2 := by
                have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
                have hy : 0 ≤ (Real.sqrt t * ‖reflFourierCoeff s (reflAxialScalar s i (W i)) n‖ -
                    (Real.sqrt t)⁻¹ * ‖reflFourierCoeff s (reflAxialScalar s i (fun x => W i x - P i x)) n‖) ^ 2 :=
                  sq_nonneg _
                have hst : Real.sqrt t * (Real.sqrt t)⁻¹ = 1 :=
                  mul_inv_cancel₀ (Real.sqrt_pos.mpr ht_pos).ne'
                have hst2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht_pos.le
                have hst3 : ((Real.sqrt t)⁻¹) ^ 2 = t⁻¹ := by rw [inv_pow, hst2]
                nlinarith [sq_nonneg ‖reflFourierCoeff s (reflAxialScalar s i (W i)) n‖,
                  sq_nonneg ‖reflFourierCoeff s (reflAxialScalar s i (fun x => W i x - P i x)) n‖]
              have hkn_nn : 0 ≤ ‖reflWaveVec s n‖ ^ 2 := sq_nonneg _
              rw [mul_div_assoc', mul_div_assoc', ← add_div]
              exact div_le_div_of_nonneg_right hsq hkn_nn
          have htsum := hsP.tsum_le_tsum hle_n ((hs1.mul_left (1 + t)).add (hs2.mul_left (1 + t⁻¹)))
          have hadd : (∑' n, ((1 + t) * (if n = 0 then (0 : ℝ) else
                  ‖reflFourierCoeff s (reflAxialScalar s i (W i)) n‖ ^ 2 / ‖reflWaveVec s n‖ ^ 2) +
                (1 + t⁻¹) * (if n = 0 then (0 : ℝ) else
                  ‖reflFourierCoeff s (reflAxialScalar s i (fun x => W i x - P i x)) n‖ ^ 2 / ‖reflWaveVec s n‖ ^ 2))) =
              (1 + t) * (∑' n, if n = 0 then (0 : ℝ) else
                  ‖reflFourierCoeff s (reflAxialScalar s i (W i)) n‖ ^ 2 / ‖reflWaveVec s n‖ ^ 2) +
              (1 + t⁻¹) * (∑' n, if n = 0 then (0 : ℝ) else
                  ‖reflFourierCoeff s (reflAxialScalar s i (fun x => W i x - P i x)) n‖ ^ 2 / ‖reflWaveVec s n‖ ^ 2) := by
            rw [Summable.tsum_add (hs1.mul_left _) (hs2.mul_left _), tsum_mul_left, tsum_mul_left]
          rw [hadd] at htsum
          unfold qInvAxial
          have := mul_le_mul_of_nonneg_left htsum (pow_nonneg hs.le 3)
          linarith
        have hsum_le : QP ≤ (1 + t) * Q1 + (1 + t⁻¹) * Q2 := by
          calc QP ≤ ∑ i : Fin 3, ((1 + t) * qInvAxial s i (W i) +
                (1 + t⁻¹) * qInvAxial s i (fun x => W i x - P i x)) := Finset.sum_le_sum fun i _ => hpt i
            _ = (1 + t) * Q1 + (1 + t⁻¹) * Q2 := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have heq_rhs : (1 + t) * Q1 + (1 + t⁻¹) * Q2 = (Real.sqrt Q1 + Real.sqrt Q2) ^ 2 := by
          set s1 : ℝ := Real.sqrt Q1
          set s2 : ℝ := Real.sqrt Q2
          have hs1 : s1 ≠ 0 := (Real.sqrt_pos.mpr hQ1_pos).ne'
          have hs2 : s2 ≠ 0 := (Real.sqrt_pos.mpr hQ2_pos).ne'
          have hq1 : Q1 = s1 ^ 2 := (Real.sq_sqrt hQ1_nn).symm
          have hq2 : Q2 = s2 ^ 2 := (Real.sq_sqrt hQ2_nn).symm
          have ht_eq : t = s2 / s1 := rfl
          rw [ht_eq, hq1, hq2]
          field_simp [hs1, hs2]
          ring
        linarith
  have htri : Real.sqrt QP ≤ Real.sqrt Q1 + Real.sqrt Q2 := by
    have hrt := Real.sqrt_le_sqrt htri_sq
    rwa [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at hrt
  have hQ2_le : Q2 ≤ (s ^ 2 / (2 * Real.pi ^ 2)) *
      ∑ i : Fin 3, ∫ x in openOriginCube s, ‖W i x - P i x‖ ^ 2 := by
    calc Q2 ≤ ∑ i : Fin 3, (s ^ 2 / (2 * Real.pi ^ 2)) *
            ∫ x in openOriginCube s, ‖W i x - P i x‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => qInvAxial_le_spectral_gap hs i ((hW i).sub (hP i))
      _ = (s ^ 2 / (2 * Real.pi ^ 2)) *
            ∑ i : Fin 3, ∫ x in openOriginCube s, ‖W i x - P i x‖ ^ 2 := by rw [← Finset.mul_sum]
  have hQ2_sqrt : Real.sqrt Q2 ≤ (s / (Real.sqrt 2 * Real.pi)) *
      Real.sqrt (∑ i : Fin 3, ∫ x in openOriginCube s, ‖W i x - P i x‖ ^ 2) := by
    have hrt := Real.sqrt_le_sqrt hQ2_le
    rw [Real.sqrt_mul (by positivity)] at hrt
    have hconst : Real.sqrt (s ^ 2 / (2 * Real.pi ^ 2)) = s / (Real.sqrt 2 * Real.pi) := by
      rw [Real.sqrt_div (sq_nonneg s), Real.sqrt_sq hs.le, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq Real.pi_pos.le]
    rwa [hconst] at hrt
  linarith

/-- Helper: 1D Fourier integration by parts on `(-s, s)` for an **even** reflection of `f ∈ C¹(ℝ; ℝ)`
(`f̃(t) = f(|t|)` on `(-s, s)`), whose derivative `g(t) = sign(t) f'(|t|)` satisfies
`∫_{-s}^s e^{-i (π/s) m t} g(t) dt = i (π/s) m ∫_{-s}^s e^{-i (π/s) m t} f̃(t) dt`
with zero boundary terms at `0` and `±s`. -/
private lemma intervalIntegral_ibp_even_refl {s : ℝ} (hs : 0 < s) (m : ℤ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    (∫ t in (-s)..0, Complex.exp (-Complex.I * ((Real.pi / s * (m : ℝ) * t : ℝ) : ℂ)) *
        (-((deriv f (-t) : ℝ) : ℂ))) +
    (∫ t in (0 : ℝ)..s, Complex.exp (-Complex.I * ((Real.pi / s * (m : ℝ) * t : ℝ) : ℂ)) *
        ((deriv f t : ℝ) : ℂ)) =
      Complex.I * ((Real.pi / s * (m : ℝ) : ℝ) : ℂ) *
        ((∫ t in (-s)..0, Complex.exp (-Complex.I * ((Real.pi / s * (m : ℝ) * t : ℝ) : ℂ)) *
            (f (-t) : ℂ)) +
         (∫ t in (0 : ℝ)..s, Complex.exp (-Complex.I * ((Real.pi / s * (m : ℝ) * t : ℝ) : ℂ)) *
            (f t : ℂ))) := by
  set freq : ℂ := ((Real.pi / s * (m : ℝ) : ℝ) : ℂ)
  let E : ℝ → ℂ := fun t => Complex.exp (-Complex.I * (freq * (t : ℂ)))
  have hE_eq : ∀ t : ℝ, Complex.exp (-Complex.I * ((Real.pi / s * (m : ℝ) * t : ℝ) : ℂ)) = E t := fun t => by
    simp only [E, freq, Complex.ofReal_mul]
  simp_rw [hE_eq]
  have hE_deriv : ∀ t : ℝ, HasDerivAt E (-Complex.I * freq * E t) t := fun t => by
    have h1 : HasDerivAt (fun r : ℝ => -Complex.I * (freq * (r : ℂ))) (-Complex.I * freq) t := by
      have h0 : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      simpa using (h0.const_mul freq).const_mul (-Complex.I)
    simpa only [E, mul_comm] using h1.cexp
  have hf_cont : Continuous f := hf.continuous
  have hdf_cont : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hE_cont : Continuous E :=
    Complex.continuous_exp.comp (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal))
  -- Right half `(0, s)` via FTC on `E(t) * f(t)`.
  have hR_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) s,
      HasDerivAt (fun r => E r * (f r : ℂ))
        ((-Complex.I * freq * E t) * (f t : ℂ) + E t * ((deriv f t : ℝ) : ℂ)) t := fun t _ => by
    have hdf : HasDerivAt (fun r => (f r : ℂ)) ((deriv f t : ℝ) : ℂ) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hf.differentiable (by norm_num) t).hasDerivAt
    exact (hE_deriv t).mul hdf
  have hR1 : IntervalIntegrable (fun t => (-Complex.I * freq * E t) * (f t : ℂ)) volume 0 s :=
    ((continuous_const.mul hE_cont).mul (Complex.continuous_ofReal.comp hf_cont)).intervalIntegrable _ _
  have hR2 : IntervalIntegrable (fun t => E t * ((deriv f t : ℝ) : ℂ)) volume 0 s :=
    (hE_cont.mul (Complex.continuous_ofReal.comp hdf_cont)).intervalIntegrable _ _
  have hR := intervalIntegral.integral_eq_sub_of_hasDerivAt hR_deriv (hR1.add hR2)
  rw [intervalIntegral.integral_add hR1 hR2] at hR
  -- Left half `(-s, 0)` via FTC on `E(t) * f(-t)`.
  have hL_deriv : ∀ t ∈ Set.uIcc (-s) 0,
      HasDerivAt (fun r => E r * (f (-r) : ℂ))
        ((-Complex.I * freq * E t) * (f (-t) : ℂ) + E t * (-((deriv f (-t) : ℝ) : ℂ))) t := fun t _ => by
    have hfn : HasDerivAt (fun r => (f (-r) : ℂ)) (-((deriv f (-t) : ℝ) : ℂ)) t := by
      have h1 : HasDerivAt (fun r : ℝ => f (-r)) (-deriv f (-t)) t := by
        have hcomp := (hf.differentiable (by norm_num) (-t)).hasDerivAt.comp t (hasDerivAt_neg t)
        simpa only [Function.comp_def, mul_neg, mul_one] using hcomp
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_neg] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1
    exact (hE_deriv t).mul hfn
  have hL1 : IntervalIntegrable (fun t => (-Complex.I * freq * E t) * (f (-t) : ℂ)) volume (-s) 0 :=
    ((continuous_const.mul hE_cont).mul (Complex.continuous_ofReal.comp (hf_cont.comp continuous_neg))).intervalIntegrable _ _
  have hL2 : IntervalIntegrable (fun t => E t * (-((deriv f (-t) : ℝ) : ℂ))) volume (-s) 0 :=
    (hE_cont.mul (Complex.continuous_ofReal.comp (hdf_cont.comp continuous_neg)).neg).intervalIntegrable _ _
  have hL := intervalIntegral.integral_eq_sub_of_hasDerivAt hL_deriv (hL1.add hL2)
  rw [intervalIntegral.integral_add hL1 hL2] at hL
  -- Periodicity `E s = E (-s)` cancels the `±s` boundary terms!
  have hEs : E s = E (-s) := by
    simp only [E, freq]
    have hdiff : -Complex.I * (((Real.pi / s * (m : ℝ) : ℝ) : ℂ) * (s : ℂ)) =
        -Complex.I * (((Real.pi / s * (m : ℝ) : ℝ) : ℂ) * ((-s : ℝ) : ℂ)) +
          ((-m : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_intCast,
        Int.cast_neg]
      field_simp [hsc]; ring
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hL1_eq : ∫ t in (-s)..0, (-Complex.I * freq * E t) * (f (-t) : ℂ) =
      (-Complex.I * freq) * ∫ t in (-s)..0, E t * (f (-t) : ℂ) := by
    have : (fun t => (-Complex.I * freq * E t) * (f (-t) : ℂ)) =
        fun t => (-Complex.I * freq) * (E t * (f (-t) : ℂ)) := by ext t; ring
    rw [this, intervalIntegral.integral_const_mul]
  have hR1_eq : ∫ t in (0 : ℝ)..s, (-Complex.I * freq * E t) * (f t : ℂ) =
      (-Complex.I * freq) * ∫ t in (0 : ℝ)..s, E t * (f t : ℂ) := by
    have : (fun t => (-Complex.I * freq * E t) * (f t : ℂ)) =
        fun t => (-Complex.I * freq) * (E t * (f t : ℂ)) := by ext t; ring
    rw [this, intervalIntegral.integral_const_mul]
  rw [hL1_eq, neg_zero, neg_neg] at hL
  rw [hR1_eq, hEs] at hR
  linear_combination hL + hR

/-- Helper: 1D Fourier integration by parts on `(-s, s)` for an **odd** reflection of `f ∈ C¹(ℝ; ℝ)`
vanishing at `0` and `s` (`f̃(t) = sign(t) f(|t|)` on `(-s, s)`), whose derivative `g(t) = f'(|t|)`
satisfies `∫_{-s}^s e^{-i (π/s) m t} g(t) dt = i (π/s) m ∫_{-s}^s e^{-i (π/s) m t} f̃(t) dt`. -/
private lemma intervalIntegral_ibp_odd_refl {s : ℝ} (_hs : 0 < s) (m : ℤ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hf0 : f 0 = 0) (hfs : f s = 0) :
    (∫ t in (-s)..0, Complex.exp (-Complex.I * ((Real.pi / s * (m : ℝ) * t : ℝ) : ℂ)) *
        ((deriv f (-t) : ℝ) : ℂ)) +
    (∫ t in (0 : ℝ)..s, Complex.exp (-Complex.I * ((Real.pi / s * (m : ℝ) * t : ℝ) : ℂ)) *
        ((deriv f t : ℝ) : ℂ)) =
      Complex.I * ((Real.pi / s * (m : ℝ) : ℝ) : ℂ) *
        ((∫ t in (-s)..0, Complex.exp (-Complex.I * ((Real.pi / s * (m : ℝ) * t : ℝ) : ℂ)) *
            (-(f (-t) : ℂ))) +
         (∫ t in (0 : ℝ)..s, Complex.exp (-Complex.I * ((Real.pi / s * (m : ℝ) * t : ℝ) : ℂ)) *
            (f t : ℂ))) := by
  set freq : ℂ := ((Real.pi / s * (m : ℝ) : ℝ) : ℂ)
  let E : ℝ → ℂ := fun t => Complex.exp (-Complex.I * (freq * (t : ℂ)))
  have hE_eq : ∀ t : ℝ, Complex.exp (-Complex.I * ((Real.pi / s * (m : ℝ) * t : ℝ) : ℂ)) = E t := fun t => by
    simp only [E, freq, Complex.ofReal_mul]
  simp_rw [hE_eq]
  have hE_deriv : ∀ t : ℝ, HasDerivAt E (-Complex.I * freq * E t) t := fun t => by
    have h1 : HasDerivAt (fun r : ℝ => -Complex.I * (freq * (r : ℂ))) (-Complex.I * freq) t := by
      have h0 : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      simpa using (h0.const_mul freq).const_mul (-Complex.I)
    simpa only [E, mul_comm] using h1.cexp
  have hf_cont : Continuous f := hf.continuous
  have hdf_cont : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hE_cont : Continuous E :=
    Complex.continuous_exp.comp (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal))
  have hR_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) s,
      HasDerivAt (fun r => E r * (f r : ℂ))
        ((-Complex.I * freq * E t) * (f t : ℂ) + E t * ((deriv f t : ℝ) : ℂ)) t := fun t _ => by
    have hdf : HasDerivAt (fun r => (f r : ℂ)) ((deriv f t : ℝ) : ℂ) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hf.differentiable (by norm_num) t).hasDerivAt
    exact (hE_deriv t).mul hdf
  have hR1 : IntervalIntegrable (fun t => (-Complex.I * freq * E t) * (f t : ℂ)) volume 0 s :=
    ((continuous_const.mul hE_cont).mul (Complex.continuous_ofReal.comp hf_cont)).intervalIntegrable _ _
  have hR2 : IntervalIntegrable (fun t => E t * ((deriv f t : ℝ) : ℂ)) volume 0 s :=
    (hE_cont.mul (Complex.continuous_ofReal.comp hdf_cont)).intervalIntegrable _ _
  have hR := intervalIntegral.integral_eq_sub_of_hasDerivAt hR_deriv (hR1.add hR2)
  rw [intervalIntegral.integral_add hR1 hR2] at hR
  have hL_deriv : ∀ t ∈ Set.uIcc (-s) 0,
      HasDerivAt (fun r => E r * (-(f (-r) : ℂ)))
        ((-Complex.I * freq * E t) * (-(f (-t) : ℂ)) + E t * ((deriv f (-t) : ℝ) : ℂ)) t := fun t _ => by
    have hfn : HasDerivAt (fun r => -(f (-r) : ℂ)) ((deriv f (-t) : ℝ) : ℂ) t := by
      have h1 : HasDerivAt (fun r : ℝ => -f (-r)) (deriv f (-t)) t := by
        have hcomp := ((hf.differentiable (by norm_num) (-t)).hasDerivAt.comp t (hasDerivAt_neg t)).fun_neg
        simpa only [Function.comp_def, mul_neg, mul_one, neg_neg] using hcomp
      have h2 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_neg] using h2
    exact (hE_deriv t).mul hfn
  have hL1 : IntervalIntegrable (fun t => (-Complex.I * freq * E t) * (-(f (-t) : ℂ))) volume (-s) 0 :=
    ((continuous_const.mul hE_cont).mul (Complex.continuous_ofReal.comp (hf_cont.comp continuous_neg)).neg).intervalIntegrable _ _
  have hL2 : IntervalIntegrable (fun t => E t * ((deriv f (-t) : ℝ) : ℂ)) volume (-s) 0 :=
    (hE_cont.mul (Complex.continuous_ofReal.comp (hdf_cont.comp continuous_neg))).intervalIntegrable _ _
  have hL := intervalIntegral.integral_eq_sub_of_hasDerivAt hL_deriv (hL1.add hL2)
  rw [intervalIntegral.integral_add hL1 hL2] at hL
  have hL1_eq : ∫ t in (-s)..0, (-Complex.I * freq * E t) * (-(f (-t) : ℂ)) =
      (-Complex.I * freq) * ∫ t in (-s)..0, E t * (-(f (-t) : ℂ)) := by
    have : (fun t => (-Complex.I * freq * E t) * (-(f (-t) : ℂ))) =
        fun t => (-Complex.I * freq) * (E t * (-(f (-t) : ℂ))) := by ext t; ring
    rw [this, intervalIntegral.integral_const_mul]
  have hR1_eq : ∫ t in (0 : ℝ)..s, (-Complex.I * freq * E t) * (f t : ℂ) =
      (-Complex.I * freq) * ∫ t in (0 : ℝ)..s, E t * (f t : ℂ) := by
    have : (fun t => (-Complex.I * freq * E t) * (f t : ℂ)) =
        fun t => (-Complex.I * freq) * (E t * (f t : ℂ)) := by ext t; ring
    rw [this, intervalIntegral.integral_const_mul]
  rw [hL1_eq, neg_zero, neg_neg, hf0, hfs] at hL
  rw [hR1_eq, hf0, hfs] at hR
  simp only [Complex.ofReal_zero, neg_zero, mul_zero, sub_self] at hL hR
  linear_combination hL + hR

/-- **Variational Cauchy–Schwarz Duality for `qInvAxial` (`NonConcentrationH` hypothesis `hCS`)**:
For any `P ∈ L²(Q_s; ℝ)` and any real `w ∈ C¹(ℝ³; ℝ)` vanishing on the four Dirichlet faces
`x_j ∈ {0, s}` (`j ≠ i`),
`(∫_{Q_s} P(x) w(x))² ≤ qInvAxial s i P * ∑_k ∫_{Q_s} (∂_k w(x))²`. -/
theorem qInvAxial_cauchy_schwarz_dirichlet {s : ℝ} (hs : 0 < s) (i : Fin 3)
    {P : Vec3 → ℝ} (hP : MemLp (fun x => (P x : ℂ)) 2 (volume.restrict (openOriginCube s)))
    {w : Vec3 → ℝ} (hw : ContDiff ℝ 1 w)
    (hvanish : ∀ j : Fin 3, j ≠ i → ∀ x : Vec3, (x j = 0 ∨ x j = s) → w x = 0) :
    (∫ x in openOriginCube s, P x * w x) ^ 2 ≤
      qInvAxial s i (fun x => (P x : ℂ)) *
        ∑ k : Fin 3, ∫ x in openOriginCube s, (fderiv ℝ w x (stdBasis k)) ^ 2 := by
  let wC : Vec3 → ℂ := fun x => (w x : ℂ)
  let PC : Vec3 → ℂ := fun x => (P x : ℂ)
  have hclQ : IsCompact (closure (openOriginCube s)) := by
    have hsub : openOriginCube s ⊆ closedBox (fun _ : Fin 3 => (0 : ℝ)) (fun _ : Fin 3 => s) :=
      fun x hx j => ⟨(hx j).1.le, (hx j).2.le⟩
    exact (isCompact_closedBox _ _).of_isClosed_subset isClosed_closure
      (closure_minimal hsub (isClosed_closedBox _ _))
  have hwC_mem : MemLp wC 2 (volume.restrict (openOriginCube s)) := by
    obtain ⟨M, hM⟩ := hclQ.exists_bound_of_continuousOn (Complex.continuous_ofReal.comp hw.continuous).continuousOn
    have : IsFiniteMeasure (volume.restrict (openOriginCube s)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact volume_openOriginCube_lt_top s⟩
    exact MemLp.of_bound (Complex.continuous_ofReal.comp hw.continuous).aestronglyMeasurable M
      (ae_restrict_of_forall_mem (measurableSet_openBox _ _) fun x hx => hM x (subset_closure hx))
  let Ptilde : Vec3 → ℂ := reflAxialScalar s i PC
  let wtilde : Vec3 → ℂ := reflAxialScalar s i wC
  have hPt_mem : MemLp Ptilde 2 (volume.restrict (openCube 0 (2 * s))) :=
    memLp_reflAxialScalar hs i hP
  have hwt_mem : MemLp wtilde 2 (volume.restrict (openCube 0 (2 * s))) :=
    memLp_reflAxialScalar hs i hwC_mem
  -- Define octant-reflected `k`-th partial derivative `gk` of `wtilde`:
  -- `gk(J_σ x) = det(σ) * σ_i * σ_k * (∂_k w)(x)`.
  let gk : Fin 3 → Vec3 → ℂ := fun k x =>
    ((foldCubeSign s (x 0) * foldCubeSign s (x 1) * foldCubeSign s (x 2) *
        foldCubeSign s (x i) * foldCubeSign s (x k) : ℝ) : ℂ) *
      (fderiv ℝ w (foldCubeVec s x) (stdBasis k) : ℂ)
  have hgk_mem : ∀ k : Fin 3, MemLp (gk k) 2 (volume.restrict (openCube 0 (2 * s))) := fun k => by
    have hdk_cont : Continuous (fun x => (fderiv ℝ w x (stdBasis k) : ℂ)) :=
      Complex.continuous_ofReal.comp ((hw.continuous_fderiv (by norm_num)).clm_apply continuous_const)
    have hdk_mem : MemLp (fun x => (fderiv ℝ w x (stdBasis k) : ℂ)) 2 (volume.restrict (openOriginCube s)) := by
      obtain ⟨M, hM⟩ := hclQ.exists_bound_of_continuousOn hdk_cont.continuousOn
      have : IsFiniteMeasure (volume.restrict (openOriginCube s)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact volume_openOriginCube_lt_top s⟩
      exact MemLp.of_bound hdk_cont.aestronglyMeasurable M
        (ae_restrict_of_forall_mem (measurableSet_openBox _ _) fun x hx => hM x (subset_closure hx))
    have hax := memLp_reflAxialScalar hs i hdk_mem
    have hmult : gk k = fun x => ((foldCubeSign s (x k) : ℝ) : ℂ) *
        reflAxialScalar s i (fun y => (fderiv ℝ w y (stdBasis k) : ℂ)) x := by
      ext x; unfold gk reflAxialScalar; push_cast; ring
    rw [hmult]
    have hm_sign : Measurable (fun x : Vec3 => ((foldCubeSign s (x k) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        ((measurable_foldCubeSign s).comp (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable)
    refine MemLp.of_le_mul hax
      (hm_sign.aestronglyMeasurable.mul hax.aestronglyMeasurable) (c := 1)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, one_mul]
    have habs : |foldCubeSign s (x k)| = 1 := by unfold foldCubeSign; split_ifs <;> norm_num
    rw [habs, one_mul]
  -- Step 1: exact 8-fold `L²` norm of `gk k` equals `8 ∫_{Q_s} (∂_k w)²`.
  have hgk_L2 : ∀ k : Fin 3,
      ∫ x in openCube 0 (2 * s), ‖gk k x‖ ^ 2 =
        8 * ∫ x in openOriginCube s, (fderiv ℝ w x (stdBasis k)) ^ 2 := fun k => by
    have hnorm : ∀ x : Vec3, ‖gk k x‖ ^ 2 =
        ‖reflAxialScalar s i (fun y => (fderiv ℝ w y (stdBasis k) : ℂ)) x‖ ^ 2 := fun x => by
      unfold gk reflAxialScalar
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, foldCubeSign_sq]
      ring
    simp_rw [hnorm]
    have hdk_cont : Continuous (fun x => (fderiv ℝ w x (stdBasis k) : ℂ)) :=
      Complex.continuous_ofReal.comp ((hw.continuous_fderiv (by norm_num)).clm_apply continuous_const)
    have hdk_mem : MemLp (fun x => (fderiv ℝ w x (stdBasis k) : ℂ)) 2 (volume.restrict (openOriginCube s)) := by
      obtain ⟨M, hM⟩ := hclQ.exists_bound_of_continuousOn hdk_cont.continuousOn
      have : IsFiniteMeasure (volume.restrict (openOriginCube s)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact volume_openOriginCube_lt_top s⟩
      exact MemLp.of_bound hdk_cont.aestronglyMeasurable M
        (ae_restrict_of_forall_mem (measurableSet_openBox _ _) fun x hx => hM x (subset_closure hx))
    rw [integral_reflAxialScalar_norm_sq hs i hdk_mem]
    congr 1
    refine setIntegral_congr_fun (measurableSet_openBox _ _) fun x _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  -- Step 2: Fourier multiplier identity `reflFourierCoeff s (gk k) n = i k_{n,k} reflFourierCoeff s wtilde n`.
  have hgk_coeff : ∀ (k : Fin 3) (n : Fin 3 → ℤ),
      reflFourierCoeff s (gk k) n =
        Complex.I * (reflWaveVec s n k : ℂ) * reflFourierCoeff s wtilde n := fun k n => by
    unfold reflFourierCoeff
    rw [← mul_assoc, mul_comm (Complex.I * (reflWaveVec s n k : ℂ)), mul_assoc]
    congr 1
    -- Peel off coordinate `k` via Fubini on `(-s, s)³ = (-s, s) × (-s, s)²`!
    let eL : Vec3 ≃ᵐ (Fin 3 → ℝ) := vecMeasurableEquivPi 3
    let eP : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) k
    let e : Vec3 ≃ᵐ ℝ × (Fin 2 → ℝ) := eL.trans eP
    have hmp : MeasurePreserving e volume volume :=
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) k).comp
        (measurePreserving_vecMeasurableEquivPi 3)
    let S : Set (ℝ × (Fin 2 → ℝ)) := Set.Ioo (-s) s ×ˢ Set.univ.pi fun _ : Fin 2 => Set.Ioo (-s) s
    have hpre : e ⁻¹' S = openCube 0 (2 * s) := by
      ext x
      rw [← reflTorusBox_eq_openCube]
      simp only [mem_preimage, S, e, eL, eP, vecMeasurableEquivPi, MeasurableEquiv.trans_apply,
        mem_prod, mem_univ_pi, reflTorusBox, openBox, mem_ofPred_eq]
      constructor
      · rintro ⟨hk, hrest⟩ l
        by_cases hlk : l = k
        · subst hlk; exact hk
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hlk; exact hrest j
      · intro hx; exact ⟨hx k, fun j => hx (k.succAbove j)⟩
    have hpull_fn : ∀ (F : Vec3 → ℂ),
        ∫ x in openCube 0 (2 * s), F x =
          ∫ p in S, F (e.symm p) := fun F => by
      have hp := hmp.setIntegral_preimage_emb e.measurableEmbedding (fun p => F (e.symm p)) S
      rw [hpre] at hp
      rw [← hp]
      exact setIntegral_congr_fun (measurableSet_openCube 0 (2 * s)) fun x _ => by simp
    have hint_F : ∀ (F : Vec3 → ℂ), MemLp F 2 (volume.restrict (openCube 0 (2 * s))) →
        Integrable (fun p : ℝ × (Fin 2 → ℝ) => starRingEnd ℂ (reflMode s n (e.symm p)) * F (e.symm p))
          ((volume.restrict (Set.Ioo (-s) s)).prod
            (volume.restrict (Set.univ.pi fun _ : Fin 2 => Set.Ioo (-s) s))) := fun F hF => by
      have : IsFiniteMeasure (volume.restrict (openCube 0 (2 * s))) :=
        ⟨by simp only [Measure.restrict_apply_univ]; exact volume_openCube_lt_top 0 (2 * s)⟩
      have he_mem : MemLp (fun x => starRingEnd ℂ (reflMode s n x)) 2 (volume.restrict (openCube 0 (2 * s))) :=
        MemLp.of_bound (Complex.continuous_conj.comp (continuous_reflMode s n)).aestronglyMeasurable 1
          (Eventually.of_forall fun x => by simp [norm_reflMode])
      have hint_x : IntegrableOn (fun x => starRingEnd ℂ (reflMode s n x) * F x) (openCube 0 (2 * s)) volume :=
        he_mem.integrable_mul hF
      rw [Measure.prod_restrict]
      have h1 := (hmp.integrableOn_comp_preimage e.measurableEmbedding
        (f := fun p => starRingEnd ℂ (reflMode s n (e.symm p)) * F (e.symm p)) (s := S)).mp
      rw [hpre] at h1
      exact h1 (hint_x.congr_fun (fun x _ => by simp) (measurableSet_openCube 0 (2 * s)))
    have hprod_meas : (volume : Measure (ℝ × (Fin 2 → ℝ))).restrict S =
        (volume.restrict (Set.Ioo (-s) s)).prod
          (volume.restrict (Set.univ.pi fun _ : Fin 2 => Set.Ioo (-s) s)) := by
      rw [Measure.prod_restrict]; rfl
    rw [hpull_fn, hpull_fn, hprod_meas,
      integral_prod_symm _ (hint_F (gk k) (hgk_mem k)),
      integral_prod_symm _ (hint_F wtilde hwt_mem),
      ← integral_const_mul]
    -- Compare the inner 1D integrals for a.e. `y ∈ (-s, s)²` (specifically `y j ≠ 0`).
    have hy_ae : ∀ᵐ y : Fin 2 → ℝ ∂volume.restrict (Set.univ.pi fun _ : Fin 2 => Set.Ioo (-s) s),
        (∀ j : Fin 2, y j ∈ Set.Ioo (-s) s) ∧ ∀ j : Fin 2, y j ≠ 0 := by
      have hmem := ae_restrict_mem (μ := volume) (MeasurableSet.univ_pi fun _ : Fin 2 => measurableSet_Ioo (a := -s) (b := s))
      have hnz : ∀ j : Fin 2, ∀ᵐ y : Fin 2 → ℝ ∂volume, y j ≠ 0 := fun j => by
        have hnull : volume {y : Fin 2 → ℝ | y j = 0} = 0 := by
          have hpre0 : (vecMeasurableEquivPi 2) ⁻¹' {y : Fin 2 → ℝ | y j = 0} =
              {x : Vec 2 | x j = 0} := by ext x; rfl
          have hmp2 := (measurePreserving_vecMeasurableEquivPi 2).measure_preimage
            (isClosed_eq (continuous_apply j) (continuous_const (y := (0 : ℝ)))).measurableSet.nullMeasurableSet
          rw [hpre0, volume_hyperplane_eq_zero j 0] at hmp2
          exact hmp2.symm
        exact ae_iff.mpr (by simpa using hnull)
      have hnz_all : ∀ᵐ y : Fin 2 → ℝ ∂volume.restrict (Set.univ.pi fun _ : Fin 2 => Set.Ioo (-s) s),
          ∀ j : Fin 2, y j ≠ 0 := by
        rw [ae_all_iff]
        exact fun j => ae_restrict_of_ae (hnz j)
      filter_upwards [hmem, hnz_all] with y hy hynz
      exact ⟨fun j => hy j (Set.mem_univ j), hynz⟩
    refine integral_congr_ae ?_
    filter_upwards [hy_ae] with y ⟨hyIoo, hynz⟩
    -- Define the 1D slice `f(t) := w (x_y(t))` where the other two coordinates are folded into `(0, s)`.
    let xbase : Vec3 := WithLp.toLp 2 fun l =>
      if l = k then 0 else foldCube s (e.symm (0, y) l)
    let f : ℝ → ℝ := fun t => w (xbase + t • stdBasis k)
    have hf_cd : ContDiff ℝ 1 f :=
      hw.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hf_deriv : ∀ t : ℝ, deriv f t = fderiv ℝ w (xbase + t • stdBasis k) (stdBasis k) := fun t => by
      have hγ : HasDerivAt (fun r : ℝ => xbase + r • stdBasis k) (stdBasis k) t := by
        simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const (stdBasis k)).const_add xbase
      exact ((hw.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t hγ).deriv
    -- Factor out the `y`-dependent phase and signs!
    let cY_phase : ℂ := Complex.exp (-Complex.I *
      ((∑ j : Fin 2, (Real.pi / s * (n (k.succAbove j) : ℝ)) * y j : ℝ) : ℂ))
    let cY_sign : ℝ := ∏ j : Fin 2, if k.succAbove j = i then 1 else foldCubeSign s (y j)
    have hmode_fac : ∀ t : ℝ, starRingEnd ℂ (reflMode s n (e.symm (t, y))) =
        cY_phase * Complex.exp (-Complex.I * ((Real.pi / s * (n k : ℝ) * t : ℝ) : ℂ)) := fun t => by
      rw [← reflMode_neg_conj]
      unfold reflMode cY_phase
      rw [← Complex.exp_add]
      congr 1
      have hsum_k : ∀ g : Fin 3 → ℝ, ∑ l : Fin 3, g l = g k + ∑ j : Fin 2, g (k.succAbove j) :=
        fun g => Fin.sum_univ_succAbove g k
      have he_k : e.symm (t, y) k = t := by
        change Fin.insertNth (α := fun _ : Fin 3 => ℝ) k t y k = t; simp
      have he_s : ∀ j : Fin 2, e.symm (t, y) (k.succAbove j) = y j := fun j => by
        change Fin.insertNth (α := fun _ : Fin 3 => ℝ) k t y (k.succAbove j) = y j; simp
      rw [PiLp.inner_apply, hsum_k]
      simp only [RCLike.inner_apply, conj_trivial, reflWaveVec_apply, Pi.neg_apply, Int.cast_neg,
        he_k, he_s, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_neg,
        mul_neg, neg_mul, Finset.sum_neg_distrib]
      have hcomm : ∑ j : Fin 2, ((y j : ℂ) * (((Real.pi / s : ℝ) : ℂ) * (((n (k.succAbove j) : ℝ) : ℂ)))) =
          ∑ j : Fin 2, (((Real.pi / s : ℝ) : ℂ) * (((n (k.succAbove j) : ℝ) : ℂ))) * (y j : ℂ) :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [hcomm]
      ring
    have hfold_eq : ∀ t : ℝ, foldCubeVec s (e.symm (t, y)) = xbase + foldCube s t • stdBasis k := fun t => by
      ext l
      simp only [foldCubeVec, xbase, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, stdBasis_apply]
      by_cases hlk : l = k
      · subst hlk
        have he_k : e.symm (t, y) l = t := by
          change Fin.insertNth (α := fun _ : Fin 3 => ℝ) l t y l = t; simp
        simp [he_k]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hlk
        have he_t : e.symm (t, y) (k.succAbove j) = y j := by
          change Fin.insertNth (α := fun _ : Fin 3 => ℝ) k t y (k.succAbove j) = y j; simp
        have he_0 : e.symm (0, y) (k.succAbove j) = y j := by
          change Fin.insertNth (α := fun _ : Fin 3 => ℝ) k (0 : ℝ) y (k.succAbove j) = y j; simp
        simp [hlk, he_t, he_0]
    have hsign_fac : ∀ t : ℝ,
        foldCubeSign s (e.symm (t, y) 0) * foldCubeSign s (e.symm (t, y) 1) *
          foldCubeSign s (e.symm (t, y) 2) * foldCubeSign s (e.symm (t, y) i) =
        cY_sign * (if k = i then 1 else foldCubeSign s t) := fun t => by
      have hprod_all : foldCubeSign s (e.symm (t, y) 0) * foldCubeSign s (e.symm (t, y) 1) *
            foldCubeSign s (e.symm (t, y) 2) * foldCubeSign s (e.symm (t, y) i) =
          ∏ l : Fin 3, if l = i then 1 else foldCubeSign s (e.symm (t, y) l) := by
        rcases fin3_cases i with rfl | rfl | rfl <;>
          simp only [Fin.prod_univ_three, ↓reduceIte, Fin.reduceEq, one_mul, mul_one]
        · linear_combination foldCubeSign s (e.symm (t, y) 1) * foldCubeSign s (e.symm (t, y) 2) *
            foldCubeSign_sq s (e.symm (t, y) 0)
        · linear_combination foldCubeSign s (e.symm (t, y) 0) * foldCubeSign s (e.symm (t, y) 2) *
            foldCubeSign_sq s (e.symm (t, y) 1)
        · linear_combination foldCubeSign s (e.symm (t, y) 0) * foldCubeSign s (e.symm (t, y) 1) *
            foldCubeSign_sq s (e.symm (t, y) 2)
      rw [hprod_all, Fin.prod_univ_succAbove _ k]
      have he_k : e.symm (t, y) k = t := by
        change Fin.insertNth (α := fun _ : Fin 3 => ℝ) k t y k = t; simp
      have he_s : ∀ j : Fin 2, e.symm (t, y) (k.succAbove j) = y j := fun j => by
        change Fin.insertNth (α := fun _ : Fin 3 => ℝ) k t y (k.succAbove j) = y j; simp
      simp only [he_k, he_s, cY_sign]
      ring
    -- Split `∫_{-s}^s = ∫_{-s}^0 + ∫_0^s` using `intervalIntegral`!
    have hsplit : ∀ h : ℝ → ℂ, IntervalIntegrable h volume (-s) 0 → IntervalIntegrable h volume 0 s →
        ∫ t in Set.Ioo (-s) s, h t = (∫ t in (-s)..0, h t) + ∫ t in (0 : ℝ)..s, h t := fun h h1 h2 => by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : -s ≤ s),
        intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hI_int : ∀ (h : ℝ → ℂ), Continuous h →
        IntervalIntegrable h volume (-s) 0 ∧ IntervalIntegrable h volume 0 s := fun h hc =>
      ⟨hc.intervalIntegrable _ _, hc.intervalIntegrable _ _⟩
    have hL_split : ∫ t in Set.Ioo (-s) s, starRingEnd ℂ (reflMode s n (e.symm (t, y))) * gk k (e.symm (t, y)) =
        (cY_phase * (cY_sign : ℂ)) *
          ((∫ t in (-s)..0, Complex.exp (-Complex.I * ((Real.pi / s * (n k : ℝ) * t : ℝ) : ℂ)) *
              ((if k = i then (-((deriv f (-t) : ℝ) : ℂ)) else ((deriv f (-t) : ℝ) : ℂ)))) +
           (∫ t in (0 : ℝ)..s, Complex.exp (-Complex.I * ((Real.pi / s * (n k : ℝ) * t : ℝ) : ℂ)) *
              ((deriv f t : ℝ) : ℂ))) := by
      have hae_sub : Set.Ioo (-s) s =ᵐ[volume] Set.Ioo (-s) 0 ∪ Set.Ioo 0 s := by
        rw [ae_eq_set]
        refine ⟨?_, ?_⟩
        · have hsub : Set.Ioo (-s) s \ (Set.Ioo (-s) 0 ∪ Set.Ioo 0 s) ⊆ {(0 : ℝ)} := by
            intro t ⟨⟨ht1, ht2⟩, hnot⟩
            simp only [mem_union, mem_Ioo, not_or, not_and, not_lt] at hnot
            simp only [mem_singleton_iff]
            have h0le : 0 ≤ t := hnot.1 ht1
            have hle0 : t ≤ 0 := not_lt.mp fun h => by linarith [hnot.2 h]
            linarith
          exact measure_mono_null hsub (by simp)
        · have hsub : (Set.Ioo (-s) 0 ∪ Set.Ioo 0 s) ⊆ Set.Ioo (-s) s :=
            union_subset (fun t ht => ⟨ht.1, ht.2.trans hs⟩) (fun t ht => ⟨(neg_lt_zero.mpr hs).trans ht.1, ht.2⟩)
          rw [sdiff_eq_empty.mpr hsub]; simp
      have hdisj : Disjoint (Set.Ioo (-s) 0) (Set.Ioo 0 s) := Set.disjoint_left.mpr fun t h1 h2 => by linarith [h1.2, h2.1]
      -- Evaluate on `(-s, 0)` and `(0, s)` separately!
      have hcongr_neg : ∀ t ∈ Set.Ioo (-s) 0,
          starRingEnd ℂ (reflMode s n (e.symm (t, y))) * gk k (e.symm (t, y)) =
            (cY_phase * (cY_sign : ℂ)) *
              (Complex.exp (-Complex.I * ((Real.pi / s * (n k : ℝ) * t : ℝ) : ℂ)) *
                (if k = i then -((deriv f (-t) : ℝ) : ℂ) else ((deriv f (-t) : ℝ) : ℂ))) := fun t ht => by
        unfold gk
        have he_k : e.symm (t, y) k = t := by
          change Fin.insertNth (α := fun _ : Fin 3 => ℝ) k t y k = t; simp
        rw [hmode_fac t, hfold_eq t, foldCube_of_neg hs ht.1 ht.2, ← hf_deriv (-t)]
        have hsf : foldCubeSign s (e.symm (t, y) 0) * foldCubeSign s (e.symm (t, y) 1) *
              foldCubeSign s (e.symm (t, y) 2) * foldCubeSign s (e.symm (t, y) i) *
              foldCubeSign s (e.symm (t, y) k) =
            cY_sign * (if k = i then -1 else 1) := by
          rw [hsign_fac t, he_k, foldCubeSign_of_neg hs ht.1 ht.2]
          split_ifs <;> ring
        rw [hsf]; split_ifs <;> push_cast <;> ring
      have hcongr_pos : ∀ t ∈ Set.Ioo (0 : ℝ) s,
          starRingEnd ℂ (reflMode s n (e.symm (t, y))) * gk k (e.symm (t, y)) =
            (cY_phase * (cY_sign : ℂ)) *
              (Complex.exp (-Complex.I * ((Real.pi / s * (n k : ℝ) * t : ℝ) : ℂ)) *
                ((deriv f t : ℝ) : ℂ)) := fun t ht => by
        unfold gk
        have he_k : e.symm (t, y) k = t := by
          change Fin.insertNth (α := fun _ : Fin 3 => ℝ) k t y k = t; simp
        rw [hmode_fac t, hfold_eq t, foldCube_of_pos hs ht.1 ht.2, ← hf_deriv t]
        have hsf : foldCubeSign s (e.symm (t, y) 0) * foldCubeSign s (e.symm (t, y) 1) *
              foldCubeSign s (e.symm (t, y) 2) * foldCubeSign s (e.symm (t, y) i) *
              foldCubeSign s (e.symm (t, y) k) = cY_sign := by
          rw [hsign_fac t, he_k, foldCubeSign_of_pos hs ht.1 ht.2]
          split_ifs <;> ring
        rw [hsf]; push_cast; ring
      have hc_neg : Continuous (fun t : ℝ => (cY_phase * (cY_sign : ℂ)) *
          (Complex.exp (-Complex.I * ((Real.pi / s * (n k : ℝ) * t : ℝ) : ℂ)) *
            (if k = i then -((deriv f (-t) : ℝ) : ℂ) else ((deriv f (-t) : ℝ) : ℂ)))) := by
        have hd : Continuous (fun t : ℝ => ((deriv f (-t) : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp ((hf_cd.continuous_deriv (by norm_num)).comp continuous_neg)
        have hif : Continuous (fun t : ℝ => if k = i then -((deriv f (-t) : ℝ) : ℂ) else ((deriv f (-t) : ℝ) : ℂ)) := by
          by_cases hki : k = i
          · simp only [hki, ↓reduceIte]; exact hd.neg
          · simp only [hki, ↓reduceIte]; exact hd
        exact continuous_const.mul ((Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))).mul hif)
      have hc_pos : Continuous (fun t : ℝ => (cY_phase * (cY_sign : ℂ)) *
          (Complex.exp (-Complex.I * ((Real.pi / s * (n k : ℝ) * t : ℝ) : ℂ)) *
            ((deriv f t : ℝ) : ℂ))) :=
        continuous_const.mul ((Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))).mul
            (Complex.continuous_ofReal.comp (hf_cd.continuous_deriv (by norm_num))))
      have hi_neg : IntegrableOn (fun t => starRingEnd ℂ (reflMode s n (e.symm (t, y))) * gk k (e.symm (t, y)))
          (Set.Ioo (-s) 0) volume :=
        ((hc_neg.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self).congr_fun
          (fun t ht => (hcongr_neg t ht).symm) measurableSet_Ioo
      have hi_pos : IntegrableOn (fun t => starRingEnd ℂ (reflMode s n (e.symm (t, y))) * gk k (e.symm (t, y)))
          (Set.Ioo 0 s) volume :=
        ((hc_pos.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self).congr_fun
          (fun t ht => (hcongr_pos t ht).symm) measurableSet_Ioo
      rw [setIntegral_congr_set hae_sub, setIntegral_union hdisj measurableSet_Ioo hi_neg hi_pos,
        setIntegral_congr_fun measurableSet_Ioo hcongr_neg,
        setIntegral_congr_fun measurableSet_Ioo hcongr_pos,
        ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith : -s ≤ 0),
        ← intervalIntegral.integral_of_le hs.le,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← mul_add]
    have hR_split : ∫ t in Set.Ioo (-s) s, starRingEnd ℂ (reflMode s n (e.symm (t, y))) * wtilde (e.symm (t, y)) =
        (cY_phase * (cY_sign : ℂ)) *
          ((∫ t in (-s)..0, Complex.exp (-Complex.I * ((Real.pi / s * (n k : ℝ) * t : ℝ) : ℂ)) *
              ((if k = i then (f (-t) : ℂ) else -(f (-t) : ℂ)))) +
           (∫ t in (0 : ℝ)..s, Complex.exp (-Complex.I * ((Real.pi / s * (n k : ℝ) * t : ℝ) : ℂ)) *
              (f t : ℂ))) := by
      have hae_sub : Set.Ioo (-s) s =ᵐ[volume] Set.Ioo (-s) 0 ∪ Set.Ioo 0 s := by
        rw [ae_eq_set]
        refine ⟨?_, ?_⟩
        · have hsub : Set.Ioo (-s) s \ (Set.Ioo (-s) 0 ∪ Set.Ioo 0 s) ⊆ {(0 : ℝ)} := by
            intro t ⟨⟨ht1, ht2⟩, hnot⟩
            simp only [mem_union, mem_Ioo, not_or, not_and, not_lt] at hnot
            simp only [mem_singleton_iff]
            have h0le : 0 ≤ t := hnot.1 ht1
            have hle0 : t ≤ 0 := not_lt.mp fun h => by linarith [hnot.2 h]
            linarith
          exact measure_mono_null hsub (by simp)
        · have hsub : (Set.Ioo (-s) 0 ∪ Set.Ioo 0 s) ⊆ Set.Ioo (-s) s :=
            union_subset (fun t ht => ⟨ht.1, ht.2.trans hs⟩) (fun t ht => ⟨(neg_lt_zero.mpr hs).trans ht.1, ht.2⟩)
          rw [sdiff_eq_empty.mpr hsub]; simp
      have hdisj : Disjoint (Set.Ioo (-s) 0) (Set.Ioo 0 s) := Set.disjoint_left.mpr fun t h1 h2 => by linarith [h1.2, h2.1]
      have hcongr_neg : ∀ t ∈ Set.Ioo (-s) 0,
          starRingEnd ℂ (reflMode s n (e.symm (t, y))) * wtilde (e.symm (t, y)) =
            (cY_phase * (cY_sign : ℂ)) *
              (Complex.exp (-Complex.I * ((Real.pi / s * (n k : ℝ) * t : ℝ) : ℂ)) *
                (if k = i then (f (-t) : ℂ) else -(f (-t) : ℂ))) := fun t ht => by
        simp only [wtilde, reflAxialScalar, wC, hmode_fac t, hfold_eq t, foldCube_of_neg hs ht.1 ht.2,
          hsign_fac t, foldCubeSign_of_neg hs ht.1 ht.2, f]
        split_ifs <;> push_cast <;> ring
      have hcongr_pos : ∀ t ∈ Set.Ioo (0 : ℝ) s,
          starRingEnd ℂ (reflMode s n (e.symm (t, y))) * wtilde (e.symm (t, y)) =
            (cY_phase * (cY_sign : ℂ)) *
              (Complex.exp (-Complex.I * ((Real.pi / s * (n k : ℝ) * t : ℝ) : ℂ)) *
                (f t : ℂ)) := fun t ht => by
        simp only [wtilde, reflAxialScalar, wC, hmode_fac t, hfold_eq t, foldCube_of_pos hs ht.1 ht.2,
          hsign_fac t, foldCubeSign_of_pos hs ht.1 ht.2, f]
        split_ifs <;> push_cast <;> ring
      have hc_neg : Continuous (fun t : ℝ => (cY_phase * (cY_sign : ℂ)) *
          (Complex.exp (-Complex.I * ((Real.pi / s * (n k : ℝ) * t : ℝ) : ℂ)) *
            (if k = i then (f (-t) : ℂ) else -(f (-t) : ℂ)))) := by
        have hf' : Continuous (fun t : ℝ => (f (-t) : ℂ)) :=
          Complex.continuous_ofReal.comp (hf_cd.continuous.comp continuous_neg)
        have hif : Continuous (fun t : ℝ => if k = i then (f (-t) : ℂ) else -(f (-t) : ℂ)) := by
          by_cases hki : k = i
          · simp only [hki, ↓reduceIte]; exact hf'
          · simp only [hki, ↓reduceIte]; exact hf'.neg
        exact continuous_const.mul ((Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))).mul hif)
      have hc_pos : Continuous (fun t : ℝ => (cY_phase * (cY_sign : ℂ)) *
          (Complex.exp (-Complex.I * ((Real.pi / s * (n k : ℝ) * t : ℝ) : ℂ)) * (f t : ℂ))) :=
        continuous_const.mul ((Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))).mul
            (Complex.continuous_ofReal.comp hf_cd.continuous))
      have hi_neg : IntegrableOn (fun t => starRingEnd ℂ (reflMode s n (e.symm (t, y))) * wtilde (e.symm (t, y)))
          (Set.Ioo (-s) 0) volume :=
        ((hc_neg.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self).congr_fun
          (fun t ht => (hcongr_neg t ht).symm) measurableSet_Ioo
      have hi_pos : IntegrableOn (fun t => starRingEnd ℂ (reflMode s n (e.symm (t, y))) * wtilde (e.symm (t, y)))
          (Set.Ioo 0 s) volume :=
        ((hc_pos.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self).congr_fun
          (fun t ht => (hcongr_pos t ht).symm) measurableSet_Ioo
      rw [setIntegral_congr_set hae_sub, setIntegral_union hdisj measurableSet_Ioo hi_neg hi_pos,
        setIntegral_congr_fun measurableSet_Ioo hcongr_neg,
        setIntegral_congr_fun measurableSet_Ioo hcongr_pos,
        ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith : -s ≤ 0),
        ← intervalIntegral.integral_of_le hs.le,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← mul_add]
    rw [hL_split, hR_split]
    by_cases hki : k = i
    · simp only [hki, ↓reduceIte]
      rw [intervalIntegral_ibp_even_refl hs (n i) hf_cd]
      simp only [reflWaveVec_apply]; ring
    · simp only [hki, ↓reduceIte]
      have hf0 : f 0 = 0 := hvanish k hki (xbase + (0 : ℝ) • stdBasis k) (Or.inl (by simp [xbase]))
      have hfs : f s = 0 := hvanish k hki (xbase + s • stdBasis k) (Or.inr (by simp [xbase, stdBasis_apply]))
      rw [intervalIntegral_ibp_odd_refl hs (n k) hf_cd hf0 hfs]
      simp only [reflWaveVec_apply]; ring
  -- Step 3: Parseval gives `s³ ∑' n, ‖k_n‖² ‖w̃̂_n‖² = ∑_k ∫_{Q_s} (∂_k w)²`.
  have hw_energy : s ^ 3 * ∑' n : Fin 3 → ℤ,
        ‖reflWaveVec s n‖ ^ 2 * ‖reflFourierCoeff s wtilde n‖ ^ 2 =
      ∑ k : Fin 3, ∫ x in openOriginCube s, (fderiv ℝ w x (stdBasis k)) ^ 2 := by
    have h8_eq : ∀ k : Fin 3,
        8 * ∫ x in openOriginCube s, (fderiv ℝ w x (stdBasis k)) ^ 2 =
          8 * s ^ 3 * ∑' n, (reflWaveVec s n k) ^ 2 * ‖reflFourierCoeff s wtilde n‖ ^ 2 := fun k => by
      rw [← hgk_L2 k, integral_norm_sq_eq_reflFourierCoeff hs (hgk_mem k)]
      congr 1
      refine tsum_congr fun n => ?_
      rw [hgk_coeff k n, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs]
    have hsumm_k : ∀ k : Fin 3, Summable fun n => (reflWaveVec s n k) ^ 2 * ‖reflFourierCoeff s wtilde n‖ ^ 2 :=
      fun k => (summable_norm_sq_reflFourierCoeff hs (hgk_mem k)).congr fun n => by
        rw [hgk_coeff k n, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, sq_abs]
    have hsum8 : 8 * ∑ k : Fin 3, ∫ x in openOriginCube s, (fderiv ℝ w x (stdBasis k)) ^ 2 =
        8 * (s ^ 3 * ∑' n, ‖reflWaveVec s n‖ ^ 2 * ‖reflFourierCoeff s wtilde n‖ ^ 2) := by
      rw [Finset.mul_sum]
      simp_rw [h8_eq, ← Finset.mul_sum]
      rw [← Summable.tsum_finsetSum fun k _ => hsumm_k k]
      have hpt : (fun n : Fin 3 → ℤ => ∑ k : Fin 3, (reflWaveVec s n k) ^ 2 * ‖reflFourierCoeff s wtilde n‖ ^ 2) =
          fun n => ‖reflWaveVec s n‖ ^ 2 * ‖reflFourierCoeff s wtilde n‖ ^ 2 := by
        ext n; rw [← Finset.sum_mul, ← norm_sq_vec]
      rw [hpt]; ring
    linarith
  -- Step 4: Parseval inner product `∫_{Q_s} P w = s³ ∑' n, conj(P̃̂_n) w̃̂_n`.
  have hinner_eq : ((∫ x in openOriginCube s, P x * w x : ℝ) : ℂ) =
      ((s ^ 3 : ℝ) : ℂ) * ∑' n, starRingEnd ℂ (reflFourierCoeff s Ptilde n) * reflFourierCoeff s wtilde n := by
    have h8_int : ∫ x in openCube 0 (2 * s), starRingEnd ℂ (Ptilde x) * wtilde x =
        ((8 : ℝ) : ℂ) * ((∫ x in openOriginCube s, P x * w x : ℝ) : ℂ) := by
      rw [← reflTorusBox_eq_openCube]
      have hPt_conj : MemLp (fun x => starRingEnd ℂ (Ptilde x)) 2 (volume.restrict (reflTorusBox s)) := by
        rw [reflTorusBox_eq_openCube]
        exact MemLp.of_le_mul hPt_mem (Complex.continuous_conj.comp_aestronglyMeasurable hPt_mem.aestronglyMeasurable)
          (c := 1) (Eventually.of_forall fun _ => by simp)
      have hint : IntegrableOn (fun x => starRingEnd ℂ (Ptilde x) * wtilde x) (reflTorusBox s) volume :=
        hPt_conj.integrable_mul (by rw [reflTorusBox_eq_openCube]; exact hwt_mem)
      have heven : ∀ σ : SignTriple, ∀ x ∈ openOriginCube s,
          starRingEnd ℂ (Ptilde (reflSignVec σ x)) * wtilde (reflSignVec σ x) =
            starRingEnd ℂ (Ptilde x) * wtilde x := fun σ x hx => by
        have h1 := reflAxialScalar_reflSignVec hs i PC σ hx
        have h2 := reflAxialScalar_reflSignVec hs i wC σ hx
        have hx0 := reflAxialScalar_reflSignVec hs i PC (fun _ => true) hx
        have hx1 := reflAxialScalar_reflSignVec hs i wC (fun _ => true) hx
        have hid : reflSignVec (fun _ => true) x = x := by ext l; simp [reflSignVec]
        rw [hid, show signDet (fun _ => true) = 1 by simp [signDet], signVal_true, mul_one,
          Complex.ofReal_one, one_mul] at hx0 hx1
        simp only [Ptilde, wtilde, h1, h2, hx0, hx1, map_mul, Complex.conj_ofReal]
        have hsq : ((signDet σ * signVal (σ i) : ℝ) : ℂ) * ((signDet σ * signVal (σ i) : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul]
          have : (signDet σ * signVal (σ i)) * (signDet σ * signVal (σ i)) = 1 := by
            nlinarith [signDet_sq σ, signVal_sq (σ i)]
          rw [this, Complex.ofReal_one]
        linear_combination (starRingEnd ℂ (PC x) * wC x) * hsq
      have h8 := setIntegral_reflTorusBox_eq_eight_mul hs hint heven
      rw [Complex.real_smul] at h8
      rw [h8]
      congr 1
      have hof : ((∫ x in openOriginCube s, P x * w x : ℝ) : ℂ) =
          ∫ x in openOriginCube s, ((P x * w x : ℝ) : ℂ) :=
        (integral_ofReal (f := fun x => P x * w x)).symm
      rw [hof]
      refine setIntegral_congr_fun (measurableSet_openBox _ _) fun x hx => ?_
      have hx0 := reflAxialScalar_reflSignVec hs i PC (fun _ => true) hx
      have hx1 := reflAxialScalar_reflSignVec hs i wC (fun _ => true) hx
      have hid : reflSignVec (fun _ => true) x = x := by ext l; simp [reflSignVec]
      rw [hid, show signDet (fun _ => true) = 1 by simp [signDet], signVal_true, mul_one,
        Complex.ofReal_one, one_mul] at hx0 hx1
      simp only [Ptilde, wtilde, hx0, hx1, PC, wC, Complex.conj_ofReal, Complex.ofReal_mul]
    have hparse := (hasSum_prod_reflFourierCoeff hs hPt_mem hwt_mem).tsum_eq
    rw [h8_int] at hparse
    rw [hparse]
    have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
    push_cast; field_simp [hsc]
  -- Step 5: `ℓ²(ℤ³)` Cauchy–Schwarz!
  let a : (Fin 3 → ℤ) → ℝ := fun n =>
    if n = 0 then 0 else ‖reflFourierCoeff s Ptilde n‖ / ‖reflWaveVec s n‖
  let b : (Fin 3 → ℤ) → ℝ := fun n =>
    ‖reflWaveVec s n‖ * ‖reflFourierCoeff s wtilde n‖
  have ha_sq : Summable fun n => a n ^ 2 := by
    refine (summable_qInvAxial_term hs i hP).congr fun n => ?_
    by_cases hn : n = 0
    · simp [a, hn]
    · simp only [a, hn, ↓reduceIte, div_pow, Ptilde, PC]
  have hb_sq : Summable fun n => b n ^ 2 := by
    have hsumm_k : ∀ k : Fin 3, Summable fun n => (reflWaveVec s n k) ^ 2 * ‖reflFourierCoeff s wtilde n‖ ^ 2 :=
      fun k => (summable_norm_sq_reflFourierCoeff hs (hgk_mem k)).congr fun n => by
        rw [hgk_coeff k n, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, sq_abs]
    refine (((hsumm_k 0).add (hsumm_k 1)).add (hsumm_k 2)).congr fun n => ?_
    have h3 : ∑ k : Fin 3, (reflWaveVec s n k) ^ 2 * ‖reflFourierCoeff s wtilde n‖ ^ 2 =
        ((reflWaveVec s n 0) ^ 2 * ‖reflFourierCoeff s wtilde n‖ ^ 2 +
          (reflWaveVec s n 1) ^ 2 * ‖reflFourierCoeff s wtilde n‖ ^ 2) +
          (reflWaveVec s n 2) ^ 2 * ‖reflFourierCoeff s wtilde n‖ ^ 2 := by
      rw [Fin.sum_univ_three]
    rw [← h3, ← Finset.sum_mul, ← norm_sq_vec, mul_pow]
  have hab_summ : Summable fun n => a n * b n := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by unfold a; split_ifs <;> positivity) (by unfold b; positivity))
      (fun n => ?_) ((ha_sq.add hb_sq).mul_left (1 / 2))
    nlinarith [sq_nonneg (a n - b n)]
  have hnorm_prod_le : ∀ n : Fin 3 → ℤ,
      ‖starRingEnd ℂ (reflFourierCoeff s Ptilde n) * reflFourierCoeff s wtilde n‖ ≤ a n * b n := fun n => by
    by_cases hn : n = 0
    · subst hn
      have hj : ∃ j : Fin 3, j ≠ i := by
        fin_cases i
        · exact ⟨1, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
      rcases hj with ⟨j, hji⟩
      have h0 := reflFourierCoeff_reflAxialScalar_eq_zero_of_coord_zero hs hji hP (n := 0) rfl
      simp [Ptilde, PC, h0, a, b]
    · simp only [a, b, hn, ↓reduceIte, norm_mul, RCLike.norm_conj]
      have hkn_pos : 0 < ‖reflWaveVec s n‖ := by
        have hsq : 0 < ‖reflWaveVec s n‖ ^ 2 := by
          rw [norm_sq_reflWaveVec]
          have h1 := one_le_intNormSq_of_ne_zero hn
          have heq : intSqNorm3 n = intNormSq n := by unfold intSqNorm3 intNormSq; rw [Fin.sum_univ_three]
          have : 0 < intSqNorm3 n := by linarith
          positivity
        nlinarith [norm_nonneg (reflWaveVec s n)]
      field_simp [hkn_pos.ne']
      exact le_rfl
  have htsum_norm : ‖∑' n, starRingEnd ℂ (reflFourierCoeff s Ptilde n) * reflFourierCoeff s wtilde n‖ ≤
      ∑' n, a n * b n := by
    have hs_norm : Summable fun n => ‖starRingEnd ℂ (reflFourierCoeff s Ptilde n) * reflFourierCoeff s wtilde n‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_prod_le hab_summ
    exact (norm_tsum_le_tsum_norm hs_norm).trans (hs_norm.tsum_le_tsum hnorm_prod_le hab_summ)
  have hCS_tsum : (∑' n, a n * b n) ^ 2 ≤ (∑' n, a n ^ 2) * (∑' n, b n ^ 2) := by
    let A := ∑' n, a n ^ 2
    let B := ∑' n, b n ^ 2
    let C := ∑' n, a n * b n
    have hA_nn : 0 ≤ A := tsum_nonneg fun _ => sq_nonneg _
    have hB_nn : 0 ≤ B := tsum_nonneg fun _ => sq_nonneg _
    have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * C * t + B := fun t => by
      have hpt : ∀ n, 0 ≤ (t * a n - b n) ^ 2 := fun _ => sq_nonneg _
      have heq : (fun n => (t * a n - b n) ^ 2) = fun n => t ^ 2 * a n ^ 2 - 2 * t * (a n * b n) + b n ^ 2 := by
        ext n; ring
      have h1 : Summable fun n => t ^ 2 * a n ^ 2 := ha_sq.mul_left _
      have h2 : Summable fun n => 2 * t * (a n * b n) := hab_summ.mul_left _
      have hts : 0 ≤ ∑' n, (t * a n - b n) ^ 2 := tsum_nonneg hpt
      rw [heq, Summable.tsum_add (h1.sub h2) hb_sq, Summable.tsum_sub h1 h2,
        tsum_mul_left, tsum_mul_left] at hts
      linarith
    by_cases hA0 : A = 0
    · have hC0 : C = 0 := by
        by_contra hne
        have h := hquad ((B + 1) / (2 * C))
        rw [hA0, zero_mul, zero_sub] at h
        have hsimp : -(2 * C * ((B + 1) / (2 * C))) + B = -1 := by
          field_simp [hne]; ring
        linarith
      change C ^ 2 ≤ A * B
      rw [hC0, hA0]; norm_num
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have h := hquad (C / A)
      have hsimp : A * (C / A) ^ 2 - 2 * C * (C / A) + B = (A * B - C ^ 2) / A := by
        field_simp [hA_pos.ne']; ring
      rw [hsimp, div_nonneg_iff] at h
      rcases h with ⟨hnum, _⟩ | ⟨_, hden⟩
      · linarith
      · linarith
  have hLHS_le : |∫ x in openOriginCube s, P x * w x| ≤ s ^ 3 * ∑' n, a n * b n := by
    have hnorm := congrArg (fun z : ℂ => ‖z‖) hinner_eq
    simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, abs_of_pos (pow_pos hs 3)] at hnorm
    rw [hnorm]
    exact mul_le_mul_of_nonneg_left htsum_norm (pow_nonneg hs.le 3)
  have hLHS_sq : (∫ x in openOriginCube s, P x * w x) ^ 2 ≤
      (s ^ 3 * ∑' n, a n ^ 2) * (s ^ 3 * ∑' n, b n ^ 2) := by
    calc (∫ x in openOriginCube s, P x * w x) ^ 2
        = |∫ x in openOriginCube s, P x * w x| ^ 2 := (sq_abs _).symm
      _ ≤ (s ^ 3 * ∑' n, a n * b n) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hLHS_le 2
      _ = (s ^ 3) ^ 2 * (∑' n, a n * b n) ^ 2 := by ring
      _ ≤ (s ^ 3) ^ 2 * ((∑' n, a n ^ 2) * (∑' n, b n ^ 2)) :=
          mul_le_mul_of_nonneg_left hCS_tsum (sq_nonneg _)
      _ = (s ^ 3 * ∑' n, a n ^ 2) * (s ^ 3 * ∑' n, b n ^ 2) := by ring
  have ha_eq : s ^ 3 * ∑' n, a n ^ 2 = qInvAxial s i PC := by
    unfold qInvAxial; congr 1
    refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · simp [a, hn]
    · simp only [a, hn, ↓reduceIte, div_pow, Ptilde]
  have hb_eq : s ^ 3 * ∑' n, b n ^ 2 =
      ∑ k : Fin 3, ∫ x in openOriginCube s, (fderiv ℝ w x (stdBasis k)) ^ 2 := by
    rw [← hw_energy]; congr 1
    exact tsum_congr fun n => by simp only [b, mul_pow]
  rwa [ha_eq, hb_eq] at hLHS_sq

end AxialQuadraticForm

/-! ### Section 3: Lemma 7.2 (`lem:reflection`), Lemma 7.4 (`lem:L6`), and `lem:dual` Curl Bridge -/

section ReflectionAndL6

/-- Convert `SignTriple` (`Fin 3 → Bool`) to `Fin 3 → ℤ` (`true ↦ 1`, `false ↦ -1`). -/
def signTripleToInt (σ : SignTriple) : Fin 3 → ℤ :=
  fun i => if σ i then 1 else -1

/-- Convert an `IsReflSign` (`Fin 3 → ℤ`) to `SignTriple` (`Fin 3 → Bool`). -/
def intToSignTriple (σ : Fin 3 → ℤ) : SignTriple :=
  fun i => decide (σ i = 1)

lemma isReflSign_signTripleToInt (σ : SignTriple) : IsReflSign (signTripleToInt σ) := fun i => by
  unfold signTripleToInt; cases σ i <;> simp

lemma signVal_intToSignTriple {σ : Fin 3 → ℤ} (hσ : IsReflSign σ) (i : Fin 3) :
    signVal (intToSignTriple σ i) = (σ i : ℝ) := by
  rcases hσ i with h | h <;> simp [intToSignTriple, signVal, h]

lemma signDet_intToSignTriple {σ : Fin 3 → ℤ} (hσ : IsReflSign σ) :
    signDet (intToSignTriple σ) = reflDet σ := by
  unfold signDet reflDet
  rw [signVal_intToSignTriple hσ 0, signVal_intToSignTriple hσ 1, signVal_intToSignTriple hσ 2]

lemma reflSignVec_intToSignTriple {σ : Fin 3 → ℤ} (hσ : IsReflSign σ) (x : Vec3) :
    reflSignVec (intToSignTriple σ) x = reflVec3 σ x := by
  ext i; simp [reflSignVec_apply, reflVec3_apply, signVal_intToSignTriple hσ i]

lemma reflSignVecC_intToSignTriple {σ : Fin 3 → ℤ} (hσ : IsReflSign σ) (v : Vec3C) :
    reflSignVecC (intToSignTriple σ) v = reflVec3C σ v := by
  ext i; simp [reflSignVecC_apply, reflVec3C_apply, signVal_intToSignTriple hσ i]

lemma signVal_eq_signTripleToInt (σ : SignTriple) (i : Fin 3) :
    signVal (σ i) = (signTripleToInt σ i : ℝ) := by
  unfold signVal signTripleToInt; cases σ i <;> simp

lemma reflSignVec_eq_reflVec3 (σ : SignTriple) (x : Vec3) :
    reflSignVec σ x = reflVec3 (signTripleToInt σ) x := by
  ext i; simp [reflSignVec_apply, reflVec3_apply, signVal_eq_signTripleToInt]

lemma reflSignVecC_eq_reflVec3C (σ : SignTriple) (v : Vec3C) :
    reflSignVecC σ v = reflVec3C (signTripleToInt σ) v := by
  ext i; simp [reflSignVecC_apply, reflVec3C_apply, signVal_eq_signTripleToInt]

lemma signDet_eq_reflDet (σ : SignTriple) : signDet σ = reflDet (signTripleToInt σ) := by
  unfold signDet reflDet
  simp [signVal_eq_signTripleToInt]

/-- Schwarz symmetry of mixed partials implies `curlSmooth (gradCComplex φ) = 0` for all `C²` scalars `φ`. -/
lemma curlSmooth_gradCComplex_eq_zero {φ : Vec3 → ℂ} (hφ : ContDiff ℝ 2 φ) (x : Vec3) :
    curlSmooth (gradCComplex φ) x = 0 := by
  have hsymm : IsSymmSndFDerivAt ℝ φ x :=
    (hφ.contDiffAt).isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ 2)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    ((hφ.contDiffAt.fderiv_right (by norm_num)).differentiableAt one_ne_zero)
  have hmixed : ∀ i j : Fin 3,
      fderiv ℝ (fun y => gradCComplex φ y i) x (stdBasis j) =
        fderiv ℝ (fderiv ℝ φ) x (stdBasis j) (stdBasis i) := fun i j => by
    have heq : (fun y => gradCComplex φ y i) =
        (ContinuousLinearMap.apply ℝ ℂ (stdBasis i)) ∘ fderiv ℝ φ := by
      ext y; rfl
    rw [heq]
    have hc := (ContinuousLinearMap.apply ℝ ℂ (stdBasis i)).hasFDerivAt.comp x hfd_diff.hasFDerivAt
    rw [hc.fderiv]; rfl
  ext k
  rcases fin3_cases k with rfl | rfl | rfl
  · simp only [curlSmooth, curlC_apply_0, PiLp.zero_apply]
    change fderiv ℝ (fun y => gradCComplex φ y 2) x (stdBasis 1) -
      fderiv ℝ (fun y => gradCComplex φ y 1) x (stdBasis 2) = 0
    rw [hmixed 2 1, hmixed 1 2, hsymm.eq (stdBasis 1) (stdBasis 2), sub_self]
  · simp only [curlSmooth, curlC_apply_1, PiLp.zero_apply]
    change fderiv ℝ (fun y => gradCComplex φ y 0) x (stdBasis 2) -
      fderiv ℝ (fun y => gradCComplex φ y 2) x (stdBasis 0) = 0
    rw [hmixed 0 2, hmixed 2 0, hsymm.eq (stdBasis 2) (stdBasis 0), sub_self]
  · simp only [curlSmooth, curlC_apply_2, PiLp.zero_apply]
    change fderiv ℝ (fun y => gradCComplex φ y 1) x (stdBasis 0) -
      fderiv ℝ (fun y => gradCComplex φ y 0) x (stdBasis 1) = 0
    rw [hmixed 1 0, hmixed 0 1, hsymm.eq (stdBasis 0) (stdBasis 1), sub_self]

/-- Helper: `∫_{Q_s} ∇χ · curl G = 0` for any `χ ∈ H¹(Q_s)` and any `C¹` `2s`-periodic axial field `G`. -/
private lemma integral_weakGrad_dot_curl_periodicAxial_eq_zero {s : ℝ} (hs : 0 < s)
    {χ : Vec3 → ℂ} {gχ : Vec3 → Vec3C} (hχ : HasWeakGradOn (openOriginCube s) χ gχ)
    {G : Vec3 → Vec3C} (hG : ContDiff ℝ 1 G) (hGax : IsPeriodicAxial s G) :
    ∫ x in openOriginCube s, dotVec3C (gχ x) (curlSmooth G x) = 0 := by
  let Q := openOriginCube s
  let cQ : Vec3 := WithLp.toLp 2 fun _ => s / 2
  have hQ_eq : openCubeD cQ s = Q := by
    ext x
    simp only [Q, openCubeD, openOriginCube, openOriginCubeD, openBox, mem_ofPred_eq, mem_Ioo, cQ]
    refine forall_congr' fun i => by constructor <;> intro h <;> constructor <;> linarith
  have hclQ : IsCompact (closure Q) := by
    have hsub : Q ⊆ closedBox (fun _ : Fin 3 => (0 : ℝ)) (fun _ : Fin 3 => s) :=
      fun x hx i => ⟨(hx i).1.le, (hx i).2.le⟩
    exact (isCompact_closedBox _ _).of_isClosed_subset isClosed_closure
      (closure_minimal hsub (isClosed_closedBox _ _))
  have hcurlG_cont : Continuous (curlSmooth G) := by
    have hGc : ∀ i : Fin 3, ContDiff ℝ 1 (fun x => G x i) := fun i =>
      ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).contDiff.comp hG
    have hfd : ∀ i k : Fin 3, Continuous (fun x => fderiv ℝ (fun y => G y i) x (stdBasis k)) :=
      fun i k => ((hGc i).continuous_fderiv (by norm_num)).clm_apply continuous_const
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp (continuous_pi fun j => ?_)
    rcases fin3_cases j with rfl | rfl | rfl
    · exact (hfd 2 1).sub (hfd 1 2)
    · exact (hfd 0 2).sub (hfd 2 0)
    · exact (hfd 1 0).sub (hfd 0 1)
  obtain ⟨M0, hM0⟩ := hclQ.exists_bound_of_continuousOn hcurlG_cont.continuousOn
  let M : ℝ := max M0 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hcurlG_mem : MemLp (curlSmooth G) 2 (volume.restrict Q) := by
    have : IsFiniteMeasure (volume.restrict Q) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact volume_openOriginCube_lt_top s⟩
    exact MemLp.of_bound hcurlG_cont.aestronglyMeasurable M
      (ae_restrict_of_forall_mem (measurableSet_openBox _ _) fun x hx =>
        (hM0 x (subset_closure hx)).trans (le_max_left _ _))
  have hdot_int : ∀ {F : Vec3 → Vec3C}, MemLp F 2 (volume.restrict Q) →
      IntegrableOn (fun x => dotVec3C (F x) (curlSmooth G x)) Q volume := fun {F} hF => by
    refine (hF.norm.integrable_mul hcurlG_mem.norm).mono' ?_ (Eventually.of_forall fun x => norm_dotVec3C_le _ _)
    have hm : ∀ i : Fin 3, AEStronglyMeasurable (fun x => F x i * curlSmooth G x i) (volume.restrict Q) := fun i =>
      ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable hF.aestronglyMeasurable).mul
        ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable hcurlG_mem.aestronglyMeasurable)
    exact ((hm 0).add (hm 1)).add (hm 2)
  suffices hzero : ∀ ε : ℝ, 0 < ε → ‖∫ x in Q, dotVec3C (gχ x) (curlSmooth G x)‖ < ε by
    by_contra hne
    linarith [hzero _ (norm_pos_iff.mpr hne)]
  intro ε hε
  let V : ℝ := s ^ 3
  have hV_pos : 0 < V := pow_pos hs 3
  let δ : ℝ := (ε / (2 * M * Real.sqrt V)) ^ 2
  have hδ : 0 < δ := sq_pos_of_pos (div_pos hε (by positivity))
  have hχ' : HasWeakGradOn (openCubeD cQ s) χ gχ := by rwa [hQ_eq]
  obtain ⟨φ, hφ_cd, _, _, hφ_G2⟩ := exists_contDiff_approx_H1_openCubeD hs hχ' hδ
  rw [hQ_eq] at hφ_G2
  have hgrad_cd : ContDiff ℝ 1 (gradCComplex φ) := by
    have hsum : gradCComplex φ = fun x => ∑ i : Fin 3, (fderiv ℝ φ x (stdBasis i)) • stdBasisC i := by
      ext x j; simp [gradCComplex_apply, Finset.sum_apply, stdBasisC_apply]
    rw [hsum]
    refine ContDiff.sum fun i _ => ?_
    have hf1 : ContDiff ℝ 1 (fderiv ℝ φ) :=
      hφ_cd.fderiv_right (by simp)
    have hcomp : ContDiff ℝ 1 (fun x => fderiv ℝ φ x (stdBasis i)) :=
      (ContinuousLinearMap.apply ℝ ℂ (stdBasis i)).contDiff.comp hf1
    exact ((ContinuousLinearMap.id ℂ ℂ).smulRight (stdBasisC i)).restrictScalars ℝ |>.contDiff.comp hcomp
  have hgreen := green_curl_cube_of_contDiff_periodicAxial hs hgrad_cd hG hGax
  have hcurl0 : ∫ x in Q, dotVec3C (curlSmooth (gradCComplex φ) x) (G x) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x _ => ?_
    rw [curlSmooth_gradCComplex_eq_zero (hφ_cd.of_le (by simp)) x]
    simp [dotVec3C]
  have hφ_zero : ∫ x in Q, dotVec3C (gradCComplex φ x) (curlSmooth G x) = 0 := by
    rw [← hgreen, hcurl0]
  have hgrad_mem : MemLp (gradCComplex φ) 2 (volume.restrict Q) := by
    obtain ⟨M1, hM1⟩ := hclQ.exists_bound_of_continuousOn hgrad_cd.continuous.continuousOn
    have : IsFiniteMeasure (volume.restrict Q) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact volume_openOriginCube_lt_top s⟩
    exact MemLp.of_bound hgrad_cd.continuous.aestronglyMeasurable M1
      (ae_restrict_of_forall_mem (measurableSet_openBox _ _) fun x hx => hM1 x (subset_closure hx))
  have hdiff : ∫ x in Q, dotVec3C (gχ x) (curlSmooth G x) =
      ∫ x in Q, dotVec3C (gχ x - gradCComplex φ x) (curlSmooth G x) := by
    have hsub := integral_sub (hdot_int hχ.2.1) (hdot_int hgrad_mem)
    rw [hφ_zero, sub_zero] at hsub
    rw [← hsub]
    refine setIntegral_congr_fun (measurableSet_openBox _ _) fun x _ => ?_
    unfold dotVec3C; simp only [PiLp.sub_apply]; ring
  rw [hdiff]
  have hCS : ∫ x in Q, ‖gχ x - gradCComplex φ x‖ ≤
      Real.sqrt V * Real.sqrt (∫ x in Q, ‖gradCComplex φ x - gχ x‖ ^ 2) := by
    have hnorm_symm : ∀ x, ‖gχ x - gradCComplex φ x‖ = ‖gradCComplex φ x - gχ x‖ :=
      fun x => norm_sub_rev _ _
    simp_rw [hnorm_symm]
    have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict Q)
      Real.HolderConjugate.two_two
      (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun _ => zero_le_one)
      (by simpa using (hgrad_mem.sub hχ.2.1).norm)
      (by
        have : IsFiniteMeasure (volume.restrict Q) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact volume_openOriginCube_lt_top s⟩
        simpa using memLp_const (1 : ℝ))
    simp only [mul_one, one_pow, Real.rpow_two, ← Real.sqrt_eq_rpow,
      setIntegral_const, smul_eq_mul, Measure.real_def, Q,
      volume_openOriginCube hs.le, ENNReal.toReal_ofReal (pow_nonneg hs.le 3)] at hholder
    dsimp only [Q, V]
    linarith
  have : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_openOriginCube_lt_top s⟩
  have hbound : ‖∫ x in Q, dotVec3C (gχ x - gradCComplex φ x) (curlSmooth G x)‖ ≤
      M * (Real.sqrt V * Real.sqrt (∫ x in Q, ‖gradCComplex φ x - gχ x‖ ^ 2)) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hmono : ∫ x in Q, ‖dotVec3C (gχ x - gradCComplex φ x) (curlSmooth G x)‖ ≤
        M * ∫ x in Q, ‖gχ x - gradCComplex φ x‖ := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hdot_int (hχ.2.1.sub hgrad_mem)).norm
        ((memLp_one_iff_integrable.mp ((hχ.2.1.sub hgrad_mem).mono_exponent one_le_two)).norm.const_mul M)
        (measurableSet_openBox _ _) fun x hx => ?_
      calc ‖dotVec3C (gχ x - gradCComplex φ x) (curlSmooth G x)‖
          ≤ ‖gχ x - gradCComplex φ x‖ * ‖curlSmooth G x‖ := norm_dotVec3C_le _ _
        _ ≤ ‖gχ x - gradCComplex φ x‖ * M :=
            mul_le_mul_of_nonneg_left ((hM0 x (subset_closure hx)).trans (le_max_left _ _)) (norm_nonneg _)
        _ = M * ‖gχ x - gradCComplex φ x‖ := mul_comm _ _
    exact hmono.trans (mul_le_mul_of_nonneg_left hCS hM_pos.le)
  have hrt : Real.sqrt (∫ x in Q, ‖gradCComplex φ x - gχ x‖ ^ 2) < ε / (2 * M * Real.sqrt V) := by
    have h1 := Real.sqrt_lt_sqrt (setIntegral_nonneg (measurableSet_openBox _ _) fun _ _ => sq_nonneg _) hφ_G2
    rwa [Real.sqrt_sq (by positivity)] at h1
  calc ‖∫ x in Q, dotVec3C (gχ x - gradCComplex φ x) (curlSmooth G x)‖
      ≤ M * (Real.sqrt V * Real.sqrt (∫ x in Q, ‖gradCComplex φ x - gχ x‖ ^ 2)) := hbound
    _ < M * (Real.sqrt V * (ε / (2 * M * Real.sqrt V))) := by
        exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hrt (Real.sqrt_pos.mpr hV_pos)) hM_pos
    _ = ε / 2 := by
        have hsq : Real.sqrt V ≠ 0 := (Real.sqrt_pos.mpr hV_pos).ne'
        field_simp [hM_pos.ne', hsq]
    _ < ε := by linarith

/-- Helper: `MemLp (reflPolar s A) 2` on `(-s, s)³` from `MemLp A 2` on `Q_s`. -/
lemma memLp_reflPolar {s : ℝ} (hs : 0 < s) {A : Vec3 → Vec3C}
    (hA : MemLp A 2 (volume.restrict (openOriginCube s))) :
    MemLp (reflPolar s A) 2 (volume.restrict (openCube 0 (2 * s))) := by
  have hsum : reflPolar s A = fun x => ∑ c : Fin 3,
      (((foldCubeSign s (x c) : ℝ) : ℂ) * A (foldCubeVec s x) c) • stdBasisC c := by
    ext x j; simp [reflPolar, Finset.sum_apply, stdBasisC_apply]
  rw [hsum]
  refine memLp_finsetSum Finset.univ fun c _ => ?_
  have hc : MemLp (fun x => A x c) 2 (volume.restrict (openOriginCube s)) :=
    (EuclideanSpace.proj (𝕜 := ℂ) c).comp_memLp' hA
  have hax := memLp_reflAxialScalar hs c hc
  have hm_prod : Measurable (fun x : Vec3 =>
      ((foldCubeSign s (x 0) * foldCubeSign s (x 1) * foldCubeSign s (x 2) : ℝ) : ℂ)) := by
    have hm1 : ∀ j : Fin 3, Measurable (fun x : Vec3 => foldCubeSign s (x j)) := fun j =>
      (measurable_foldCubeSign s).comp (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
    exact Complex.continuous_ofReal.measurable.comp (((hm1 0).mul (hm1 1)).mul (hm1 2))
  have hcomp_eq : (fun x => ((foldCubeSign s (x c) : ℝ) : ℂ) * A (foldCubeVec s x) c) =
      fun x => ((foldCubeSign s (x 0) * foldCubeSign s (x 1) * foldCubeSign s (x 2) : ℝ) : ℂ) *
        reflAxialScalar s c (fun y => A y c) x := by
    ext x; unfold reflAxialScalar
    push_cast
    have h0 : (foldCubeSign s (x 0) : ℂ) ^ 2 = 1 := by exact_mod_cast foldCubeSign_sq s (x 0)
    have h1 : (foldCubeSign s (x 1) : ℂ) ^ 2 = 1 := by exact_mod_cast foldCubeSign_sq s (x 1)
    have h2 : (foldCubeSign s (x 2) : ℂ) ^ 2 = 1 := by exact_mod_cast foldCubeSign_sq s (x 2)
    have hprod2 : ((foldCubeSign s (x 0) : ℂ) * (foldCubeSign s (x 1) : ℂ) * (foldCubeSign s (x 2) : ℂ)) ^ 2 = 1 := by
      rw [mul_pow, mul_pow, h0, h1, h2]; ring
    linear_combination -((foldCubeSign s (x c) : ℂ) * A (foldCubeVec s x) c) * hprod2
  have hcomp_mem : MemLp (fun x => ((foldCubeSign s (x c) : ℝ) : ℂ) * A (foldCubeVec s x) c) 2
      (volume.restrict (openCube 0 (2 * s))) := by
    rw [hcomp_eq]
    refine MemLp.of_le_mul hax (hm_prod.aestronglyMeasurable.mul hax.aestronglyMeasurable) (c := 1)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, one_mul]
    have habs : ∀ t, |foldCubeSign s t| = 1 := fun t => by unfold foldCubeSign; split_ifs <;> norm_num
    simp [habs]
  exact ((ContinuousLinearMap.id ℂ ℂ).smulRight (stdBasisC c)).comp_memLp' hcomp_mem

/-- Helper: `MemLp (reflAxial s B) 2` on `(-s, s)³` from `MemLp B 2` on `Q_s`. -/
lemma memLp_reflAxial {s : ℝ} (hs : 0 < s) {B : Vec3 → Vec3C}
    (hB : MemLp B 2 (volume.restrict (openOriginCube s))) :
    MemLp (reflAxial s B) 2 (volume.restrict (openCube 0 (2 * s))) := by
  have hsum : reflAxial s B = fun x => ∑ c : Fin 3,
      (reflAxialScalar s c (fun y => B y c) x) • stdBasisC c := by
    ext x j; simp [reflAxial, reflAxialScalar, Finset.sum_apply, stdBasisC_apply]
  rw [hsum]
  refine memLp_finsetSum Finset.univ fun c _ => ?_
  have hc := memLp_reflAxialScalar hs c ((EuclideanSpace.proj (𝕜 := ℂ) c).comp_memLp' hB)
  exact ((ContinuousLinearMap.id ℂ ℂ).smulRight (stdBasisC c)).comp_memLp' hc

/-- **Paper I, Lemma 7.2 (`lem:reflection`) on `Q_s = openOriginCube s`**:
For any real `C¹` vector field `a : ℝ³ → ℝ³` with curl `ϖ = curl a` and real Helmholtz
decomposition `a = a' + ∇χ` on `Q_s`, the reflection-torus Fourier coefficients
`ahat = reflFourierCoeffVec s (reflPolar s a')` and `what = reflFourierCoeffVec s (reflAxial s ϖ)`
satisfy:
1. zero mean `ahat 0 = 0`, Hermitian reality, and polar reflection equivariance;
2. exact divergence-free condition `k_n · â_n = 0`;
3. exact curl identity `i k_n × â_n = ϖ̂_n` and `‖ϖ̂_n‖² = ‖k_n‖² ‖â_n‖²`;
4. exact Parseval norms `8 s³ ∑ ‖â_n‖² = 8 ∫_{Q_s} ‖a'‖²` and `8 s³ ∑ ‖ϖ̂_n‖² = 8 ∫_{Q_s} ‖ϖ‖²`;
5. exact quadratic form identity `∑_i qInvAxial s i ϖ_i = ∫_{Q_s} ‖a'‖²` and spectral gap
   `∫_{Q_s} ‖a'‖² ≤ (s² / (2 π²)) ∫_{Q_s} ‖ϖ‖²`. -/
theorem paperI_lemma_7_2_reflection {s : ℝ} (hs : 0 < s)
    {a : Vec3 → Vec3} (ha_cd : ContDiff ℝ 1 a)
    {χ : Vec3 → ℝ} {gχ a' : Vec3 → Vec3}
    (ha'_mem : MemLp a' 2 (volume.restrict (openOriginCube s)))
    (hχ_wg : HasWeakGradOn (openOriginCube s) (fun x => (χ x : ℂ)) (fun x => vecToComplex 3 (gχ x)))
    (ha_split : a =ᵐ[volume.restrict (openOriginCube s)] fun x => a' x + gχ x)
    (hortho : ∀ {u : Vec3 → ℂ} {gu : Vec3 → Vec3C},
      HasWeakGradOn (openOriginCube s) u gu →
      ∫ x in openOriginCube s, ∑ i : Fin 3, (a' x i : ℂ) * gu x i = 0) :
    let aC : Vec3 → Vec3C := fun x => vecToComplex 3 (a x)
    let a'C : Vec3 → Vec3C := fun x => vecToComplex 3 (a' x)
    let ϖ : Vec3 → Vec3C := curlSmooth aC
    let ahat := reflFourierCoeffVec s (reflPolar s a'C)
    let what := reflFourierCoeffVec s (reflAxial s ϖ)
    ahat 0 = 0 ∧
    (∀ n, ahat (-n) = conjVec3C (ahat n)) ∧
    (∀ σ : Fin 3 → ℤ, IsReflSign σ → ∀ n, ahat (reflInt σ n) = reflVec3C σ (ahat n)) ∧
    (∀ n, dotC (vecToComplex 3 (reflWaveVec s n)) (ahat n) = 0) ∧
    (∀ n, Complex.I • crossC (vecToComplex 3 (reflWaveVec s n)) (ahat n) = what n) ∧
    (∀ n, ‖what n‖ ^ 2 = ‖reflWaveVec s n‖ ^ 2 * ‖ahat n‖ ^ 2) ∧
    Summable (fun n => ‖ahat n‖ ^ 2) ∧
    Summable (fun n => ‖what n‖ ^ 2) ∧
    (8 * s ^ 3 * ∑' n, ‖ahat n‖ ^ 2 = 8 * ∫ x in openOriginCube s, ‖a' x‖ ^ 2) ∧
    (8 * s ^ 3 * ∑' n, ‖what n‖ ^ 2 = 8 * ∫ x in openOriginCube s, ‖ϖ x‖ ^ 2) ∧
    (∑ i : Fin 3, qInvAxial s i (fun x => ϖ x i) = ∫ x in openOriginCube s, ‖a' x‖ ^ 2) ∧
    (∫ x in openOriginCube s, ‖a' x‖ ^ 2 ≤ (s ^ 2 / (2 * Real.pi ^ 2)) * ∫ x in openOriginCube s, ‖ϖ x‖ ^ 2) := by
  intro aC a'C ϖ ahat what
  have haC_cd : ContDiff ℝ 1 aC := (vecToComplex 3).contDiff.comp ha_cd
  have hclQ : IsCompact (closure (openOriginCube s)) := by
    have hsub : openOriginCube s ⊆ closedBox (fun _ : Fin 3 => (0 : ℝ)) (fun _ : Fin 3 => s) :=
      fun x hx i => ⟨(hx i).1.le, (hx i).2.le⟩
    exact (isCompact_closedBox _ _).of_isClosed_subset isClosed_closure
      (closure_minimal hsub (isClosed_closedBox _ _))
  have ha'C_mem : MemLp a'C 2 (volume.restrict (openOriginCube s)) :=
    MemLp.of_le_mul ha'_mem
      ((vecToComplex 3).continuous.comp_aestronglyMeasurable ha'_mem.aestronglyMeasurable)
      (c := 1) (Eventually.of_forall fun x => by simp [a'C, (vecToComplex 3).norm_map])
  have hϖ_cont : Continuous ϖ := by
    have hAc : ∀ i : Fin 3, ContDiff ℝ 1 (fun x => aC x i) := fun i =>
      ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).contDiff.comp haC_cd
    have hfd : ∀ i k : Fin 3, Continuous (fun x => fderiv ℝ (fun y => aC y i) x (stdBasis k)) :=
      fun i k => ((hAc i).continuous_fderiv (by norm_num)).clm_apply continuous_const
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp (continuous_pi fun j => ?_)
    rcases fin3_cases j with rfl | rfl | rfl
    · exact (hfd 2 1).sub (hfd 1 2)
    · exact (hfd 0 2).sub (hfd 2 0)
    · exact (hfd 1 0).sub (hfd 0 1)
  have hϖ_mem : MemLp ϖ 2 (volume.restrict (openOriginCube s)) := by
    obtain ⟨M, hM⟩ := hclQ.exists_bound_of_continuousOn hϖ_cont.continuousOn
    have : IsFiniteMeasure (volume.restrict (openOriginCube s)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact volume_openOriginCube_lt_top s⟩
    exact MemLp.of_bound hϖ_cont.aestronglyMeasurable M
      (ae_restrict_of_forall_mem (measurableSet_openBox _ _) fun x hx => hM x (subset_closure hx))
  have hat_mem : MemLp (reflPolar s a'C) 2 (volume.restrict (openCube 0 (2 * s))) :=
    memLp_reflPolar hs ha'C_mem
  have hwt_mem : MemLp (reflAxial s ϖ) 2 (volume.restrict (openCube 0 (2 * s))) :=
    memLp_reflAxial hs hϖ_mem
  -- 1. Polar reflection equivariance of `ahat` and `ahat 0 = 0`.
  have hrefl : ∀ σ : Fin 3 → ℤ, IsReflSign σ → ∀ n, ahat (reflInt σ n) = reflVec3C σ (ahat n) := by
    intro σ hσ n
    let τ := intToSignTriple σ
    ext c
    simp only [ahat, reflFourierCoeffVec_apply, reflVec3C_apply, reflFourierCoeff]
    rw [← mul_assoc, mul_comm ((σ c : ℝ) : ℂ), mul_assoc]
    congr 1
    rw [← reflTorusBox_eq_openCube, ← integral_const_mul]
    have hmp := measurePreserving_reflSignVec τ
    have hpre : reflSignVec τ ⁻¹' reflTorusBox s = reflTorusBox s := by
      ext x
      simp only [mem_preimage, reflTorusBox, openBox, mem_ofPred_eq, mem_Ioo, reflSignVec_apply]
      refine forall_congr' fun k => ?_
      cases τ k
      · simp only [signVal_false, neg_one_mul]; constructor <;> intro h <;> constructor <;> linarith
      · simp only [signVal_true, one_mul]
    have hpull := hmp.setIntegral_preimage_emb (reflSignMeasEquiv τ).measurableEmbedding
      (fun y => starRingEnd ℂ (reflMode s (reflInt σ n) y) * reflPolar s a'C y c) (reflTorusBox s)
    rw [hpre] at hpull
    rw [← hpull]
    have hU_sub : (⋃ ρ : SignTriple, octantBox s ρ) ⊆ reflTorusBox s :=
      iUnion_subset fun ρ => octantBox_subset_reflTorusBox hs ρ
    have hdiff_null : volume (reflTorusBox s \ ⋃ ρ : SignTriple, octantBox s ρ) = 0 := by
      have hsub_hyp : (reflTorusBox s \ ⋃ ρ : SignTriple, octantBox s ρ) ⊆
          ⋃ k : Fin 3, {x : Vec3 | x k = 0} := by
        intro x ⟨hxT, hxNotU⟩
        by_contra hnone
        simp only [mem_iUnion, mem_ofPred_eq, not_exists] at hnone
        let ρ : SignTriple := fun k => decide (0 < x k)
        have hxρ : x ∈ octantBox s ρ := fun k => by
          have hTk := hxT k; have hne0 := hnone k
          dsimp only [ρ]
          by_cases hpos : 0 < x k
          · simp only [decide_eq_true hpos, ↓reduceIte, mem_Ioo]; exact ⟨hpos, hTk.2⟩
          · have hneg' : x k < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne0
            simp only [decide_eq_false hpos, Bool.false_eq_true, ↓reduceIte, mem_Ioo]
            exact ⟨hTk.1, hneg'⟩
        exact hxNotU (mem_iUnion.mpr ⟨ρ, hxρ⟩)
      exact measure_mono_null hsub_hyp (measure_iUnion_null_iff.mpr fun k => volume_hyperplane_eq_zero k 0)
    have hae : ∀ᵐ x ∂volume.restrict (reflTorusBox s), x ∈ ⋃ ρ : SignTriple, octantBox s ρ := by
      rw [ae_restrict_iff' (measurableSet_reflTorusBox s), ae_iff]
      have hsub : {x | ¬ (x ∈ reflTorusBox s → x ∈ ⋃ ρ : SignTriple, octantBox s ρ)} =
          reflTorusBox s \ ⋃ ρ : SignTriple, octantBox s ρ := by ext x; simp [not_imp]
      rw [hsub]; exact hdiff_null
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hxU
    rcases mem_iUnion.mp hxU with ⟨ρ, hxρ⟩
    have hxQ : reflSignVec ρ x ∈ openOriginCube s := by
      have h1 := Set.ext_iff.mp (reflSignVec_preimage_octantBox (s := s) ρ) (reflSignVec ρ x)
      simp only [mem_preimage, reflSignVec_involutive] at h1
      exact h1.mp hxρ
    have hmode : reflMode s (reflInt σ n) (reflSignVec τ x) = reflMode s n x := by
      rw [reflSignVec_intToSignTriple hσ, reflMode_reflVec3, reflInt_involutive hσ n]
    have hpol : reflPolar s a'C (reflSignVec τ x) c = ((σ c : ℝ) : ℂ) * reflPolar s a'C x c := by
      have h1 := congrArg (fun v : Vec3C => v c) (reflPolar_reflSignVec hs a'C ρ hxQ)
      rw [reflSignVec_involutive] at h1
      have h2 := congrArg (fun v : Vec3C => v c) (reflPolar_reflSignVec hs a'C (signMul τ ρ) hxQ)
      rw [← reflSignVec_comp, reflSignVec_involutive] at h2
      rw [h2, h1, reflSignVecC_apply, reflSignVecC_apply, signVal_signMul,
        signVal_intToSignTriple hσ c]
      push_cast; ring
    rw [hmode, hpol]; ring
  have hmean : ahat 0 = 0 := by
    have hneg := hrefl (fun _ => -1) (fun _ => Or.inr rfl) 0
    have hr0 : reflInt (fun _ => -1) 0 = 0 := by ext i; simp [reflInt]
    rw [hr0] at hneg
    ext c
    have hc := congrArg (fun v : Vec3C => v c) hneg
    simp only [reflVec3C_apply, Int.cast_neg, Int.cast_one, Complex.ofReal_neg, Complex.ofReal_one,
      neg_one_mul] at hc
    have h2 : (2 : ℂ) * ahat 0 c = 0 := by linear_combination hc
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  -- 2. Hermitian symmetry of `ahat`.
  have hherm : ∀ n, ahat (-n) = conjVec3C (ahat n) :=
    reflFourierCoeffVec_neg_of_real s fun x c => by
      simp [reflPolar, a'C, Complex.mul_im]
  -- 3. Divergence-free `k_n · â_n = 0` via `reflPolar_weakDivZero`.
  have hdiv : ∀ n : Fin 3 → ℤ, dotC (vecToComplex 3 (reflWaveVec s n)) (ahat n) = 0 := fun n => by
    let φ : Vec3 → ℂ := reflMode s (-n)
    have hφ_cd : ContDiff ℝ 1 φ := (contDiff_reflMode s (-n)).of_le (by simp)
    have hgrad_φ : ∀ x : Vec3, gradCComplex φ x =
        (-Complex.I * starRingEnd ℂ (reflMode s n x)) • vecToComplex 3 (reflWaveVec s n) := fun x => by
      ext j
      simp only [gradCComplex_apply, φ, fderiv_reflMode_stdBasis, reflWaveVec_neg,
        PiLp.neg_apply, Complex.ofReal_neg, PiLp.smul_apply, smul_eq_mul, vecToComplex_apply,
        reflMode_neg_conj]
      ring
    have hA_int : IntegrableOn (fun x => dotVec3C (reflPolar s a'C x) (gradCComplex φ x))
        (reflTorusBox s) volume := by
      rw [reflTorusBox_eq_openCube]
      have hgrad_mem : MemLp (gradCComplex φ) 2 (volume.restrict (openCube 0 (2 * s))) := by
        have : IsFiniteMeasure (volume.restrict (openCube 0 (2 * s))) :=
          ⟨by simp only [Measure.restrict_apply_univ]; exact volume_openCube_lt_top 0 (2 * s)⟩
        have hgc : Continuous (gradCComplex φ) := by
          rw [show gradCComplex φ = fun x =>
              (-Complex.I * starRingEnd ℂ (reflMode s n x)) • vecToComplex 3 (reflWaveVec s n) from
            funext hgrad_φ]
          exact (continuous_const.mul (Complex.continuous_conj.comp (continuous_reflMode s n))).smul continuous_const
        refine MemLp.of_bound hgc.aestronglyMeasurable ‖reflWaveVec s n‖ (Eventually.of_forall fun x => ?_)
        rw [hgrad_φ x, norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul, RCLike.norm_conj,
          norm_reflMode, one_mul, (vecToComplex 3).norm_map]
      refine (hat_mem.norm.integrable_mul hgrad_mem.norm).mono' ?_ (Eventually.of_forall fun x => norm_dotVec3C_le _ _)
      have hm : ∀ i : Fin 3, AEStronglyMeasurable (fun x => reflPolar s a'C x i * gradCComplex φ x i)
          (volume.restrict (openCube 0 (2 * s))) := fun i =>
        ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable hat_mem.aestronglyMeasurable).mul
          ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable hgrad_mem.aestronglyMeasurable)
      exact ((hm 0).add (hm 1)).add (hm 2)
    have hortho' : ∀ {u : Vec3 → ℂ} {gu : Vec3 → Vec3C},
        HasWeakGradOn (openOriginCube s) u gu →
        ∫ x in openOriginCube s, dotVec3C (a'C x) (gu x) = 0 := fun hu => by
      have h0 := hortho hu
      rw [← h0]
      refine setIntegral_congr_fun (measurableSet_openBox _ _) fun x _ => ?_
      rw [Fin.sum_univ_three]; rfl
    have h0 := reflPolar_weakDivZero hs hA_int hortho' hφ_cd
    rw [reflTorusBox_eq_openCube] at h0
    have hval : ∫ x in openCube 0 (2 * s), dotVec3C (reflPolar s a'C x) (gradCComplex φ x) =
        (-Complex.I * ((8 * s ^ 3 : ℝ) : ℂ)) * dotC (vecToComplex 3 (reflWaveVec s n)) (ahat n) := by
      have : IsFiniteMeasure (volume.restrict (openCube 0 (2 * s))) :=
        ⟨by simp only [Measure.restrict_apply_univ]; exact volume_openCube_lt_top 0 (2 * s)⟩
      have he_mem : MemLp (fun x => starRingEnd ℂ (reflMode s n x)) 2 (volume.restrict (openCube 0 (2 * s))) :=
        MemLp.of_bound (Complex.continuous_conj.comp (continuous_reflMode s n)).aestronglyMeasurable 1
          (Eventually.of_forall fun x => by simp [norm_reflMode])
      have hint_c : ∀ c : Fin 3, IntegrableOn
          (fun x => (reflWaveVec s n c : ℂ) * (starRingEnd ℂ (reflMode s n x) * reflPolar s a'C x c))
          (openCube 0 (2 * s)) volume := fun c =>
        (he_mem.integrable_mul ((EuclideanSpace.proj (𝕜 := ℂ) c).comp_memLp' hat_mem)).const_mul _
      have hpt : (fun x => dotVec3C (reflPolar s a'C x) (gradCComplex φ x)) =
          fun x => (-Complex.I) * ∑ c : Fin 3,
            (reflWaveVec s n c : ℂ) * (starRingEnd ℂ (reflMode s n x) * reflPolar s a'C x c) := by
        ext x
        rw [hgrad_φ x, Fin.sum_univ_three]
        simp only [dotVec3C, PiLp.smul_apply, smul_eq_mul, vecToComplex_apply]
        ring
      rw [hpt, integral_const_mul, integral_finsetSum Finset.univ fun c _ => hint_c c,
        Fin.sum_univ_three]
      simp_rw [integral_const_mul]
      have h8 : ∀ c : Fin 3, ∫ x in openCube 0 (2 * s), starRingEnd ℂ (reflMode s n x) * reflPolar s a'C x c =
          ((8 * s ^ 3 : ℝ) : ℂ) * ahat n c := fun c => by
        simp only [ahat, reflFourierCoeffVec_apply, reflFourierCoeff]
        rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (by positivity)), one_mul]
      rw [h8 0, h8 1, h8 2]
      unfold dotC; simp only [vecToComplex_apply]; ring
    rw [hval] at h0
    have hfac_ne : (-Complex.I * ((8 * s ^ 3 : ℝ) : ℂ)) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.2 (by positivity))
    exact (mul_eq_zero.mp h0).resolve_left hfac_ne
  -- 4. Exact curl identity `i k_n × â_n = ϖ̂_n` via `green_curl_cube_of_contDiff_periodicAxial`!
  have hcurl : ∀ n : Fin 3 → ℤ,
      Complex.I • crossC (vecToComplex 3 (reflWaveVec s n)) (ahat n) = what n := fun n => by
    ext c
    -- Build the `C^∞` `2s`-periodic axial test field `G(x) = ∑ σ, det(σ) conj(e_n(J_σ x)) J_σ e_c`.
    let Fσ : SignTriple → Vec3 → Vec3C := fun σ x =>
      ((signDet σ : ℝ) : ℂ) • (starRingEnd ℂ (reflMode s n (reflSignVec σ x)) • reflSignVecC σ (stdBasisC c))
    let G : Vec3 → Vec3C := fun x => ∑ σ : SignTriple, Fσ σ x
    have hFσ_cd : ∀ σ : SignTriple, ContDiff ℝ 1 (Fσ σ) := fun σ => by
      have hmode_cd : ContDiff ℝ 1 (fun x => starRingEnd ℂ (reflMode s n (reflSignVec σ x))) := by
        have h1 : ContDiff ℝ 1 (reflMode s (-n)) := (contDiff_reflMode s (-n)).of_le (by simp)
        have h2 : ContDiff ℝ 1 (reflSignVec σ) := (contDiff_reflSignVec σ).of_le (by simp)
        have heq : (fun x => starRingEnd ℂ (reflMode s n (reflSignVec σ x))) =
            (reflMode s (-n)) ∘ (reflSignVec σ) := funext fun x => (reflMode_neg_conj s n (reflSignVec σ x)).symm
        rw [heq]
        exact h1.comp h2
      let L : ℂ →L[ℝ] Vec3C :=
        ((ContinuousLinearMap.id ℂ ℂ).smulRight (reflSignVecC σ (stdBasisC c))).restrictScalars ℝ
      have hL : ContDiff ℝ 1 (fun x => starRingEnd ℂ (reflMode s n (reflSignVec σ x)) • reflSignVecC σ (stdBasisC c)) :=
        L.contDiff.comp hmode_cd
      have hsm : ContDiff ℝ 1 (fun x => ((signDet σ : ℝ) : ℂ) • (starRingEnd ℂ (reflMode s n (reflSignVec σ x)) • reflSignVecC σ (stdBasisC c))) :=
        (((ContinuousLinearMap.id ℂ Vec3C).restrictScalars ℝ).comp
          (((signDet σ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ Vec3C |>.restrictScalars ℝ)).contDiff.comp hL
      simpa only [Fσ] using hsm
    have hG_cd : ContDiff ℝ 1 G := ContDiff.sum fun σ _ => hFσ_cd σ
    have hG_ax : IsPeriodicAxial s G := by
      refine ⟨fun k x => ?_, fun τ x => ?_⟩
      · refine Finset.sum_congr rfl fun σ _ => ?_
        have harg : reflSignVec σ (x + (2 * s) • stdBasis k) =
            reflSignVec σ x + ((signTripleToInt σ k : ℝ) * (2 * s)) • stdBasis k := by
          ext j
          simp only [reflSignVec_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            stdBasis_apply, signVal_eq_signTripleToInt]
          split_ifs with hjk
          · subst hjk; ring
          · ring
        simp only [Fσ, harg, reflMode_periodic s (hs := hs.ne') n (reflSignVec σ x) k (signTripleToInt σ k)]
      · -- Axial parity by reindexing `σ' = signMul σ τ`!
        let eτ : SignTriple ≃ SignTriple :=
          { toFun := fun σ => signMul σ τ
            invFun := fun σ => signMul σ τ
            left_inv := fun σ => by dsimp only; rw [signMul_assoc, signMul_self]; ext i; simp [signMul]
            right_inv := fun σ => by dsimp only; rw [signMul_assoc, signMul_self]; ext i; simp [signMul] }
        have hsum_push : (signDet τ : ℂ) • reflSignVecC τ (G x) =
            ∑ σ : SignTriple, (signDet τ : ℂ) • reflSignVecC τ (Fσ σ x) := by
          ext j
          simp only [G, PiLp.smul_apply, smul_eq_mul, reflSignVecC_apply,
            WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum]
        rw [hsum_push]
        change ∑ σ : SignTriple, Fσ σ (reflSignVec τ x) = _
        rw [← Equiv.sum_comp eτ]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have h1 : reflSignVec (signMul σ τ) (reflSignVec τ x) = reflSignVec σ x := by
          rw [reflSignVec_comp, signMul_assoc, signMul_self]
          ext i; simp [reflSignVec_apply, signMul]
        have h2 : reflSignVecC (signMul σ τ) (stdBasisC c) =
            reflSignVecC τ (reflSignVecC σ (stdBasisC c)) := by
          rw [signMul_comm, ← reflSignVecC_comp]
        simp only [eτ, Equiv.coe_fn_mk, Fσ, h1, h2, signDet_signMul, Complex.ofReal_mul,
          reflSignVecC_smul]
        ext j
        simp only [PiLp.smul_apply, smul_eq_mul]
        ring
    -- Apply smooth Green's formula to `aC` and `G`, and cancel `gχ` via `integral_weakGrad_dot_curl_periodicAxial_eq_zero`.
    have hgreen := green_curl_cube_of_contDiff_periodicAxial hs haC_cd hG_cd hG_ax
    have hgχ_zero := integral_weakGrad_dot_curl_periodicAxial_eq_zero hs hχ_wg hG_cd hG_ax
    have hcurlG_cont : Continuous (curlSmooth G) := by
      have hGc : ∀ i : Fin 3, ContDiff ℝ 1 (fun x => G x i) := fun i =>
        ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).contDiff.comp hG_cd
      have hfd : ∀ i k : Fin 3, Continuous (fun x => fderiv ℝ (fun y => G y i) x (stdBasis k)) :=
        fun i k => ((hGc i).continuous_fderiv (by norm_num)).clm_apply continuous_const
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp (continuous_pi fun j => ?_)
      rcases fin3_cases j with rfl | rfl | rfl
      · exact (hfd 2 1).sub (hfd 1 2)
      · exact (hfd 0 2).sub (hfd 2 0)
      · exact (hfd 1 0).sub (hfd 0 1)
    have hcurlG_mem : MemLp (curlSmooth G) 2 (volume.restrict (openOriginCube s)) := by
      obtain ⟨M, hM⟩ := hclQ.exists_bound_of_continuousOn hcurlG_cont.continuousOn
      have : IsFiniteMeasure (volume.restrict (openOriginCube s)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact volume_openOriginCube_lt_top s⟩
      exact MemLp.of_bound hcurlG_cont.aestronglyMeasurable M
        (ae_restrict_of_forall_mem (measurableSet_openBox _ _) fun x hx => hM x (subset_closure hx))
    have hdot_int : ∀ {F : Vec3 → Vec3C}, MemLp F 2 (volume.restrict (openOriginCube s)) →
        IntegrableOn (fun x => dotVec3C (F x) (curlSmooth G x)) (openOriginCube s) volume := fun {F} hF => by
      refine (hF.norm.integrable_mul hcurlG_mem.norm).mono' ?_ (Eventually.of_forall fun x => norm_dotVec3C_le _ _)
      have hm : ∀ i : Fin 3, AEStronglyMeasurable (fun x => F x i * curlSmooth G x i) (volume.restrict (openOriginCube s)) := fun i =>
        ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable hF.aestronglyMeasurable).mul
          ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable hcurlG_mem.aestronglyMeasurable)
      exact ((hm 0).add (hm 1)).add (hm 2)
    have hgreen_a' : ∫ x in openOriginCube s, dotVec3C (ϖ x) (G x) =
        ∫ x in openOriginCube s, dotVec3C (a'C x) (curlSmooth G x) := by
      rw [hgreen]
      have hae_dot : (fun x => dotVec3C (aC x) (curlSmooth G x)) =ᵐ[volume.restrict (openOriginCube s)]
          fun x => dotVec3C (a'C x) (curlSmooth G x) + dotVec3C (vecToComplex 3 (gχ x)) (curlSmooth G x) := by
        filter_upwards [ha_split] with x hx
        simp only [aC, a'C, hx, dotVec3C, vecToComplex_apply, PiLp.add_apply, Complex.ofReal_add]
        ring
      rw [integral_congr_ae hae_dot, integral_add (hdot_int ha'C_mem) (hdot_int hχ_wg.2.1),
        hgχ_zero, add_zero]
    -- Evaluate LHS `∫_{Q_s} ϖ · G = (8 s³) * what n c`!
    have hLHS : ∫ x in openOriginCube s, dotVec3C (ϖ x) (G x) =
        ((8 * s ^ 3 : ℝ) : ℂ) * what n c := by
      have hterm_int : ∀ σ : SignTriple, IntegrableOn (fun x => dotVec3C (ϖ x) (Fσ σ x))
          (openOriginCube s) volume := fun σ => by
        have hc : Continuous (fun x => dotVec3C (ϖ x) (Fσ σ x)) := by
          unfold dotVec3C
          have hm : ∀ j : Fin 3, Continuous (fun x => ϖ x j * Fσ σ x j) := fun j =>
            ((EuclideanSpace.proj (𝕜 := ℂ) j).continuous.comp hϖ_cont).mul
              ((EuclideanSpace.proj (𝕜 := ℂ) j).continuous.comp (hFσ_cd σ).continuous)
          exact ((hm 0).add (hm 1)).add (hm 2)
        exact (hc.continuousOn.integrableOn_compact hclQ).mono_set subset_closure
      have hpt : (fun x => dotVec3C (ϖ x) (G x)) = fun x => ∑ σ : SignTriple, dotVec3C (ϖ x) (Fσ σ x) := by
        ext x
        simp only [dotVec3C, G, WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum, Finset.sum_add_distrib]
      rw [hpt, integral_finsetSum Finset.univ fun σ _ => hterm_int σ]
      have hoct : ∀ σ : SignTriple, ∫ x in openOriginCube s, dotVec3C (ϖ x) (Fσ σ x) =
          ∫ x in openOriginCube s, starRingEnd ℂ (reflMode s n (reflSignVec σ x)) *
            reflAxial s ϖ (reflSignVec σ x) c := fun σ =>
        setIntegral_congr_fun (measurableSet_openBox _ _) fun x hx => by
          rw [reflAxial_reflSignVec hs ϖ σ hx]
          have hd : dotVec3C (ϖ x) (reflSignVecC σ (stdBasisC c)) =
              dotVec3C (reflSignVecC σ (ϖ x)) (stdBasisC c) := by
            have := dotVec3C_reflSignVecC σ (ϖ x) (reflSignVecC σ (stdBasisC c))
            rw [reflSignVecC_involutive] at this
            exact this.symm
          have hstd : ∀ v : Vec3C, dotVec3C v (stdBasisC c) = v c := fun v => by
            rcases fin3_cases c with rfl | rfl | rfl <;> simp [dotVec3C, stdBasisC_apply]
          have h1 : dotVec3C (ϖ x) (Fσ σ x) =
              ((signDet σ : ℝ) : ℂ) * starRingEnd ℂ (reflMode s n (reflSignVec σ x)) *
                dotVec3C (ϖ x) (reflSignVecC σ (stdBasisC c)) := by
            simp only [Fσ, dotVec3C, PiLp.smul_apply, smul_eq_mul]; ring
          rw [h1, hd, hstd]
          simp only [PiLp.smul_apply, smul_eq_mul]; ring
      simp_rw [hoct]
      have hint_T : IntegrableOn (fun y => starRingEnd ℂ (reflMode s n y) * reflAxial s ϖ y c)
          (reflTorusBox s) volume := by
        rw [reflTorusBox_eq_openCube]
        have : IsFiniteMeasure (volume.restrict (openCube 0 (2 * s))) :=
          ⟨by simp only [Measure.restrict_apply_univ]; exact volume_openCube_lt_top 0 (2 * s)⟩
        have he_mem : MemLp (fun y => starRingEnd ℂ (reflMode s n y)) 2 (volume.restrict (openCube 0 (2 * s))) :=
          MemLp.of_bound (Complex.continuous_conj.comp (continuous_reflMode s n)).aestronglyMeasurable 1
            (Eventually.of_forall fun y => by simp [norm_reflMode])
        exact he_mem.integrable_mul ((EuclideanSpace.proj (𝕜 := ℂ) c).comp_memLp' hwt_mem)
      rw [← setIntegral_reflTorusBox_eq_sum_octants hs hint_T, reflTorusBox_eq_openCube]
      simp only [what, reflFourierCoeffVec_apply, reflFourierCoeff]
      rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (by positivity)), one_mul]
    -- Compute `curlSmooth (Fσ σ)` explicitly and evaluate RHS `∫_{Q_s} a'C · curlSmooth G`!
    have hcurl_Fσ : ∀ (σ : SignTriple) (v : Vec3C) (x : Vec3),
        dotVec3C v (curlSmooth (Fσ σ) x) =
          starRingEnd ℂ (reflMode s n (reflSignVec σ x)) *
            (Complex.I • crossC (vecToComplex 3 (reflWaveVec s n)) (reflSignVecC σ v)) c := by
      intro σ v x
      have hfd_phase : ∀ j : Fin 3,
          fderiv ℝ (fun y => starRingEnd ℂ (reflMode s n (reflSignVec σ y))) x (stdBasis j) =
            -Complex.I * (reflWaveVec s n j : ℂ) * (signVal (σ j) : ℂ) *
              starRingEnd ℂ (reflMode s n (reflSignVec σ x)) := fun j => by
        have heq : (fun y => starRingEnd ℂ (reflMode s n (reflSignVec σ y))) =
            fun y => reflMode s (-n) (reflSignVec σ y) := by
          ext y; exact (reflMode_neg_conj s n (reflSignVec σ y)).symm
        rw [heq]
        have hd := ((contDiff_reflMode s (-n)).differentiable (by simp) (reflSignVec σ x)).hasFDerivAt.comp x
          (hasFDerivAt_reflSignVec σ x)
        change fderiv ℝ (reflMode s (-n) ∘ reflSignVec σ) x (stdBasis j) = _
        rw [hd.fderiv]
        simp only [ContinuousLinearMap.comp_apply, reflSignCLM_apply, reflSignVec_stdBasis, map_smul,
          Complex.real_smul, fderiv_reflMode_stdBasis, reflWaveVec_neg, PiLp.neg_apply,
          Complex.ofReal_neg, reflMode_neg_conj]
        ring
      have hfd_Fσ : ∀ (a_idx j : Fin 3),
          fderiv ℝ (fun y => Fσ σ y a_idx) x (stdBasis j) =
            ((signDet σ : ℝ) : ℂ) * (reflSignVecC σ (stdBasisC c) a_idx) *
              (-Complex.I * (reflWaveVec s n j : ℂ) * (signVal (σ j) : ℂ) *
                starRingEnd ℂ (reflMode s n (reflSignVec σ x))) := fun a_idx j => by
        have heq : (fun y => Fσ σ y a_idx) =
            fun y => (((signDet σ : ℝ) : ℂ) * (reflSignVecC σ (stdBasisC c) a_idx)) *
              starRingEnd ℂ (reflMode s n (reflSignVec σ y)) := by
          ext y; simp only [Fσ, PiLp.smul_apply, smul_eq_mul]; ring
        rw [heq]
        have hphase_diff : DifferentiableAt ℝ (fun y => starRingEnd ℂ (reflMode s n (reflSignVec σ y))) x := by
          have hm1 : ContDiff ℝ 1 (reflMode s (-n)) := (contDiff_reflMode s (-n)).of_le (by simp)
          have hm2 : ContDiff ℝ 1 (reflSignVec σ) := (contDiff_reflSignVec σ).of_le (by simp)
          have h1 : ContDiff ℝ 1 (fun y => reflMode s (-n) (reflSignVec σ y)) := hm1.comp hm2
          refine (h1.differentiable (by norm_num) x).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
          exact (reflMode_neg_conj s n (reflSignVec σ y)).symm
        have hd := hphase_diff.hasFDerivAt.const_mul
          (((signDet σ : ℝ) : ℂ) * (reflSignVecC σ (stdBasisC c) a_idx))
        rw [hd.fderiv, smul_apply, smul_eq_mul, hfd_phase j]
      simp only [dotVec3C, curlSmooth, curlC_apply_0, curlC_apply_1, curlC_apply_2,
        gradCComplex_apply, hfd_Fσ, reflSignVecC_apply, stdBasisC_apply, PiLp.smul_apply,
        smul_eq_mul, signDet, Complex.ofReal_mul]
      rcases fin3_cases c with rfl | rfl | rfl
      · simp only [crossC_apply_0, reflSignVecC_apply, vecToComplex_apply, ↓reduceIte, Fin.reduceEq,
          mul_zero, zero_mul, sub_zero, zero_sub]
        generalize σ 0 = b0; generalize σ 1 = b1; generalize σ 2 = b2
        cases b0 <;> cases b1 <;> cases b2 <;> simp [signVal] <;> ring
      · simp only [crossC_apply_1, reflSignVecC_apply, vecToComplex_apply, ↓reduceIte, Fin.reduceEq,
          mul_zero, zero_mul, sub_zero, zero_sub]
        generalize σ 0 = b0; generalize σ 1 = b1; generalize σ 2 = b2
        cases b0 <;> cases b1 <;> cases b2 <;> simp [signVal] <;> ring
      · simp only [crossC_apply_2, reflSignVecC_apply, vecToComplex_apply, ↓reduceIte, Fin.reduceEq,
          mul_zero, zero_mul, sub_zero, zero_sub]
        generalize σ 0 = b0; generalize σ 1 = b1; generalize σ 2 = b2
        cases b0 <;> cases b1 <;> cases b2 <;> simp [signVal] <;> ring
    have hcurl_G : ∀ x : Vec3, curlSmooth G x = ∑ σ : SignTriple, curlSmooth (Fσ σ) x := fun x => by
      have hfd_sum : ∀ (a_idx j : Fin 3),
          fderiv ℝ (fun y => G y a_idx) x (stdBasis j) =
            ∑ σ : SignTriple, fderiv ℝ (fun y => Fσ σ y a_idx) x (stdBasis j) := fun a_idx j => by
        have heq : (fun y => G y a_idx) = ∑ σ : SignTriple, fun y => Fσ σ y a_idx := by
          ext y; simp [G, WithLp.ofLp_sum]
        rw [heq]
        have hdiff : ∀ σ : SignTriple, DifferentiableAt ℝ (fun y => Fσ σ y a_idx) x := fun σ =>
          (((EuclideanSpace.proj (𝕜 := ℂ) a_idx).restrictScalars ℝ).contDiff.comp (hFσ_cd σ)).differentiable (by norm_num) x
        have hd := HasFDerivAt.sum fun σ (_ : σ ∈ Finset.univ) => (hdiff σ).hasFDerivAt
        rw [hd.fderiv]; simp
      ext k
      rcases fin3_cases k with rfl | rfl | rfl <;>
        simp [curlSmooth, curlC_apply_0, curlC_apply_1, curlC_apply_2, gradCComplex_apply,
          hfd_sum, WithLp.ofLp_sum, Finset.sum_sub_distrib]
    have hRHS : ∫ x in openOriginCube s, dotVec3C (a'C x) (curlSmooth G x) =
        ((8 * s ^ 3 : ℝ) : ℂ) * (Complex.I • crossC (vecToComplex 3 (reflWaveVec s n)) (ahat n)) c := by
      have hpt : (fun x => dotVec3C (a'C x) (curlSmooth G x)) =
          fun x => ∑ σ : SignTriple, dotVec3C (a'C x) (curlSmooth (Fσ σ) x) := by
        ext x
        rw [hcurl_G x]
        simp only [dotVec3C, WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum, Finset.sum_add_distrib]
      have hterm_int : ∀ σ : SignTriple,
          IntegrableOn (fun x => dotVec3C (a'C x) (curlSmooth (Fσ σ) x)) (openOriginCube s) volume := fun σ => by
        have hF_c : Continuous (curlSmooth (Fσ σ)) := by
          have hFc : ∀ i : Fin 3, ContDiff ℝ 1 (fun x => Fσ σ x i) := fun i =>
            ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).contDiff.comp (hFσ_cd σ)
          have hfd : ∀ i k : Fin 3, Continuous (fun x => fderiv ℝ (fun y => Fσ σ y i) x (stdBasis k)) :=
            fun i k => ((hFc i).continuous_fderiv (by norm_num)).clm_apply continuous_const
          refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp (continuous_pi fun j => ?_)
          rcases fin3_cases j with rfl | rfl | rfl
          · exact (hfd 2 1).sub (hfd 1 2)
          · exact (hfd 0 2).sub (hfd 2 0)
          · exact (hfd 1 0).sub (hfd 0 1)
        have hF_mem : MemLp (curlSmooth (Fσ σ)) 2 (volume.restrict (openOriginCube s)) := by
          obtain ⟨M, hM⟩ := hclQ.exists_bound_of_continuousOn hF_c.continuousOn
          have : IsFiniteMeasure (volume.restrict (openOriginCube s)) :=
            ⟨by rw [Measure.restrict_apply_univ]; exact volume_openOriginCube_lt_top s⟩
          exact MemLp.of_bound hF_c.aestronglyMeasurable M
            (ae_restrict_of_forall_mem (measurableSet_openBox _ _) fun x hx => hM x (subset_closure hx))
        refine (ha'C_mem.norm.integrable_mul hF_mem.norm).mono' ?_ (Eventually.of_forall fun x => norm_dotVec3C_le _ _)
        have hm : ∀ i : Fin 3, AEStronglyMeasurable (fun x => a'C x i * curlSmooth (Fσ σ) x i)
            (volume.restrict (openOriginCube s)) := fun i =>
          ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable ha'C_mem.aestronglyMeasurable).mul
            ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable hF_mem.aestronglyMeasurable)
        exact ((hm 0).add (hm 1)).add (hm 2)
      rw [hpt, integral_finsetSum Finset.univ fun σ _ => hterm_int σ]
      have hoct : ∀ σ : SignTriple, ∫ x in openOriginCube s, dotVec3C (a'C x) (curlSmooth (Fσ σ) x) =
          ∫ x in openOriginCube s, starRingEnd ℂ (reflMode s n (reflSignVec σ x)) *
            (Complex.I • crossC (vecToComplex 3 (reflWaveVec s n)) (reflPolar s a'C (reflSignVec σ x))) c := fun σ =>
        setIntegral_congr_fun (measurableSet_openBox _ _) fun x hx => by
          rw [hcurl_Fσ σ (a'C x) x, reflPolar_reflSignVec hs a'C σ hx]
      simp_rw [hoct]
      have hint_T : IntegrableOn (fun y => starRingEnd ℂ (reflMode s n y) *
            (Complex.I • crossC (vecToComplex 3 (reflWaveVec s n)) (reflPolar s a'C y)) c)
          (reflTorusBox s) volume := by
        rw [reflTorusBox_eq_openCube]
        have : IsFiniteMeasure (volume.restrict (openCube 0 (2 * s))) :=
          ⟨by simp only [Measure.restrict_apply_univ]; exact volume_openCube_lt_top 0 (2 * s)⟩
        have he_mem : MemLp (fun y => starRingEnd ℂ (reflMode s n y)) 2 (volume.restrict (openCube 0 (2 * s))) :=
          MemLp.of_bound (Complex.continuous_conj.comp (continuous_reflMode s n)).aestronglyMeasurable 1
            (Eventually.of_forall fun y => by simp [norm_reflMode])
        have hcross_mem : MemLp (fun y => (Complex.I • crossC (vecToComplex 3 (reflWaveVec s n)) (reflPolar s a'C y)) c)
            2 (volume.restrict (openCube 0 (2 * s))) := by
          have hc_mem : ∀ j : Fin 3, MemLp (fun y => reflPolar s a'C y j) 2 (volume.restrict (openCube 0 (2 * s))) :=
            fun j => (EuclideanSpace.proj (𝕜 := ℂ) j).comp_memLp' hat_mem
          rcases fin3_cases c with rfl | rfl | rfl
          · simp only [PiLp.smul_apply, smul_eq_mul, crossC_apply_0]
            exact (((hc_mem 2).const_mul _).sub ((hc_mem 1).const_mul _)).const_mul _
          · simp only [PiLp.smul_apply, smul_eq_mul, crossC_apply_1]
            exact (((hc_mem 0).const_mul _).sub ((hc_mem 2).const_mul _)).const_mul _
          · simp only [PiLp.smul_apply, smul_eq_mul, crossC_apply_2]
            exact (((hc_mem 1).const_mul _).sub ((hc_mem 0).const_mul _)).const_mul _
        exact he_mem.integrable_mul hcross_mem
      rw [← setIntegral_reflTorusBox_eq_sum_octants hs hint_T, reflTorusBox_eq_openCube]
      have : IsFiniteMeasure (volume.restrict (openCube 0 (2 * s))) :=
        ⟨by simp only [Measure.restrict_apply_univ]; exact volume_openCube_lt_top 0 (2 * s)⟩
      have he_mem : MemLp (fun y => starRingEnd ℂ (reflMode s n y)) 2 (volume.restrict (openCube 0 (2 * s))) :=
        MemLp.of_bound (Complex.continuous_conj.comp (continuous_reflMode s n)).aestronglyMeasurable 1
          (Eventually.of_forall fun y => by simp [norm_reflMode])
      have hint_j : ∀ j : Fin 3, IntegrableOn (fun y => starRingEnd ℂ (reflMode s n y) * reflPolar s a'C y j)
          (openCube 0 (2 * s)) volume := fun j =>
        he_mem.integrable_mul ((EuclideanSpace.proj (𝕜 := ℂ) j).comp_memLp' hat_mem)
      have h8j : ∀ j : Fin 3, ∫ y in openCube 0 (2 * s), starRingEnd ℂ (reflMode s n y) * reflPolar s a'C y j =
          ((8 * s ^ 3 : ℝ) : ℂ) * ahat n j := fun j => by
        simp only [ahat, reflFourierCoeffVec_apply, reflFourierCoeff]
        rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (by positivity)), one_mul]
      rcases fin3_cases c with rfl | rfl | rfl
      · have heq : (fun y => starRingEnd ℂ (reflMode s n y) *
            (Complex.I • crossC (vecToComplex 3 (reflWaveVec s n)) (reflPolar s a'C y)) 0) =
            fun y => (Complex.I * (reflWaveVec s n 1 : ℂ)) * (starRingEnd ℂ (reflMode s n y) * reflPolar s a'C y 2) -
              (Complex.I * (reflWaveVec s n 2 : ℂ)) * (starRingEnd ℂ (reflMode s n y) * reflPolar s a'C y 1) := by
          ext y; simp only [PiLp.smul_apply, smul_eq_mul, crossC_apply_0, vecToComplex_apply]; ring
        rw [heq, integral_sub ((hint_j 2).const_mul _) ((hint_j 1).const_mul _),
          integral_const_mul, integral_const_mul, h8j 2, h8j 1]
        simp only [PiLp.smul_apply, smul_eq_mul, crossC_apply_0, vecToComplex_apply]; ring
      · have heq : (fun y => starRingEnd ℂ (reflMode s n y) *
            (Complex.I • crossC (vecToComplex 3 (reflWaveVec s n)) (reflPolar s a'C y)) 1) =
            fun y => (Complex.I * (reflWaveVec s n 2 : ℂ)) * (starRingEnd ℂ (reflMode s n y) * reflPolar s a'C y 0) -
              (Complex.I * (reflWaveVec s n 0 : ℂ)) * (starRingEnd ℂ (reflMode s n y) * reflPolar s a'C y 2) := by
          ext y; simp only [PiLp.smul_apply, smul_eq_mul, crossC_apply_1, vecToComplex_apply]; ring
        rw [heq, integral_sub ((hint_j 0).const_mul _) ((hint_j 2).const_mul _),
          integral_const_mul, integral_const_mul, h8j 0, h8j 2]
        simp only [PiLp.smul_apply, smul_eq_mul, crossC_apply_1, vecToComplex_apply]; ring
      · have heq : (fun y => starRingEnd ℂ (reflMode s n y) *
            (Complex.I • crossC (vecToComplex 3 (reflWaveVec s n)) (reflPolar s a'C y)) 2) =
            fun y => (Complex.I * (reflWaveVec s n 0 : ℂ)) * (starRingEnd ℂ (reflMode s n y) * reflPolar s a'C y 1) -
              (Complex.I * (reflWaveVec s n 1 : ℂ)) * (starRingEnd ℂ (reflMode s n y) * reflPolar s a'C y 0) := by
          ext y; simp only [PiLp.smul_apply, smul_eq_mul, crossC_apply_2, vecToComplex_apply]; ring
        rw [heq, integral_sub ((hint_j 1).const_mul _) ((hint_j 0).const_mul _),
          integral_const_mul, integral_const_mul, h8j 1, h8j 0]
        simp only [PiLp.smul_apply, smul_eq_mul, crossC_apply_2, vecToComplex_apply]; ring
    rw [hLHS, hRHS] at hgreen_a'
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by positivity : (8 * s ^ 3 : ℝ) ≠ 0)) hgreen_a'.symm
  -- 5. Mode-by-mode energy identity `‖what n‖² = ‖k_n‖² ‖ahat n‖²`.
  have hmode_norm : ∀ n, ‖what n‖ ^ 2 = ‖reflWaveVec s n‖ ^ 2 * ‖ahat n‖ ^ 2 := fun n => by
    rw [← hcurl n, norm_smul, Complex.norm_I, one_mul, norm_sq_crossC_of_dotC_eq_zero (hdiv n)]
  -- 6. Parseval norm identities!
  have hsumm_a : Summable fun n => ‖ahat n‖ ^ 2 := summable_norm_sq_reflFourierCoeffVec hs hat_mem
  have hsumm_w : Summable fun n => ‖what n‖ ^ 2 := summable_norm_sq_reflFourierCoeffVec hs hwt_mem
  have hL2_a : 8 * s ^ 3 * ∑' n, ‖ahat n‖ ^ 2 = 8 * ∫ x in openOriginCube s, ‖a' x‖ ^ 2 := by
    rw [← integral_norm_sq_eq_reflFourierCoeffVec hs hat_mem, ← reflTorusBox_eq_openCube,
      integral_reflPolar_norm_sq hs (by rw [reflTorusBox_eq_openCube]; exact hat_mem.norm.integrable_sq)]
    congr 1
    refine setIntegral_congr_fun (measurableSet_openBox _ _) fun x _ => ?_
    simp [a'C, (vecToComplex 3).norm_map]
  have hL2_w : 8 * s ^ 3 * ∑' n, ‖what n‖ ^ 2 = 8 * ∫ x in openOriginCube s, ‖ϖ x‖ ^ 2 := by
    rw [← integral_norm_sq_eq_reflFourierCoeffVec hs hwt_mem, ← reflTorusBox_eq_openCube,
      integral_reflAxial_norm_sq hs (by rw [reflTorusBox_eq_openCube]; exact hwt_mem.norm.integrable_sq)]
  -- 7. Exact quadratic form identity `∑_i qInvAxial s i ϖ_i = ∫_{Q_s} ‖a'‖²` and spectral gap!
  have hqInv_sum : ∑ i : Fin 3, qInvAxial s i (fun x => ϖ x i) = ∫ x in openOriginCube s, ‖a' x‖ ^ 2 := by
    have hϖ_i : ∀ i : Fin 3, MemLp (fun x => ϖ x i) 2 (volume.restrict (openOriginCube s)) :=
      fun i => (EuclideanSpace.proj (𝕜 := ℂ) i).comp_memLp' hϖ_mem
    unfold qInvAxial
    rw [← Finset.mul_sum, ← Summable.tsum_finsetSum fun i _ => summable_qInvAxial_term hs i (hϖ_i i)]
    have hterm_eq : ∀ n : Fin 3 → ℤ,
        (∑ i : Fin 3, if n = 0 then (0 : ℝ) else
            ‖reflFourierCoeff s (reflAxialScalar s i (fun x => ϖ x i)) n‖ ^ 2 / ‖reflWaveVec s n‖ ^ 2) =
          ‖ahat n‖ ^ 2 := fun n => by
      by_cases hn : n = 0
      · subst hn; simp [hmean]
      · simp only [hn, ↓reduceIte, ← Finset.sum_div]
        have hnum : ∑ i : Fin 3, ‖reflFourierCoeff s (reflAxialScalar s i (fun x => ϖ x i)) n‖ ^ 2 =
            ‖what n‖ ^ 2 := by
          rw [norm_sq_vecC]; rfl
        rw [hnum, hmode_norm n]
        have hkn_pos : 0 < ‖reflWaveVec s n‖ ^ 2 := by
          rw [norm_sq_reflWaveVec]
          have h1 := one_le_intNormSq_of_ne_zero hn
          have heq : intSqNorm3 n = intNormSq n := by unfold intSqNorm3 intNormSq; rw [Fin.sum_univ_three]
          have : 0 < intSqNorm3 n := by linarith
          positivity
        have hkn_ne : ‖reflWaveVec s n‖ ≠ 0 := by
          intro h0
          rw [h0] at hkn_pos
          norm_num at hkn_pos
        field_simp [hkn_ne]
    simp_rw [hterm_eq]
    linarith
  have hgap : ∫ x in openOriginCube s, ‖a' x‖ ^ 2 ≤
      (s ^ 2 / (2 * Real.pi ^ 2)) * ∫ x in openOriginCube s, ‖ϖ x‖ ^ 2 := by
    have hϖ_i : ∀ i : Fin 3, MemLp (fun x => ϖ x i) 2 (volume.restrict (openOriginCube s)) :=
      fun i => (EuclideanSpace.proj (𝕜 := ℂ) i).comp_memLp' hϖ_mem
    calc ∫ x in openOriginCube s, ‖a' x‖ ^ 2
        = ∑ i : Fin 3, qInvAxial s i (fun x => ϖ x i) := hqInv_sum.symm
      _ ≤ ∑ i : Fin 3, (s ^ 2 / (2 * Real.pi ^ 2)) * ∫ x in openOriginCube s, ‖ϖ x i‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => qInvAxial_le_spectral_gap hs i (hϖ_i i)
      _ = (s ^ 2 / (2 * Real.pi ^ 2)) * ∑ i : Fin 3, ∫ x in openOriginCube s, ‖ϖ x i‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ = (s ^ 2 / (2 * Real.pi ^ 2)) * ∫ x in openOriginCube s, ‖ϖ x‖ ^ 2 := by
          congr 1
          rw [← integral_finsetSum Finset.univ fun i _ => (hϖ_i i).norm.integrable_sq]
          refine setIntegral_congr_fun (measurableSet_openBox _ _) fun x _ => ?_
          rw [norm_sq_vecC]
  exact ⟨hmean, hherm, hrefl, hdiv, hcurl, hmode_norm, hsumm_a, hsumm_w, hL2_a, hL2_w,
    hqInv_sum, hgap⟩

/-- **Paper I, Lemma 7.4 (`lem:L6`) on `Q_s = openOriginCube s` (Sharp Vector `L⁶` and `L³` Bounds)**:
Under the Helmholtz decomposition `a = a' + ∇χ` on `Q_s`,
`‖a'‖_{L⁶(Q_s)} ≤ 2 S_* ‖ϖ‖_{L²(Q_s)}` (exact constant `2 S_*`, no `√3` loss!) and
`‖a'‖_{L³(Q_s)}² ≤ ‖a'‖_{L²(Q_s)} ‖a'‖_{L⁶(Q_s)}`. -/
theorem paperI_lemma_7_4_L6_origin {s : ℝ} (hs : 0 < s)
    {a : Vec3 → Vec3} (ha_cd : ContDiff ℝ 1 a)
    {χ : Vec3 → ℝ} {gχ a' : Vec3 → Vec3}
    (ha'_mem : MemLp a' 2 (volume.restrict (openOriginCube s)))
    (hχ_wg : HasWeakGradOn (openOriginCube s) (fun x => (χ x : ℂ)) (fun x => vecToComplex 3 (gχ x)))
    (ha_split : a =ᵐ[volume.restrict (openOriginCube s)] fun x => a' x + gχ x)
    (hortho : ∀ {u : Vec3 → ℂ} {gu : Vec3 → Vec3C},
      HasWeakGradOn (openOriginCube s) u gu →
      ∫ x in openOriginCube s, ∑ i : Fin 3, (a' x i : ℂ) * gu x i = 0) :
    let ϖ : Vec3 → Vec3C := curlSmooth (fun x => vecToComplex 3 (a x))
    MemLp a' 6 (volume.restrict (openOriginCube s)) ∧
    (∫ x in openOriginCube s, ‖a' x‖ ^ 6) ^ ((1 : ℝ) / 6) ≤
      2 * cubeSobolevPoincareConst * Real.sqrt (∫ x in openOriginCube s, ‖ϖ x‖ ^ 2) ∧
    (∫ x in openOriginCube s, ‖a' x‖ ^ 3) ^ ((2 : ℝ) / 3) ≤
      Real.sqrt (∫ x in openOriginCube s, ‖a' x‖ ^ 2) *
        (∫ x in openOriginCube s, ‖a' x‖ ^ 6) ^ ((1 : ℝ) / 6) := by
  intro ϖ
  let a'C : Vec3 → Vec3C := fun x => vecToComplex 3 (a' x)
  let atilde : Vec3 → Vec3C := reflPolar s a'C
  let ahat := reflFourierCoeffVec s atilde
  obtain ⟨hmean, _, _, _, _, hmode_norm, _, hsumm_w, _, hL2_w, _, _⟩ :=
    paperI_lemma_7_2_reflection hs ha_cd ha'_mem hχ_wg ha_split hortho
  have ha'C_mem : MemLp a'C 2 (volume.restrict (openOriginCube s)) :=
    MemLp.of_le_mul ha'_mem
      ((vecToComplex 3).continuous.comp_aestronglyMeasurable ha'_mem.aestronglyMeasurable)
      (c := 1) (Eventually.of_forall fun x => by simp [a'C, (vecToComplex 3).norm_map])
  have hat_mem : MemLp atilde 2 (volume.restrict (openCube 0 (2 * s))) :=
    memLp_reflPolar hs ha'C_mem
  have hH1_summ : Summable fun n => ‖reflWaveVec s n‖ ^ 2 * ‖ahat n‖ ^ 2 :=
    hsumm_w.congr fun n => hmode_norm n
  -- Step 1: Each component `atilde · c` lies in `H¹((-s, s)³)` with zero mean and exact Dirichlet energy!
  have hcomp_H1 : ∀ c : Fin 3, ∃ Gc : Vec3 → Vec3C,
      HasWeakGradOn (openCube 0 (2 * s)) (fun x => atilde x c) Gc ∧
      (∫ x in openCube 0 (2 * s), atilde x c = 0) ∧
      (∫ x in openCube 0 (2 * s), ‖Gc x‖ ^ 2 =
        8 * s ^ 3 * ∑' n, ‖reflWaveVec s n‖ ^ 2 * ‖ahat n c‖ ^ 2) := fun c => by
    have hGc_summ : ∀ j : Fin 3,
        Summable fun n => ‖Complex.I * (reflWaveVec s n j : ℂ) * ahat n c‖ ^ 2 := fun j => by
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) hH1_summ
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs]
      have h1 : (reflWaveVec s n j) ^ 2 ≤ ‖reflWaveVec s n‖ ^ 2 := by
        rw [norm_sq_vec]
        exact Finset.single_le_sum (f := fun k : Fin 3 => (reflWaveVec s n k) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      have h2 : ‖ahat n c‖ ^ 2 ≤ ‖ahat n‖ ^ 2 := by
        rw [norm_sq_vecC]
        exact Finset.single_le_sum (f := fun k : Fin 3 => ‖ahat n k‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
      exact mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
    have hex : ∀ j : Fin 3, ∃ Gcj : Vec3 → ℂ,
        MemLp Gcj 2 (volume.restrict (openCube 0 (2 * s))) ∧
        Tendsto (fun N : ℕ => ∫ x in openCube 0 (2 * s),
            ‖(∑ n ∈ intBox3 N, reflMode s n x * (Complex.I * (reflWaveVec s n j : ℂ) * ahat n c)) -
              Gcj x‖ ^ 2) atTop (𝓝 0) ∧
        ∫ x in openCube 0 (2 * s), ‖Gcj x‖ ^ 2 =
          8 * s ^ 3 * ∑' n, ‖Complex.I * (reflWaveVec s n j : ℂ) * ahat n c‖ ^ 2 :=
      fun j => exists_L2_reflFourier_limit hs _ (hGc_summ j)
    choose Gcj hGcj_mem hGcj_lim hGcj_norm using hex
    let Gc : Vec3 → Vec3C := fun x => (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => Gcj j x
    have hGc_mem : MemLp Gc 2 (volume.restrict (openCube 0 (2 * s))) := by
      have hGc_eq : Gc = fun x => ∑ j : Fin 3, Gcj j x • stdBasisC j := by
        ext x k; simp [Gc, WithLp.equiv_symm_apply, Finset.sum_apply]
      rw [hGc_eq]
      exact memLp_finsetSum Finset.univ fun j _ =>
        ((ContinuousLinearMap.id ℂ ℂ).smulRight (stdBasisC j)).comp_memLp' (hGcj_mem j)
    have hsub_box : openCube 0 (2 * s) ⊆ closedBox (fun _ => -s) (fun _ => s) := fun x hx j => by
      have hj := hx j
      change x j ∈ Set.Ioo ((0 : Vec3) j - (2 * s) / 2) ((0 : Vec3) j + (2 * s) / 2) at hj
      simp only [PiLp.zero_apply, zero_sub, zero_add, Set.mem_Ioo] at hj
      exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
    let un : ℕ → Vec3 → ℂ := fun N x => ∑ n ∈ intBox3 N, reflMode s n x * ahat n c
    let gn : ℕ → Vec3 → Vec3C := fun N x =>
      (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j =>
        ∑ n ∈ intBox3 N, reflMode s n x * (Complex.I * (reflWaveVec s n j : ℂ) * ahat n c)
    have hwg_N : ∀ N : ℕ, HasWeakGradOn (openCube 0 (2 * s)) (un N) (gn N) := fun N => by
      have hun_cd : ContDiff ℝ 1 (un N) :=
        ContDiff.sum fun n _ => ((contDiff_reflMode s n).of_le (by simp)).mul contDiff_const
      have hgn_cont : Continuous (gn N) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp (continuous_pi fun j =>
          continuous_finsetSum _ fun n _ => (continuous_reflMode s n).mul continuous_const)
      have hun_mem : MemLp (un N) 2 (volume.restrict (openCube 0 (2 * s))) := by
        obtain ⟨M, hM⟩ := (isCompact_closedBox _ _).exists_bound_of_continuousOn hun_cd.continuous.continuousOn
        have : IsFiniteMeasure (volume.restrict (openCube 0 (2 * s))) :=
          ⟨by simp only [Measure.restrict_apply_univ]; exact volume_openCube_lt_top 0 (2 * s)⟩
        exact MemLp.of_bound hun_cd.continuous.aestronglyMeasurable M
          (ae_restrict_of_forall_mem (measurableSet_openCube 0 (2 * s)) fun x hx => hM x (hsub_box hx))
      have hgn_mem : MemLp (gn N) 2 (volume.restrict (openCube 0 (2 * s))) := by
        obtain ⟨M, hM⟩ := (isCompact_closedBox _ _).exists_bound_of_continuousOn hgn_cont.continuousOn
        have : IsFiniteMeasure (volume.restrict (openCube 0 (2 * s))) :=
          ⟨by simp only [Measure.restrict_apply_univ]; exact volume_openCube_lt_top 0 (2 * s)⟩
        exact MemLp.of_bound hgn_cont.aestronglyMeasurable M
          (ae_restrict_of_forall_mem (measurableSet_openCube 0 (2 * s)) fun x hx => hM x (hsub_box hx))
      have hgrad_eq : gradCComplex (un N) = gn N := by
        ext x j
        have hsum : HasFDerivAt (un N) (∑ n ∈ intBox3 N, (ahat n c) • fderiv ℝ (reflMode s n) x) x := by
          have hterm : ∀ n ∈ intBox3 N, HasFDerivAt (fun y => reflMode s n y * ahat n c)
              ((ahat n c) • fderiv ℝ (reflMode s n) x) x := fun n _ => by
            have hd := ((contDiff_reflMode s n).differentiable (by simp) x).hasFDerivAt.mul_const (ahat n c)
            refine hd.congr_fderiv ?_
            ext v; simp
          exact HasFDerivAt.fun_sum hterm
        rw [gradCComplex_apply, hsum.fderiv]
        simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
          fderiv_reflMode_stdBasis, smul_eq_mul, gn, WithLp.equiv_symm_apply]
        refine Finset.sum_congr rfl fun n _ => by ring
      rw [← hgrad_eq]
      exact HasWeakGradOn.of_contDiff hun_cd hun_mem (by change MemLp (gradCComplex (un N)) _ _; rwa [hgrad_eq])
    have hun_lim : Tendsto (fun N => ∫ x in openCube 0 (2 * s), ‖un N x - atilde x c‖ ^ 2) atTop (𝓝 0) :=
      tendsto_reflFourierSum_scalar_L2 hs ((EuclideanSpace.proj (𝕜 := ℂ) c).comp_memLp' hat_mem)
    have hgn_lim : Tendsto (fun N => ∫ x in openCube 0 (2 * s), ‖gn N x - Gc x‖ ^ 2) atTop (𝓝 0) := by
      have hsum : Tendsto (fun N => ∑ j : Fin 3, ∫ x in openCube 0 (2 * s),
          ‖(∑ n ∈ intBox3 N, reflMode s n x * (Complex.I * (reflWaveVec s n j : ℂ) * ahat n c)) -
            Gcj j x‖ ^ 2) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum Finset.univ fun j _ => hGcj_lim j
      refine hsum.congr fun N => ?_
      have hint_j : ∀ j : Fin 3, Integrable (fun x => ‖(∑ n ∈ intBox3 N, reflMode s n x *
          (Complex.I * (reflWaveVec s n j : ℂ) * ahat n c)) - Gcj j x‖ ^ 2)
          (volume.restrict (openCube 0 (2 * s))) := fun j => by
        have h1 : MemLp (fun x => ∑ n ∈ intBox3 N, reflMode s n x *
            (Complex.I * (reflWaveVec s n j : ℂ) * ahat n c)) 2 (volume.restrict (openCube 0 (2 * s))) := by
          have hc_j : Continuous (fun x => ∑ n ∈ intBox3 N, reflMode s n x *
              (Complex.I * (reflWaveVec s n j : ℂ) * ahat n c)) :=
            continuous_finsetSum _ fun n _ => (continuous_reflMode s n).mul continuous_const
          obtain ⟨M, hM⟩ := (isCompact_closedBox _ _).exists_bound_of_continuousOn hc_j.continuousOn
          have : IsFiniteMeasure (volume.restrict (openCube 0 (2 * s))) :=
            ⟨by simp only [Measure.restrict_apply_univ]; exact volume_openCube_lt_top 0 (2 * s)⟩
          exact MemLp.of_bound hc_j.aestronglyMeasurable M
            (ae_restrict_of_forall_mem (measurableSet_openCube 0 (2 * s)) fun x hx => hM x (hsub_box hx))
        exact (h1.sub (hGcj_mem j)).norm.integrable_sq
      rw [← integral_finsetSum _ fun j _ => hint_j j]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only; rw [norm_sq_vecC]; rfl
    have hwg : HasWeakGradOn (openCube 0 (2 * s)) (fun x => atilde x c) Gc :=
      hasWeakGradOn_of_L2_tendsto ((EuclideanSpace.proj (𝕜 := ℂ) c).comp_memLp' hat_mem)
        hGc_mem hwg_N hun_lim hgn_lim
    have hzero_mean : ∫ x in openCube 0 (2 * s), atilde x c = 0 := by
      have h0 : ahat 0 c = 0 := by
        change (reflFourierCoeffVec s (reflPolar s a'C) 0) c = 0
        rw [hmean]; rfl
      simp only [ahat, reflFourierCoeffVec_apply, reflFourierCoeff] at h0
      have he0 : ∀ x : Vec3, starRingEnd ℂ (reflMode s 0 x) = 1 := fun x => by
        simp [reflMode, reflWaveVec, PiLp.inner_apply]
      simp_rw [he0, one_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)))
    have hGc_norm : ∫ x in openCube 0 (2 * s), ‖Gc x‖ ^ 2 =
        8 * s ^ 3 * ∑' n, ‖reflWaveVec s n‖ ^ 2 * ‖ahat n c‖ ^ 2 := by
      have hpt : (fun x => ‖Gc x‖ ^ 2) = fun x => ∑ j : Fin 3, ‖Gcj j x‖ ^ 2 := by
        ext x; rw [norm_sq_vecC]; rfl
      rw [hpt, integral_finsetSum _ fun j _ => (hGcj_mem j).norm.integrable_sq]
      simp_rw [hGcj_norm, ← Finset.mul_sum]
      congr 1
      rw [← Summable.tsum_finsetSum fun j _ => hGc_summ j]
      refine tsum_congr fun n => ?_
      have hterm : ∀ j : Fin 3, ‖Complex.I * (reflWaveVec s n j : ℂ) * ahat n c‖ ^ 2 =
          (reflWaveVec s n j) ^ 2 * ‖ahat n c‖ ^ 2 := fun j => by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          mul_pow, sq_abs]
      simp_rw [hterm, ← Finset.sum_mul, ← norm_sq_vec]
    exact ⟨Gc, hwg, hzero_mean, hGc_norm⟩
  choose Gc hGc_wg hGc_mean hGc_norm using hcomp_H1
  -- Step 2: Apply `sobolev_poincare_openCube` to each component on `T = openCube 0 (2 * s)`!
  have hsp_c : ∀ c : Fin 3,
      MemLp (fun x => atilde x c) 6 (volume.restrict (openCube 0 (2 * s))) ∧
      (∫ x in openCube 0 (2 * s), ‖atilde x c‖ ^ 6) ^ ((1 : ℝ) / 3) ≤
        cubeSobolevPoincareConst ^ 2 * ∫ x in openCube 0 (2 * s), ‖Gc c x‖ ^ 2 := fun c => by
    obtain ⟨h6, hle⟩ := sobolev_poincare_openCube (c := 0) (s := 2 * s) (by positivity) (hGc_wg c)
    rw [hGc_mean c, smul_zero] at hle
    simp only [sub_zero] at hle
    refine ⟨h6, ?_⟩
    have hsq := pow_le_pow_left₀ (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _) hle 2
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ => by positivity),
      show (1 / 6 : ℝ) * (2 : ℕ) = (1 / 3 : ℝ) by norm_num, mul_pow,
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hsq
    exact hsq
  -- Step 3: `L³` Minkowski on `‖atilde x‖² = ∑_c ‖atilde x c‖²` (NO `√3` loss!)!
  let μT : Measure Vec3 := volume.restrict (openCube 0 (2 * s))
  have h6div2 : (6 : ℝ≥0∞) / 2 = 3 := by
    rw [show (6 : ℝ≥0∞) = 3 * 2 by norm_num, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]
  have hfc_mem3 : ∀ c : Fin 3, MemLp (fun x => ‖atilde x c‖ ^ 2) 3 μT := fun c => by
    have h6 := (hsp_c c).1
    have h3 := h6.norm_rpow_div 2
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, h6div2] using h3
  have hnorm_sq_mem3 : MemLp (fun x => ‖atilde x‖ ^ 2) 3 μT := by
    have hsum : (fun x => ‖atilde x‖ ^ 2) = (fun x => ‖atilde x 0‖ ^ 2) +
        (fun x => ‖atilde x 1‖ ^ 2) + (fun x => ‖atilde x 2‖ ^ 2) := by
      ext x; rw [norm_sq_vecC, Fin.sum_univ_three]; rfl
    rw [hsum]
    exact ((hfc_mem3 0).add (hfc_mem3 1)).add (hfc_mem3 2)
  have hat_mem6 : MemLp atilde 6 μT := by
    have hiff := memLp_norm_rpow_iff (p := 6) (q := 2) (μ := μT) hat_mem.aestronglyMeasurable
      (by norm_num) (by norm_num)
    exact hiff.mp (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two, h6div2] using hnorm_sq_mem3)
  have ha'_mem6 : MemLp a' 6 (volume.restrict (openOriginCube s)) := by
    have hQ_sub : openOriginCube s ⊆ openCube 0 (2 * s) := fun x hx j => by
      have hj := hx j
      change x j ∈ Set.Ioo (0 : ℝ) s at hj
      change x j ∈ Set.Ioo ((0 : Vec3) j - (2 * s) / 2) ((0 : Vec3) j + (2 * s) / 2)
      simp only [PiLp.zero_apply, zero_sub, zero_add, Set.mem_Ioo] at hj ⊢
      exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
    have hat_Q : MemLp atilde 6 (volume.restrict (openOriginCube s)) :=
      hat_mem6.mono_measure (Measure.restrict_mono hQ_sub le_rfl)
    refine MemLp.of_le_mul hat_Q ha'_mem.aestronglyMeasurable (c := 1) ?_
    filter_upwards [ae_restrict_mem (measurableSet_openBox _ _)] with x hx
    have h1 := reflPolar_reflSignVec hs a'C (fun _ => true) hx
    have hid : reflSignVec (fun _ => true) x = x := by ext j; simp [reflSignVec]
    have hidC : reflSignVecC (fun _ => true) (a'C x) = a'C x := by ext j; simp [reflSignVecC]
    rw [hid, hidC] at h1
    simp only [atilde, h1, a'C, (vecToComplex 3).norm_map, one_mul, le_rfl]
  -- Apply `L³` triangle inequality `eLpNorm (f0 + f1 + f2) 3 ≤ ∑ eLpNorm fc 3`!
  have hmink3 : (∫ x in openCube 0 (2 * s), ‖atilde x‖ ^ 6) ^ ((1 : ℝ) / 3) ≤
      ∑ c : Fin 3, (∫ x in openCube 0 (2 * s), ‖atilde x c‖ ^ 6) ^ ((1 : ℝ) / 3) := by
    have heq_f : (fun x => ‖atilde x‖ ^ 2) =
        ((fun x => ‖atilde x 0‖ ^ 2) + (fun x => ‖atilde x 1‖ ^ 2)) + (fun x => ‖atilde x 2‖ ^ 2) := by
      ext x; rw [norm_sq_vecC, Fin.sum_univ_three]; rfl
    have htri1 := eLpNorm_add_le
      (f := (fun x => ‖atilde x 0‖ ^ 2) + (fun x => ‖atilde x 1‖ ^ 2))
      (g := fun x => ‖atilde x 2‖ ^ 2) (μ := μT)
      (by norm_num : (1 : ℝ≥0∞) ≤ 3)
    have htri0 := eLpNorm_add_le
      (f := fun x => ‖atilde x 0‖ ^ 2) (g := fun x => ‖atilde x 1‖ ^ 2) (μ := μT)
      (by norm_num : (1 : ℝ≥0∞) ≤ 3)
    rw [← heq_f] at htri1
    have htri := htri1.trans (add_le_add htri0 le_rfl)
    have heLp_sq : ∀ {g : Vec3 → ℝ}, (∀ x, 0 ≤ g x) → MemLp g 3 μT →
        Integrable (fun x => g x ^ 3) μT →
        eLpNorm g 3 μT = ENNReal.ofReal ((∫ x, g x ^ 3 ∂μT) ^ ((1 : ℝ) / 3)) := fun {g} hg_nn hg3 hint3 => by
      rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hg3.aestronglyMeasurable,
        eLpNorm'_eq_lintegral_enorm, ENNReal.toReal_ofNat]
      symm
      rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun x => pow_nonneg (hg_nn x) 3) (by norm_num),
        ofReal_integral_eq_lintegral_ofReal hint3 (Eventually.of_forall fun x => pow_nonneg (hg_nn x) 3)]
      congr 1
      refine lintegral_congr fun x => ?_
      rw [Real.enorm_eq_ofReal (hg_nn x), ENNReal.ofReal_pow (hg_nn x),
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
    have hint_all : Integrable (fun x => (‖atilde x‖ ^ 2) ^ 3) μT := by
      have : (fun x => (‖atilde x‖ ^ 2) ^ 3) = fun x => ‖atilde x‖ ^ 6 := by ext x; ring
      rw [this]
      simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
        memLp_one_iff_integrable.mp (hat_mem6.norm_rpow (by norm_num) (by norm_num))
    have hint_c : ∀ c : Fin 3, Integrable (fun x => (‖atilde x c‖ ^ 2) ^ 3) μT := fun c => by
      have : (fun x => (‖atilde x c‖ ^ 2) ^ 3) = fun x => ‖atilde x c‖ ^ 6 := by ext x; ring
      rw [this]
      simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
        memLp_one_iff_integrable.mp ((hsp_c c).1.norm_rpow (by norm_num) (by norm_num))
    rw [heLp_sq (fun _ => sq_nonneg _) hnorm_sq_mem3 hint_all,
      heLp_sq (fun _ => sq_nonneg _) (hfc_mem3 0) (hint_c 0),
      heLp_sq (fun _ => sq_nonneg _) (hfc_mem3 1) (hint_c 1),
      heLp_sq (fun _ => sq_nonneg _) (hfc_mem3 2) (hint_c 2),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)] at htri
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htri
    have hpow6 : ∀ r : ℝ, (r ^ 2) ^ 3 = r ^ 6 := fun r => by ring
    simp_rw [hpow6] at hreal
    rw [Fin.sum_univ_three]
    exact hreal
  -- Step 4: Exact 8-fold `L⁶` norm identity `∫_T ‖atilde‖⁶ = 8 ∫_{Q_s} ‖a'‖⁶` and sum of `‖∇atilde_c‖²`!
  have h8_L6 : ∫ x in openCube 0 (2 * s), ‖atilde x‖ ^ 6 =
      8 * ∫ x in openOriginCube s, ‖a' x‖ ^ 6 := by
    rw [← reflTorusBox_eq_openCube]
    have hint : IntegrableOn (fun x => ‖atilde x‖ ^ 6) (reflTorusBox s) volume := by
      rw [reflTorusBox_eq_openCube]
      change Integrable (fun x => ‖atilde x‖ ^ 6) μT
      simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
        memLp_one_iff_integrable.mp (hat_mem6.norm_rpow (by norm_num) (by norm_num))
    have heven : ∀ σ : SignTriple, ∀ x ∈ openOriginCube s,
        ‖atilde (reflSignVec σ x)‖ ^ 6 = ‖atilde x‖ ^ 6 := fun σ x hx => by
      have h1 : ‖atilde (reflSignVec σ x)‖ ^ 2 = ‖atilde x‖ ^ 2 := by
        simp only [atilde, norm_reflPolar_sq, foldCubeVec_reflSignVec hs σ hx]
        have h2 := foldCubeVec_reflSignVec hs (fun _ => true) hx
        have hx' : foldCubeVec s x = x := by simpa [reflSignVec] using h2
        rw [hx']
      have : ∀ r : ℝ, r ^ 6 = (r ^ 2) ^ 3 := fun r => by ring
      rw [this, this, h1]
    have h8 := setIntegral_reflTorusBox_eq_eight_mul hs hint heven
    rw [smul_eq_mul] at h8
    rw [h8]
    congr 1
    refine setIntegral_congr_fun (measurableSet_openBox _ _) fun x hx => ?_
    have h1 := reflPolar_reflSignVec hs a'C (fun _ => true) hx
    have hid : reflSignVec (fun _ => true) x = x := by ext j; simp [reflSignVec]
    have hidC : reflSignVecC (fun _ => true) (a'C x) = a'C x := by ext j; simp [reflSignVecC]
    rw [hid, hidC] at h1
    simp only [atilde, h1, a'C, (vecToComplex 3).norm_map]
  have hsum_G : ∑ c : Fin 3, ∫ x in openCube 0 (2 * s), ‖Gc c x‖ ^ 2 =
      8 * ∫ x in openOriginCube s, ‖ϖ x‖ ^ 2 := by
    let what := reflFourierCoeffVec s (reflAxial s ϖ)
    simp_rw [hGc_norm, ← Finset.mul_sum]
    have hc_summ : ∀ c : Fin 3, Summable fun n => ‖reflWaveVec s n‖ ^ 2 * ‖ahat n c‖ ^ 2 := fun c =>
      Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => by
        have hle : ‖ahat n c‖ ^ 2 ≤ ‖ahat n‖ ^ 2 := by
          rw [norm_sq_vecC]
          exact Finset.single_le_sum (f := fun k : Fin 3 => ‖ahat n k‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
        exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)) hH1_summ
    rw [← Summable.tsum_finsetSum fun c _ => hc_summ c]
    have hpt : (fun n : Fin 3 → ℤ => ∑ c : Fin 3, ‖reflWaveVec s n‖ ^ 2 * ‖ahat n c‖ ^ 2) =
        fun n => ‖what n‖ ^ 2 := by
      ext n; rw [← Finset.mul_sum, ← norm_sq_vecC, ← hmode_norm n]
    rw [hpt, hL2_w]
  -- Combine Steps 2, 3, 4!
  have hL6_bound : (∫ x in openOriginCube s, ‖a' x‖ ^ 6) ^ ((1 : ℝ) / 6) ≤
      2 * cubeSobolevPoincareConst * Real.sqrt (∫ x in openOriginCube s, ‖ϖ x‖ ^ 2) := by
    have hchain : (8 * ∫ x in openOriginCube s, ‖a' x‖ ^ 6) ^ ((1 : ℝ) / 3) ≤
        8 * cubeSobolevPoincareConst ^ 2 * ∫ x in openOriginCube s, ‖ϖ x‖ ^ 2 := by
      calc (8 * ∫ x in openOriginCube s, ‖a' x‖ ^ 6) ^ ((1 : ℝ) / 3)
          = (∫ x in openCube 0 (2 * s), ‖atilde x‖ ^ 6) ^ ((1 : ℝ) / 3) := by rw [h8_L6]
        _ ≤ ∑ c : Fin 3, (∫ x in openCube 0 (2 * s), ‖atilde x c‖ ^ 6) ^ ((1 : ℝ) / 3) := hmink3
        _ ≤ ∑ c : Fin 3, cubeSobolevPoincareConst ^ 2 * ∫ x in openCube 0 (2 * s), ‖Gc c x‖ ^ 2 :=
            Finset.sum_le_sum fun c _ => (hsp_c c).2
        _ = cubeSobolevPoincareConst ^ 2 * ∑ c : Fin 3, ∫ x in openCube 0 (2 * s), ‖Gc c x‖ ^ 2 := by
            rw [← Finset.mul_sum]
        _ = 8 * cubeSobolevPoincareConst ^ 2 * ∫ x in openOriginCube s, ‖ϖ x‖ ^ 2 := by
            rw [hsum_G]; ring
    have h8_rpow : (8 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
      have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [this, ← Real.rpow_natCast (2 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [Real.mul_rpow (by norm_num) (integral_nonneg fun _ => by positivity), h8_rpow] at hchain
    have hdiv2 : (∫ x in openOriginCube s, ‖a' x‖ ^ 6) ^ ((1 : ℝ) / 3) ≤
        (2 * cubeSobolevPoincareConst) ^ 2 * ∫ x in openOriginCube s, ‖ϖ x‖ ^ 2 := by linarith
    have hrt := Real.sqrt_le_sqrt hdiv2
    have hinv_pi : 0 < 1 / Real.pi := by positivity
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (integral_nonneg fun _ => by positivity),
      show ((1 : ℝ) / 3) * (1 / 2 : ℝ) = (1 : ℝ) / 6 by norm_num,
      Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by linarith [inv_pi_le_cubeSobolevPoincareConst])] at hrt
    exact hrt
  -- Step 5: Exact `L³` interpolation `‖a'‖_{L³}² ≤ ‖a'‖_{L²} ‖a'‖_{L⁶}` by Hölder `(4/3, 4)`!
  have hL3_bound : (∫ x in openOriginCube s, ‖a' x‖ ^ 3) ^ ((2 : ℝ) / 3) ≤
      Real.sqrt (∫ x in openOriginCube s, ‖a' x‖ ^ 2) *
        (∫ x in openOriginCube s, ‖a' x‖ ^ 6) ^ ((1 : ℝ) / 6) := by
    let Q := openOriginCube s
    have : IsFiniteMeasure (volume.restrict Q) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact volume_openOriginCube_lt_top s⟩
    have ha'_mem3 : MemLp a' 3 (volume.restrict Q) := ha'_mem6.mono_exponent (by norm_num)
    have hint3 : IntegrableOn (fun x => ‖a' x‖ ^ 3) Q volume := by
      change Integrable (fun x => ‖a' x‖ ^ 3) (volume.restrict Q)
      simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
        memLp_one_iff_integrable.mp (ha'_mem3.norm_rpow (by norm_num) (by norm_num))
    have hint6 : IntegrableOn (fun x => ‖a' x‖ ^ 6) Q volume := by
      change Integrable (fun x => ‖a' x‖ ^ 6) (volume.restrict (openOriginCube s))
      simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
        memLp_one_iff_integrable.mp (ha'_mem6.norm_rpow (by norm_num) (by norm_num))
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict Q)
      (p := (4 / 3 : ℝ)) (q := (4 : ℝ))
      (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
      (f := fun x => ‖a' x‖ₑ ^ (3 / 2 : ℝ)) (g := fun x => ‖a' x‖ₑ ^ (3 / 2 : ℝ))
      (ha'_mem6.aestronglyMeasurable.enorm.pow_const _)
      (ha'_mem6.aestronglyMeasurable.enorm.pow_const _)
    have hL : ∫⁻ x in Q, ‖a' x‖ₑ ^ (3 / 2 : ℝ) * ‖a' x‖ₑ ^ (3 / 2 : ℝ) =
        ENNReal.ofReal (∫ x in Q, ‖a' x‖ ^ 3) := by
      symm
      rw [ofReal_integral_eq_lintegral_ofReal hint3 (Eventually.of_forall fun _ => by positivity)]
      refine lintegral_congr fun x => ?_
      have hadd := (ENNReal.rpow_add_of_nonneg (x := ‖a' x‖ₑ) (y := (3 / 2 : ℝ)) (z := (3 / 2 : ℝ))
        (by norm_num) (by norm_num)).symm
      rw [hadd, show (3 / 2 : ℝ) + 3 / 2 = (3 : ℕ) by norm_num, ENNReal.rpow_natCast,
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have hR1 : (∫⁻ x in Q, (‖a' x‖ₑ ^ (3 / 2 : ℝ)) ^ (4 / 3 : ℝ)) ^ (1 / (4 / 3 : ℝ)) =
        ENNReal.ofReal ((∫ x in Q, ‖a' x‖ ^ 2) ^ ((3 : ℝ) / 4)) := by
      have hp : ∀ x : Vec3, (‖a' x‖ₑ ^ (3 / 2 : ℝ)) ^ (4 / 3 : ℝ) = ‖a' x‖ₑ ^ (2 : ℝ) := fun x => by
        rw [← ENNReal.rpow_mul]; norm_num
      simp_rw [hp]
      symm
      rw [show (1 : ℝ) / (4 / 3 : ℝ) = (3 : ℝ) / 4 by norm_num,
        ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num),
        ofReal_integral_eq_lintegral_ofReal ha'_mem.norm.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)]
      congr 1; refine lintegral_congr fun x => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]; norm_cast
    have hR2 : (∫⁻ x in Q, (‖a' x‖ₑ ^ (3 / 2 : ℝ)) ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) =
        ENNReal.ofReal ((∫ x in Q, ‖a' x‖ ^ 6) ^ ((1 : ℝ) / 4)) := by
      have hp : ∀ x : Vec3, (‖a' x‖ₑ ^ (3 / 2 : ℝ)) ^ (4 : ℝ) = ‖a' x‖ₑ ^ (6 : ℝ) := fun x => by
        rw [← ENNReal.rpow_mul]; norm_num
      simp_rw [hp]
      symm
      rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by norm_num),
        ofReal_integral_eq_lintegral_ofReal hint6 (Eventually.of_forall fun _ => by positivity)]
      congr 1; refine lintegral_congr fun x => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]; norm_cast
    change ∫⁻ x in Q, ‖a' x‖ₑ ^ (3 / 2 : ℝ) * ‖a' x‖ₑ ^ (3 / 2 : ℝ) ≤ _ at hholder
    rw [hL, hR1, hR2, ← ENNReal.ofReal_mul (by positivity)] at hholder
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hholder
    have hpow := Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hreal (by norm_num : (0 : ℝ) ≤ 2 / 3)
    refine hpow.trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (integral_nonneg fun _ => sq_nonneg _),
      ← Real.rpow_mul (integral_nonneg fun _ => by positivity),
      show ((3 : ℝ) / 4) * (2 / 3 : ℝ) = (1 / 2 : ℝ) by norm_num,
      show ((1 : ℝ) / 4) * (2 / 3 : ℝ) = (1 / 6 : ℝ) by norm_num,
      ← Real.sqrt_eq_rpow]
  exact ⟨ha'_mem6, hL6_bound, hL3_bound⟩

/-- Helper 1 for `paperI_dualField_bridge_origin`: construct component weak gradients `G c` of
`g = dualField s ahat` as `L²` Fourier limits on `(-s, s)³` and `Q_s`. -/
private lemma dualField_weakGrad_helper {s : ℝ} (hs : 0 < s)
    {ahat : (Fin 3 → ℤ) → Vec3C}
    (hsumm_g : Summable fun n => ‖dualFieldCoeff s ahat n‖)
    (hcont_g : Continuous (dualField s ahat))
    (hH1_summ : Summable fun n => ((Real.pi / s) ^ 2 * intSqNorm3 n) * ‖dualFieldCoeff s ahat n‖ ^ 2) :
    let ghat := dualFieldCoeff s ahat
    let g := dualField s ahat
    ∃ Gcj : Fin 3 → Fin 3 → Vec3 → ℂ,
      let G : Fin 3 → Vec3 → Vec3C := fun c x => (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => Gcj c j x
      (∀ c j, MemLp (Gcj c j) 2 (volume.restrict (openCube 0 (2 * s)))) ∧
      (∀ c j, Tendsto (fun M : ℕ => ∫ x in openCube 0 (2 * s),
          ‖(∑ n ∈ intBox3 M, reflMode s n x * (Complex.I * (reflWaveVec s n j : ℂ) * ghat n c)) -
            Gcj c j x‖ ^ 2) atTop (𝓝 0)) ∧
      (∀ c j, ∫ x in openCube 0 (2 * s), ‖Gcj c j x‖ ^ 2 =
          8 * s ^ 3 * ∑' n, ‖Complex.I * (reflWaveVec s n j : ℂ) * ghat n c‖ ^ 2) ∧
      (∀ c : Fin 3, HasWeakGradOn (openCube 0 (2 * s)) (fun x => g x c) (G c) ∧
        HasWeakGradOn (openOriginCube s) (fun x => g x c) (G c)) := by
  intro ghat g
  have hGc_summ : ∀ (c j : Fin 3),
      Summable fun n => ‖Complex.I * (reflWaveVec s n j : ℂ) * ghat n c‖ ^ 2 := fun c j => by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) hH1_summ
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
    have h1 : (reflWaveVec s n j) ^ 2 ≤ (Real.pi / s) ^ 2 * intSqNorm3 n := by
      rw [← norm_sq_reflWaveVec s n, norm_sq_vec]
      exact Finset.single_le_sum (f := fun k : Fin 3 => (reflWaveVec s n k) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have h2 : ‖ghat n c‖ ^ 2 ≤ ‖ghat n‖ ^ 2 := by
      rw [norm_sq_vecC]
      exact Finset.single_le_sum (f := fun k : Fin 3 => ‖ghat n k‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
    exact mul_le_mul h1 h2 (sq_nonneg _) (by unfold intSqNorm3; positivity)
  have hex : ∀ (c j : Fin 3), ∃ Gcj : Vec3 → ℂ,
      MemLp Gcj 2 (volume.restrict (openCube 0 (2 * s))) ∧
      Tendsto (fun M : ℕ => ∫ x in openCube 0 (2 * s),
          ‖(∑ n ∈ intBox3 M, reflMode s n x * (Complex.I * (reflWaveVec s n j : ℂ) * ghat n c)) -
            Gcj x‖ ^ 2) atTop (𝓝 0) ∧
      ∫ x in openCube 0 (2 * s), ‖Gcj x‖ ^ 2 =
        8 * s ^ 3 * ∑' n, ‖Complex.I * (reflWaveVec s n j : ℂ) * ghat n c‖ ^ 2 :=
    fun c j => exists_L2_reflFourier_limit hs _ (hGc_summ c j)
  choose Gcj hGcj_mem hGcj_lim hGcj_norm using hex
  let G : Fin 3 → Vec3 → Vec3C := fun c x => (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => Gcj c j x
  have hsub_box : openCube 0 (2 * s) ⊆ closedBox (fun _ => -s) (fun _ => s) := fun x hx j => by
    have hj := hx j
    change x j ∈ Set.Ioo ((0 : Vec3) j - (2 * s) / 2) ((0 : Vec3) j + (2 * s) / 2) at hj
    simp only [PiLp.zero_apply, zero_sub, zero_add, Set.mem_Ioo] at hj
    exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
  have hQ_sub : openOriginCube s ⊆ openCube 0 (2 * s) := fun x hx j => by
    have hj := hx j
    change x j ∈ Set.Ioo (0 : ℝ) s at hj
    change x j ∈ Set.Ioo ((0 : Vec3) j - (2 * s) / 2) ((0 : Vec3) j + (2 * s) / 2)
    simp only [PiLp.zero_apply, zero_sub, zero_add, Set.mem_Ioo] at hj ⊢
    exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
  have hG_wg : ∀ c : Fin 3,
      HasWeakGradOn (openCube 0 (2 * s)) (fun x => g x c) (G c) ∧
      HasWeakGradOn (openOriginCube s) (fun x => g x c) (G c) := fun c => by
    have hGc_mem : MemLp (G c) 2 (volume.restrict (openCube 0 (2 * s))) := by
      have hEq : G c = fun x => ∑ j : Fin 3, Gcj c j x • stdBasisC j := by
        ext x k; simp [G, WithLp.equiv_symm_apply, Finset.sum_apply]
      rw [hEq]
      exact memLp_finsetSum Finset.univ fun j _ =>
        ((ContinuousLinearMap.id ℂ ℂ).smulRight (stdBasisC j)).comp_memLp' (hGcj_mem c j)
    have hgc_cont : Continuous (fun x => g x c) :=
      (EuclideanSpace.proj (𝕜 := ℂ) c).continuous.comp hcont_g
    have hgc_mem : MemLp (fun x => g x c) 2 (volume.restrict (openCube 0 (2 * s))) := by
      obtain ⟨M, hM⟩ := (isCompact_closedBox _ _).exists_bound_of_continuousOn hgc_cont.continuousOn
      have : IsFiniteMeasure (volume.restrict (openCube 0 (2 * s))) :=
        ⟨by simp only [Measure.restrict_apply_univ]; exact volume_openCube_lt_top 0 (2 * s)⟩
      exact MemLp.of_bound hgc_cont.aestronglyMeasurable M
        (ae_restrict_of_forall_mem (measurableSet_openCube 0 (2 * s)) fun x hx => hM x (hsub_box hx))
    let un : ℕ → Vec3 → ℂ := fun M x => ∑ n ∈ intBox3 M, reflMode s n x * ghat n c
    let gn : ℕ → Vec3 → Vec3C := fun M x =>
      (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j =>
        ∑ n ∈ intBox3 M, reflMode s n x * (Complex.I * (reflWaveVec s n j : ℂ) * ghat n c)
    have hwg_M : ∀ M : ℕ, HasWeakGradOn (openCube 0 (2 * s)) (un M) (gn M) := fun M => by
      have hun_cd : ContDiff ℝ 1 (un M) :=
        ContDiff.sum fun n _ => ((contDiff_reflMode s n).of_le (by simp)).mul contDiff_const
      have hgn_cont : Continuous (gn M) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp (continuous_pi fun j =>
          continuous_finsetSum _ fun n _ => (continuous_reflMode s n).mul continuous_const)
      have hun_mem : MemLp (un M) 2 (volume.restrict (openCube 0 (2 * s))) := by
        obtain ⟨K, hK⟩ := (isCompact_closedBox _ _).exists_bound_of_continuousOn hun_cd.continuous.continuousOn
        have : IsFiniteMeasure (volume.restrict (openCube 0 (2 * s))) :=
          ⟨by simp only [Measure.restrict_apply_univ]; exact volume_openCube_lt_top 0 (2 * s)⟩
        exact MemLp.of_bound hun_cd.continuous.aestronglyMeasurable K
          (ae_restrict_of_forall_mem (measurableSet_openCube 0 (2 * s)) fun x hx => hK x (hsub_box hx))
      have hgn_mem : MemLp (gn M) 2 (volume.restrict (openCube 0 (2 * s))) := by
        obtain ⟨K, hK⟩ := (isCompact_closedBox _ _).exists_bound_of_continuousOn hgn_cont.continuousOn
        have : IsFiniteMeasure (volume.restrict (openCube 0 (2 * s))) :=
          ⟨by simp only [Measure.restrict_apply_univ]; exact volume_openCube_lt_top 0 (2 * s)⟩
        exact MemLp.of_bound hgn_cont.aestronglyMeasurable K
          (ae_restrict_of_forall_mem (measurableSet_openCube 0 (2 * s)) fun x hx => hK x (hsub_box hx))
      have hgrad_eq : gradCComplex (un M) = gn M := by
        ext x j
        have hsum : HasFDerivAt (un M) (∑ n ∈ intBox3 M, (ghat n c) • fderiv ℝ (reflMode s n) x) x := by
          have hterm : ∀ n ∈ intBox3 M, HasFDerivAt (fun y => reflMode s n y * ghat n c)
              ((ghat n c) • fderiv ℝ (reflMode s n) x) x := fun n _ => by
            have hd := ((contDiff_reflMode s n).differentiable (by simp) x).hasFDerivAt.mul_const (ghat n c)
            refine hd.congr_fderiv ?_
            ext v; simp
          exact HasFDerivAt.fun_sum hterm
        rw [gradCComplex_apply, hsum.fderiv]
        simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
          fderiv_reflMode_stdBasis, smul_eq_mul, gn, WithLp.equiv_symm_apply]
        refine Finset.sum_congr rfl fun n _ => by ring
      rw [← hgrad_eq]
      exact HasWeakGradOn.of_contDiff hun_cd hun_mem (by change MemLp (gradCComplex (un M)) _ _; rwa [hgrad_eq])
    have hun_lim : Tendsto (fun M => ∫ x in openCube 0 (2 * s), ‖un M x - g x c‖ ^ 2) atTop (𝓝 0) := by
      have hfc : ∀ n : Fin 3 → ℤ, reflFourierCoeff s (fun x => g x c) n = ghat n c := fun n => by
        have hpt_g : ∀ x : Vec3, g x c = ∑' m, reflMode s m x * ghat m c := fun x => by
          have hs_v : Summable fun m => reflMode s m x • ghat m :=
            (hsumm_g.congr fun m => by rw [norm_smul, norm_reflMode, one_mul]).of_norm
          simpa [g, dualField, reflFourierEval] using
            ((EuclideanSpace.proj (𝕜 := ℂ) c).hasSum hs_v.hasSum).tsum_eq.symm
        have hdom_summ : Summable fun m => ∫ x in openCube 0 (2 * s), ‖starRingEnd ℂ (reflMode s n x) * (reflMode s m x * ghat m c)‖ := by
          have hvol : (volume (openCube 0 (2 * s))).toReal = 8 * s ^ 3 := by
            rw [volume_openCube 0 (by positivity), ENNReal.toReal_ofReal (by positivity)]; ring
          refine (hsumm_g.mul_left (8 * s ^ 3)).of_nonneg_of_le
            (fun _ => integral_nonneg fun _ => norm_nonneg _) fun m => ?_
          have hconst : Integrable (fun _ : Vec3 => ‖ghat m‖) (volume.restrict (openCube 0 (2 * s))) := by
            have : IsFiniteMeasure (volume.restrict (openCube 0 (2 * s))) :=
              ⟨by simp only [Measure.restrict_apply_univ]; exact volume_openCube_lt_top 0 (2 * s)⟩
            exact integrable_const _
          have hle_pt : ∀ x : Vec3, ‖starRingEnd ℂ (reflMode s n x) * (reflMode s m x * ghat m c)‖ ≤ ‖ghat m‖ := fun x => by
            rw [norm_mul, norm_mul, RCLike.norm_conj, norm_reflMode, norm_reflMode, one_mul, one_mul]
            exact PiLp.norm_apply_le (ghat m) c
          have hint_m : Integrable (fun x => ‖starRingEnd ℂ (reflMode s n x) * (reflMode s m x * ghat m c)‖)
              (volume.restrict (openCube 0 (2 * s))) := by
            have hc : Continuous (fun x => ‖starRingEnd ℂ (reflMode s n x) * (reflMode s m x * ghat m c)‖) :=
              ((Complex.continuous_conj.comp (continuous_reflMode s n)).mul
                ((continuous_reflMode s m).mul continuous_const)).norm
            exact (hc.continuousOn.integrableOn_compact (isCompact_closedBox _ _)).mono_set hsub_box
          calc ∫ x in openCube 0 (2 * s), ‖starRingEnd ℂ (reflMode s n x) * (reflMode s m x * ghat m c)‖
              ≤ ∫ _x in openCube 0 (2 * s), ‖ghat m‖ := integral_mono hint_m hconst hle_pt
            _ = 8 * s ^ 3 * ‖ghat m‖ := by rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol]
        have hint_term : ∀ m : Fin 3 → ℤ, Integrable (fun x => starRingEnd ℂ (reflMode s n x) * (reflMode s m x * ghat m c))
            (volume.restrict (openCube 0 (2 * s))) := fun m => by
          have hc : Continuous (fun x => starRingEnd ℂ (reflMode s n x) * (reflMode s m x * ghat m c)) :=
            (Complex.continuous_conj.comp (continuous_reflMode s n)).mul ((continuous_reflMode s m).mul continuous_const)
          exact (hc.continuousOn.integrableOn_compact (isCompact_closedBox _ _)).mono_set hsub_box
        have hswap := integral_tsum (fun m => (hint_term m).aestronglyMeasurable)
          (by
            have hne : ∑' m, ∫⁻ x in openCube 0 (2 * s), ‖starRingEnd ℂ (reflMode s n x) * (reflMode s m x * ghat m c)‖ₑ =
                ENNReal.ofReal (∑' m, ∫ x in openCube 0 (2 * s), ‖starRingEnd ℂ (reflMode s n x) * (reflMode s m x * ghat m c)‖) := by
              rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => norm_nonneg _) hdom_summ]
              refine tsum_congr fun m => ?_
              rw [ofReal_integral_norm_eq_lintegral_enorm (hint_term m)]
            rw [hne]; exact ENNReal.ofReal_ne_top)
        have hpt_sum : (fun x => starRingEnd ℂ (reflMode s n x) * g x c) =
            fun x => ∑' m, starRingEnd ℂ (reflMode s n x) * (reflMode s m x * ghat m c) := by
          ext x
          rw [hpt_g x, ← tsum_mul_left]
        unfold reflFourierCoeff
        rw [hpt_sum, hswap]
        have hterm_val : ∀ m : Fin 3 → ℤ,
            ∫ x in openCube 0 (2 * s), starRingEnd ℂ (reflMode s n x) * (reflMode s m x * ghat m c) =
              if m = n then ((8 * s ^ 3 : ℝ) : ℂ) * ghat n c else 0 := fun m => by
          have heq : (fun x => starRingEnd ℂ (reflMode s n x) * (reflMode s m x * ghat m c)) =
              fun x => (starRingEnd ℂ (reflMode s n x) * reflMode s m x) * ghat m c := by ext x; ring
          rw [heq, integral_mul_const, setIntegral_symmCube_reflMode_orth hs n m]
          by_cases hmn : m = n
          · subst hmn; simp
          · simp [Ne.symm hmn, hmn]
        simp_rw [hterm_val, tsum_ite_eq]
        rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (by positivity)), one_mul]
      have hconv := tendsto_reflFourierSum_scalar_L2 hs hgc_mem
      simpa only [hfc] using hconv
    have hgn_lim : Tendsto (fun M => ∫ x in openCube 0 (2 * s), ‖gn M x - G c x‖ ^ 2) atTop (𝓝 0) := by
      have hsum : Tendsto (fun M => ∑ j : Fin 3, ∫ x in openCube 0 (2 * s),
          ‖(∑ n ∈ intBox3 M, reflMode s n x * (Complex.I * (reflWaveVec s n j : ℂ) * ghat n c)) -
            Gcj c j x‖ ^ 2) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum Finset.univ fun j _ => hGcj_lim c j
      refine hsum.congr fun M => ?_
      have hint_j : ∀ j : Fin 3, Integrable (fun x => ‖(∑ n ∈ intBox3 M, reflMode s n x *
          (Complex.I * (reflWaveVec s n j : ℂ) * ghat n c)) - Gcj c j x‖ ^ 2)
          (volume.restrict (openCube 0 (2 * s))) := fun j => by
        have h1 : MemLp (fun x => ∑ n ∈ intBox3 M, reflMode s n x *
            (Complex.I * (reflWaveVec s n j : ℂ) * ghat n c)) 2 (volume.restrict (openCube 0 (2 * s))) := by
          have hc_j : Continuous (fun x => ∑ n ∈ intBox3 M, reflMode s n x *
              (Complex.I * (reflWaveVec s n j : ℂ) * ghat n c)) :=
            continuous_finsetSum _ fun n _ => (continuous_reflMode s n).mul continuous_const
          obtain ⟨K, hK⟩ := (isCompact_closedBox _ _).exists_bound_of_continuousOn hc_j.continuousOn
          have : IsFiniteMeasure (volume.restrict (openCube 0 (2 * s))) :=
            ⟨by simp only [Measure.restrict_apply_univ]; exact volume_openCube_lt_top 0 (2 * s)⟩
          exact MemLp.of_bound hc_j.aestronglyMeasurable K
            (ae_restrict_of_forall_mem (measurableSet_openCube 0 (2 * s)) fun x hx => hK x (hsub_box hx))
        exact (h1.sub (hGcj_mem c j)).norm.integrable_sq
      rw [← integral_finsetSum _ fun j _ => hint_j j]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only; rw [norm_sq_vecC]; rfl
    have hwgT := hasWeakGradOn_of_L2_tendsto hgc_mem hGc_mem hwg_M hun_lim hgn_lim
    exact ⟨hwgT, hasWeakGradOn_mono hQ_sub hwgT⟩
  exact ⟨Gcj, hGcj_mem, hGcj_lim, hGcj_norm, hG_wg⟩

/-- Helper 2 for `paperI_dualField_bridge_origin`: exact cube gradient energy `∑_c ∫_{Q_s} ‖G c‖² = N`. -/
private lemma dualField_grad_energy_helper {s : ℝ} (hs : 0 < s) {N : ℝ}
    {ahat : (Fin 3 → ℤ) → Vec3C}
    (hmean : ahat 0 = 0)
    (hrefl : ∀ σ : Fin 3 → ℤ, IsReflSign σ → ∀ n, ahat (reflInt σ n) = reflVec3C σ (ahat n))
    (hdiv : ∀ n, dotC (vecToComplex 3 (reflWaveVec s n)) (ahat n) = 0)
    (hL2_a : 8 * s ^ 3 * ∑' n, ‖ahat n‖ ^ 2 = 8 * N)
    (hH1_summ : Summable fun n => ((Real.pi / s) ^ 2 * intSqNorm3 n) * ‖dualFieldCoeff s ahat n‖ ^ 2)
    {Gcj : Fin 3 → Fin 3 → Vec3 → ℂ}
    (hGcj_mem : ∀ c j, MemLp (Gcj c j) 2 (volume.restrict (openCube 0 (2 * s))))
    (hGcj_lim : ∀ c j, Tendsto (fun M : ℕ => ∫ x in openCube 0 (2 * s),
        ‖(∑ n ∈ intBox3 M, reflMode s n x * (Complex.I * (reflWaveVec s n j : ℂ) * dualFieldCoeff s ahat n c)) -
          Gcj c j x‖ ^ 2) atTop (𝓝 0))
    (hGcj_norm : ∀ c j, ∫ x in openCube 0 (2 * s), ‖Gcj c j x‖ ^ 2 =
        8 * s ^ 3 * ∑' n, ‖Complex.I * (reflWaveVec s n j : ℂ) * dualFieldCoeff s ahat n c‖ ^ 2)
    (hG_mem : ∀ c : Fin 3, MemLp (fun x => (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => Gcj c j x) 2
        (volume.restrict (openCube 0 (2 * s)))) :
    let G : Fin 3 → Vec3 → Vec3C := fun c x => (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => Gcj c j x
    ∑ c : Fin 3, ∫ x in openOriginCube s, ‖G c x‖ ^ 2 = N := by
  intro G
  let ghat := dualFieldCoeff s ahat
  have hsub_box : openCube 0 (2 * s) ⊆ closedBox (fun _ => -s) (fun _ => s) := fun x hx j => by
    have hj := hx j
    change x j ∈ Set.Ioo ((0 : Vec3) j - (2 * s) / 2) ((0 : Vec3) j + (2 * s) / 2) at hj
    simp only [PiLp.zero_apply, zero_sub, zero_add, Set.mem_Ioo] at hj
    exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
  have hQ_sub : openOriginCube s ⊆ openCube 0 (2 * s) := fun x hx j => by
    have hj := hx j
    change x j ∈ Set.Ioo (0 : ℝ) s at hj
    change x j ∈ Set.Ioo ((0 : Vec3) j - (2 * s) / 2) ((0 : Vec3) j + (2 * s) / 2)
    simp only [PiLp.zero_apply, zero_sub, zero_add, Set.mem_Ioo] at hj ⊢
    exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
  have hGc_summ : ∀ (c j : Fin 3),
      Summable fun n => ‖Complex.I * (reflWaveVec s n j : ℂ) * ghat n c‖ ^ 2 := fun c j => by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) hH1_summ
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
    have h1 : (reflWaveVec s n j) ^ 2 ≤ (Real.pi / s) ^ 2 * intSqNorm3 n := by
      rw [← norm_sq_reflWaveVec s n, norm_sq_vec]
      exact Finset.single_le_sum (f := fun k : Fin 3 => (reflWaveVec s n k) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have h2 : ‖ghat n c‖ ^ 2 ≤ ‖ghat n‖ ^ 2 := by
      rw [norm_sq_vecC]
      exact Finset.single_le_sum (f := fun k : Fin 3 => ‖ghat n k‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
    exact mul_le_mul h1 h2 (sq_nonneg _) (by unfold intSqNorm3; positivity)
  have hG_T : ∑ c : Fin 3, ∫ x in openCube 0 (2 * s), ‖G c x‖ ^ 2 = 8 * N := by
    have hG_c_T : ∀ c : Fin 3, ∫ x in openCube 0 (2 * s), ‖G c x‖ ^ 2 =
        8 * s ^ 3 * ∑' n, ((Real.pi / s) ^ 2 * intSqNorm3 n) * ‖ghat n c‖ ^ 2 := fun c => by
      have hpt : (fun x => ‖G c x‖ ^ 2) = fun x => ∑ j : Fin 3, ‖Gcj c j x‖ ^ 2 := by
        ext x; rw [norm_sq_vecC]; rfl
      rw [hpt, integral_finsetSum _ fun j _ => (hGcj_mem c j).norm.integrable_sq]
      simp_rw [hGcj_norm c, ← Finset.mul_sum]
      congr 1
      rw [← Summable.tsum_finsetSum fun j _ => hGc_summ c j]
      refine tsum_congr fun n => ?_
      have hterm : ∀ j : Fin 3, ‖Complex.I * (reflWaveVec s n j : ℂ) * ghat n c‖ ^ 2 =
          (reflWaveVec s n j) ^ 2 * ‖ghat n c‖ ^ 2 := fun j => by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          mul_pow, sq_abs]
      simp_rw [hterm, ← Finset.sum_mul, ← norm_sq_vec, norm_sq_reflWaveVec]
    simp_rw [hG_c_T, ← Finset.mul_sum]
    have hc_summ : ∀ c : Fin 3, Summable fun n => ((Real.pi / s) ^ 2 * intSqNorm3 n) * ‖ghat n c‖ ^ 2 :=
      fun c => Summable.of_nonneg_of_le (fun _ => by unfold intSqNorm3; positivity) (fun n => by
        have hle : ‖ghat n c‖ ^ 2 ≤ ‖ghat n‖ ^ 2 := by
          rw [norm_sq_vecC]
          exact Finset.single_le_sum (f := fun k : Fin 3 => ‖ghat n k‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
        exact mul_le_mul_of_nonneg_left hle (by unfold intSqNorm3; positivity)) hH1_summ
    rw [← Summable.tsum_finsetSum fun c _ => hc_summ c]
    have hpt : (fun n : Fin 3 → ℤ => ∑ c : Fin 3, ((Real.pi / s) ^ 2 * intSqNorm3 n) * ‖ghat n c‖ ^ 2) =
        fun n => ‖ahat n‖ ^ 2 := by
      ext n; rw [← Finset.mul_sum, ← norm_sq_vecC, norm_sq_grad_dualFieldCoeff hs ahat hmean hdiv n]
    rw [hpt, hL2_a]
  have hoct_eq : ∀ (c : Fin 3) (σ : SignTriple),
      ∫ x in openOriginCube s, ‖G c (reflSignVec σ x)‖ ^ 2 =
        ∫ x in openOriginCube s, ‖G c x‖ ^ 2 := fun c σ => by
    have hghat_refl : ∀ n, ghat (reflInt (signTripleToInt σ) n) =
        ((signDet σ : ℝ) : ℂ) • reflSignVecC σ (ghat n) := fun n => by
      have hσ := isReflSign_signTripleToInt σ
      by_cases hn : n = 0
      · subst hn
        have hr0 : reflInt (signTripleToInt σ) 0 = 0 := by ext i; simp [reflInt]
        rw [hr0]; ext i; simp [ghat, dualFieldCoeff, reflSignVecC]
      · have hrn : reflInt (signTripleToInt σ) n ≠ 0 := by
          intro h0; apply hn
          have := congrArg (reflInt (signTripleToInt σ)) h0
          have hr0 : reflInt (signTripleToInt σ) 0 = 0 := by ext i; simp [reflInt]
          rwa [reflInt_involutive hσ n, hr0] at this
        simp only [ghat, dualFieldCoeff, hn, hrn, ↓reduceIte]
        have hkn : ‖reflWaveVec s (reflInt (signTripleToInt σ) n)‖ ^ 2 = ‖reflWaveVec s n‖ ^ 2 := by
          rw [norm_sq_reflWaveVec, norm_sq_reflWaveVec, reflInt_sqNorm hσ n]
        have hvec : vecToComplex 3 (reflWaveVec s (reflInt (signTripleToInt σ) n)) =
            reflVec3C (signTripleToInt σ) (vecToComplex 3 (reflWaveVec s n)) := by
          ext i; simp [reflWaveVec_reflInt]
        rw [hkn, hvec, hrefl (signTripleToInt σ) hσ n, crossC_reflVec3C hσ,
          reflSignVecC_eq_reflVec3C, signDet_eq_reflDet,
          reflVec3C_smul, smul_smul, smul_smul, mul_comm]
    let gn : ℕ → Vec3 → Vec3C := fun M x =>
      (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j =>
        ∑ n ∈ intBox3 M, reflMode s n x * (Complex.I * (reflWaveVec s n j : ℂ) * ghat n c)
    have hgn_symm : ∀ (M : ℕ) (x : Vec3), ‖gn M (reflSignVec σ x)‖ ^ 2 = ‖gn M x‖ ^ 2 := fun M x => by
      have hσ := isReflSign_signTripleToInt σ
      let eσ : (Fin 3 → ℤ) ≃ (Fin 3 → ℤ) :=
        { toFun := reflInt (signTripleToInt σ)
          invFun := reflInt (signTripleToInt σ)
          left_inv := fun n => reflInt_involutive hσ n
          right_inv := fun n => reflInt_involutive hσ n }
      have hbox : ∀ n, n ∈ intBox3 M ↔ eσ n ∈ intBox3 M := fun n => by
        rw [mem_intBox3_iff, mem_intBox3_iff]
        have heq : intLinfNorm3 (eσ n) = intLinfNorm3 n := by
          change intLinfNorm3 (reflInt (signTripleToInt σ) n) = intLinfNorm3 n
          have habs : ∀ i : Fin 3, (signTripleToInt σ i * n i).natAbs = (n i).natAbs := fun i => by
            unfold signTripleToInt; cases σ i <;> simp
          unfold intLinfNorm3 reflInt
          simp only [habs]
        rw [heq]
      have hcomp : ∀ j : Fin 3, gn M (reflSignVec σ x) j =
          ((signDet σ * signVal (σ c) * signVal (σ j) : ℝ) : ℂ) * gn M x j := fun j => by
        simp only [gn, WithLp.equiv_symm_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun n _ => eσ n) (fun n hn => (hbox n).1 hn)
          (fun n1 _ n2 _ h => eσ.injective h)
          (fun m hm => ⟨eσ m, (hbox m).1 hm, reflInt_involutive hσ m⟩)
          fun n _ => ?_
        have h1 : reflMode s n (reflSignVec σ x) = reflMode s (eσ n) x := by
          change reflMode s n (reflSignVec σ x) = reflMode s (reflInt (signTripleToInt σ) n) x
          rw [reflSignVec_eq_reflVec3, reflMode_reflVec3]
        have h2 : reflWaveVec s (eσ n) j = signVal (σ j) * reflWaveVec s n j := by
          change reflWaveVec s (reflInt (signTripleToInt σ) n) j = _
          rw [reflWaveVec_reflInt, reflVec3_apply, signVal_eq_signTripleToInt]
        have h3 : ghat (eσ n) c = ((signDet σ : ℝ) : ℂ) * (signVal (σ c) : ℂ) * ghat n c := by
          change ghat (reflInt (signTripleToInt σ) n) c = _
          rw [hghat_refl n, PiLp.smul_apply, reflSignVecC_apply, smul_eq_mul]; ring
        have hsq_all : (signDet σ * signVal (σ c) * signVal (σ j)) ^ 2 = 1 := by
          rw [mul_pow, mul_pow, signDet_sq, signVal_sq, signVal_sq]; ring
        have hsq_c : (((signDet σ : ℝ) : ℂ) * (signVal (σ c) : ℂ) * (signVal (σ j) : ℂ)) ^ 2 = 1 := by
          exact_mod_cast hsq_all
        rw [h1, h2, h3]
        push_cast
        linear_combination -(reflMode s (eσ n) x * Complex.I * (reflWaveVec s n j : ℂ) * ghat n c) * hsq_c
      rw [norm_sq_vecC, norm_sq_vecC]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hcomp j, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      have hsq1 : (signDet σ * signVal (σ c) * signVal (σ j)) ^ 2 = 1 := by
        rw [mul_pow, mul_pow, signDet_sq, signVal_sq, signVal_sq]; ring
      rw [hsq1, one_mul]
    have hgn_lim : Tendsto (fun M => ∫ x in openCube 0 (2 * s), ‖gn M x - G c x‖ ^ 2) atTop (𝓝 0) := by
      have hsum : Tendsto (fun M => ∑ j : Fin 3, ∫ x in openCube 0 (2 * s),
          ‖(∑ n ∈ intBox3 M, reflMode s n x * (Complex.I * (reflWaveVec s n j : ℂ) * ghat n c)) -
            Gcj c j x‖ ^ 2) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum Finset.univ fun j _ => hGcj_lim c j
      refine hsum.congr fun M => ?_
      have hint_j : ∀ j : Fin 3, Integrable (fun x => ‖(∑ n ∈ intBox3 M, reflMode s n x *
          (Complex.I * (reflWaveVec s n j : ℂ) * ghat n c)) - Gcj c j x‖ ^ 2)
          (volume.restrict (openCube 0 (2 * s))) := fun j => by
        have h1 : MemLp (fun x => ∑ n ∈ intBox3 M, reflMode s n x *
            (Complex.I * (reflWaveVec s n j : ℂ) * ghat n c)) 2 (volume.restrict (openCube 0 (2 * s))) := by
          have hc_j : Continuous (fun x => ∑ n ∈ intBox3 M, reflMode s n x *
              (Complex.I * (reflWaveVec s n j : ℂ) * ghat n c)) :=
            continuous_finsetSum _ fun n _ => (continuous_reflMode s n).mul continuous_const
          obtain ⟨K, hK⟩ := (isCompact_closedBox _ _).exists_bound_of_continuousOn hc_j.continuousOn
          have : IsFiniteMeasure (volume.restrict (openCube 0 (2 * s))) :=
            ⟨by simp only [Measure.restrict_apply_univ]; exact volume_openCube_lt_top 0 (2 * s)⟩
          exact MemLp.of_bound hc_j.aestronglyMeasurable K
            (ae_restrict_of_forall_mem (measurableSet_openCube 0 (2 * s)) fun x hx => hK x (hsub_box hx))
        exact (h1.sub (hGcj_mem c j)).norm.integrable_sq
      rw [← integral_finsetSum _ fun j _ => hint_j j]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only; rw [norm_sq_vecC]; rfl
    have hnorm_tend : ∀ {U : Set Vec3}, U ⊆ openCube 0 (2 * s) → MeasurableSet U →
        Tendsto (fun M => ∫ x in U, ‖gn M x‖ ^ 2) atTop (𝓝 (∫ x in U, ‖G c x‖ ^ 2)) := by
      intro U hU _
      have hdiff_lim : Tendsto (fun M => ∫ x in U, ‖gn M x - G c x‖ ^ 2) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun M => ?_) hgn_lim
        have hgn_m : MemLp (gn M) 2 (volume.restrict (openCube 0 (2 * s))) := by
          have hc : Continuous (gn M) :=
            (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp (continuous_pi fun j =>
              continuous_finsetSum _ fun n _ => (continuous_reflMode s n).mul continuous_const)
          obtain ⟨K, hK⟩ := (isCompact_closedBox _ _).exists_bound_of_continuousOn hc.continuousOn
          have : IsFiniteMeasure (volume.restrict (openCube 0 (2 * s))) :=
            ⟨by simp only [Measure.restrict_apply_univ]; exact volume_openCube_lt_top 0 (2 * s)⟩
          exact MemLp.of_bound hc.aestronglyMeasurable K
            (ae_restrict_of_forall_mem (measurableSet_openCube 0 (2 * s)) fun x hx => hK x (hsub_box hx))
        exact setIntegral_mono_set ((hgn_m.sub (hG_mem c)).norm.integrable_sq)
          (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hU)
      have hG_lp : MemLp (G c) 2 (volume.restrict U) :=
        (hG_mem c).mono_measure (Measure.restrict_mono hU le_rfl)
      have hgn_lp : ∀ M, MemLp (gn M) 2 (volume.restrict U) := fun M => by
        have hc : Continuous (gn M) :=
          (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp (continuous_pi fun j =>
            continuous_finsetSum _ fun n _ => (continuous_reflMode s n).mul continuous_const)
        obtain ⟨K, hK⟩ := (isCompact_closedBox _ _).exists_bound_of_continuousOn hc.continuousOn
        have : IsFiniteMeasure (volume.restrict (openCube 0 (2 * s))) :=
          ⟨by simp only [Measure.restrict_apply_univ]; exact volume_openCube_lt_top 0 (2 * s)⟩
        exact (MemLp.of_bound hc.aestronglyMeasurable K
          (ae_restrict_of_forall_mem (measurableSet_openCube 0 (2 * s)) fun x hx => hK x (hsub_box hx))).mono_measure
            (Measure.restrict_mono hU le_rfl)
      let fLp := hG_lp.toLp (G c)
      let seqLp : ℕ → Lp Vec3C 2 (volume.restrict U) := fun M => (hgn_lp M).toLp (gn M)
      have hlp_norm : ∀ {F : Vec3 → Vec3C} (hF : MemLp F 2 (volume.restrict U)),
          ‖hF.toLp F‖ ^ 2 = ∫ x in U, ‖F x‖ ^ 2 := fun {F} hF => by
        rw [norm_sq_L2_eq_integral]
        exact integral_congr_ae (hF.coeFn_toLp.mono fun x hx => by dsimp only; rw [hx])
      have hlp_lim : Tendsto seqLp atTop (𝓝 fLp) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hsq : Tendsto (fun M => ‖seqLp M - fLp‖ ^ 2) atTop (𝓝 0) := by
          refine hdiff_lim.congr fun M => ?_
          symm
          rw [norm_sq_L2_eq_integral]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (seqLp M) fLp, (hgn_lp M).coeFn_toLp, hG_lp.coeFn_toLp] with x h1 h2 h3
          rw [h1, Pi.sub_apply, h2, h3]
        have hrt := (Real.continuous_sqrt.tendsto 0).comp hsq
        rw [Real.sqrt_zero] at hrt
        exact hrt.congr fun M => Real.sqrt_sq (norm_nonneg _)
      have hsq_tend := (hlp_lim.norm).pow 2
      refine hsq_tend.congr' (Eventually.of_forall fun M => hlp_norm (hgn_lp M)) |>.trans ?_
      rw [hlp_norm hG_lp]
    have hlim_Q := hnorm_tend hQ_sub (measurableSet_openBox _ _)
    have hlim_oct := hnorm_tend
      (by rw [← reflTorusBox_eq_openCube]; exact octantBox_subset_reflTorusBox hs σ)
      (measurableSet_octantBox s σ)
    have heq_oct : ∀ (F : Vec3 → ℝ), ∫ x in octantBox s σ, F x =
        ∫ x in openOriginCube s, F (reflSignVec σ x) := fun F => by
      have hmp := measurePreserving_reflSignVec σ
      have heq_set : octantBox s σ = reflSignVec σ ⁻¹' openOriginCube s := by
        ext x
        have h1 := Set.ext_iff.mp (reflSignVec_preimage_octantBox (s := s) σ) (reflSignVec σ x)
        simp only [mem_preimage, reflSignVec_involutive] at h1
        exact h1
      have hstep := hmp.setIntegral_preimage_emb (reflSignMeasEquiv σ).measurableEmbedding
        (fun y => F (reflSignVec σ y)) (openOriginCube s)
      change ∫ x in reflSignVec σ ⁻¹' openOriginCube s, F (reflSignVec σ (reflSignVec σ x)) = _ at hstep
      rw [← heq_set] at hstep
      simpa only [reflSignVec_involutive] using hstep
    rw [heq_oct (fun x => ‖G c x‖ ^ 2)] at hlim_oct
    have hlim_oct' : Tendsto (fun M => ∫ x in openOriginCube s, ‖gn M x‖ ^ 2) atTop
        (𝓝 (∫ x in openOriginCube s, ‖G c (reflSignVec σ x)‖ ^ 2)) := by
      refine hlim_oct.congr fun M => ?_
      rw [heq_oct (fun x => ‖gn M x‖ ^ 2)]
      exact setIntegral_congr_fun (measurableSet_openBox _ _) fun x _ => hgn_symm M x
    exact tendsto_nhds_unique hlim_oct' hlim_Q
  have h8_c : ∀ c : Fin 3, ∫ x in openCube 0 (2 * s), ‖G c x‖ ^ 2 =
      8 * ∫ x in openOriginCube s, ‖G c x‖ ^ 2 := fun c => by
    rw [← reflTorusBox_eq_openCube,
      setIntegral_reflTorusBox_eq_sum_octants hs (by rw [reflTorusBox_eq_openCube]; exact (hG_mem c).norm.integrable_sq)]
    simp_rw [hoct_eq c, Finset.sum_const, Finset.card_univ]
    have hcard : Fintype.card SignTriple = 8 := by decide
    rw [hcard, nsmul_eq_mul]; norm_num
  have hsum8 : 8 * ∑ c : Fin 3, ∫ x in openOriginCube s, ‖G c x‖ ^ 2 = 8 * N := by
    rw [Finset.mul_sum]
    simp_rw [← h8_c]
    exact hG_T
  linarith

/-- Helper 3 for `paperI_dualField_bridge_origin`: `curlC G =ᵐ[Q_s] a'C`. -/
private lemma dualField_curl_ae_helper {s : ℝ} (hs : 0 < s)
    {a'C : Vec3 → Vec3C}
    (ha'C_mem : MemLp a'C 2 (volume.restrict (openOriginCube s)))
    (hmean : reflFourierCoeffVec s (reflPolar s a'C) 0 = 0)
    (hdiv : ∀ n, dotC (vecToComplex 3 (reflWaveVec s n)) (reflFourierCoeffVec s (reflPolar s a'C) n) = 0)
    {Gcj : Fin 3 → Fin 3 → Vec3 → ℂ}
    (hGcj_mem : ∀ c j, MemLp (Gcj c j) 2 (volume.restrict (openCube 0 (2 * s))))
    (hGcj_lim : ∀ c j, Tendsto (fun M : ℕ => ∫ x in openCube 0 (2 * s),
        ‖(∑ n ∈ intBox3 M, reflMode s n x *
            (Complex.I * (reflWaveVec s n j : ℂ) * dualFieldCoeff s (reflFourierCoeffVec s (reflPolar s a'C)) n c)) -
          Gcj c j x‖ ^ 2) atTop (𝓝 0))
    (hG_wg : ∀ c : Fin 3, HasWeakGradOn (openCube 0 (2 * s))
        (fun x => dualField s (reflFourierCoeffVec s (reflPolar s a'C)) x c)
        (fun x => (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => Gcj c j x)) :
    curlC (fun c x => (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => Gcj c j x) =ᵐ[volume.restrict (openOriginCube s)] a'C := by
  let atilde := reflPolar s a'C
  let ahat := reflFourierCoeffVec s atilde
  let ghat := dualFieldCoeff s ahat
  let G : Fin 3 → Vec3 → Vec3C := fun c x => (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => Gcj c j x
  have hat_mem : MemLp atilde 2 (volume.restrict (openCube 0 (2 * s))) := memLp_reflPolar hs ha'C_mem
  have hsub_box : openCube 0 (2 * s) ⊆ closedBox (fun _ => -s) (fun _ => s) := fun x hx j => by
    have hj := hx j
    change x j ∈ Set.Ioo ((0 : Vec3) j - (2 * s) / 2) ((0 : Vec3) j + (2 * s) / 2) at hj
    simp only [PiLp.zero_apply, zero_sub, zero_add, Set.mem_Ioo] at hj
    exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
  have hQ_sub : openOriginCube s ⊆ openCube 0 (2 * s) := fun x hx j => by
    have hj := hx j
    change x j ∈ Set.Ioo (0 : ℝ) s at hj
    change x j ∈ Set.Ioo ((0 : Vec3) j - (2 * s) / 2) ((0 : Vec3) j + (2 * s) / 2)
    simp only [PiLp.zero_apply, zero_sub, zero_add, Set.mem_Ioo] at hj ⊢
    exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
  let gnM : ℕ → Fin 3 → Vec3 → Vec3C := fun M c x =>
    (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j =>
      ∑ n ∈ intBox3 M, reflMode s n x * (Complex.I * (reflWaveVec s n j : ℂ) * ghat n c)
  have hcurl_gnM : ∀ (M : ℕ) (x : Vec3), curlC (gnM M) x = reflFourierSum s (intBox3 M) ahat x := fun M x => by
    ext k
    have hsum_k : (reflFourierSum s (intBox3 M) ahat x) k =
        ∑ n ∈ intBox3 M, reflMode s n x * ahat n k := by
      simp [reflFourierSum, WithLp.ofLp_sum]
    rw [hsum_k]
    rcases fin3_cases k with rfl | rfl | rfl
    · simp only [curlC_apply_0, gnM, WithLp.equiv_symm_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hc0 := congrArg (fun v : Vec3C => v 0) (curl_dualFieldCoeff hs ahat hmean hdiv n)
      simp only [PiLp.smul_apply, smul_eq_mul, crossC_apply_0, vecToComplex_apply] at hc0
      rw [← hc0]; change _ = reflMode s n x * (Complex.I * ((reflWaveVec s n 1 : ℂ) * ghat n 2 -
        (reflWaveVec s n 2 : ℂ) * ghat n 1))
      ring
    · simp only [curlC_apply_1, gnM, WithLp.equiv_symm_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hc1 := congrArg (fun v : Vec3C => v 1) (curl_dualFieldCoeff hs ahat hmean hdiv n)
      simp only [PiLp.smul_apply, smul_eq_mul, crossC_apply_1, vecToComplex_apply] at hc1
      rw [← hc1]; change _ = reflMode s n x * (Complex.I * ((reflWaveVec s n 2 : ℂ) * ghat n 0 -
        (reflWaveVec s n 0 : ℂ) * ghat n 2))
      ring
    · simp only [curlC_apply_2, gnM, WithLp.equiv_symm_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hc2 := congrArg (fun v : Vec3C => v 2) (curl_dualFieldCoeff hs ahat hmean hdiv n)
      simp only [PiLp.smul_apply, smul_eq_mul, crossC_apply_2, vecToComplex_apply] at hc2
      rw [← hc2]; change _ = reflMode s n x * (Complex.I * ((reflWaveVec s n 0 : ℂ) * ghat n 1 -
        (reflWaveVec s n 1 : ℂ) * ghat n 0))
      ring
  have hlim_atilde : Tendsto (fun M => ∫ x in openCube 0 (2 * s),
      ‖reflFourierSum s (intBox3 M) ahat x - atilde x‖ ^ 2) atTop (𝓝 0) := by
    have hsum : Tendsto (fun M => ∑ c : Fin 3, ∫ x in openCube 0 (2 * s),
        ‖(∑ n ∈ intBox3 M, reflMode s n x * ahat n c) - atilde x c‖ ^ 2) atTop (𝓝 0) := by
      have hc_lim : ∀ c : Fin 3, Tendsto (fun M => ∫ x in openCube 0 (2 * s),
          ‖(∑ n ∈ intBox3 M, reflMode s n x * ahat n c) - atilde x c‖ ^ 2) atTop (𝓝 0) := fun c =>
        tendsto_reflFourierSum_scalar_L2 hs ((EuclideanSpace.proj (𝕜 := ℂ) c).comp_memLp' hat_mem)
      simpa using tendsto_finsetSum Finset.univ fun c _ => hc_lim c
    refine hsum.congr fun M => ?_
    have hint_c : ∀ c : Fin 3, Integrable (fun x => ‖(∑ n ∈ intBox3 M, reflMode s n x * ahat n c) - atilde x c‖ ^ 2)
        (volume.restrict (openCube 0 (2 * s))) := fun c => by
      have h1 : MemLp (fun x => ∑ n ∈ intBox3 M, reflMode s n x * ahat n c) 2
          (volume.restrict (openCube 0 (2 * s))) := by
        have hc : Continuous (fun x => ∑ n ∈ intBox3 M, reflMode s n x * ahat n c) :=
          continuous_finsetSum _ fun n _ => (continuous_reflMode s n).mul continuous_const
        obtain ⟨K, hK⟩ := (isCompact_closedBox _ _).exists_bound_of_continuousOn hc.continuousOn
        have : IsFiniteMeasure (volume.restrict (openCube 0 (2 * s))) :=
          ⟨by simp only [Measure.restrict_apply_univ]; exact volume_openCube_lt_top 0 (2 * s)⟩
        exact MemLp.of_bound hc.aestronglyMeasurable K
          (ae_restrict_of_forall_mem (measurableSet_openCube 0 (2 * s)) fun x hx => hK x (hsub_box hx))
      exact (h1.sub ((EuclideanSpace.proj (𝕜 := ℂ) c).comp_memLp' hat_mem)).norm.integrable_sq
    rw [← integral_finsetSum _ fun c _ => hint_c c]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only; rw [norm_sq_vecC]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [reflFourierSum, WithLp.ofLp_sum]
  have hcurl_mem : MemLp (curlC G) 2 (volume.restrict (openCube 0 (2 * s))) :=
    (HasWeakCurlOn.of_componentH1 fun c => hG_wg c).2.1
  have hlim_curlG : Tendsto (fun M => ∫ x in openCube 0 (2 * s),
      ‖curlC (gnM M) x - curlC G x‖ ^ 2) atTop (𝓝 0) := by
    have hdom : Tendsto (fun M => 2 * ∑ c : Fin 3, ∑ j : Fin 3, ∫ x in openCube 0 (2 * s),
        ‖(∑ n ∈ intBox3 M, reflMode s n x * (Complex.I * (reflWaveVec s n j : ℂ) * ghat n c)) -
          Gcj c j x‖ ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_finsetSum Finset.univ fun c _ =>
        tendsto_finsetSum Finset.univ fun j _ => hGcj_lim c j).const_mul 2
    refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun M => ?_) hdom
    have hgnM_mem : MemLp (curlC (gnM M)) 2 (volume.restrict (openCube 0 (2 * s))) := by
      have hEq : curlC (gnM M) = reflFourierSum s (intBox3 M) ahat := funext (hcurl_gnM M)
      rw [hEq]
      have hc : Continuous (reflFourierSum s (intBox3 M) ahat) :=
        continuous_finsetSum _ fun n _ => (continuous_reflMode s n).smul continuous_const
      obtain ⟨K, hK⟩ := (isCompact_closedBox _ _).exists_bound_of_continuousOn hc.continuousOn
      have : IsFiniteMeasure (volume.restrict (openCube 0 (2 * s))) :=
        ⟨by simp only [Measure.restrict_apply_univ]; exact volume_openCube_lt_top 0 (2 * s)⟩
      exact MemLp.of_bound hc.aestronglyMeasurable K
        (ae_restrict_of_forall_mem (measurableSet_openCube 0 (2 * s)) fun x hx => hK x (hsub_box hx))
    have hint_cj : ∀ c j : Fin 3, Integrable (fun x =>
        ‖(∑ n ∈ intBox3 M, reflMode s n x * (Complex.I * (reflWaveVec s n j : ℂ) * ghat n c)) -
          Gcj c j x‖ ^ 2) (volume.restrict (openCube 0 (2 * s))) := fun c j => by
      have hc : Continuous (fun x => ∑ n ∈ intBox3 M, reflMode s n x *
          (Complex.I * (reflWaveVec s n j : ℂ) * ghat n c)) :=
        continuous_finsetSum _ fun n _ => (continuous_reflMode s n).mul continuous_const
      obtain ⟨K, hK⟩ := (isCompact_closedBox _ _).exists_bound_of_continuousOn hc.continuousOn
      have : IsFiniteMeasure (volume.restrict (openCube 0 (2 * s))) :=
        ⟨by simp only [Measure.restrict_apply_univ]; exact volume_openCube_lt_top 0 (2 * s)⟩
      exact ((MemLp.of_bound hc.aestronglyMeasurable K
        (ae_restrict_of_forall_mem (measurableSet_openCube 0 (2 * s)) fun x hx => hK x (hsub_box hx))).sub
          (hGcj_mem c j)).norm.integrable_sq
    have hsum_int : ∀ c : Fin 3, Integrable (fun x => ∑ j : Fin 3,
        ‖(∑ n ∈ intBox3 M, reflMode s n x * (Complex.I * (reflWaveVec s n j : ℂ) * ghat n c)) -
          Gcj c j x‖ ^ 2) (volume.restrict (openCube 0 (2 * s))) := fun c =>
      integrable_finsetSum Finset.univ fun j _ => hint_cj c j
    have hswap1 : ∑ c : Fin 3, ∑ j : Fin 3, ∫ x in openCube 0 (2 * s),
          ‖(∑ n ∈ intBox3 M, reflMode s n x * (Complex.I * (reflWaveVec s n j : ℂ) * ghat n c)) -
            Gcj c j x‖ ^ 2 =
        ∫ x in openCube 0 (2 * s), ∑ c : Fin 3, ∑ j : Fin 3,
          ‖(∑ n ∈ intBox3 M, reflMode s n x * (Complex.I * (reflWaveVec s n j : ℂ) * ghat n c)) -
            Gcj c j x‖ ^ 2 := by
      simp_rw [← integral_finsetSum Finset.univ fun j _ => hint_cj _ j]
      rw [← integral_finsetSum Finset.univ fun c _ => hsum_int c]
    rw [hswap1, ← integral_const_mul]
    refine integral_mono (hgnM_mem.sub hcurl_mem).norm.integrable_sq
      ((integrable_finsetSum Finset.univ fun c _ => hsum_int c).const_mul 2) fun x => ?_
    have h2sq : ∀ u v : ℂ, ‖u - v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := fun u v => by
      have := norm_sub_le u v
      nlinarith [sq_nonneg (‖u‖ - ‖v‖), norm_nonneg (u - v), norm_nonneg u, norm_nonneg v]
    let d : Fin 3 → Fin 3 → ℂ := fun c j =>
      (∑ n ∈ intBox3 M, reflMode s n x * (Complex.I * (reflWaveVec s n j : ℂ) * ghat n c)) - Gcj c j x
    have h0 : ‖(curlC (gnM M) x - curlC G x) 0‖ ^ 2 ≤ 2 * (‖d 2 1‖ ^ 2 + ‖d 1 2‖ ^ 2) := by
      have hr : (curlC (gnM M) x - curlC G x) 0 = d 2 1 - d 1 2 := by
        simp only [PiLp.sub_apply, curlC_apply_0, gnM, G, WithLp.equiv_symm_apply, d]; ring
      rw [hr]; exact h2sq _ _
    have h1 : ‖(curlC (gnM M) x - curlC G x) 1‖ ^ 2 ≤ 2 * (‖d 0 2‖ ^ 2 + ‖d 2 0‖ ^ 2) := by
      have hr : (curlC (gnM M) x - curlC G x) 1 = d 0 2 - d 2 0 := by
        simp only [PiLp.sub_apply, curlC_apply_1, gnM, G, WithLp.equiv_symm_apply, d]; ring
      rw [hr]; exact h2sq _ _
    have h2 : ‖(curlC (gnM M) x - curlC G x) 2‖ ^ 2 ≤ 2 * (‖d 1 0‖ ^ 2 + ‖d 0 1‖ ^ 2) := by
      have hr : (curlC (gnM M) x - curlC G x) 2 = d 1 0 - d 0 1 := by
        simp only [PiLp.sub_apply, curlC_apply_2, gnM, G, WithLp.equiv_symm_apply, d]; ring
      rw [hr]; exact h2sq _ _
    rw [norm_sq_vecC, Fin.sum_univ_three]
    change _ ≤ 2 * ∑ c : Fin 3, ∑ j : Fin 3, ‖d c j‖ ^ 2
    simp only [Fin.sum_univ_three]
    linarith [sq_nonneg ‖d 0 0‖, sq_nonneg ‖d 1 1‖, sq_nonneg ‖d 2 2‖]
  have hzero_int : ∫ x in openCube 0 (2 * s), ‖curlC G x - atilde x‖ ^ 2 = 0 := by
    have hle_M : ∀ M : ℕ, ∫ x in openCube 0 (2 * s), ‖curlC G x - atilde x‖ ^ 2 ≤
        2 * (∫ x in openCube 0 (2 * s), ‖curlC (gnM M) x - curlC G x‖ ^ 2) +
        2 * (∫ x in openCube 0 (2 * s), ‖reflFourierSum s (intBox3 M) ahat x - atilde x‖ ^ 2) := fun M => by
      have hgnM_mem : MemLp (curlC (gnM M)) 2 (volume.restrict (openCube 0 (2 * s))) := by
        have hEq : curlC (gnM M) = reflFourierSum s (intBox3 M) ahat := funext (hcurl_gnM M)
        rw [hEq]
        have hc : Continuous (reflFourierSum s (intBox3 M) ahat) :=
          continuous_finsetSum _ fun n _ => (continuous_reflMode s n).smul continuous_const
        obtain ⟨K, hK⟩ := (isCompact_closedBox _ _).exists_bound_of_continuousOn hc.continuousOn
        have : IsFiniteMeasure (volume.restrict (openCube 0 (2 * s))) :=
          ⟨by simp only [Measure.restrict_apply_univ]; exact volume_openCube_lt_top 0 (2 * s)⟩
        exact MemLp.of_bound hc.aestronglyMeasurable K
          (ae_restrict_of_forall_mem (measurableSet_openCube 0 (2 * s)) fun x hx => hK x (hsub_box hx))
      have hS_mem : MemLp (reflFourierSum s (intBox3 M) ahat) 2 (volume.restrict (openCube 0 (2 * s))) := by
        have hEq : curlC (gnM M) = reflFourierSum s (intBox3 M) ahat := funext (hcurl_gnM M)
        rwa [← hEq]
      have hi1 : Integrable (fun x => 2 * ‖curlC (gnM M) x - curlC G x‖ ^ 2)
          (volume.restrict (openCube 0 (2 * s))) :=
        (hgnM_mem.sub hcurl_mem).norm.integrable_sq.const_mul 2
      have hi2 : Integrable (fun x => 2 * ‖reflFourierSum s (intBox3 M) ahat x - atilde x‖ ^ 2)
          (volume.restrict (openCube 0 (2 * s))) :=
        (hS_mem.sub hat_mem).norm.integrable_sq.const_mul 2
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi1 hi2]
      refine integral_mono (hcurl_mem.sub hat_mem).norm.integrable_sq (hi1.add hi2) fun x => ?_
      have htri : ‖curlC G x - atilde x‖ ≤
          ‖curlC (gnM M) x - curlC G x‖ + ‖reflFourierSum s (intBox3 M) ahat x - atilde x‖ := by
        have hEq := hcurl_gnM M x
        calc ‖curlC G x - atilde x‖
            = ‖-(curlC (gnM M) x - curlC G x) + (reflFourierSum s (intBox3 M) ahat x - atilde x)‖ := by
              rw [hEq]; congr 1; abel
          _ ≤ ‖-(curlC (gnM M) x - curlC G x)‖ + ‖reflFourierSum s (intBox3 M) ahat x - atilde x‖ :=
              norm_add_le _ _
          _ = _ := by rw [norm_neg]
      nlinarith [sq_nonneg (‖curlC (gnM M) x - curlC G x‖ - ‖reflFourierSum s (intBox3 M) ahat x - atilde x‖),
        norm_nonneg (curlC G x - atilde x), norm_nonneg (curlC (gnM M) x - curlC G x),
        norm_nonneg (reflFourierSum s (intBox3 M) ahat x - atilde x)]
    have hlim_rhs : Tendsto (fun M =>
        2 * (∫ x in openCube 0 (2 * s), ‖curlC (gnM M) x - curlC G x‖ ^ 2) +
        2 * (∫ x in openCube 0 (2 * s), ‖reflFourierSum s (intBox3 M) ahat x - atilde x‖ ^ 2))
        atTop (𝓝 0) := by
      simpa using (hlim_curlG.const_mul 2).add (hlim_atilde.const_mul 2)
    exact le_antisymm (ge_of_tendsto' hlim_rhs hle_M) (integral_nonneg fun _ => sq_nonneg _)
  have hae_T : curlC G =ᵐ[volume.restrict (openCube 0 (2 * s))] atilde := by
    have h0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      (hcurl_mem.sub hat_mem).norm.integrable_sq).mp hzero_int
    filter_upwards [h0] with x hx
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx))
  have hae_Q : curlC G =ᵐ[volume.restrict (openOriginCube s)] atilde :=
    ae_restrict_of_ae_restrict_of_subset hQ_sub hae_T
  filter_upwards [hae_Q, ae_restrict_mem (measurableSet_openBox _ _)] with x hEq hx
  rw [hEq]
  have h1 := reflPolar_reflSignVec hs a'C (fun _ => true) hx
  have hid : reflSignVec (fun _ => true) x = x := by ext j; simp [reflSignVec]
  have hidC : reflSignVecC (fun _ => true) (a'C x) = a'C x := by ext j; simp [reflSignVecC]
  rw [hid, hidC] at h1
  exact h1

/-- **Paper I, Lemma 7.7 (`lem:dual`) Complete Analytic Bridge on `Q_s = openOriginCube s`**:
Given `a ∈ C¹(ℝ³; ℝ³)` with Helmholtz decomposition `a = a' + ∇χ` on `Q_s`, the dual test field
`g := dualField s ahat` satisfies:
1. `g` is continuous, `2s`-periodic axial (`IsPeriodicAxial s g`), and real-valued;
2. `‖g x‖² ≤ 8 C_A √(∫_{Q_s} ‖a'‖²) √(∫_{Q_s} ‖ϖ‖²)` for all `x ∈ ℝ³`;
3. `g` has component weak gradients `G c` on both `(-s, s)³` and `Q_s` with exact cube gradient
   energy `∑_c ∫_{Q_s} ‖G c‖² = ∫_{Q_s} ‖a'‖²` and **`curlC G =ᵐ[Q_s] a'`**! -/
theorem paperI_dualField_bridge_origin {s : ℝ} (hs : 0 < s)
    {a : Vec3 → Vec3} (ha_cd : ContDiff ℝ 1 a)
    {χ : Vec3 → ℝ} {gχ a' : Vec3 → Vec3}
    (ha'_mem : MemLp a' 2 (volume.restrict (openOriginCube s)))
    (hχ_wg : HasWeakGradOn (openOriginCube s) (fun x => (χ x : ℂ)) (fun x => vecToComplex 3 (gχ x)))
    (ha_split : a =ᵐ[volume.restrict (openOriginCube s)] fun x => a' x + gχ x)
    (hortho : ∀ {u : Vec3 → ℂ} {gu : Vec3 → Vec3C},
      HasWeakGradOn (openOriginCube s) u gu →
      ∫ x in openOriginCube s, ∑ i : Fin 3, (a' x i : ℂ) * gu x i = 0) :
    let a'C : Vec3 → Vec3C := fun x => vecToComplex 3 (a' x)
    let ϖ : Vec3 → Vec3C := curlSmooth (fun x => vecToComplex 3 (a x))
    let ahat := reflFourierCoeffVec s (reflPolar s a'C)
    let g := dualField s ahat
    Continuous g ∧
    IsPeriodicAxial s g ∧
    (∀ x : Vec3, ∀ i : Fin 3, (g x i).im = 0) ∧
    (∀ x : Vec3, ‖g x‖ ^ 2 ≤
      8 * agmonCA * Real.sqrt (∫ y in openOriginCube s, ‖a' y‖ ^ 2) *
        Real.sqrt (∫ y in openOriginCube s, ‖ϖ y‖ ^ 2)) ∧
    ∃ G : Fin 3 → Vec3 → Vec3C,
      (∀ c : Fin 3, HasWeakGradOn (openCube 0 (2 * s)) (fun x => g x c) (G c) ∧
        HasWeakGradOn (openOriginCube s) (fun x => g x c) (G c)) ∧
      (∑ c : Fin 3, ∫ x in openOriginCube s, ‖G c x‖ ^ 2 = ∫ x in openOriginCube s, ‖a' x‖ ^ 2) ∧
      (curlC G =ᵐ[volume.restrict (openOriginCube s)] a'C) := by
  intro a'C ϖ ahat g
  obtain ⟨hmean, hherm, hrefl, hdiv, hcurl, _, hsumm_a, hsumm_w, hL2_a, hL2_w, _, _⟩ :=
    paperI_lemma_7_2_reflection hs ha_cd ha'_mem hχ_wg ha_split hortho
  set N : ℝ := ∫ y in openOriginCube s, ‖a' y‖ ^ 2
  set W : ℝ := Real.sqrt (∫ y in openOriginCube s, ‖ϖ y‖ ^ 2)
  have hW_nn : 0 ≤ W := Real.sqrt_nonneg _
  have hW_sq : W ^ 2 = ∫ y in openOriginCube s, ‖ϖ y‖ ^ 2 :=
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  have hCurl_summ : Summable fun n => ‖Complex.I • crossC (vecToComplex 3 (reflWaveVec s n)) (ahat n)‖ ^ 2 :=
    hsumm_w.congr fun n => by rw [hcurl n]
  have hCurl_eq : 8 * s ^ 3 * ∑' n, ‖Complex.I • crossC (vecToComplex 3 (reflWaveVec s n)) (ahat n)‖ ^ 2 =
      8 * W ^ 2 := by
    rw [hW_sq, ← hL2_w]
    congr 1; exact tsum_congr fun n => by rw [hcurl n]
  obtain ⟨hcont_g, hper_g, _, _, hPhi_g, _⟩ :=
    paperI_lemma_7_7_dual_a hs hW_nn ahat hmean hdiv hsumm_a hCurl_summ hL2_a hCurl_eq
  let ghat := dualFieldCoeff s ahat
  have hH1_eq : (fun n => ((Real.pi / s) ^ 2 * intSqNorm3 n) * ‖ghat n‖ ^ 2) = fun n => ‖ahat n‖ ^ 2 :=
    funext fun n => norm_sq_grad_dualFieldCoeff hs ahat hmean hdiv n
  have hH2_eq : (fun n => ((Real.pi / s) ^ 4 * intSqNorm3 n ^ 2) * ‖ghat n‖ ^ 2) =
      fun n => ‖Complex.I • crossC (vecToComplex 3 (reflWaveVec s n)) (ahat n)‖ ^ 2 :=
    funext fun n => norm_sq_lap_dualFieldCoeff hs ahat hmean hdiv n
  have hH1_summ : Summable fun n => ((Real.pi / s) ^ 2 * intSqNorm3 n) * ‖ghat n‖ ^ 2 := by
    rwa [hH1_eq]
  have hH2_summ : Summable fun n => ((Real.pi / s) ^ 4 * intSqNorm3 n ^ 2) * ‖ghat n‖ ^ 2 := by
    rwa [hH2_eq]
  obtain ⟨hsumm_g, _, _, _⟩ :=
    paperI_lemma_7_6_agmon hs ghat (dualFieldCoeff_zero s ahat) hH1_summ hH2_summ
  obtain ⟨hequiv_g, _⟩ := paperI_lemma_7_7_dual_b hs ahat hrefl hsumm_g
  have hGax : IsPeriodicAxial s g := by
    refine ⟨fun k x => ?_, fun σ x => ?_⟩
    · simpa using hper_g x k 1
    · rw [reflSignVec_eq_reflVec3, reflSignVecC_eq_reflVec3C, signDet_eq_reflDet]
      exact hequiv_g (signTripleToInt σ) (isReflSign_signTripleToInt σ) x
  have hreal_g : ∀ x i, (g x i).im = 0 := dualField_im_eq_zero s ahat hherm hsumm_g
  have ha'C_mem : MemLp a'C 2 (volume.restrict (openOriginCube s)) :=
    MemLp.of_le_mul ha'_mem
      ((vecToComplex 3).continuous.comp_aestronglyMeasurable ha'_mem.aestronglyMeasurable)
      (c := 1) (Eventually.of_forall fun x => by simp [a'C, (vecToComplex 3).norm_map])
  obtain ⟨Gcj, hGcj_mem, hGcj_lim, hGcj_norm, hG_wg⟩ :=
    dualField_weakGrad_helper hs hsumm_g hcont_g hH1_summ
  have hG_energy_Q := dualField_grad_energy_helper hs hmean hrefl hdiv hL2_a hH1_summ
    hGcj_mem hGcj_lim hGcj_norm (fun c => (hG_wg c).1.2.1)
  have hcurl_ae := dualField_curl_ae_helper hs ha'C_mem hmean hdiv hGcj_mem hGcj_lim
    (fun c => (hG_wg c).1)
  exact ⟨hcont_g, hGax, hreal_g, hPhi_g,
    fun c x => (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => Gcj c j x,
    hG_wg, hG_energy_Q, hcurl_ae⟩

end ReflectionAndL6

/-! ### Section 4: Cube Translation Wrappers (`openCube c s` ↔ `openOriginCube s`) -/

section CubeTranslation

/-- Lower-left corner `x₀ = (c₀ - s/2, c₁ - s/2, c₂ - s/2)` translating `openOriginCube s`
onto `openCube c s`. -/
noncomputable def shiftOrigin (c : Vec3) (s : ℝ) : Vec3 :=
  WithLp.toLp 2 fun i => c i - s / 2

@[simp] lemma shiftOrigin_apply (c : Vec3) (s : ℝ) (i : Fin 3) :
    shiftOrigin c s i = c i - s / 2 := rfl

lemma preimage_add_shiftOrigin_openCube (c : Vec3) (s : ℝ) :
    (fun y : Vec3 => y + shiftOrigin c s) ⁻¹' openCube c s = openOriginCube s := by
  ext y
  simp only [mem_preimage, openCube, openCubeD, openOriginCube, openOriginCubeD, openBox,
    mem_ofPred_eq, mem_Ioo, PiLp.add_apply, shiftOrigin_apply]
  refine forall_congr' fun i => by constructor <;> intro h <;> constructor <;> linarith

lemma preimage_sub_shiftOrigin_openOriginCube (c : Vec3) (s : ℝ) :
    (fun x : Vec3 => x - shiftOrigin c s) ⁻¹' openOriginCube s = openCube c s := by
  ext x
  simp only [mem_preimage, openCube, openCubeD, openOriginCube, openOriginCubeD, openBox,
    mem_ofPred_eq, mem_Ioo, PiLp.sub_apply, shiftOrigin_apply]
  refine forall_congr' fun i => by constructor <;> intro h <;> constructor <;> linarith

lemma setIntegral_openCube_eq_openOriginCube {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Vec3) (s : ℝ) (F : Vec3 → E) :
    ∫ x in openCube c s, F x = ∫ y in openOriginCube s, F (y + shiftOrigin c s) := by
  have hmp : MeasurePreserving (fun y : Vec3 => y + shiftOrigin c s) volume volume :=
    measurePreserving_add_right volume (shiftOrigin c s)
  have hemb : MeasurableEmbedding (fun y : Vec3 => y + shiftOrigin c s) :=
    (MeasurableEquiv.addRight (shiftOrigin c s)).measurableEmbedding
  have h := hmp.setIntegral_preimage_emb hemb F (openCube c s)
  rw [preimage_add_shiftOrigin_openCube] at h
  exact h.symm

lemma memLp_openCube_iff_shift {E : Type*} [NormedAddCommGroup E]
    (c : Vec3) (s : ℝ) {p : ℝ≥0∞} {F : Vec3 → E} :
    MemLp F p (volume.restrict (openCube c s)) ↔
      MemLp (fun y => F (y + shiftOrigin c s)) p (volume.restrict (openOriginCube s)) := by
  have hmp : MeasurePreserving (fun y : Vec3 => y + shiftOrigin c s) volume volume :=
    measurePreserving_add_right volume (shiftOrigin c s)
  have hemb : MeasurableEmbedding (fun y : Vec3 => y + shiftOrigin c s) :=
    (MeasurableEquiv.addRight (shiftOrigin c s)).measurableEmbedding
  have hmp_res : MeasurePreserving (fun y : Vec3 => y + shiftOrigin c s)
      (volume.restrict (openOriginCube s)) (volume.restrict (openCube c s)) := by
    rw [← preimage_add_shiftOrigin_openCube c s]
    exact hmp.restrict_preimage_emb hemb (openCube c s)
  have hmp_inv : MeasurePreserving (fun x : Vec3 => x - shiftOrigin c s)
      (volume.restrict (openCube c s)) (volume.restrict (openOriginCube s)) := by
    have h1 : MeasurePreserving (fun x : Vec3 => x + (-shiftOrigin c s)) volume volume :=
      measurePreserving_add_right volume (-shiftOrigin c s)
    have h2 : (fun x : Vec3 => x - shiftOrigin c s) = fun x => x + (-shiftOrigin c s) := by
      ext x; simp [sub_eq_add_neg]
    rw [h2, ← preimage_sub_shiftOrigin_openOriginCube c s]
    have hemb2 : MeasurableEmbedding (fun x : Vec3 => x + (-shiftOrigin c s)) :=
      (MeasurableEquiv.addRight (-shiftOrigin c s)).measurableEmbedding
    have hpre2 : (fun x : Vec3 => x + (-shiftOrigin c s)) ⁻¹' openOriginCube s =
        (fun x : Vec3 => x - shiftOrigin c s) ⁻¹' openOriginCube s := by rw [h2]
    rw [← hpre2]
    exact h1.restrict_preimage_emb hemb2 (openOriginCube s)
  constructor
  · intro h; exact h.comp_measurePreserving hmp_res
  · intro h
    have h1 := h.comp_measurePreserving hmp_inv
    refine MemLp.ae_eq (Eventually.of_forall fun x => ?_) h1
    simp

lemma hasWeakGradOn_openCube_iff_shift (c : Vec3) (s : ℝ) {u : Vec3 → ℂ} {g : Vec3 → Vec3C} :
    HasWeakGradOn (openCube c s) u g ↔
      HasWeakGradOn (openOriginCube s) (fun y => u (y + shiftOrigin c s))
        (fun y => g (y + shiftOrigin c s)) := by
  let x0 := shiftOrigin c s
  constructor
  · rintro ⟨hu, hg, hibp⟩
    refine ⟨(memLp_openCube_iff_shift c s).1 hu, (memLp_openCube_iff_shift c s).1 hg,
      fun φ hφ hcs hsupp i => ?_⟩
    let ψ : Vec3 → ℝ := fun x => φ (x - x0)
    have hψ_cd : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_id.sub contDiff_const)
    have hψ_cs : HasCompactSupport ψ := by
      have hsupp_eq : Function.support ψ = (fun y => y + x0) '' Function.support φ := by
        ext x
        simp only [Function.mem_support, ψ, mem_image]
        constructor
        · intro hx; exact ⟨x - x0, hx, sub_add_cancel x x0⟩
        · rintro ⟨y, hy, rfl⟩; simpa using hy
      rw [HasCompactSupport, tsupport, hsupp_eq]
      have hcl : closure ((fun y => y + x0) '' Function.support φ) =
          (fun y => y + x0) '' closure (Function.support φ) :=
        (Homeomorph.addRight x0).image_closure (Function.support φ) |>.symm
      rw [hcl]
      exact hcs.image (continuous_id.add continuous_const)
    have hψ_supp : tsupport ψ ⊆ openCube c s := by
      have hsupp_eq : Function.support ψ = (fun y => y + x0) '' Function.support φ := by
        ext x
        simp only [Function.mem_support, ψ, mem_image]
        constructor
        · intro hx; exact ⟨x - x0, hx, sub_add_cancel x x0⟩
        · rintro ⟨y, hy, rfl⟩; simpa using hy
      rw [tsupport, hsupp_eq]
      have hcl : closure ((fun y => y + x0) '' Function.support φ) =
          (fun y => y + x0) '' closure (Function.support φ) :=
        (Homeomorph.addRight x0).image_closure (Function.support φ) |>.symm
      rw [hcl]
      rintro _ ⟨y, hy, rfl⟩
      have hyQ : y ∈ openOriginCube s := hsupp hy
      rwa [← preimage_add_shiftOrigin_openCube c s] at hyQ
    have hfd_ψ : ∀ y : Vec3, fderiv ℝ ψ (y + x0) (stdBasis i) = fderiv ℝ φ y (stdBasis i) := fun y => by
      have hd1 : HasFDerivAt (fun x : Vec3 => x - x0) (ContinuousLinearMap.id ℝ Vec3) (y + x0) :=
        (hasFDerivAt_id (y + x0)).sub_const x0
      have hd2 := ((hφ.differentiable (by simp) ((y + x0) - x0)).hasFDerivAt).comp (y + x0) hd1
      rw [add_sub_cancel_right] at hd2
      have hfun : ψ = φ ∘ fun x => x - x0 := rfl
      rw [hfun, hd2.fderiv]; rfl
    have h := hibp ψ hψ_cd hψ_cs hψ_supp i
    rw [setIntegral_openCube_eq_openOriginCube c s, setIntegral_openCube_eq_openOriginCube c s] at h
    simpa only [ψ, x0, add_sub_cancel_right, hfd_ψ] using h
  · rintro ⟨hu, hg, hibp⟩
    refine ⟨(memLp_openCube_iff_shift c s).2 hu, (memLp_openCube_iff_shift c s).2 hg,
      fun ψ hψ hcs hsupp i => ?_⟩
    let φ : Vec3 → ℝ := fun y => ψ (y + x0)
    have hφ_cd : ContDiff ℝ ∞ φ := hψ.comp (contDiff_id.add contDiff_const)
    have hφ_cs : HasCompactSupport φ := by
      have hsupp_eq : Function.support φ = (fun x => x - x0) '' Function.support ψ := by
        ext y
        simp only [Function.mem_support, φ, mem_image]
        constructor
        · intro hy; exact ⟨y + x0, hy, add_sub_cancel_right y x0⟩
        · rintro ⟨x, hx, rfl⟩; simpa using hx
      rw [HasCompactSupport, tsupport, hsupp_eq]
      have hcl : closure ((fun x => x - x0) '' Function.support ψ) =
          (fun x => x - x0) '' closure (Function.support ψ) :=
        (Homeomorph.subRight x0).image_closure (Function.support ψ) |>.symm
      rw [hcl]
      exact hcs.image (continuous_id.sub continuous_const)
    have hφ_supp : tsupport φ ⊆ openOriginCube s := by
      have hsupp_eq : Function.support φ = (fun x => x - x0) '' Function.support ψ := by
        ext y
        simp only [Function.mem_support, φ, mem_image]
        constructor
        · intro hy; exact ⟨y + x0, hy, add_sub_cancel_right y x0⟩
        · rintro ⟨x, hx, rfl⟩; simpa using hx
      rw [tsupport, hsupp_eq]
      have hcl : closure ((fun x => x - x0) '' Function.support ψ) =
          (fun x => x - x0) '' closure (Function.support ψ) :=
        (Homeomorph.subRight x0).image_closure (Function.support ψ) |>.symm
      rw [hcl]
      rintro _ ⟨x, hx, rfl⟩
      have hxQ : x ∈ openCube c s := hsupp hx
      rwa [← preimage_sub_shiftOrigin_openOriginCube c s] at hxQ
    have hfd_φ : ∀ y : Vec3, fderiv ℝ φ y (stdBasis i) = fderiv ℝ ψ (y + x0) (stdBasis i) := fun y => by
      have hd1 : HasFDerivAt (fun z : Vec3 => z + x0) (ContinuousLinearMap.id ℝ Vec3) y :=
        (hasFDerivAt_id y).add_const x0
      have hd2 := ((hψ.differentiable (by simp) (y + x0)).hasFDerivAt).comp y hd1
      have hfun : φ = ψ ∘ fun z => z + x0 := rfl
      rw [hfun, hd2.fderiv]; rfl
    have h := hibp φ hφ_cd hφ_cs hφ_supp i
    rw [setIntegral_openCube_eq_openOriginCube c s, setIntegral_openCube_eq_openOriginCube c s]
    simpa only [φ, hfd_φ] using h

lemma curlSmooth_translate (W : Vec3 → Vec3C) (x0 : Vec3) (hW : ContDiff ℝ 1 W) (y : Vec3) :
    curlSmooth (fun z => W (z + x0)) y = curlSmooth W (y + x0) := by
  have hfd : ∀ (i k : Fin 3),
      fderiv ℝ (fun z => W (z + x0) i) y (stdBasis k) = fderiv ℝ (fun z => W z i) (y + x0) (stdBasis k) := by
    intro i k
    have hWi : ContDiff ℝ 1 (fun z => W z i) :=
      ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).contDiff.comp hW
    have hd1 : HasFDerivAt (fun z : Vec3 => z + x0) (ContinuousLinearMap.id ℝ Vec3) y :=
      (hasFDerivAt_id y).add_const x0
    have hd2 := ((hWi.differentiable (by norm_num) (y + x0)).hasFDerivAt).comp y hd1
    have hfun : (fun z => W (z + x0) i) = (fun z => W z i) ∘ fun z => z + x0 := rfl
    rw [hfun, hd2.fderiv]; rfl
  ext j
  rcases fin3_cases j with rfl | rfl | rfl <;>
    simp [curlSmooth, curlC_apply_0, curlC_apply_1, curlC_apply_2, gradCComplex_apply, hfd]

/-- Inverse mixed-Laplacian quadratic form `⟨v, L_i⁻¹ v⟩_{L²(Q)}` on an arbitrary open cube
`Q = openCube c s`, obtained by shifting `Q` to `openOriginCube s`. -/
noncomputable def qInvCube (c : Vec3) (s : ℝ) (i : Fin 3) (v : Vec3 → ℂ) : ℝ :=
  qInvAxial s i (fun y => v (y + shiftOrigin c s))

lemma qInvCube_nonneg (c : Vec3) {s : ℝ} (hs : 0 < s) (i : Fin 3) (v : Vec3 → ℂ) :
    0 ≤ qInvCube c s i v :=
  qInvAxial_nonneg hs i _

theorem qInvCube_le_spectral_gap (c : Vec3) {s : ℝ} (hs : 0 < s) (i : Fin 3) {v : Vec3 → ℂ}
    (hv : MemLp v 2 (volume.restrict (openCube c s))) :
    qInvCube c s i v ≤ (s ^ 2 / (2 * Real.pi ^ 2)) * ∫ x in openCube c s, ‖v x‖ ^ 2 := by
  rw [setIntegral_openCube_eq_openOriginCube c s]
  exact qInvAxial_le_spectral_gap hs i ((memLp_openCube_iff_shift c s).1 hv)

theorem qInvCube_sub_sqrt_le (c : Vec3) {s : ℝ} (hs : 0 < s)
    {W P : Fin 3 → Vec3 → ℂ}
    (hW : ∀ i, MemLp (W i) 2 (volume.restrict (openCube c s)))
    (hP : ∀ i, MemLp (P i) 2 (volume.restrict (openCube c s))) :
    Real.sqrt (∑ i : Fin 3, qInvCube c s i (P i)) ≤
      Real.sqrt (∑ i : Fin 3, qInvCube c s i (W i)) +
        (s / (Real.sqrt 2 * Real.pi)) *
          Real.sqrt (∑ i : Fin 3, ∫ x in openCube c s, ‖W i x - P i x‖ ^ 2) := by
  have h := qInvAxial_sub_sqrt_le hs (W := fun i y => W i (y + shiftOrigin c s))
    (P := fun i y => P i (y + shiftOrigin c s))
    (fun i => (memLp_openCube_iff_shift c s).1 (hW i))
    (fun i => (memLp_openCube_iff_shift c s).1 (hP i))
  have hsum : ∑ i : Fin 3, ∫ y in openOriginCube s, ‖W i (y + shiftOrigin c s) - P i (y + shiftOrigin c s)‖ ^ 2 =
      ∑ i : Fin 3, ∫ x in openCube c s, ‖W i x - P i x‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ => (setIntegral_openCube_eq_openOriginCube c s (fun x => ‖W i x - P i x‖ ^ 2)).symm
  rwa [hsum] at h

/-- **Variational Cauchy–Schwarz Duality on `openCube c s`** (directly supplies `hCS` in
`NonConcentrationH.nonConc_step_iv_H_variational`!):
For any real `P ∈ L²(openCube c s)` and real `w ∈ C¹(ℝ³; ℝ)` vanishing on the four Dirichlet
faces `x_j ∈ {c_j - s/2, c_j + s/2}` (`j ≠ i`),
`(∫_Q P w)² ≤ qInvCube c s i P * ∑_k ∫_Q (∂_k w)²`. -/
theorem qInvCube_cauchy_schwarz_dirichlet (c : Vec3) {s : ℝ} (hs : 0 < s) (i : Fin 3)
    {P : Vec3 → ℝ} (hP : MemLp (fun x => (P x : ℂ)) 2 (volume.restrict (openCube c s)))
    {w : Vec3 → ℝ} (hw : ContDiff ℝ 1 w)
    (hvanish : ∀ j : Fin 3, j ≠ i → ∀ x : Vec3, (x j = c j - s / 2 ∨ x j = c j + s / 2) → w x = 0) :
    (∫ x in openCube c s, P x * w x) ^ 2 ≤
      qInvCube c s i (fun x => (P x : ℂ)) *
        ∑ k : Fin 3, ∫ x in openCube c s, (fderiv ℝ w x (stdBasis k)) ^ 2 := by
  let x0 := shiftOrigin c s
  have hP' : MemLp (fun y => (P (y + x0) : ℂ)) 2 (volume.restrict (openOriginCube s)) :=
    (memLp_openCube_iff_shift c s).1 hP
  have hw' : ContDiff ℝ 1 (fun y => w (y + x0)) := hw.comp (contDiff_id.add contDiff_const)
  have hvan' : ∀ j : Fin 3, j ≠ i → ∀ y : Vec3, (y j = 0 ∨ y j = s) → w (y + x0) = 0 := by
    intro j hji y hy
    apply hvanish j hji (y + x0)
    rcases hy with h0 | hs'
    · left; simp [PiLp.add_apply, x0, h0]
    · right; simp only [PiLp.add_apply, x0, shiftOrigin_apply, hs']; ring
  have h := qInvAxial_cauchy_schwarz_dirichlet hs i hP' hw' hvan'
  have hfd : ∀ (k : Fin 3) (y : Vec3),
      fderiv ℝ (fun z => w (z + x0)) y (stdBasis k) = fderiv ℝ w (y + x0) (stdBasis k) := fun k y => by
    have hd1 : HasFDerivAt (fun z : Vec3 => z + x0) (ContinuousLinearMap.id ℝ Vec3) y :=
      (hasFDerivAt_id y).add_const x0
    have hd2 := ((hw.differentiable (by norm_num) (y + x0)).hasFDerivAt).comp y hd1
    have hfun : (fun z => w (z + x0)) = w ∘ fun z => z + x0 := rfl
    rw [hfun, hd2.fderiv]; rfl
  simp_rw [hfd] at h
  rw [setIntegral_openCube_eq_openOriginCube c s]
  have hsum_eq : ∑ k : Fin 3, ∫ x in openCube c s, (fderiv ℝ w x (stdBasis k)) ^ 2 =
      ∑ k : Fin 3, ∫ y in openOriginCube s, (fderiv ℝ w (y + x0) (stdBasis k)) ^ 2 :=
    Finset.sum_congr rfl fun k _ => setIntegral_openCube_eq_openOriginCube c s _
  rw [hsum_eq]
  exact h

/-- **Paper I, Lemma 7.2 (`lem:reflection`) + Lemma 7.4 (`lem:L6`) on ANY Open Cube `Q = openCube c s`**:
Directly expressed in terms of `u'_Q = ‖divFreeProjCube c hs aL2‖²`, with NO manual Helmholtz
unpacking required by downstream callers! -/
theorem paperI_reflection_and_L6_cube (c : Vec3) {s : ℝ} (hs : 0 < s)
    {a : Vec3 → Vec3} (ha_cd : ContDiff ℝ 1 a) :
    let aC : Vec3 → Vec3C := fun x => vecToComplex 3 (a x)
    let ϖ : Vec3 → Vec3C := curlSmooth aC
    ∃ (χ : Vec3 → ℝ) (gχ a' : Vec3 → Vec3),
      MemLp a' 2 (volume.restrict (openCube c s)) ∧
      MemLp a' 6 (volume.restrict (openCube c s)) ∧
      HasWeakGradOn (openCube c s) (fun x => (χ x : ℂ)) (fun x => vecToComplex 3 (gχ x)) ∧
      (a =ᵐ[volume.restrict (openCube c s)] fun x => a' x + gχ x) ∧
      (∀ {u : Vec3 → ℂ} {gu : Vec3 → Vec3C},
        HasWeakGradOn (openCube c s) u gu →
        ∫ x in openCube c s, ∑ i : Fin 3, (a' x i : ℂ) * gu x i = 0) ∧
      (∀ (haC_mem : MemLp aC 2 (volume.restrict (openCubeD c s))),
        ∫ x in openCube c s, ‖a' x‖ ^ 2 = ‖divFreeProjCube c hs (haC_mem.toLp aC)‖ ^ 2) ∧
      (∑ i : Fin 3, qInvCube c s i (fun x => ϖ x i) = ∫ x in openCube c s, ‖a' x‖ ^ 2) ∧
      (∫ x in openCube c s, ‖a' x‖ ^ 2 ≤ (s ^ 2 / (2 * Real.pi ^ 2)) * ∫ x in openCube c s, ‖ϖ x‖ ^ 2) ∧
      ((∫ x in openCube c s, ‖a' x‖ ^ 6) ^ ((1 : ℝ) / 6) ≤
        2 * cubeSobolevPoincareConst * Real.sqrt (∫ x in openCube c s, ‖ϖ x‖ ^ 2)) ∧
      ((∫ x in openCube c s, ‖a' x‖ ^ 3) ^ ((2 : ℝ) / 3) ≤
        Real.sqrt (∫ x in openCube c s, ‖a' x‖ ^ 2) *
          (∫ x in openCube c s, ‖a' x‖ ^ 6) ^ ((1 : ℝ) / 6)) := by
  intro aC ϖ
  have hclQ : IsCompact (closure (openCube c s)) := by
    have hsub : openCube c s ⊆ closedBox (fun i => c i - s / 2) (fun i => c i + s / 2) :=
      openBox_subset_closedBox _ _
    exact (isCompact_closedBox _ _).of_isClosed_subset isClosed_closure
      (closure_minimal hsub (isClosed_closedBox _ _))
  have ha_mem : MemLp a 2 (volume.restrict (openCube c s)) := by
    obtain ⟨M, hM⟩ := hclQ.exists_bound_of_continuousOn ha_cd.continuous.continuousOn
    have : IsFiniteMeasure (volume.restrict (openCube c s)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact volume_openCube_lt_top c s⟩
    exact MemLp.of_bound ha_cd.continuous.aestronglyMeasurable M
      (ae_restrict_of_forall_mem (measurableSet_openCube c s) fun x hx => hM x (subset_closure hx))
  obtain ⟨χ, gχ, a', ha'_mem, hgχ_mem, hχ_wg, _, ha_split, hortho, hpyth⟩ :=
    exists_real_helmholtz_openCube c hs ha_mem
  -- Translate to `openOriginCube s`!
  let x0 := shiftOrigin c s
  let a0 : Vec3 → Vec3 := fun y => a (y + x0)
  let χ0 : Vec3 → ℝ := fun y => χ (y + x0)
  let gχ0 : Vec3 → Vec3 := fun y => gχ (y + x0)
  let a'0 : Vec3 → Vec3 := fun y => a' (y + x0)
  have ha0_cd : ContDiff ℝ 1 a0 := ha_cd.comp (contDiff_id.add contDiff_const)
  have ha'0_mem : MemLp a'0 2 (volume.restrict (openOriginCube s)) :=
    (memLp_openCube_iff_shift c s).1 ha'_mem
  have hχ0_wg : HasWeakGradOn (openOriginCube s) (fun y => (χ0 y : ℂ)) (fun y => vecToComplex 3 (gχ0 y)) :=
    (hasWeakGradOn_openCube_iff_shift c s).1 hχ_wg
  have ha0_split : a0 =ᵐ[volume.restrict (openOriginCube s)] fun y => a'0 y + gχ0 y := by
    have hmp : MeasurePreserving (fun y : Vec3 => y + x0)
        (volume.restrict (openOriginCube s)) (volume.restrict (openCube c s)) := by
      rw [← preimage_add_shiftOrigin_openCube c s]
      exact (measurePreserving_add_right volume x0).restrict_preimage_emb
        (MeasurableEquiv.addRight x0).measurableEmbedding (openCube c s)
    exact hmp.quasiMeasurePreserving.ae_eq_comp ha_split
  have hortho0 : ∀ {u : Vec3 → ℂ} {gu : Vec3 → Vec3C},
      HasWeakGradOn (openOriginCube s) u gu →
      ∫ y in openOriginCube s, ∑ i : Fin 3, (a'0 y i : ℂ) * gu y i = 0 := by
    intro u gu hu
    have hu' : HasWeakGradOn (openCube c s) (fun x => u (x - x0)) (fun x => gu (x - x0)) := by
      rw [hasWeakGradOn_openCube_iff_shift c s]
      simpa only [x0, add_sub_cancel_right] using hu
    have h0 := hortho hu'
    rw [setIntegral_openCube_eq_openOriginCube c s] at h0
    simpa only [a'0, x0, add_sub_cancel_right] using h0
  have hcurl_eq : curlSmooth (fun y => vecToComplex 3 (a0 y)) = fun y => ϖ (y + x0) := by
    ext y i
    have h1 := curlSmooth_translate aC x0 ((vecToComplex 3).contDiff.comp ha_cd) y
    exact congrArg (fun v : Vec3C => v i) h1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hqInv0, hgap0⟩ :=
    paperI_lemma_7_2_reflection hs ha0_cd ha'0_mem hχ0_wg ha0_split hortho0
  obtain ⟨ha'0_mem6, hL6_0, hL3_0⟩ :=
    paperI_lemma_7_4_L6_origin hs ha0_cd ha'0_mem hχ0_wg ha0_split hortho0
  -- Exact equality `∫_Q ‖a'‖² = ‖divFreeProjCube c hs (aC.toLp)‖²`!
  have hu'_eq : ∀ (haC_mem : MemLp aC 2 (volume.restrict (openCubeD c s))),
      ∫ x in openCube c s, ‖a' x‖ ^ 2 = ‖divFreeProjCube c hs (haC_mem.toLp aC)‖ ^ 2 := by
    intro haC_mem
    let aL2 : VecFieldL2 (openCubeD c s) := haC_mem.toLp aC
    have ha'C_mem : MemLp (fun x => vecToComplex 3 (a' x)) 2 (volume.restrict (openCubeD c s)) :=
      MemLp.of_le_mul ha'_mem
        ((vecToComplex 3).continuous.comp_aestronglyMeasurable ha'_mem.aestronglyMeasurable)
        (c := 1) (Eventually.of_forall fun x => by simp [(vecToComplex 3).norm_map])
    let a'L2 : VecFieldL2 (openCubeD c s) := ha'C_mem.toLp _
    have hχ_wgD : HasWeakGradOn (openCubeD c s) (fun x => (χ x : ℂ)) (fun x => vecToComplex 3 (gχ x)) := hχ_wg
    have hgχC_mem : MemLp (fun x => vecToComplex 3 (gχ x)) 2 (volume.restrict (openCubeD c s)) := hχ_wgD.2.1
    let χH : H1Space (openCubeD c s) :=
      { toLp := hχ_wgD.1.toLp _
        grad := hgχC_mem.toLp _
        hasWeakGrad := hχ_wgD.congr_ae hχ_wgD.1.coeFn_toLp.symm hgχC_mem.coeFn_toLp.symm }
    have hsplitL2 : aL2 = a'L2 + χH.grad := by
      apply Lp.ext
      filter_upwards [haC_mem.coeFn_toLp, Lp.coeFn_add a'L2 χH.grad, ha'C_mem.coeFn_toLp,
        hgχC_mem.coeFn_toLp, ha_split] with x h1 h2 h3 h4 h5
      rw [h1, h2, Pi.add_apply, h3]
      dsimp only [χH]
      rw [h4]
      ext i; simp [aC, h5, PiLp.add_apply]
    have ha'_orth : a'L2 ∈ (gradSubspaceOn (openCubeD c s))ᗮ := by
      rintro g ⟨u, rfl⟩
      have h0 := hortho u.hasWeakGrad
      have hconj : ∫ x in openCubeD c s, ⟪(a'L2 : Vec3 → Vec3C) x, (u.grad : Vec3 → Vec3C) x⟫_ℂ = 0 := by
        rw [← h0]
        refine integral_congr_ae ?_
        filter_upwards [ha'C_mem.coeFn_toLp] with x hx
        rw [hx, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct]
        refine Finset.sum_congr rfl fun i _ => ?_
        change (u.grad : Vec3 → Vec3C) x i * starRingEnd ℂ ((vecToComplex 3 (a' x)) i) =
          (a' x i : ℂ) * (u.grad : Vec3 → Vec3C) x i
        rw [vecToComplex_apply, Complex.conj_ofReal]; ring
      change ⟪u.grad, a'L2⟫_ℂ = 0
      rw [← inner_conj_symm]
      have hL2_inner : ⟪a'L2, u.grad⟫_ℂ = 0 := by rwa [L2.inner_def]
      rw [hL2_inner, map_zero]
    have hproj_eq : divFreeProjCube c hs aL2 = a'L2 := by
      have := hasOrthogonalProjection_gradSubspaceOn_openCubeD c hs
      rw [hsplitL2, map_add]
      have h0 : divFreeProjCube c hs χH.grad = 0 := by
        have h1 := divFreeProjCube_gauge_invariant c hs (0 : VecFieldL2 (openCubeD c s)) χH
        simp only [zero_sub, map_neg, map_zero, neg_eq_zero] at h1
        exact h1
      have hself : divFreeProjCube c hs a'L2 = a'L2 :=
        Submodule.starProjection_eq_self_iff.mpr ha'_orth
      rw [h0, hself, add_zero]
    change ∫ x in openCube c s, ‖a' x‖ ^ 2 = ‖divFreeProjCube c hs aL2‖ ^ 2
    rw [hproj_eq, norm_sq_L2_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [ha'C_mem.coeFn_toLp] with x hx
    rw [hx, (vecToComplex 3).norm_map]
  refine ⟨χ, gχ, a', ha'_mem, (memLp_openCube_iff_shift c s).2 ha'0_mem6, hχ_wg, ha_split, hortho,
    hu'_eq, ?_, ?_, ?_, ?_⟩
  · rw [setIntegral_openCube_eq_openOriginCube c s]
    simpa only [qInvCube, hcurl_eq] using hqInv0
  · rw [setIntegral_openCube_eq_openOriginCube c s, setIntegral_openCube_eq_openOriginCube c s]
    simpa only [hcurl_eq] using hgap0
  · rw [setIntegral_openCube_eq_openOriginCube c s, setIntegral_openCube_eq_openOriginCube c s]
    simpa only [hcurl_eq] using hL6_0
  · rw [setIntegral_openCube_eq_openOriginCube c s, setIntegral_openCube_eq_openOriginCube c s,
      setIntegral_openCube_eq_openOriginCube c s]
    exact hL3_0

end CubeTranslation

end PauliFierzUV.PaperI.NeumannLower
