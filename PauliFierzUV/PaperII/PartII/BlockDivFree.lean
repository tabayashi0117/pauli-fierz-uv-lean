import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import PauliFierzUV.Foundations.Analysis.Basic
import PauliFierzUV.Foundations.Analysis.Sobolev.WeakGrad
import PauliFierzUV.Foundations.Analysis.Sobolev.PoincareSobolev
import PauliFierzUV.PaperII.PartII.FieldEstimators
import PauliFierzUV.PaperII.PartII.MassLocalization

/-!
# Paper II, Part II: Concrete Divergence-Free Block Projection and Unconditional Cube Transfer

This file discharges two foundational analytic pieces of Paper II (`arXiv:2610.34125`):

1. **Concrete block projection `P'_Q` onto `(∇ H¹(Q))⊥ ∩ L²(Q; ℝ³)` (Section 7.1)**:
   - Measure-theoretic equivalence `volume.restrict (closedCube c s) = volume.restrict (openCube c s)`
     (the boundary of a cube is null).
   - Closed support subspace `suppSubspace₀ s := {A ∈ RealFieldL2 | A = 0 a.e. outside closedCube 0 s}`
     via the continuous indicator map `indicatorL2`.
   - Real-gradient range `gradSubspace₀ s := range (reGradExtZero s)` from `H1Space (openCube 0 s)`.
   - Concrete `BlockProj s` instance `blockDivFreeProj s hs` with
     `K₀ = suppSubspace₀ s ⊓ (gradSubspace₀ s)ᗮ`, complete characterization
     `mem_blockDivFreeSubspace₀_iff`, translated orthogonality
     `blockDivFreeProj_projAt_orthogonal_grad`, and global distributional divergence-freeness
     `blockDivFree_weak_div_zero_univ` (`∫ ⟪A x, ∇φ x⟫ = 0` for all `φ ∈ C_c^∞(ℝ³; ℝ)`).

2. **Unconditional Lemma 11.1 (`lem:cubes`, Transfer to cubes, Section 11.1)**:
   Discharging all Poincaré, Fubini, and 3D Sobolev hypotheses of `MassLocalization.lean`
   directly from `HasWeakGradOn Set.univ (fun x => (φ x : ℂ)) g` via
   `Foundations.Analysis.Sobolev.PoincareSobolev`:
   - Real Neumann Poincaré on cubes `poincare_openCube_real` with the sharp constant `(L / π)²`.
   - **Lemma 11.1(i)**: finite disjoint cube families (`lem_cubes_i_finset`) and the full `ℤ³`
     cubic tiling (`lem_cubes_i_lattice`), plus the high-cube mass lower bound (`lem_cubes_high_mass`).
   - **Lemma 11.1(ii)**: continuity of the moving-block integral `continuous_setIntegral_closedCube`,
     Tonelli/Fubini transfer on a single high cube (`lem_cubes_ii_single_cube`), finite disjoint
     families (`lem_cubes_ii_finset`), and the full `ℤ³` cubic tiling (`lem_cubes_ii_lattice`).
   - **Lemma 11.1(iii)**: 3D Sobolev sublevel-set bound `lem_cubes_iii` and volume lower bound
     `lem_cubes_iii_volume_lower` with `sobolevS3 := (gnsConst 3)⁻¹ ^ 2 > 0`.
-/

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped InnerProductSpace ENNReal ContDiff

namespace PauliFierzUV.PaperII

open PauliFierzUV.Foundations.Analysis

/-! ### 1. Open and Closed Cubes Have Equal Measure -/

lemma openCube_subset_closedCube (c : Vec3) (s : ℝ) :
    openCube c s ⊆ closedCube c s :=
  openBox_subset_closedBox _ _

lemma volume_closedCube_diff_openCube (c : Vec3) {s : ℝ} (hs : 0 ≤ s) :
    volume (closedCube c s \ openCube c s) = 0 := by
  rw [measure_sdiff (openCube_subset_closedCube c s) (measurableSet_openCube c s).nullMeasurableSet
    (volume_openCube_lt_top c s).ne, volume_closedCube c hs, volume_openCube c hs, tsub_self]

lemma closedCube_ae_eq_openCube (c : Vec3) {s : ℝ} (hs : 0 ≤ s) :
    (closedCube c s : Set Vec3) =ᵐ[volume] openCube c s := by
  rw [ae_eq_set]
  refine ⟨volume_closedCube_diff_openCube c hs, ?_⟩
  rw [Set.sdiff_eq_empty.2 (openCube_subset_closedCube c s), measure_empty]

lemma restrict_closedCube_eq_openCube (c : Vec3) {s : ℝ} (hs : 0 ≤ s) :
    (volume : Measure Vec3).restrict (closedCube c s) =
      (volume : Measure Vec3).restrict (openCube c s) :=
  Measure.restrict_congr_set (closedCube_ae_eq_openCube c hs)

lemma volume_real_openCube (c : Vec3) {s : ℝ} (hs : 0 ≤ s) :
    volume.real (openCube c s) = s ^ 3 := by
  rw [Measure.real, volume_openCube c hs, ENNReal.toReal_ofReal (pow_nonneg hs 3)]

lemma volume_real_closedCube (c : Vec3) {s : ℝ} (hs : 0 ≤ s) :
    volume.real (closedCube c s) = s ^ 3 := by
  rw [Measure.real, volume_closedCube c hs, ENNReal.toReal_ofReal (pow_nonneg hs 3)]

lemma setIntegral_closedCube_eq_openCube {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Vec3) {s : ℝ} (hs : 0 ≤ s) (f : Vec3 → E) :
    ∫ x in closedCube c s, f x = ∫ x in openCube c s, f x := by
  rw [restrict_closedCube_eq_openCube c hs]

/-! ### 2. Concrete Block Projection `P'_Q` onto `(∇ H¹(Q))⊥ ∩ L²(Q; ℝ³)` -/

/-- Coordinatewise real-part projection `ℂ³ →L[ℝ] ℝ³`. -/
def vecCToReal : Vec3C →L[ℝ] Vec3 :=
  LinearMap.mkContinuous
    { toFun := fun v => WithLp.toLp 2 (fun i : Fin 3 => (v i).re)
      map_add' := fun u v => by ext i; simp
      map_smul' := fun r v => by ext i; simp }
    1 (fun v => by
      change ‖WithLp.toLp 2 (fun i : Fin 3 => (v i).re)‖ ≤ 1 * ‖v‖
      rw [one_mul]
      have hsq : ‖WithLp.toLp 2 (fun i : Fin 3 => (v i).re)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [norm_sq_vec, norm_sq_vecC]
        refine Finset.sum_le_sum fun i _ => ?_
        have hre : |(v i).re| ≤ ‖v i‖ := Complex.abs_re_le_norm (v i)
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hre 2
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin 3 => (v i).re)), norm_nonneg v])

@[simp]
lemma vecCToReal_apply (v : Vec3C) (i : Fin 3) : vecCToReal v i = (v i).re := rfl

lemma norm_vecCToReal_le (v : Vec3C) : ‖vecCToReal v‖ ≤ ‖v‖ := by
  have hsq : ‖vecCToReal v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sq_vec, norm_sq_vecC]
    refine Finset.sum_le_sum fun i _ => ?_
    have hre : |(v i).re| ≤ ‖v i‖ := Complex.abs_re_le_norm (v i)
    simpa [vecCToReal_apply, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hre 2
  nlinarith [norm_nonneg (vecCToReal v), norm_nonneg v]

@[simp]
lemma vecCToReal_vecToComplex (v : Vec3) : vecCToReal (vecToComplex 3 v) = v := by
  ext i; simp [vecCToReal, vecToComplex]

/-- Continuous indicator multiplication `1_S : RealFieldL2 →L[ℝ] RealFieldL2` for a measurable set `S`. -/
def indicatorL2 {S : Set Vec3} (hS : MeasurableSet S) : RealFieldL2 →L[ℝ] RealFieldL2 :=
  LinearMap.mkContinuous
    { toFun := fun A => ((Lp.memLp A).indicator hS.nullMeasurableSet).toLp (S.indicator A)
      map_add' := fun A B => by
        apply Lp.ext
        filter_upwards [((Lp.memLp (A + B)).indicator hS.nullMeasurableSet).coeFn_toLp,
          Lp.coeFn_add (((Lp.memLp A).indicator hS.nullMeasurableSet).toLp (S.indicator A))
            (((Lp.memLp B).indicator hS.nullMeasurableSet).toLp (S.indicator B)),
          ((Lp.memLp A).indicator hS.nullMeasurableSet).coeFn_toLp,
          ((Lp.memLp B).indicator hS.nullMeasurableSet).coeFn_toLp,
          Lp.coeFn_add A B] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4]
        by_cases hx : x ∈ S
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx, h5,
            Pi.add_apply]
        · simp [Set.indicator_of_notMem hx]
      map_smul' := fun r A => by
        apply Lp.ext
        rw [RingHom.id_apply]
        filter_upwards [((Lp.memLp (r • A)).indicator hS.nullMeasurableSet).coeFn_toLp,
          Lp.coeFn_smul r (((Lp.memLp A).indicator hS.nullMeasurableSet).toLp (S.indicator A)),
          ((Lp.memLp A).indicator hS.nullMeasurableSet).coeFn_toLp,
          Lp.coeFn_smul r A] with x h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, h3]
        by_cases hx : x ∈ S
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h4, Pi.smul_apply]
        · simp [Set.indicator_of_notMem hx] }
    1 (fun A => by
      change ‖((Lp.memLp A).indicator hS.nullMeasurableSet).toLp (S.indicator A)‖ ≤ 1 * ‖A‖
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.memLp A).eLpNorm_ne_top ?_
      rw [eLpNorm_congr_ae ((Lp.memLp A).indicator hS.nullMeasurableSet).coeFn_toLp]
      exact eLpNorm_mono_ae ((Lp.memLp A).indicator hS.nullMeasurableSet).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          by_cases hx : x ∈ S
          · simp [Set.indicator_of_mem hx]
          · simp [Set.indicator_of_notMem hx]))

lemma indicatorL2_coeFn_ae {S : Set Vec3} (hS : MeasurableSet S) (A : RealFieldL2) :
    (indicatorL2 hS A : Vec3 → Vec3) =ᵐ[volume] S.indicator A :=
  ((Lp.memLp A).indicator hS.nullMeasurableSet).coeFn_toLp

/-- Closed subspace of `L²(ℝ³; ℝ³)` consisting of vector fields supported a.e. inside `closedCube 0 s`. -/
def suppSubspace₀ (s : ℝ) : Submodule ℝ RealFieldL2 :=
  LinearMap.ker (indicatorL2 (measurableSet_closedCube 0 s).compl).toLinearMap

lemma mem_suppSubspace₀_iff (s : ℝ) (A : RealFieldL2) :
    A ∈ suppSubspace₀ s ↔ ∀ᵐ x : Vec3, x ∉ closedCube 0 s → A x = 0 := by
  change indicatorL2 (measurableSet_closedCube 0 s).compl A = 0 ↔ _
  constructor
  · intro hA
    filter_upwards [indicatorL2_coeFn_ae (measurableSet_closedCube 0 s).compl A,
      Lp.coeFn_zero Vec3 2 volume] with x h1 h0 hx
    have hmem : x ∈ (closedCube 0 s)ᶜ := hx
    rw [hA] at h1
    have hzero : (closedCube 0 s)ᶜ.indicator A x = 0 := h1.symm.trans h0
    simpa [Set.indicator_of_mem hmem] using hzero
  · intro hA
    apply Lp.ext
    filter_upwards [indicatorL2_coeFn_ae (measurableSet_closedCube 0 s).compl A,
      Lp.coeFn_zero Vec3 2 volume, hA] with x h1 h0 hx
    rw [h1, h0]
    by_cases hmem : x ∈ closedCube 0 s
    · exact Set.indicator_of_notMem (by simpa using hmem) _
    · rw [Set.indicator_of_mem (by simpa using hmem)]
      exact hx hmem

lemma isClosed_suppSubspace₀ (s : ℝ) : IsClosed (suppSubspace₀ s : Set RealFieldL2) :=
  (indicatorL2 (measurableSet_closedCube 0 s).compl).isClosed_ker

private lemma memLp_reGradExtZero (s : ℝ) (u : H1Space (openCube 0 s)) :
    MemLp ((openCube 0 s).indicator (fun x => vecCToReal (u.grad x))) 2 volume := by
  have hcomp : MemLp (fun x => vecCToReal (u.grad x)) 2 (volume.restrict (openCube 0 s)) :=
    vecCToReal.comp_memLp' (Lp.memLp u.grad)
  exact (memLp_indicator_iff_restrict (measurableSet_openCube 0 s).nullMeasurableSet).2 hcomp

/-- Zero-extended real weak gradient `u ↦ 1_{Q₀} Re(∇u) ∈ L²(ℝ³; ℝ³)` on `Q₀ = openCube 0 s`. -/
def reGradExtZero (s : ℝ) : H1Space (openCube 0 s) →ₗ[ℝ] RealFieldL2 where
  toFun u := (memLp_reGradExtZero s u).toLp
    ((openCube 0 s).indicator (fun x => vecCToReal (u.grad x)))
  map_add' u v := by
    apply Lp.ext
    have hadd : ∀ᵐ x ∂(volume : Measure Vec3), x ∈ openCube 0 s →
        (u.grad + v.grad : Lp Vec3C 2 (volume.restrict (openCube 0 s))) x =
          u.grad x + v.grad x :=
      (ae_restrict_iff' (measurableSet_openCube 0 s)).1 (Lp.coeFn_add u.grad v.grad)
    filter_upwards [(memLp_reGradExtZero s (u + v)).coeFn_toLp,
      Lp.coeFn_add ((memLp_reGradExtZero s u).toLp _) ((memLp_reGradExtZero s v).toLp _),
      (memLp_reGradExtZero s u).coeFn_toLp, (memLp_reGradExtZero s v).coeFn_toLp, hadd]
      with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4]
    by_cases hx : x ∈ openCube 0 s
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx,
        H1Space.grad_add, h5 hx, map_add]
    · simp [Set.indicator_of_notMem hx]
  map_smul' r u := by
    apply Lp.ext
    rw [RingHom.id_apply]
    have hsm : ∀ᵐ x ∂(volume : Measure Vec3), x ∈ openCube 0 s →
        ((r : ℂ) • u.grad : Lp Vec3C 2 (volume.restrict (openCube 0 s))) x =
          (r : ℂ) • u.grad x :=
      (ae_restrict_iff' (measurableSet_openCube 0 s)).1 (Lp.coeFn_smul (r : ℂ) u.grad)
    refine (memLp_reGradExtZero s _).coeFn_toLp.trans ?_
    filter_upwards [Lp.coeFn_smul r ((memLp_reGradExtZero s u).toLp _),
      (memLp_reGradExtZero s u).coeFn_toLp, hsm] with x h2 h3 h4
    rw [h2, Pi.smul_apply, h3]
    by_cases hx : x ∈ openCube 0 s
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      rw [← Complex.coe_smul r u, H1Space.grad_smul, h4 hx, Complex.coe_smul, map_smul]
    · simp [Set.indicator_of_notMem hx]

lemma reGradExtZero_coeFn_ae (s : ℝ) (u : H1Space (openCube 0 s)) :
    (reGradExtZero s u : Vec3 → Vec3) =ᵐ[volume]
      (openCube 0 s).indicator (fun x => vecCToReal (u.grad x)) :=
  (memLp_reGradExtZero s u).coeFn_toLp

/-- Range of zero-extended real gradients `∇ H¹(Q₀)` inside `RealFieldL2`. -/
def gradSubspace₀ (s : ℝ) : Submodule ℝ RealFieldL2 :=
  LinearMap.range (reGradExtZero s)

/-- Concrete divergence-free block subspace `K₀ = (∇ H¹(Q₀))⊥ ∩ L²(Q₀; ℝ³)` of Paper II, §7.1. -/
def blockDivFreeSubspace₀ (s : ℝ) : Submodule ℝ RealFieldL2 :=
  suppSubspace₀ s ⊓ (gradSubspace₀ s)ᗮ

lemma isClosed_blockDivFreeSubspace₀ (s : ℝ) :
    IsClosed (blockDivFreeSubspace₀ s : Set RealFieldL2) :=
  (isClosed_suppSubspace₀ s).inter (gradSubspace₀ s).isClosed_orthogonal

/-- **Paper II, Section 7.1 Concrete `BlockProj` (`P'_Q` onto `(∇ H¹(Q))⊥ ∩ L²(Q; ℝ³)`)**:
instantiates `FieldEstimators.BlockProj` with `K₀ = suppSubspace₀ s ⊓ (gradSubspace₀ s)ᗮ`. -/
def blockDivFreeProj (s : ℝ) (hs : 0 < s) : BlockProj s where
  hs := hs
  K₀ := blockDivFreeSubspace₀ s
  isClosed_K₀ := isClosed_blockDivFreeSubspace₀ s
  supp_K₀ := fun A hA => (mem_suppSubspace₀_iff s A).1 hA.1

lemma inner_reGradExtZero_eq (s : ℝ) (A : RealFieldL2) (u : H1Space (openCube 0 s)) :
    ⟪reGradExtZero s u, A⟫_ℝ =
      ∫ x in openCube 0 s, ⟪vecCToReal (u.grad x), A x⟫_ℝ := by
  rw [L2.inner_def]
  have hae : (fun x : Vec3 => ⟪(reGradExtZero s u) x, A x⟫_ℝ) =ᵐ[volume]
      (openCube 0 s).indicator (fun x : Vec3 => ⟪vecCToReal (u.grad x), A x⟫_ℝ) := by
    filter_upwards [reGradExtZero_coeFn_ae s u] with x hx
    rw [hx]
    by_cases hmem : x ∈ openCube 0 s
    · simp [Set.indicator_of_mem hmem]
    · simp [Set.indicator_of_notMem hmem]
  rw [integral_congr_ae hae, integral_indicator (measurableSet_openCube 0 s)]

/-- Characterization of `blockDivFreeSubspace₀ s`: `A = 0` a.e. outside `closedCube 0 s` and
`A ⊥ Re(∇u)` in `L²(openCube 0 s; ℝ³)` for every `u ∈ H¹(openCube 0 s)`. -/
theorem mem_blockDivFreeSubspace₀_iff (s : ℝ) (A : RealFieldL2) :
    A ∈ blockDivFreeSubspace₀ s ↔
      (∀ᵐ x : Vec3, x ∉ closedCube 0 s → A x = 0) ∧
      ∀ u : H1Space (openCube 0 s),
        ∫ x in openCube 0 s, ⟪A x, vecCToReal (u.grad x)⟫_ℝ = 0 := by
  constructor
  · rintro ⟨hsupp, horth⟩
    refine ⟨(mem_suppSubspace₀_iff s A).1 hsupp, fun u => ?_⟩
    have h0 : ⟪reGradExtZero s u, A⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal (gradSubspace₀ s) A).1 horth (reGradExtZero s u) ⟨u, rfl⟩
    rw [inner_reGradExtZero_eq] at h0
    simpa only [real_inner_comm] using h0
  · rintro ⟨hsupp, horth⟩
    refine ⟨(mem_suppSubspace₀_iff s A).2 hsupp, ?_⟩
    change A ∈ (gradSubspace₀ s)ᗮ
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨u, rfl⟩
    rw [inner_reGradExtZero_eq]
    simpa only [real_inner_comm] using horth u

/-- Translated orthogonality: for any block center `z : Vec3`, the projected field
`P'_{Q(z)} A` is orthogonal in `L²(openCube z s; ℝ³)` to `Re(∇u)` for every `u ∈ H¹(openCube z s)`. -/
theorem blockDivFreeProj_projAt_orthogonal_grad {s : ℝ} (hs : 0 < s) (z : Vec3)
    (A : RealFieldL2) (u : H1Space (openCube z s)) :
    ∫ x in openCube z s, ⟪((blockDivFreeProj s hs).projAt z A) x, vecCToReal (u.grad x)⟫_ℝ = 0 := by
  -- Pull back `u ∈ H¹(openCube z s)` by translation `y ↦ y + z` to `u₀ ∈ H¹(openCube 0 s)`.
  have htr : HasWeakGradOn (openCube 0 s) (fun y => u.toLp (y + z)) (fun y => u.grad (y + z)) := by
    have h1 := u.hasWeakGrad.comp_sub_const (measurableSet_openCube z s) (-z)
    have himg : (fun y : Vec3 => y + (-z)) '' openCube z s = openCube 0 s := by
      ext y; simp only [mem_image, openCube, openCubeD, openBox, mem_ofPred_eq, mem_Ioo]
      constructor
      · rintro ⟨x, hx, rfl⟩ i
        simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.zero_apply, zero_sub, zero_add]
        exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
      · intro hy
        refine ⟨y + z, fun i => ?_, by simp⟩
        simp only [PiLp.add_apply, PiLp.zero_apply, zero_sub, zero_add] at hy ⊢
        exact ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩
    change HasWeakGradOn ((fun y : Vec3 => y + (-z)) '' openCube z s) _ _ at h1
    rw [himg] at h1
    simpa only [sub_neg_eq_add] using h1
  let u₀ : H1Space (openCube 0 s) := H1Space.ofHasWeakGradOn htr
  let A₀ : RealFieldL2 := (blockDivFreeProj s hs).proj₀ (fieldTranslate (-z) A)
  have hA₀_orth : ∫ y in openCube 0 s, ⟪A₀ y, vecCToReal (u₀.grad y)⟫_ℝ = 0 :=
    ((mem_blockDivFreeSubspace₀_iff s A₀).1 ((blockDivFreeProj s hs).proj₀_mem _)).2 u₀
  have hu₀_grad : (u₀.grad : Vec3 → Vec3C) =ᵐ[volume.restrict (openCube 0 s)]
      fun y => u.grad (y + z) := htr.2.1.coeFn_toLp
  have h0_eq : ∫ y in openCube 0 s, ⟪A₀ y, vecCToReal (u.grad (y + z))⟫_ℝ = 0 := by
    rw [← hA₀_orth]
    refine integral_congr_ae ?_
    filter_upwards [hu₀_grad] with y hy
    rw [hy]
  -- Push the integral from `openCube 0 s` to `openCube z s` via `x ↦ x - z`.
  have hpre : (fun x : Vec3 => x - z) ⁻¹' openCube 0 s = openCube z s := by
    ext x; simp only [mem_preimage, openCube, openCubeD, openBox, mem_ofPred_eq, mem_Ioo,
      PiLp.sub_apply, PiLp.zero_apply, zero_sub, zero_add]
    exact forall_congr' fun i => ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
  have hmp : MeasurePreserving (fun x : Vec3 => x - z)
      (volume.restrict (openCube z s)) (volume.restrict (openCube 0 s)) := by
    rw [← hpre]
    exact (measurePreserving_sub_right volume z).restrict_preimage (measurableSet_openCube 0 s)
  have hchg := hmp.integral_comp (Homeomorph.subRight z).measurableEmbedding
    (fun y => ⟪A₀ y, vecCToReal (u.grad (y + z))⟫_ℝ)
  have hproj_ae : ∀ᵐ x ∂(volume.restrict (openCube z s)),
      ((blockDivFreeProj s hs).projAt z A) x = A₀ (x - z) :=
    ae_restrict_of_ae (fieldTranslate_coeFn_ae z A₀)
  calc
    ∫ x in openCube z s, ⟪((blockDivFreeProj s hs).projAt z A) x, vecCToReal (u.grad x)⟫_ℝ
        = ∫ x in openCube z s, ⟪A₀ (x - z), vecCToReal (u.grad ((x - z) + z))⟫_ℝ := by
          refine integral_congr_ae ?_
          filter_upwards [hproj_ae] with x hx
          rw [hx, sub_add_cancel]
    _ = ∫ y in openCube 0 s, ⟪A₀ y, vecCToReal (u.grad (y + z))⟫_ℝ := hchg
    _ = 0 := h0_eq

/-- Real classical gradient of a smooth function `φ : ℝ³ → ℝ`. -/
def gradReal (φ : Vec3 → ℝ) (x : Vec3) : Vec3 :=
  WithLp.toLp 2 fun i : Fin 3 => fderiv ℝ φ x (stdBasis i)

/-- Every element of `blockDivFreeSubspace₀ s` is globally divergence-free in `𝒟'(ℝ³)`
(in particular, it belongs to the Leray subspace `L²_σ(Q₀)` with zero normal trace on `∂Q₀`):
`∫_{ℝ³} ⟪A x, ∇φ x⟫ = 0` for EVERY `φ ∈ C_c^∞(ℝ³; ℝ)`. -/
theorem blockDivFree_weak_div_zero_univ {s : ℝ} (hs : 0 ≤ s) {A : RealFieldL2}
    (hA : A ∈ blockDivFreeSubspace₀ s) (φ : Vec3 → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ x : Vec3, ⟪A x, gradReal φ x⟫_ℝ = 0 := by
  let φC : Vec3 → ℂ := fun x => (φ x : ℂ)
  have hφC : ContDiff ℝ 1 φC :=
    Complex.ofRealCLM.contDiff.comp (hφ.of_le (by simp))
  have hcφC : HasCompactSupport φC := hc.comp_left Complex.ofReal_zero
  let u : H1Space (openCube 0 s) := H1Space.ofContDiffCompactSupport hφC hcφC
  have hu_grad : (u.grad : Vec3 → Vec3C) =ᵐ[volume.restrict (openCube 0 s)]
      fun x => (WithLp.equiv 2 (Fin 3 → ℂ)).symm (fun i => fderiv ℝ φC x (stdBasis i)) :=
    (HasWeakGradOn.of_contDiff_hasCompactSupport hφC hcφC).2.1.coeFn_toLp
  have hgrad_re : ∀ x : Vec3,
      vecCToReal ((WithLp.equiv 2 (Fin 3 → ℂ)).symm (fun i => fderiv ℝ φC x (stdBasis i))) =
        gradReal φ x := fun x => by
    ext i
    have h1 : HasFDerivAt φ (fderiv ℝ φ x) x := (hφ.differentiable (by simp) x).hasFDerivAt
    have h2 : HasFDerivAt φC (Complex.ofRealCLM.comp (fderiv ℝ φ x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x h1
    change (fderiv ℝ φC x (stdBasis i)).re = fderiv ℝ φ x (stdBasis i)
    rw [h2.fderiv]
    simp
  have horth : ∫ x in openCube 0 s, ⟪A x, gradReal φ x⟫_ℝ = 0 := by
    rw [← ((mem_blockDivFreeSubspace₀_iff s A).1 hA).2 u]
    refine integral_congr_ae ?_
    filter_upwards [hu_grad] with x hx
    rw [hx, hgrad_re x]
  -- Since `A = 0` a.e. outside `closedCube 0 s` and `closedCube 0 s =ᵐ openCube 0 s`,
  -- the full-space integral equals the integral over `openCube 0 s`.
  have hsupp_open : ∀ᵐ x : Vec3, x ∉ openCube 0 s → A x = 0 := by
    have hdiff : ∀ᵐ x : Vec3, x ∉ closedCube 0 s \ openCube 0 s :=
      ae_iff.2 (by
        have hset : {a : Vec3 | ¬ a ∉ closedCube 0 s \ openCube 0 s} =
            closedCube 0 s \ openCube 0 s := by ext a; simp
        rw [hset]
        exact volume_closedCube_diff_openCube 0 hs)
    filter_upwards [((mem_blockDivFreeSubspace₀_iff s A).1 hA).1, hdiff] with x hx1 hx2 hnot
    refine hx1 fun hcl => hx2 ⟨hcl, hnot⟩
  have hind : (fun x : Vec3 => ⟪A x, gradReal φ x⟫_ℝ) =ᵐ[volume]
      (openCube 0 s).indicator (fun x : Vec3 => ⟪A x, gradReal φ x⟫_ℝ) := by
    filter_upwards [hsupp_open] with x hx
    by_cases hmem : x ∈ openCube 0 s
    · rw [Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem, hx hmem, inner_zero_left]
  rw [integral_congr_ae hind, integral_indicator (measurableSet_openCube 0 s), horth]

/-! ### 3. Unconditional Paper II Lemma 11.1 (`lem:cubes`, Transfer to Cubes) -/

/-- Real-valued cube Neumann Poincaré inequality on `openCube c L` with the sharp constant
`(L / π)²`, deduced directly from `Foundations.Analysis.poincare_openCube`. -/
theorem poincare_openCube_real {c : Vec3} {L : ℝ} (hL : 0 < L)
    {φ : Vec3 → ℝ} {g : Vec3 → Vec3C}
    (h : HasWeakGradOn (openCube c L) (fun x => (φ x : ℂ)) g) :
    let mB := (volume.real (openCube c L))⁻¹ * ∫ y in openCube c L, φ y
    ∫ y in openCube c L, (φ y - mB) ^ 2 ≤
      (L / π) ^ 2 * ∫ y in openCube c L, ‖g y‖ ^ 2 := by
  intro mB
  have hp := poincare_openCube hL h
  dsimp only at hp
  have hmean : (((L ^ 3)⁻¹ : ℝ) • ∫ x in openCube c L, (φ x : ℂ)) = (mB : ℂ) := by
    have hof : ∫ x in openCube c L, (φ x : ℂ) = ((∫ x in openCube c L, φ x : ℝ) : ℂ) :=
      integral_ofReal
    rw [hof, Complex.real_smul]
    dsimp only [mB]
    rw [volume_real_openCube c hL.le]
    push_cast
    rfl
  rw [hmean] at hp
  have heq : (fun x : Vec3 => ‖(φ x : ℂ) - (mB : ℂ)‖ ^ 2) = fun x => (φ x - mB) ^ 2 := by
    ext x
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rwa [heq] at hp

private lemma integrableOn_of_hasWeakGradOn_cube {c : Vec3} {L : ℝ} (_hL : 0 < L)
    {φ : Vec3 → ℝ} {g : Vec3 → Vec3C}
    (h : HasWeakGradOn (openCube c L) (fun x => (φ x : ℂ)) g) :
    IntegrableOn φ (openCube c L) volume ∧
      IntegrableOn (fun y => φ y ^ 2) (openCube c L) volume := by
  have hfin : IsFiniteMeasure (volume.restrict (openCube c L)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_openCube_lt_top c L⟩
  have hφ_mem : MemLp φ 2 (volume.restrict (openCube c L)) := by
    have hre := Complex.reCLM.comp_memLp' h.1
    simpa [Function.comp_def] using hre
  refine ⟨hφ_mem.integrable one_le_two, ?_⟩
  change Integrable (fun y => φ y ^ 2) (volume.restrict (openCube c L))
  simpa [Real.norm_eq_abs, sq_abs] using hφ_mem.norm.integrable_sq

private lemma integrable_sq_of_hasWeakGradOn_univ {φ : Vec3 → ℝ} {g : Vec3 → Vec3C}
    (h : HasWeakGradOn Set.univ (fun x => (φ x : ℂ)) g) :
    Integrable (fun y : Vec3 => φ y ^ 2) volume ∧
      Integrable (fun y : Vec3 => ‖g y‖ ^ 2) volume := by
  have hφ2 : MemLp (fun x => (φ x : ℂ)) 2 volume := by simpa [Measure.restrict_univ] using h.1
  have hg2 : MemLp g 2 volume := by simpa [Measure.restrict_univ] using h.2.1
  refine ⟨?_, hg2.norm.integrable_sq⟩
  simpa [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hφ2.norm.integrable_sq

/-- **Paper II, Lemma 11.1(i) (`lem:cubes` part (i), finite disjoint cube family)**:
for any finite pairwise-disjoint family of cubes `openCube (c i) L` (`i ∈ I`) with cube means
`≤ a_bar` (`0 ≤ a_bar`),
`∑ i ∈ I, ∫_{B_i} φ² ≤ (L / π)² ∫_{ℝ³} ‖g‖² + a_bar ∫_{ℝ³} φ`. -/
theorem lem_cubes_i_finset {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (c : ι → Vec3) {L a_bar : ℝ} (hL : 0 < L) (ha : 0 ≤ a_bar)
    {φ : Vec3 → ℝ} {g : Vec3 → Vec3C}
    (h : HasWeakGradOn Set.univ (fun x => (φ x : ℂ)) g)
    (hφ_nn : ∀ y : Vec3, 0 ≤ φ y) (hφ_L1 : Integrable φ volume)
    (hdisj : (I : Set ι).PairwiseDisjoint fun i => openCube (c i) L)
    (hmean : ∀ i ∈ I, (volume.real (openCube (c i) L))⁻¹ * ∫ y in openCube (c i) L, φ y ≤ a_bar) :
    ∑ i ∈ I, ∫ y in openCube (c i) L, φ y ^ 2 ≤
      (L / π) ^ 2 * (∫ y : Vec3, ‖g y‖ ^ 2) + a_bar * (∫ y : Vec3, φ y) := by
  obtain ⟨_, hg_sq⟩ := integrable_sq_of_hasWeakGradOn_univ h
  have hsingle : ∀ i ∈ I,
      ∫ y in openCube (c i) L, φ y ^ 2 ≤
        (L / π) ^ 2 * (∫ y in openCube (c i) L, ‖g y‖ ^ 2) +
          a_bar * (∫ y in openCube (c i) L, φ y) := fun i hi => by
    have hBi : HasWeakGradOn (openCube (c i) L) (fun x => (φ x : ℂ)) g :=
      h.mono_open (Set.subset_univ _)
    obtain ⟨h1, h2⟩ := integrableOn_of_hasWeakGradOn_cube hL hBi
    exact lem_cubes_i_single (measurableSet_openCube (c i) L)
      (by rw [volume_real_openCube (c i) hL.le]; positivity)
      (volume_openCube_lt_top (c i) L).ne
      (fun y _ => hφ_nn y) h1 h2 (poincare_openCube_real hL hBi) (hmean i hi)
  have hsum_le : ∑ i ∈ I, ∫ y in openCube (c i) L, φ y ^ 2 ≤
      (L / π) ^ 2 * (∑ i ∈ I, ∫ y in openCube (c i) L, ‖g y‖ ^ 2) +
        a_bar * (∑ i ∈ I, ∫ y in openCube (c i) L, φ y) := by
    calc
      ∑ i ∈ I, ∫ y in openCube (c i) L, φ y ^ 2
          ≤ ∑ i ∈ I, ((L / π) ^ 2 * (∫ y in openCube (c i) L, ‖g y‖ ^ 2) +
              a_bar * (∫ y in openCube (c i) L, φ y)) := Finset.sum_le_sum hsingle
      _ = (L / π) ^ 2 * (∑ i ∈ I, ∫ y in openCube (c i) L, ‖g y‖ ^ 2) +
            a_bar * (∑ i ∈ I, ∫ y in openCube (c i) L, φ y) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hg_sum : ∑ i ∈ I, ∫ y in openCube (c i) L, ‖g y‖ ^ 2 ≤ ∫ y : Vec3, ‖g y‖ ^ 2 := by
    rw [← integral_biUnion_finset I (fun i _ => measurableSet_openCube (c i) L) hdisj
      (fun i _ => hg_sq.integrableOn)]
    exact setIntegral_le_integral hg_sq (Eventually.of_forall fun _ => sq_nonneg _)
  have hφ_sum : ∑ i ∈ I, ∫ y in openCube (c i) L, φ y ≤ ∫ y : Vec3, φ y := by
    rw [← integral_biUnion_finset I (fun i _ => measurableSet_openCube (c i) L) hdisj
      (fun i _ => hφ_L1.integrableOn)]
    exact setIntegral_le_integral hφ_L1 (Eventually.of_forall hφ_nn)
  have h1 := mul_le_mul_of_nonneg_left hg_sum (sq_nonneg (L / π))
  have h2 := mul_le_mul_of_nonneg_left hφ_sum ha
  linarith

/-- Standard `L`-scaled `ℤ³` cubic tiling of `ℝ³`: open cube of side `L` centered at `L z`. -/
def latticeCube (L : ℝ) (z : Fin 3 → ℤ) : Set Vec3 :=
  openCube (WithLp.toLp 2 fun k : Fin 3 => (z k : ℝ) * L) L

lemma measurableSet_latticeCube (L : ℝ) (z : Fin 3 → ℤ) : MeasurableSet (latticeCube L z) :=
  measurableSet_openCube _ L

lemma pairwise_disjoint_latticeCube {L : ℝ} (hL : 0 < L) :
    Pairwise fun z₁ z₂ : Fin 3 → ℤ => Disjoint (latticeCube L z₁) (latticeCube L z₂) := by
  intro z₁ z₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hex : ∃ k : Fin 3, z₁ k ≠ z₂ k := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨k, hk⟩ := hex
  have h1 := hx₁ k
  have h2 := hx₂ k
  dsimp only [WithLp.toLp] at h1 h2
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · have hle : (z₁ k : ℝ) + 1 ≤ (z₂ k : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hlt
    nlinarith [h1.2, h2.1]
  · have hle : (z₂ k : ℝ) + 1 ≤ (z₁ k : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hgt
    nlinarith [h1.1, h2.2]

private lemma volume_coord_hyperplane (k : Fin 3) (r : ℝ) :
    volume ({x : Vec3 | x k = r} : Set Vec3) = 0 := by
  let S : Set (Fin 3 → ℝ) := Set.univ.pi fun i => if i = k then {r} else Set.univ
  have hS_meas : MeasurableSet S :=
    MeasurableSet.univ_pi fun i => by by_cases hi : i = k <;> simp [hi]
  have hpre : ({x : Vec3 | x k = r} : Set Vec3) =
      (WithLp.ofLp (p := 2) (V := Fin 3 → ℝ)) ⁻¹' S := by
    ext x; simp only [mem_ofPred_eq, mem_preimage, S, mem_univ_pi]
    constructor
    · intro hx i; by_cases hi : i = k <;> simp [hi, hx]
    · intro hx; simpa using hx k
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage hS_meas.nullMeasurableSet,
    volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)

/-- The `ℤ³` cubic tiling covers `ℝ³` up to a set of Lebesgue measure zero (the boundary grid). -/
lemma volume_compl_iUnion_latticeCube {L : ℝ} (hL : 0 < L) :
    volume ((⋃ z : Fin 3 → ℤ, latticeCube L z)ᶜ) = 0 := by
  have hsub : (⋃ z : Fin 3 → ℤ, latticeCube L z)ᶜ ⊆
      ⋃ p : Fin 3 × ℤ, {x : Vec3 | x p.1 = ((p.2 : ℝ) + 1 / 2) * L} := by
    intro x hx
    simp only [mem_compl_iff, mem_iUnion, not_exists] at hx
    -- Pick nearest integer `z k = ⌊x k / L + 1 / 2⌋` for each coordinate `k`.
    let z : Fin 3 → ℤ := fun k => ⌊x k / L + 1 / 2⌋
    have hnot : x ∉ latticeCube L z := hx z
    have hmem : ∀ k : Fin 3, (z k : ℝ) * L - L / 2 ≤ x k ∧ x k < (z k : ℝ) * L + L / 2 := fun k => by
      have hfl := Int.floor_le (x k / L + 1 / 2)
      have hlt := Int.lt_floor_add_one (x k / L + 1 / 2)
      dsimp only [z]
      constructor
      · have h1 := mul_le_mul_of_nonneg_right hfl hL.le
        have heq : (x k / L + 1 / 2) * L = x k + L / 2 := by field_simp [hL.ne']
        linarith
      · have h2 := mul_lt_mul_of_pos_right hlt hL
        have heq : (x k / L + 1 / 2) * L = x k + L / 2 := by field_simp [hL.ne']
        linarith
    have hex : ∃ k : Fin 3, ¬ ((z k : ℝ) * L - L / 2 < x k ∧ x k < (z k : ℝ) * L + L / 2) := by
      by_contra hall; push Not at hall
      exact hnot fun k => hall k
    obtain ⟨k, hk⟩ := hex
    have hlo : x k = (z k : ℝ) * L - L / 2 := by
      have h1 := (hmem k).1
      have h2 := (hmem k).2
      by_contra hne
      exact hk ⟨lt_of_le_of_ne h1 (Ne.symm hne), h2⟩
    refine mem_iUnion.2 ⟨(k, z k - 1), ?_⟩
    simp only [mem_ofPred_eq, Int.cast_sub, Int.cast_one]
    linarith
  exact measure_mono_null hsub (measure_iUnion_null fun p => volume_coord_hyperplane p.1 _)

/-- **Paper II, Lemma 11.1(i) (`lem:cubes` part (i), full `ℤ³` cubic tiling)**:
summing over all lattice cubes `B = latticeCube L z` with cube mean `< a_bar` (or `≤ a_bar`),
`∫_{⋃_{z ∈ S} B_z} φ² ≤ (L / π)² ∫_{ℝ³} ‖g‖² + a_bar ∫_{ℝ³} φ`. -/
theorem lem_cubes_i_lattice {L a_bar : ℝ} (hL : 0 < L) (ha : 0 ≤ a_bar)
    {φ : Vec3 → ℝ} {g : Vec3 → Vec3C}
    (h : HasWeakGradOn Set.univ (fun x => (φ x : ℂ)) g)
    (hφ_nn : ∀ y : Vec3, 0 ≤ φ y) (hφ_L1 : Integrable φ volume)
    (S : Set (Fin 3 → ℤ))
    (hmean : ∀ z ∈ S, (volume.real (latticeCube L z))⁻¹ * ∫ y in latticeCube L z, φ y ≤ a_bar) :
    ∫ y in ⋃ z ∈ S, latticeCube L z, φ y ^ 2 ≤
      (L / π) ^ 2 * (∫ y : Vec3, ‖g y‖ ^ 2) + a_bar * (∫ y : Vec3, φ y) := by
  obtain ⟨hφ_sq, _⟩ := integrable_sq_of_hasWeakGradOn_univ h
  -- Rewrite the `biUnion` as a countable `iUnion` over subtype `S`, then use `hasSum_integral_iUnion`.
  have hunion : (⋃ z ∈ S, latticeCube L z) = ⋃ z : S, latticeCube L z.1 := by
    ext y; simp
  rw [hunion]
  have hdisjS : Pairwise (Function.onFun Disjoint fun z : S => latticeCube L z.1) := fun z₁ z₂ hne =>
    pairwise_disjoint_latticeCube hL (fun heq => hne (Subtype.ext heq))
  have hsum : HasSum (fun z : S => ∫ y in latticeCube L z.1, φ y ^ 2)
      (∫ y in ⋃ z : S, latticeCube L z.1, φ y ^ 2) :=
    hasSum_integral_iUnion (fun z => measurableSet_latticeCube L z.1) hdisjS hφ_sq.integrableOn
  refine le_of_tendsto_of_tendsto' hsum tendsto_const_nhds fun F => ?_
  let F' : Finset (Fin 3 → ℤ) := F.image Subtype.val
  have heq_sum : ∑ z ∈ F, ∫ y in latticeCube L z.1, φ y ^ 2 =
      ∑ z ∈ F', ∫ y in openCube (WithLp.toLp 2 fun k : Fin 3 => (z k : ℝ) * L) L, φ y ^ 2 := by
    rw [Finset.sum_image (fun a _ b _ hab => Subtype.ext hab)]
    rfl
  rw [heq_sum]
  refine lem_cubes_i_finset F' (fun z => WithLp.toLp 2 fun k : Fin 3 => (z k : ℝ) * L) hL ha h
    hφ_nn hφ_L1 ?_ ?_
  · intro z₁ _ z₂ _ hne
    exact pairwise_disjoint_latticeCube hL hne
  · intro z hz
    rcases Finset.mem_image.1 hz with ⟨⟨z', hz'⟩, _, rfl⟩
    exact hmean z' hz'

/-- **High-cube `L²` mass lower bound (Proposition 11.6 Step 2)**:
for `H := {z : Fin 3 → ℤ | a_bar ≤ m_{B_z}}`,
`∫_{ℝ³} φ² - (L / π)² ∫_{ℝ³} ‖g‖² - a_bar ∫_{ℝ³} φ ≤ ∫_{⋃_{z ∈ H} B_z} φ²`. -/
theorem lem_cubes_high_mass {L a_bar : ℝ} (hL : 0 < L) (ha : 0 ≤ a_bar)
    {φ : Vec3 → ℝ} {g : Vec3 → Vec3C}
    (h : HasWeakGradOn Set.univ (fun x => (φ x : ℂ)) g)
    (hφ_nn : ∀ y : Vec3, 0 ≤ φ y) (hφ_L1 : Integrable φ volume) :
    let H : Set (Fin 3 → ℤ) :=
      {z | a_bar ≤ (volume.real (latticeCube L z))⁻¹ * ∫ y in latticeCube L z, φ y}
    (∫ y : Vec3, φ y ^ 2) - (L / π) ^ 2 * (∫ y : Vec3, ‖g y‖ ^ 2) - a_bar * (∫ y : Vec3, φ y) ≤
      ∫ y in ⋃ z ∈ H, latticeCube L z, φ y ^ 2 := by
  intro H
  obtain ⟨hφ_sq, _⟩ := integrable_sq_of_hasWeakGradOn_univ h
  let UH : Set Vec3 := ⋃ z ∈ H, latticeCube L z
  let UL : Set Vec3 := ⋃ z ∈ Hᶜ, latticeCube L z
  have hUH_m : MeasurableSet UH :=
    MeasurableSet.biUnion (Set.to_countable H) fun z _ => measurableSet_latticeCube L z
  have hUL_m : MeasurableSet UL :=
    MeasurableSet.biUnion (Set.to_countable Hᶜ) fun z _ => measurableSet_latticeCube L z
  have hdisj : Disjoint UH UL := by
    rw [Set.disjoint_left]
    intro y hyH hyL
    simp only [UH, UL, mem_iUnion, mem_compl_iff] at hyH hyL
    rcases hyH with ⟨z₁, hz₁, hy₁⟩
    rcases hyL with ⟨z₂, hz₂, hy₂⟩
    have hne : z₁ ≠ z₂ := fun heq => hz₂ (heq ▸ hz₁)
    exact Set.disjoint_left.1 (pairwise_disjoint_latticeCube hL hne) hy₁ hy₂
  have hunion_eq : UH ∪ UL = ⋃ z : Fin 3 → ℤ, latticeCube L z := by
    ext y; simp only [UH, UL, mem_union, mem_iUnion, mem_compl_iff]
    constructor
    · rintro (⟨z, _, hy⟩ | ⟨z, _, hy⟩) <;> exact ⟨z, hy⟩
    · rintro ⟨z, hy⟩
      by_cases hz : z ∈ H
      · exact Or.inl ⟨z, hz, hy⟩
      · exact Or.inr ⟨z, hz, hy⟩
  have htot : ∫ y : Vec3, φ y ^ 2 = (∫ y in UH, φ y ^ 2) + (∫ y in UL, φ y ^ 2) := by
    rw [← setIntegral_union hdisj hUL_m hφ_sq.integrableOn hφ_sq.integrableOn, hunion_eq]
    have hae : (⋃ z : Fin 3 → ℤ, latticeCube L z : Set Vec3) =ᵐ[volume] Set.univ := by
      rw [ae_eq_set]
      refine ⟨by simp, ?_⟩
      simpa [compl_eq_univ_sdiff] using volume_compl_iUnion_latticeCube hL
    rw [Measure.restrict_congr_set hae, Measure.restrict_univ]
  have hlow : ∫ y in UL, φ y ^ 2 ≤
      (L / π) ^ 2 * (∫ y : Vec3, ‖g y‖ ^ 2) + a_bar * (∫ y : Vec3, φ y) :=
    lem_cubes_i_lattice hL ha h hφ_nn hφ_L1 Hᶜ fun z hz => by
      simp only [H, mem_compl_iff, mem_ofPred_eq, not_le] at hz
      exact hz.le
  linarith

/-! ### 4. Continuity of Moving-Block Integrals and Unconditional Lemma 11.1(ii) -/

/-- Exact geometric characterization of block containment inside an open cube:
for `r > 0`, `closedCube c r ⊆ openCube c₀ L` iff `c ∈ openCube c₀ (L - r)`. -/
lemma closedCube_subset_openCube_iff {c c₀ : Vec3} {r L : ℝ} (hr : 0 ≤ r) :
    closedCube c r ⊆ openCube c₀ L ↔ c ∈ openCube c₀ (L - r) := by
  constructor
  · intro hsub i
    let x_lo : Vec3 := WithLp.toLp 2 fun j => c j - r / 2
    let x_hi : Vec3 := WithLp.toLp 2 fun j => c j + r / 2
    have hlo_mem : x_lo ∈ closedCube c r := fun j => by
      simp only [x_lo]
      exact ⟨le_rfl, by linarith⟩
    have hhi_mem : x_hi ∈ closedCube c r := fun j => by
      simp only [x_hi]
      exact ⟨by linarith, le_rfl⟩
    have h1 := (hsub hlo_mem i).1
    have h2 := (hsub hhi_mem i).2
    simp only [x_lo, x_hi] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · intro hc x hx i
    have hci : c₀ i - (L - r) / 2 < c i ∧ c i < c₀ i + (L - r) / 2 := hc i
    have hxi : c i - r / 2 ≤ x i ∧ x i ≤ c i + r / 2 := hx i
    exact ⟨by linarith, by linarith⟩

/-- For every integrable function `f : ℝ³ → ℝ` and side length `r ≥ 0`, the moving-block
integral `c ↦ ∫ y in closedCube c r, f y` is continuous on `ℝ³`. -/
theorem continuous_setIntegral_closedCube {r : ℝ} (hr : 0 ≤ r) {f : Vec3 → ℝ}
    (hf : Integrable f volume) :
    Continuous (fun c : Vec3 => ∫ y in closedCube c r, f y) := by
  rw [continuous_iff_continuousAt]
  intro c₀
  have hrew : (fun c : Vec3 => ∫ y in closedCube c r, f y) =
      fun c => ∫ y : Vec3, (closedCube c r).indicator f y :=
    funext fun c => (integral_indicator (measurableSet_closedCube c r)).symm
  rw [ContinuousAt, hrew, ← integral_indicator (measurableSet_closedCube c₀ r)]
  refine tendsto_integral_filter_of_dominated_convergence (l := 𝓝 c₀)
    (F := fun c y => (closedCube c r).indicator f y)
    (f := (closedCube c₀ r).indicator f) (fun y => ‖f y‖) ?_ ?_ hf.norm ?_
  · exact Eventually.of_forall fun c =>
      hf.aestronglyMeasurable.indicator (measurableSet_closedCube c r)
  · exact Eventually.of_forall fun c => Eventually.of_forall fun y => by
      by_cases hy : y ∈ closedCube c r
      · simp [Set.indicator_of_mem hy]
      · simp [Set.indicator_of_notMem hy]
  · have hbd : ∀ᵐ y : Vec3, y ∉ closedCube c₀ r \ openCube c₀ r :=
      ae_iff.2 (by
        have hset : {a : Vec3 | ¬ a ∉ closedCube c₀ r \ openCube c₀ r} =
            closedCube c₀ r \ openCube c₀ r := by ext a; simp
        rw [hset]
        exact volume_closedCube_diff_openCube c₀ hr)
    filter_upwards [hbd] with y hy
    by_cases hopen : y ∈ openCube c₀ r
    · -- `y` is in the open cube `openCube c₀ r`, so `y ∈ closedCube c r` for all `c` near `c₀`.
      have hmem_nhds : {c : Vec3 | y ∈ openCube c r} ∈ 𝓝 c₀ := by
        have hisopen : IsOpen {c : Vec3 | y ∈ openCube c r} := by
          have heq : {c : Vec3 | y ∈ openCube c r} = openCube y r := by
            ext c; simp only [mem_ofPred_eq, openCube, openCubeD, openBox, mem_Ioo]
            exact forall_congr' fun i => ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
              fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
          rw [heq]; exact isOpen_openCube y r
        exact hisopen.mem_nhds hopen
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hmem_nhds] with c hc
      rw [Set.indicator_of_mem (openCube_subset_closedCube c r hc),
        Set.indicator_of_mem (openCube_subset_closedCube c₀ r hopen)]
    · -- `y` is outside `closedCube c₀ r` (open complement), so `y ∉ closedCube c r` for `c` near `c₀`.
      have hnot_cl : y ∉ closedCube c₀ r := fun hcl => hy ⟨hcl, hopen⟩
      have hmem_nhds : {c : Vec3 | y ∉ closedCube c r} ∈ 𝓝 c₀ := by
        have hisopen : IsOpen {c : Vec3 | y ∉ closedCube c r} := by
          have heq : {c : Vec3 | y ∉ closedCube c r} = (closedCube y r)ᶜ := by
            ext c; simp only [mem_ofPred_eq, mem_compl_iff, mem_closedCube]
            refine not_congr (forall_congr' fun i => ?_)
            rw [abs_sub_comm]
          rw [heq]; exact (isClosed_closedCube y r).isOpen_compl
        exact hisopen.mem_nhds hnot_cl
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hmem_nhds] with c hc
      rw [Set.indicator_of_notMem hc, Set.indicator_of_notMem hnot_cl]

/-- Tonelli/Fubini moving-block integral bound on any measurable set `Bad ⊆ {c | closedCube c r ⊆ B}`:
`∫_{c ∈ Bad} (∫_{y ∈ Q_c} h y) ≤ r³ ∫_{y ∈ B} h y` for any nonnegative `h ∈ L¹(B)`. -/
lemma moving_block_fubini_bound {B Bad : Set Vec3} {r : ℝ} (hr : 0 ≤ r)
    (hB_m : MeasurableSet B) (hBad_m : MeasurableSet Bad)
    (hsub : ∀ c ∈ Bad, closedCube c r ⊆ B)
    {h : Vec3 → ℝ} (hh_nn : ∀ y, 0 ≤ h y) (hh_int : IntegrableOn h B volume) :
    ∫ c in Bad, (∫ y in closedCube c r, h y) ≤ r ^ 3 * ∫ y in B, h y := by
  let hB : Vec3 → ℝ := B.indicator h
  have hhB_int : Integrable hB volume := (integrable_indicator_iff hB_m).2 hh_int
  have hhB_nn : ∀ y, 0 ≤ hB y := fun y => Set.indicator_nonneg (fun z _ => hh_nn z) y
  -- Rewrite the inner integral with `hB` for every `c ∈ Bad`.
  have hinner_eq : ∀ c ∈ Bad, ∫ y in closedCube c r, h y = ∫ y in closedCube c r, hB y := fun c hc =>
    setIntegral_congr_fun (measurableSet_closedCube c r) fun y hy =>
      (Set.indicator_of_mem (hsub c hc hy) h).symm
  have hLHS_eq : ∫ c in Bad, (∫ y in closedCube c r, h y) =
      ∫ c in Bad, (∫ y in closedCube c r, hB y) :=
    setIntegral_congr_fun hBad_m hinner_eq
  rw [hLHS_eq]
  have hcont : Continuous (fun c : Vec3 => ∫ y in closedCube c r, hB y) :=
    continuous_setIntegral_closedCube hr hhB_int
  -- Express via `ENNReal` Tonelli (`lintegral_lintegral_swap`).
  let K : Vec3 → Vec3 → ℝ≥0∞ := fun c y =>
    (closedCube 0 r).indicator (fun _ => (1 : ℝ≥0∞)) (y - c) * ENNReal.ofReal (hB y)
  have hK_meas : AEMeasurable (Function.uncurry K) ((volume.restrict Bad).prod volume) := by
    have h1 : Measurable (fun p : Vec3 × Vec3 =>
        (closedCube 0 r).indicator (fun _ => (1 : ℝ≥0∞)) (p.2 - p.1)) :=
      (measurable_const.indicator (measurableSet_closedCube 0 r)).comp
        (continuous_snd.sub continuous_fst).measurable
    have h2 : AEMeasurable (fun p : Vec3 × Vec3 => ENNReal.ofReal (hB p.2))
        ((volume.restrict Bad).prod volume) :=
      hhB_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
    exact h1.aemeasurable.mul h2
  have hinner_lint : ∀ c : Vec3,
      ENNReal.ofReal (∫ y in closedCube c r, hB y) = ∫⁻ y : Vec3, K c y := fun c => by
    rw [← integral_indicator (measurableSet_closedCube c r),
      ofReal_integral_eq_lintegral_ofReal (hhB_int.indicator (measurableSet_closedCube c r))
        (Eventually.of_forall fun y => Set.indicator_nonneg (fun z _ => hhB_nn z) y)]
    refine lintegral_congr fun y => ?_
    dsimp only [K]
    have hmem_iff : y - c ∈ closedCube 0 r ↔ y ∈ closedCube c r := by
      simpa [zero_add] using (mem_closedCube_sub_iff (c := (0 : Vec3)) (a := c) (x := y) (s := r))
    by_cases hy : y ∈ closedCube c r
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hmem_iff.2 hy), one_mul]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt hmem_iff.1 hy),
        ENNReal.ofReal_zero, zero_mul]
  have hton : ∫⁻ c in Bad, ENNReal.ofReal (∫ y in closedCube c r, hB y) ≤
      ENNReal.ofReal (r ^ 3 * ∫ y in B, h y) := by
    calc
      ∫⁻ c in Bad, ENNReal.ofReal (∫ y in closedCube c r, hB y)
          = ∫⁻ c in Bad, ∫⁻ y : Vec3, K c y := lintegral_congr hinner_lint
      _ = ∫⁻ y : Vec3, ∫⁻ c in Bad, K c y := lintegral_lintegral_swap hK_meas
      _ ≤ ∫⁻ y : Vec3, ENNReal.ofReal (r ^ 3) * ENNReal.ofReal (hB y) := by
          refine lintegral_mono fun y => ?_
          dsimp only [K]
          have hind_eq : ∀ c : Vec3,
              (closedCube 0 r).indicator (fun _ => (1 : ℝ≥0∞)) (y - c) =
                (closedCube y r).indicator (fun _ => (1 : ℝ≥0∞)) c := fun c => by
            have hmem : y - c ∈ closedCube 0 r ↔ c ∈ closedCube y r := by
              simp only [mem_closedCube, PiLp.sub_apply, PiLp.zero_apply, sub_zero]
              exact forall_congr' fun i => by rw [abs_sub_comm]
            by_cases hc : c ∈ closedCube y r
            · rw [Set.indicator_of_mem hc, Set.indicator_of_mem (hmem.2 hc)]
            · rw [Set.indicator_of_notMem hc, Set.indicator_of_notMem (mt hmem.1 hc)]
          simp_rw [hind_eq]
          rw [lintegral_mul_const _ (measurable_const.indicator (measurableSet_closedCube y r))]
          gcongr
          calc
            ∫⁻ c in Bad, (closedCube y r).indicator (fun _ => (1 : ℝ≥0∞)) c
                ≤ ∫⁻ c : Vec3, (closedCube y r).indicator (fun _ => (1 : ℝ≥0∞)) c :=
                  (lintegral_mono_set (Set.subset_univ Bad)).trans_eq (by rw [Measure.restrict_univ])
            _ = volume (closedCube y r) := by
                  rw [lintegral_indicator (measurableSet_closedCube y r), lintegral_const,
                    one_mul, Measure.restrict_apply_univ]
            _ = ENNReal.ofReal (r ^ 3) := volume_closedCube y hr
      _ = ENNReal.ofReal (r ^ 3) * ∫⁻ y : Vec3, ENNReal.ofReal (hB y) :=
            lintegral_const_mul'' _ hhB_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      _ = ENNReal.ofReal (r ^ 3) * ENNReal.ofReal (∫ y in B, h y) := by
            rw [← ofReal_integral_eq_lintegral_ofReal hhB_int (Eventually.of_forall hhB_nn),
              integral_indicator hB_m]
      _ = ENNReal.ofReal (r ^ 3 * ∫ y in B, h y) :=
            (ENNReal.ofReal_mul (pow_nonneg hr 3)).symm
  -- Note `∫⁻ < ⊤` implies `IntegrableOn`, so we convert directly to the real integral inequality.
  have hRHS_nn : 0 ≤ r ^ 3 * ∫ y in B, h y :=
    mul_nonneg (pow_nonneg hr 3) (setIntegral_nonneg hB_m fun y _ => hh_nn y)
  have hf_nn : ∀ c : Vec3, 0 ≤ ∫ y in closedCube c r, hB y := fun c =>
    setIntegral_nonneg (measurableSet_closedCube c r) fun y _ => hhB_nn y
  have hint_Bad : IntegrableOn (fun c : Vec3 => ∫ y in closedCube c r, hB y) Bad volume := by
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq_enorm : (∫⁻ c in Bad, ‖∫ y in closedCube c r, hB y‖ₑ) =
        ∫⁻ c in Bad, ENNReal.ofReal (∫ y in closedCube c r, hB y) := by
      refine lintegral_congr fun c => ?_
      rw [Real.enorm_eq_ofReal (hf_nn c)]
    rw [heq_enorm]
    exact lt_of_le_of_lt hton ENNReal.ofReal_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal hint_Bad (Eventually.of_forall hf_nn)] at hton
  exact (ENNReal.ofReal_le_ofReal_iff hRHS_nn).1 hton

/-- **Paper II, Lemma 11.1(ii) (`lem:cubes` part (ii), single high cube `B = openCube c₀ L`)**:
if `φ̄_B ≥ a_bar > √s₁ ≥ 0`, then the set of block centers `c` with `closedCube c r ⊆ B` and
block `L²`-mean `≤ s₁` is measurable (in fact open when `< s₁`, closed-in-open when `≤ s₁`) and has
volume at most `(L / π)² (∫_B ‖g‖²) / (a_bar - √s₁)²`. -/
theorem lem_cubes_ii_single_cube {c₀ : Vec3} {L r s₁ a_bar : ℝ}
    (hL : 0 < L) (hr : 0 < r) (hs₁ : 0 ≤ s₁) (hsep : Real.sqrt s₁ < a_bar)
    {φ : Vec3 → ℝ} {g : Vec3 → Vec3C}
    (h : HasWeakGradOn (openCube c₀ L) (fun x => (φ x : ℂ)) g)
    (hmean : a_bar ≤ (volume.real (openCube c₀ L))⁻¹ * ∫ y in openCube c₀ L, φ y) :
    let Bad := {c : Vec3 | closedCube c r ⊆ openCube c₀ L ∧
      (volume.real (closedCube c r))⁻¹ * ∫ y in closedCube c r, φ y ^ 2 ≤ s₁}
    MeasurableSet Bad ∧
      volume.real Bad ≤
        (L / π) ^ 2 * (∫ y in openCube c₀ L, ‖g y‖ ^ 2) / (a_bar - Real.sqrt s₁) ^ 2 := by
  intro Bad
  obtain ⟨hφ1, hφ2⟩ := integrableOn_of_hasWeakGradOn_cube hL h
  set mB : ℝ := (volume.real (openCube c₀ L))⁻¹ * ∫ y in openCube c₀ L, φ y
  let fB : Vec3 → ℝ := (openCube c₀ L).indicator (fun y => φ y ^ 2)
  have hfB_int : Integrable fB volume :=
    (integrable_indicator_iff (measurableSet_openCube c₀ L)).2 hφ2
  have hBad_eq : Bad = openCube c₀ (L - r) ∩
      {c : Vec3 | (r ^ 3)⁻¹ * ∫ y in closedCube c r, fB y ≤ s₁} := by
    ext c
    simp only [Bad, mem_inter_iff, mem_ofPred_eq, closedCube_subset_openCube_iff hr.le,
      volume_real_closedCube c hr.le]
    refine and_congr_right fun hc => ?_
    have hsub : closedCube c r ⊆ openCube c₀ L := (closedCube_subset_openCube_iff hr.le).2 hc
    have heq : ∫ y in closedCube c r, φ y ^ 2 = ∫ y in closedCube c r, fB y :=
      setIntegral_congr_fun (measurableSet_closedCube c r) fun y hy =>
        (Set.indicator_of_mem (hsub hy) (fun z => φ z ^ 2)).symm
    rw [heq]
  have hcont_fB : Continuous (fun c : Vec3 => (r ^ 3)⁻¹ * ∫ y in closedCube c r, fB y) :=
    continuous_const.mul (continuous_setIntegral_closedCube hr.le hfB_int)
  have hBad_m : MeasurableSet Bad := by
    rw [hBad_eq]
    exact (measurableSet_openCube c₀ (L - r)).inter (isClosed_le hcont_fB continuous_const).measurableSet
  have hBad_fin : volume Bad ≠ ⊤ := by
    have hsub_box : Bad ⊆ openCube c₀ (L - r) := by rw [hBad_eq]; exact Set.inter_subset_left
    exact ne_top_of_le_ne_top (volume_openCube_lt_top c₀ (L - r)).ne (measure_mono hsub_box)
  have hdiff_int : IntegrableOn (fun y => (φ y - mB) ^ 2) (openCube c₀ L) volume := by
    have heq : (fun y => (φ y - mB) ^ 2) = fun y => φ y ^ 2 - 2 * mB * φ y + mB ^ 2 := by
      ext y; ring
    rw [heq]
    exact (hφ2.sub (hφ1.const_mul (2 * mB))).add
      (integrableOn_const (volume_openCube_lt_top c₀ L).ne)
  have hfub : ∫ c in Bad, (∫ y in closedCube c r, (φ y - mB) ^ 2) ≤
      r ^ 3 * ∫ y in openCube c₀ L, (φ y - mB) ^ 2 :=
    moving_block_fubini_bound hr.le (measurableSet_openCube c₀ L) hBad_m
      (fun c hc => hc.1) (fun _ => sq_nonneg _) hdiff_int
  have hblock_lo : ∀ c ∈ Bad,
      r ^ 3 * (a_bar - Real.sqrt s₁) ^ 2 ≤ ∫ y in closedCube c r, (φ y - mB) ^ 2 := fun c hc => by
    have hvol : volume.real (closedCube c r) = r ^ 3 := volume_real_closedCube c hr.le
    rw [← hvol]
    exact lem_cubes_ii_block_lower (measurableSet_closedCube c r)
      (by rw [hvol]; positivity) (volume_closedCube_lt_top c r).ne
      hs₁ hsep.le hmean (hφ1.mono_set hc.1) (hφ2.mono_set hc.1) hc.2
  have hint_c : IntegrableOn (fun c => ∫ y in closedCube c r, (φ y - mB) ^ 2) Bad volume := by
    let hB : Vec3 → ℝ := (openCube c₀ L).indicator (fun y => (φ y - mB) ^ 2)
    have hhB_int : Integrable hB volume :=
      (integrable_indicator_iff (measurableSet_openCube c₀ L)).2 hdiff_int
    have hcont_hB : Continuous (fun c : Vec3 => ∫ y in closedCube c r, hB y) :=
      continuous_setIntegral_closedCube hr.le hhB_int
    have hbd_cont : IntegrableOn (fun c : Vec3 => ∫ y in closedCube c r, hB y)
        (closedCube c₀ (max (L - r) 0)) volume :=
      hcont_hB.continuousOn.integrableOn_compact (isCompact_closedCube _ _)
    have hsub_cl : Bad ⊆ closedCube c₀ (max (L - r) 0) := by
      intro c hc
      have hmem : c ∈ openCube c₀ (L - r) := (closedCube_subset_openCube_iff hr.le).1 hc.1
      intro i
      have hi : c₀ i - (L - r) / 2 < c i ∧ c i < c₀ i + (L - r) / 2 := hmem i
      have hmax : L - r ≤ max (L - r) 0 := le_max_left _ _
      exact ⟨by linarith, by linarith⟩
    refine (hbd_cont.mono_set hsub_cl).congr_fun (fun c hc => ?_) hBad_m
    exact setIntegral_congr_fun (measurableSet_closedCube c r) fun y hy =>
      Set.indicator_of_mem (hc.1 hy) (fun z => (φ z - mB) ^ 2)
  refine ⟨hBad_m, lem_cubes_ii_volume_bound (pow_pos hr 3) hsep hBad_m hBad_fin
    (measurableSet_openCube c₀ L) hfub hblock_lo hint_c (poincare_openCube_real hL h)⟩

/-- **Paper II, Lemma 11.1(ii) (`lem:cubes` part (ii), finite disjoint family of high cubes)**:
the union of low-density block centers inside pairwise-disjoint high cubes `B_i = openCube (c i) L`
(`i ∈ I`) has volume at most `(L / π)² (∫_{ℝ³} ‖g‖²) / (a_bar - √s₁)²`. -/
theorem lem_cubes_ii_finset {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (c : ι → Vec3) {L r s₁ a_bar : ℝ}
    (hL : 0 < L) (hr : 0 < r) (hs₁ : 0 ≤ s₁) (hsep : Real.sqrt s₁ < a_bar)
    {φ : Vec3 → ℝ} {g : Vec3 → Vec3C}
    (h : HasWeakGradOn Set.univ (fun x => (φ x : ℂ)) g)
    (hdisj : (I : Set ι).PairwiseDisjoint fun i => openCube (c i) L)
    (hmean : ∀ i ∈ I, a_bar ≤ (volume.real (openCube (c i) L))⁻¹ * ∫ y in openCube (c i) L, φ y) :
    let Bad : ι → Set Vec3 := fun i =>
      {x : Vec3 | closedCube x r ⊆ openCube (c i) L ∧
        (volume.real (closedCube x r))⁻¹ * ∫ y in closedCube x r, φ y ^ 2 ≤ s₁}
    volume.real (⋃ i ∈ I, Bad i) ≤
      (L / π) ^ 2 * (∫ y : Vec3, ‖g y‖ ^ 2) / (a_bar - Real.sqrt s₁) ^ 2 := by
  intro Bad
  obtain ⟨_, hg_sq⟩ := integrable_sq_of_hasWeakGradOn_univ h
  have hBad_sub : ∀ i : ι, Bad i ⊆ openCube (c i) L := fun i x hx =>
    hx.1 (fun k => by simp only [mem_Icc]; exact ⟨by linarith, by linarith⟩)
  have hsingle : ∀ i ∈ I, MeasurableSet (Bad i) ∧
      volume.real (Bad i) ≤
        (L / π) ^ 2 * (∫ y in openCube (c i) L, ‖g y‖ ^ 2) / (a_bar - Real.sqrt s₁) ^ 2 :=
    fun i hi => lem_cubes_ii_single_cube hL hr hs₁ hsep (h.mono_open (Set.subset_univ _)) (hmean i hi)
  have hBad_disj : (I : Set ι).PairwiseDisjoint Bad := fun i hi j hj hij =>
    (hdisj hi hj hij).mono (hBad_sub i) (hBad_sub j)
  have hvol_eq : volume.real (⋃ i ∈ I, Bad i) = ∑ i ∈ I, volume.real (Bad i) := by
    rw [Measure.real, measure_biUnion_finset hBad_disj (fun i hi => (hsingle i hi).1),
      ENNReal.toReal_sum (fun i _ => ne_top_of_le_ne_top (volume_openCube_lt_top (c i) L).ne
        (measure_mono (hBad_sub i)))]
    rfl
  rw [hvol_eq]
  have hgap_pos : 0 < (a_bar - Real.sqrt s₁) ^ 2 := sq_pos_of_pos (by linarith)
  have hg_sum : ∑ i ∈ I, ∫ y in openCube (c i) L, ‖g y‖ ^ 2 ≤ ∫ y : Vec3, ‖g y‖ ^ 2 := by
    rw [← integral_biUnion_finset I (fun i _ => measurableSet_openCube (c i) L) hdisj
      (fun i _ => hg_sq.integrableOn)]
    exact setIntegral_le_integral hg_sq (Eventually.of_forall fun _ => sq_nonneg _)
  calc
    ∑ i ∈ I, volume.real (Bad i)
        ≤ ∑ i ∈ I, (L / π) ^ 2 * (∫ y in openCube (c i) L, ‖g y‖ ^ 2) /
            (a_bar - Real.sqrt s₁) ^ 2 := Finset.sum_le_sum fun i hi => (hsingle i hi).2
    _ = (L / π) ^ 2 * (∑ i ∈ I, ∫ y in openCube (c i) L, ‖g y‖ ^ 2) /
          (a_bar - Real.sqrt s₁) ^ 2 := by
          rw [← Finset.sum_div, ← Finset.mul_sum]
    _ ≤ (L / π) ^ 2 * (∫ y : Vec3, ‖g y‖ ^ 2) / (a_bar - Real.sqrt s₁) ^ 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hg_sum (sq_nonneg (L / π))) hgap_pos.le

/-- **Paper II, Lemma 11.1(ii) (`lem:cubes` part (ii), full `ℤ³` cubic tiling)**:
the set of ALL centers `c ∈ ℝ³` with `closedCube c r ⊆ latticeCube L z` for some high lattice
cube `z` (`φ̄_{B_z} ≥ a_bar`) and block `L²`-mean `≤ s₁` has finite Lebesgue measure and
`volume.real Bad_all ≤ (L / π)² (∫_{ℝ³} ‖g‖²) / (a_bar - √s₁)²`. -/
theorem lem_cubes_ii_lattice {L r s₁ a_bar : ℝ}
    (hL : 0 < L) (hr : 0 < r) (hs₁ : 0 ≤ s₁) (hsep : Real.sqrt s₁ < a_bar)
    {φ : Vec3 → ℝ} {g : Vec3 → Vec3C}
    (h : HasWeakGradOn Set.univ (fun x => (φ x : ℂ)) g) :
    let H : Set (Fin 3 → ℤ) :=
      {z | a_bar ≤ (volume.real (latticeCube L z))⁻¹ * ∫ y in latticeCube L z, φ y}
    let Bad : (Fin 3 → ℤ) → Set Vec3 := fun z =>
      {x : Vec3 | closedCube x r ⊆ latticeCube L z ∧
        (volume.real (closedCube x r))⁻¹ * ∫ y in closedCube x r, φ y ^ 2 ≤ s₁}
    volume (⋃ z ∈ H, Bad z) < ⊤ ∧
      volume.real (⋃ z ∈ H, Bad z) ≤
        (L / π) ^ 2 * (∫ y : Vec3, ‖g y‖ ^ 2) / (a_bar - Real.sqrt s₁) ^ 2 := by
  intro H Bad
  set C : ℝ := (L / π) ^ 2 * (∫ y : Vec3, ‖g y‖ ^ 2) / (a_bar - Real.sqrt s₁) ^ 2
  have hC_nn : 0 ≤ C := by
    have h1 : 0 ≤ ∫ y : Vec3, ‖g y‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have h2 : 0 ≤ (a_bar - Real.sqrt s₁) ^ 2 := sq_nonneg _
    exact div_nonneg (mul_nonneg (sq_nonneg _) h1) h2
  have hBad_sub : ∀ z : Fin 3 → ℤ, Bad z ⊆ latticeCube L z := fun z x hx =>
    hx.1 (fun k => by simp only [mem_Icc]; exact ⟨by linarith, by linarith⟩)
  have hsingle : ∀ z ∈ H, MeasurableSet (Bad z) := fun z hz =>
    (lem_cubes_ii_single_cube hL hr hs₁ hsep (h.mono_open (Set.subset_univ _)) hz).1
  have hunion : (⋃ z ∈ H, Bad z) = ⋃ z : H, Bad z.1 := by ext y; simp
  have hdisjH : Pairwise (Function.onFun Disjoint fun z : H => Bad z.1) := fun z₁ z₂ hne =>
    (pairwise_disjoint_latticeCube hL (fun heq => hne (Subtype.ext heq))).mono
      (hBad_sub z₁.1) (hBad_sub z₂.1)
  have hvol_tsum : volume (⋃ z ∈ H, Bad z) = ∑' z : H, volume (Bad z.1) := by
    rw [hunion, measure_iUnion hdisjH (fun z => hsingle z.1 z.2)]
  have hvol_le : volume (⋃ z ∈ H, Bad z) ≤ ENNReal.ofReal C := by
    rw [hvol_tsum, ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun F => ?_
    let F' : Finset (Fin 3 → ℤ) := F.image Subtype.val
    have hF_fin : ∀ z ∈ F, volume (Bad z.1) ≠ ⊤ := fun z _ =>
      ne_top_of_le_ne_top (volume_openCube_lt_top _ L).ne (measure_mono (hBad_sub z.1))
    have hF_eq : ∑ z ∈ F, volume (Bad z.1) =
        ENNReal.ofReal (volume.real (⋃ z ∈ F', Bad z)) := by
      have hdisjF' : (F' : Set (Fin 3 → ℤ)).PairwiseDisjoint Bad := fun z₁ _ z₂ _ hne =>
        (pairwise_disjoint_latticeCube hL hne).mono (hBad_sub z₁) (hBad_sub z₂)
      have hmeasF' : ∀ z ∈ F', MeasurableSet (Bad z) := fun z hz => by
        rcases Finset.mem_image.1 hz with ⟨⟨z', hz'⟩, _, rfl⟩
        exact hsingle z' hz'
      have hbi : volume (⋃ z ∈ F', Bad z) = ∑ z ∈ F, volume (Bad z.1) := by
        rw [measure_biUnion_finset hdisjF' hmeasF',
          Finset.sum_image (fun a _ b _ hab => Subtype.ext hab)]
      rw [Measure.real, ENNReal.ofReal_toReal (by
        rw [hbi]; exact ne_of_lt (ENNReal.sum_lt_top.2 fun z hz => lt_top_iff_ne_top.2 (hF_fin z hz))),
        hbi]
    rw [hF_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    refine lem_cubes_ii_finset F' (fun z => WithLp.toLp 2 fun k : Fin 3 => (z k : ℝ) * L)
      hL hr hs₁ hsep h ?_ ?_
    · intro z₁ _ z₂ _ hne; exact pairwise_disjoint_latticeCube hL hne
    · intro z hz
      rcases Finset.mem_image.1 hz with ⟨⟨z', hz'⟩, _, rfl⟩
      exact hz'
  refine ⟨lt_of_le_of_lt hvol_le ENNReal.ofReal_lt_top, ?_⟩
  rw [Measure.real]
  exact (ENNReal.toReal_le_of_le_ofReal hC_nn hvol_le)

/-! ### 5. Unconditional Paper II Lemma 11.1(iii) (3D Sobolev Sublevel-Set Bound) -/

/-- Positive 3D Sobolev constant `S_3 := (gnsConst 3)⁻¹ ^ 2 > 0` entering Lemma 11.1(iii) and
Section 11 of Paper II. -/
def sobolevS3 : ℝ := (gnsConst 3)⁻¹ ^ 2

lemma sobolevS3_pos : 0 < sobolevS3 := by
  unfold sobolevS3
  exact sq_pos_of_pos (inv_pos.2 (gnsConst_pos 3))

lemma sobolevS3_inv : sobolevS3⁻¹ = (gnsConst 3) ^ 2 := by
  unfold sobolevS3
  rw [inv_pow, inv_inv]

/-- **Paper II, Lemma 11.1(iii) (`lem:cubes` part (iii), unconditional 3D Sobolev bound)**:
for every measurable `A ⊆ ℝ³` of finite volume and every `φ ∈ H¹(ℝ³; ℝ)` with weak gradient `g`,
`∫_A φ² ≤ S_3⁻¹ * (∫_{ℝ³} ‖g‖²) * (volume.real A)^(2/3)`. -/
theorem lem_cubes_iii {φ : Vec3 → ℝ} {g : Vec3 → Vec3C}
    (h : HasWeakGradOn Set.univ (fun x => (φ x : ℂ)) g)
    {A : Set Vec3} (hA : MeasurableSet A) (hA_fin : volume A < ⊤) :
    ∫ x in A, φ x ^ 2 ≤
      sobolevS3⁻¹ * (∫ x : Vec3, ‖g x‖ ^ 2) * (volume.real A) ^ ((2 : ℝ) / 3) := by
  rw [sobolevS3_inv]
  have hsob := setIntegral_norm_sq_le_H1_volume h hA hA_fin
  have heq : (fun x : Vec3 => ‖(φ x : ℂ)‖ ^ 2) = fun x => φ x ^ 2 := by
    ext x; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rwa [heq] at hsob

/-- **Unconditional Sobolev volume lower bound (Lemma 11.1(iii) + Proposition 11.6 Step 2)**:
from `0 < μ_hi ≤ ∫_A φ²` and `0 < T_grad := ∫ ‖g‖²`, we deduce
`(μ_hi * S_3 / T_grad)^{3/2} ≤ volume.real A`. -/
theorem lem_cubes_iii_volume_lower {φ : Vec3 → ℝ} {g : Vec3 → Vec3C}
    (h : HasWeakGradOn Set.univ (fun x => (φ x : ℂ)) g)
    {A : Set Vec3} (hA : MeasurableSet A) (hA_fin : volume A < ⊤)
    {μ_hi : ℝ} (hμ : 0 < μ_hi) (hT : 0 < ∫ x : Vec3, ‖g x‖ ^ 2)
    (hmass : μ_hi ≤ ∫ x in A, φ x ^ 2) :
    (μ_hi * sobolevS3 / ∫ x : Vec3, ‖g x‖ ^ 2) ^ ((3 : ℝ) / 2) ≤ volume.real A :=
  lem_cubes_iii_vol_lower hμ sobolevS3_pos hT ENNReal.toReal_nonneg
    (hmass.trans (lem_cubes_iii h hA hA_fin))

end PauliFierzUV.PaperII
