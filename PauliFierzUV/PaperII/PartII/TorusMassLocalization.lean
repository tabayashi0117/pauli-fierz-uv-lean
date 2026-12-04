import PauliFierzUV.PaperI.NeumannLower.CurrentAndFloor
import PauliFierzUV.PaperI.ConfigBO
import PauliFierzUV.PaperII.PartII.BlockDivFree
import PauliFierzUV.PaperII.PartII.MassEventDesign

/-!
# Paper II, Part II: Concrete Torus Mass Localization (`prop:massloc`) & Perturbed Torus Form Lower Bound

This module establishes the deterministic torus mass-localization theorem of Paper II, Section 11
(`arXiv:2610.34125`, `sec8_constructive.tex`, `prop:massloc` and `prop:SMexpl` Step 1) and the
resulting perturbed torus quadratic-form lower bound (`prop:MF(b)` / `eq:630P` on `𝕋_L`),
bridging Paper I's torus configuration-space Born–Oppenheimer decomposition (`PaperI.ConfigBO`,
`PaperI.HardyGap`, `PaperI.NeumannLower.CurrentAndFloor`) with Paper II's concrete divergence-free
block projection (`ConcreteBoostEst.blockDivFreeProj`), concrete design (`MassEventDesign.ConcreteDesign`),
and mass-localization indicator (`PhysicalMFBridge.concreteMassIndicatorXi0`).

Main sections:
1. **Torus–Block Bridge & Unconditional `NeumannLowerBoundCond`**:
   - `torusFieldCont`: continuous restriction of `torusPhysFieldVecReal` to `closedCenteredCube n'_e`.
   - `blockDivFreeProj_blockEnergy_eq_torusBlockFieldMass`: exact identity between
     `(blockDivFreeProj s hs).blockEnergy z (cubeTranslateCLM ... x (torusFieldCont ... q))` and
     `torusBlockFieldMass L τ₀ (x + z - originCubeCenter s) s hs q`.
   - `neumannLowerBoundCond_of_paperI`: discharges `ConfigBO.NeumannLowerBoundCond` unconditionally
     from `PaperI.NeumannLower.paperI_theorem_7_1_neumann_torusPhysField`.
2. **Ball-Localized Proposition 11.6 Step 6 (`paperII_prop_massloc_ball`)**:
   - Upgrades `PhysicalMFBridge.paperII_prop_massloc_concrete` to use only the ball-restricted far
     integral `∫ y in Metric.ball 0 (r_W + R_c) \ Metric.ball 0 (D_C / 2), depInd ... y A ≤ V_flat / 8`
     (matching `sec8_constructive.tex` Step 5 without requiring global integrability of `depInd`).
3. **Rescaled Electron Wave Function `φ(y') = R_*^{3/2} |ψ(x + R_* y')|`**:
   - `HasWeakGradOn`, `L²` normalization, gradient energy rescaling, `L¹` norm rescaling,
     comparison lower bound `F1 ≤ (1/2) T_grad + l1Phi`, and support containment in
     `closedCenteredCube (2 * K_e_bar)`.
-/

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology ENNReal BigOperators InnerProductSpace Pointwise ContDiff

namespace PauliFierzUV.PaperII.PartII

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Analysis.Neumann
open PauliFierzUV.PaperI
open PauliFierzUV.PaperI.NeumannLower
open PauliFierzUV.PaperII
open PauliFierzUV.Statements

/-! ### 1. Torus–Block Bridge and Unconditional `NeumannLowerBoundCond` -/

section TorusBlockBridge

/-- Exact pointwise equality between `NeumannLower.torusPhysFieldReal` and
`ConfigBO.torusPhysFieldVecReal`. -/
lemma torusPhysFieldReal_eq_vecReal (L : ℕ) (τ : Vec3) (q : SincIdx L → ℝ) (x : Vec3) :
    torusPhysFieldReal L τ q x = torusPhysFieldVecReal L τ q x := by
  ext i; rfl

/-- Continuity of the real physical torus vector field `torusPhysFieldVecReal L τ q`. -/
lemma continuous_torusPhysFieldVecReal (L : ℕ) (τ : Vec3) (q : SincIdx L → ℝ) :
    Continuous (torusPhysFieldVecReal L τ q) :=
  (continuous_reVecC 3).comp (continuous_torusPhysFieldVec L τ q)

/-- Continuous restriction of the torus physical field `torusPhysFieldVecReal L τ q` to
`closedCenteredCube n'_e`. -/
def torusFieldCont (L : ℕ) (τ : Vec3) (n'_e : ℝ) (q : EuclideanSpace ℝ (SincIdx L)) :
    C(closedCenteredCube n'_e, Vec3) :=
  ⟨fun y => torusPhysFieldVecReal L τ q.ofLp y.1,
    (continuous_torusPhysFieldVecReal L τ q.ofLp).comp continuous_subtype_val⟩

@[simp]
lemma torusFieldCont_apply (L : ℕ) (τ : Vec3) (n'_e : ℝ) (q : EuclideanSpace ℝ (SincIdx L))
    (y : closedCenteredCube n'_e) :
    torusFieldCont L τ n'_e q y = torusPhysFieldVecReal L τ q.ofLp y.1 := rfl

/-- If `x ∈ closedCenteredCube n_e`, `n_e + 2 * R_loc ≤ n'_e`, and `y ∈ Metric.closedBall 0 R_loc`,
then `x + y ∈ closedCenteredCube n'_e`. -/
lemma add_mem_closedCenteredCube_of_ball {n_e n'_e R_loc : ℝ}
    (hle : n_e + 2 * R_loc ≤ n'_e) {x y : Vec3}
    (hx : x ∈ closedCenteredCube n_e) (hy : y ∈ Metric.closedBall (0 : Vec3) R_loc) :
    x + y ∈ closedCenteredCube n'_e := by
  rw [mem_closedCenteredCube_iff] at hx ⊢
  intro i
  have hxi : |x i| ≤ n_e / 2 := abs_le.2 ⟨by linarith [(hx i).1], (hx i).2⟩
  have hyi : |y i| ≤ R_loc := by
    have h1 : |y i| ≤ ‖y‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) y i
    have h2 : ‖y‖ ≤ R_loc := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    exact h1.trans h2
  have hsum : |(x + y) i| ≤ n'_e / 2 := by
    change |x i + y i| ≤ n'_e / 2
    exact (abs_add_le _ _).trans (by linarith)
  have hab := abs_le.1 hsum
  exact ⟨by linarith [hab.1], hab.2⟩

/-- On `Metric.closedBall 0 R_loc`, `cubeTranslateCLM n'_e hn' R_loc x (torusFieldCont ... q)`
agrees a.e. with `y ↦ torusPhysFieldVecReal L τ q.ofLp (x + y)`. -/
lemma cubeTranslateCLM_torusFieldCont_ae {n_e n'_e R_loc : ℝ} (hn' : 0 < n'_e)
    (hle : n_e + 2 * R_loc ≤ n'_e) (L : ℕ) (τ : Vec3) (q : EuclideanSpace ℝ (SincIdx L))
    {x : Vec3} (hx : x ∈ closedCenteredCube n_e) :
    ∀ᵐ y : Vec3, y ∈ Metric.closedBall (0 : Vec3) R_loc →
      (cubeTranslateCLM n'_e hn' R_loc x (torusFieldCont L τ n'_e q) : Vec3 → Vec3) y =
        torusPhysFieldVecReal L τ q.ofLp (x + y) := by
  filter_upwards [cubeTranslateCLM_coeFn_ae n'_e hn' R_loc x (torusFieldCont L τ n'_e q)] with y hy hyB
  rw [hy, cubeTranslateFun, Set.indicator_of_mem hyB]
  have hmem := add_mem_closedCenteredCube_of_ball hle hx hyB
  rw [clampCube_of_mem hn' hmem]
  rfl

/-- Translation invariance of `‖divFreeProjCube c hs ·‖²` between any two centers `c₁, c₂`. -/
private lemma norm_sq_divFreeProjCube_translate (c₁ c₂ : Vec3) {s : ℝ} (hs : 0 < s)
    (f : VecFieldL2 (openOriginCube s)) :
    ‖divFreeProjCube c₁ hs (translateCubeLp c₁ s f)‖ ^ 2 =
      ‖divFreeProjCube c₂ hs (translateCubeLp c₂ s f)‖ ^ 2 := by
  have h1 := congrArg (fun v : VecFieldL2 (openCube c₁ s) => ‖v‖)
    (translateCubeLp_divFreeProjCube c₁ hs f)
  have h2 := congrArg (fun v : VecFieldL2 (openCube c₂ s) => ‖v‖)
    (translateCubeLp_divFreeProjCube c₂ hs f)
  rw [(translateCubeLp c₁ s).norm_map] at h1
  rw [(translateCubeLp c₂ s).norm_map] at h2
  have h1' : ‖divFreeProjCube c₁ hs (translateCubeLp c₁ s f)‖ =
      ‖divFreeProjCube c₂ hs (translateCubeLp c₂ s f)‖ := h1.trans h2.symm
  rw [h1']

/-- Exact block-energy coincidence between Paper II's `blockDivFreeProj (s : ℝ) hs` evaluated on any
`A_loc : RealFieldL2` agreeing a.e. on `closedBall 0 R_loc` with `y ↦ torusPhysFieldVecReal L τ q (x + y)`
and Paper I's `torusBlockFieldMass` on the shifted block corner `a₀ = x + z - originCubeCenter s`! -/
theorem blockDivFreeProj_blockEnergy_eq_torusBlockFieldMass {s : ℕ} (hs : 0 < (s : ℝ))
    (L : ℕ) (τ : Vec3) (q : EuclideanSpace ℝ (SincIdx L))
    {x z : Vec3} {R_loc : ℝ} {A_loc : RealFieldL2}
    (hzR : ‖z‖ + Real.sqrt 3 * ((s : ℝ) / 2) ≤ R_loc)
    (hA_ae : ∀ᵐ y : Vec3, y ∈ Metric.closedBall (0 : Vec3) R_loc →
      (A_loc : Vec3 → Vec3) y = torusPhysFieldVecReal L τ q.ofLp (x + y)) :
    (blockDivFreeProj (s : ℝ) hs).blockEnergy z A_loc =
      torusBlockFieldMass L τ (x + z - originCubeCenter (s : ℝ)) s hs q := by
  let a₀ : Vec3 := x + z - originCubeCenter (s : ℝ)
  have hbc : blockCenter a₀ s = x + z := by
    ext i
    simp only [blockCenter, originCubeCenter, a₀, PiLp.sub_apply, PiLp.add_apply, WithLp.ofLp_toLp]
    ring
  have h1 : (blockDivFreeProj (s : ℝ) hs).blockEnergy z A_loc =
      ‖divFreeProjCube (0 : Vec3) hs (restrictOpenCubeC (s : ℝ) (fieldTranslate (-z) A_loc))‖ ^ 2 := by
    rw [BlockProj.blockEnergy, BlockProj.projAt_apply, (fieldTranslate z).norm_map]
    exact blockDivFreeProj_proj₀_norm_sq (s : ℝ) hs (fieldTranslate (-z) A_loc)
  have h2 : torusBlockFieldMass L τ a₀ s hs q =
      ‖divFreeProjCube (blockCenter a₀ s) hs (torusPhysFieldL2 L τ a₀ s q.ofLp)‖ ^ 2 := by
    unfold torusBlockFieldMass
    exact norm_sq_projFieldMapTorus_eq L τ a₀ s hs q
  rw [h1, h2]
  let f₀ : VecFieldL2 (openOriginCube (s : ℝ)) :=
    (translateCubeLp (blockCenter a₀ s) (s : ℝ)).symm (torusPhysFieldL2 L τ a₀ s q.ofLp)
  have hright : torusPhysFieldL2 L τ a₀ s q.ofLp = translateCubeLp (blockCenter a₀ s) (s : ℝ) f₀ :=
    ((translateCubeLp (blockCenter a₀ s) (s : ℝ)).apply_symm_apply _).symm
  -- Show `restrictOpenCubeC s (fieldTranslate (-z) A_loc) = translateCubeLp 0 s f₀`
  have hleft : restrictOpenCubeC (s : ℝ) (fieldTranslate (-z) A_loc) = translateCubeLp (0 : Vec3) (s : ℝ) f₀ := by
    apply Lp.ext
    have hmp_add : MeasurePreserving (fun u : Vec3 => u + z) volume volume :=
      measurePreserving_add_right volume z
    have hA_shift : ∀ᵐ u : Vec3, u + z ∈ Metric.closedBall (0 : Vec3) R_loc →
        (A_loc : Vec3 → Vec3) (u + z) = torusPhysFieldVecReal L τ q.ofLp (x + (u + z)) :=
      hmp_add.quasiMeasurePreserving.ae hA_ae
    have hmp_orig : MeasurePreserving (fun u : Vec3 => u - ((0 : Vec3) - originCubeCenter (s : ℝ)))
        (volume.restrict (openCube (0 : Vec3) (s : ℝ)))
        (volume.restrict (openOriginCube (s : ℝ))) := by
      rw [← preimage_sub_openOriginCube (0 : Vec3) (s : ℝ)]
      exact (measurePreserving_sub_right (volume : Measure Vec3) _).restrict_preimage
        (measurableSet_openBox _ _)
    have hmp_blk : MeasurePreserving (fun w : Vec3 => w + (blockCenter a₀ s - originCubeCenter (s : ℝ)))
        (volume.restrict (openOriginCube (s : ℝ)))
        (volume.restrict (openCube (blockCenter a₀ s) (s : ℝ))) := by
      rw [← preimage_add_openCube (blockCenter a₀ s) (s : ℝ)]
      exact (measurePreserving_add_right (volume : Measure Vec3) _).restrict_preimage
        (measurableSet_openCube _ _)
    have hf₀_ae : (f₀ : Vec3 → Vec3C) =ᵐ[volume.restrict (openOriginCube (s : ℝ))]
        fun w => torusPhysFieldVec L τ q.ofLp (w + a₀) := by
      let v : VecFieldL2 (openCube (blockCenter a₀ s) (s : ℝ)) := torusPhysFieldL2 L τ a₀ s q.ofLp
      have ht_ae : (v : Vec3 → Vec3C) =ᵐ[volume.restrict (openCube (blockCenter a₀ s) (s : ℝ))]
          torusPhysFieldVec L τ q.ofLp := torusPhysFieldL2_coeFn_ae L τ a₀ s q.ofLp
      filter_upwards [translateCubeLp_symm_coeFn_ae (blockCenter a₀ s) (s : ℝ) v,
        hmp_blk.quasiMeasurePreserving.ae ht_ae] with w hw1 hw2
      change ((translateCubeLp (blockCenter a₀ s) (s : ℝ)).symm v : Vec3 → Vec3C) w =
        torusPhysFieldVec L τ q.ofLp (w + a₀)
      rw [hw1, hw2]
      congr 1; dsimp only [a₀]; rw [hbc]
    have htr_ae := hmp_orig.quasiMeasurePreserving.ae hf₀_ae
    have htr0 : ((translateCubeLp (0 : Vec3) (s : ℝ) f₀ : VecFieldL2 (openCube (0 : Vec3) (s : ℝ))) :
          Vec3 → Vec3C) =ᵐ[volume.restrict (openCube (0 : Vec3) (s : ℝ))]
        fun u => (f₀ : Vec3 → Vec3C) (u - ((0 : Vec3) - originCubeCenter (s : ℝ))) :=
      translateCubeLp_coeFn_ae (0 : Vec3) (s : ℝ) f₀
    filter_upwards [restrictOpenCubeC_coeFn_ae (s : ℝ) (fieldTranslate (-z) A_loc),
      ae_restrict_of_ae (fieldTranslate_coeFn_ae (-z) A_loc),
      ae_restrict_of_ae hA_shift,
      ae_restrict_mem (isOpen_openCube (0 : Vec3) (s : ℝ)).measurableSet,
      htr0, htr_ae] with u hu1 hu2 hu3 huQ hu4 hu5
    change (restrictOpenCubeC (s : ℝ) (fieldTranslate (-z) A_loc) : Vec3 → Vec3C) u =
      ((translateCubeLp (0 : Vec3) (s : ℝ) f₀ : VecFieldL2 (openCube (0 : Vec3) (s : ℝ))) : Vec3 → Vec3C) u
    rw [hu1, hu2, sub_neg_eq_add, hu4, hu5]
    have huB : u + z ∈ Metric.closedBall (0 : Vec3) R_loc := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hu_norm : ‖u‖ ≤ Real.sqrt 3 * ((s : ℝ) / 2) := by
        have hsq : ‖u‖ ^ 2 ≤ 3 * ((s : ℝ) / 2) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hle : ∀ i : Fin 3, ‖u i‖ ^ 2 ≤ ((s : ℝ) / 2) ^ 2 := fun i => by
            have hi := huQ i
            simp only [PiLp.zero_apply, zero_sub, zero_add, Set.mem_Ioo] at hi
            rw [Real.norm_eq_abs, sq_abs]
            have hab : |u i| ≤ (s : ℝ) / 2 := abs_le.2 ⟨hi.1.le, hi.2.le⟩
            simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hab
          calc ∑ i : Fin 3, ‖u i‖ ^ 2 ≤ ∑ _i : Fin 3, ((s : ℝ) / 2) ^ 2 := Finset.sum_le_sum fun i _ => hle i
            _ = 3 * ((s : ℝ) / 2) ^ 2 := by simp
        have hsq' : ‖u‖ ^ 2 ≤ (Real.sqrt 3 * ((s : ℝ) / 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; exact hsq
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq'
      calc ‖u + z‖ ≤ ‖u‖ + ‖z‖ := norm_add_le _ _
        _ ≤ R_loc := by linarith
    rw [hu3 huB, vecToComplex_torusPhysFieldVecReal]
    congr 1
    dsimp only [a₀]
    abel
  rw [hleft, hright]
  exact norm_sq_divFreeProjCube_translate (0 : Vec3) (blockCenter a₀ s) hs f₀

/-- Corollary specialized directly to `cubeTranslateCLM n'_e hn' R_loc x (torusFieldCont ...)`. -/
theorem blockDivFreeProj_blockEnergy_cubeTranslateCLM_torus {n_e n'_e R_loc : ℝ}
    (hn' : 0 < n'_e) (hle : n_e + 2 * R_loc ≤ n'_e)
    {s : ℕ} (hs : 0 < (s : ℝ)) (L : ℕ) (τ : Vec3) (q : EuclideanSpace ℝ (SincIdx L))
    {x z : Vec3} (hx : x ∈ closedCenteredCube n_e)
    (hzR : ‖z‖ + Real.sqrt 3 * ((s : ℝ) / 2) ≤ R_loc) :
    (blockDivFreeProj (s : ℝ) hs).blockEnergy z
        (cubeTranslateCLM n'_e hn' R_loc x (torusFieldCont L τ n'_e q)) =
      torusBlockFieldMass L τ (x + z - originCubeCenter (s : ℝ)) s hs q :=
  blockDivFreeProj_blockEnergy_eq_torusBlockFieldMass hs L τ q hzR
    (cubeTranslateCLM_torusFieldCont_ae hn' hle L τ q hx)

/-- **Unconditional `ConfigBO.NeumannLowerBoundCond`** directly from Paper I Theorem 7.1
(`PaperI.NeumannLower.paperI_theorem_7_1_neumann_torusPhysField`): for any `L ≥ s ≥ 1`, `ν ≥ 1`,
`η ∈ (0, 1]`, `e > 0`, `Υ ≥ 0`, and `u_b := neumannCPrime * η * s / (17 * D⁶) / (ν² e²)`. -/
theorem neumannLowerBoundCond_of_paperI {L s ν : ℕ} {η e Υ : ℝ}
    (hs : 1 ≤ s) (hsL : s ≤ L) (hν : 1 ≤ ν)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (he : 0 < e) (hΥ : 0 ≤ Υ) (τ₀ : Vec3) :
    let D : ℕ := Nat.ceil (neumannC1 * (1 + (s : ℝ) + Real.log (1 + Υ)))
    let K_V : ℝ := 17 * (D : ℝ) ^ 6
    let N_b : ℝ := neumannCPrime * η * (s : ℝ) / K_V
    let u_b : ℝ := N_b / ((ν : ℝ) ^ 2 * e ^ 2)
    NeumannLowerBoundCond L s ν η e u_b Υ τ₀ := by
  intro D K_V N_b u_b a₀ hs0 q hgrad
  have hLpos : 0 < L := lt_of_lt_of_le (by omega) hsL
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hsL' : (s : ℝ) ≤ (L : ℝ) := by exact_mod_cast hsL
  let c : Vec3 := blockCenter a₀ s
  have hc_sub : (fun j : Fin 3 => c j - (s : ℝ) / 2) = fun j : Fin 3 => a₀ j := by
    funext j; simp [c, blockCenter]
  have hB_mem : MemLp (fun x => vecToComplex 3 (torusPhysFieldReal L τ₀ q.ofLp x)) 2
      (volume.restrict (openCubeD c (s : ℝ))) := by
    have hcont : Continuous (fun x => vecToComplex 3 (torusPhysFieldReal L τ₀ q.ofLp x)) := by
      have hfn : torusPhysFieldReal L τ₀ q.ofLp = torusPhysFieldVecReal L τ₀ q.ofLp :=
        funext (torusPhysFieldReal_eq_vecReal L τ₀ q.ofLp)
      rw [hfn]
      exact (vecToComplex 3).continuous.comp (continuous_torusPhysFieldVecReal L τ₀ q.ofLp)
    exact memLp_openCube_of_continuous hcont c (s : ℝ)
  have hLp_eq : hB_mem.toLp _ = torusPhysFieldL2 L τ₀ a₀ s q.ofLp := by
    apply Lp.ext
    filter_upwards [hB_mem.coeFn_toLp, torusPhysFieldL2_coeFn_ae L τ₀ a₀ s q.ofLp] with x h1 h2
    change (hB_mem.toLp _ : Vec3 → Vec3C) x = (torusPhysFieldL2 L τ₀ a₀ s q.ofLp : Vec3 → Vec3C) x
    rw [h1, h2, torusPhysFieldReal_eq_vecReal, vecToComplex_torusPhysFieldVecReal]
  have hu'_eq : ‖divFreeProjCube c hs0 (hB_mem.toLp _)‖ ^ 2 =
      torusBlockFieldMass L τ₀ a₀ s hs0 q := by
    rw [hLp_eq, torusBlockFieldMass, norm_sq_projFieldMapTorus_eq]
  have hgrad' : ∫ x in openOriginCube (L : ℝ),
      torusWeight (L : ℝ) (fun j => x j) (fun j => c j - (s : ℝ) / 2) (s : ℝ) *
        ∑ α : Fin 3, ∑ i : Fin 3, ‖torusPhysFieldGrad L τ₀ q.ofLp x α i‖ ^ 2 ≤
      Υ * ‖divFreeProjCube c hs0 (hB_mem.toLp _)‖ ^ 2 := by
    rw [hc_sub, hu'_eq]; exact hgrad
  have hthm := (paperI_theorem_7_1_neumann_torusPhysField hLpos hs1 hsL' hΥ hη0 hη1 he hν τ₀ c
    q.ofLp hB_mem hgrad').2
  rw [hu'_eq] at hthm
  have hfield : (fun x => ((ν : ℝ) * e) • torusPhysFieldReal L τ₀ q.ofLp x) =
      fun x => ((ν : ℝ) * e) • torusPhysFieldVecReal L τ₀ q.ofLp x := by
    funext x; rw [torusPhysFieldReal_eq_vecReal]
  rw [hfield] at hthm
  change _ ≤ neumannMagEnergy (openCube c (s : ℝ)) _
  rw [neumannMagEnergy_eq_E0Neumann (isOpen_openCube c (s : ℝ))]
  exact hthm

end TorusBlockBridge

/-! ### 2. Ball-Localized Proposition 11.6 Step 6 (`paperII_prop_massloc_ball`) -/

section BallTruncatedMassLoc

private lemma continuous_uncurry_left_t {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {f : α → β → γ}
    (hf : Continuous (fun p : α × β => f p.1 p.2)) (b : β) :
    Continuous (fun a => f a b) :=
  hf.comp (continuous_id.prodMk continuous_const)

private lemma continuous_uncurry_right_t {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {f : α → β → γ}
    (hf : Continuous (fun p : α × β => f p.1 p.2)) (a : α) :
    Continuous (fun b => f a b) :=
  hf.comp (continuous_const.prodMk continuous_id)

private lemma continuous_comp_cubeTranslate_prod {X : Type*} [TopologicalSpace X]
    {n'_e ρ : ℝ} (hn' : 0 < n'_e) {Ξ : RealFieldL2 → ℝ}
    {F : X → C(closedCenteredCube n'_e, Vec3)} (hΞ : Continuous Ξ) (hF : Continuous F) :
    Continuous (fun p : X × Vec3 => Ξ (cubeTranslateCLM n'_e hn' ρ p.2 (F p.1))) :=
  hΞ.comp ((continuous_cubeTranslateCLM_uncurry n'_e hn' ρ).comp
    (continuous_snd.prodMk (hF.comp continuous_fst)))

private lemma measurable_comp_t {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {f : β → γ} {g : α → β} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => f (g a)) :=
  hf.comp hg

private lemma continuous_comp_t {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {f : β → γ} {g : α → β} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a => f (g a)) :=
  hf.comp hg

/-- **Ball-Localized Paper II, Proposition 11.6 (`prop:massloc`, Step 6)**:
identical conclusions to `PhysicalMFBridge.paperII_prop_massloc_concrete`, but requiring ONLY
the far-region integral inside `Metric.ball 0 (r_W + R_c) \ Metric.ball 0 (D_C / 2)` (matching
`sec8_constructive.tex` Step 5 without assuming global `L¹(ℝ³)` integrability of `depInd`). -/
theorem paperII_prop_massloc_ball {s : ℝ} (P : BlockProj s)
    {τ b_θ g_s R_c D_C r_W w τ_w b g_w ρ V_flat V_w_flat : ℝ}
    (hτ : 0 < τ) (hbθ : 0 < b_θ) (hRc : 0 < R_c) (hRc_eq : R_c = D_C)
    (hw : 0 < w) (hw_lt : w < r_W) (hχ_in : R_c / 2 ≤ r_W - w)
    (hτw : 0 < τ_w) (hb : 0 < b) (hρ : 0 < ρ) (hρ_ge : R_c + D_C ≤ ρ / 2)
    (hVf : 0 < V_flat) (hVwf : 0 < V_w_flat)
    {C_box : Set Vec3} (hC_m : MeasurableSet C_box)
    (hC_sub : C_box ⊆ Metric.ball (0 : Vec3) (D_C / 2))
    (A : RealFieldL2)
    (hC_mass : V_flat ≤ ∫ y in C_box, depInd P τ b_θ g_s y A)
    (hFar_mass : ∫ y in Metric.ball (0 : Vec3) (r_W + R_c) \ Metric.ball (0 : Vec3) (D_C / 2),
      depInd P τ b_θ g_s y A ≤ V_flat / 8)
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
  have hDC_pos : 0 < D_C := hRc_eq ▸ hRc
  have hvolRc_pos : 0 < volRc :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Vec3) hRc).ne'
      (measure_ball_lt_top (x := (0 : Vec3)) (r := R_c)).ne
  have hM₀_pos : 0 < M₀ := div_pos hVf (by positivity)
  have hvolHalf_pos : 0 < volume.real (Metric.ball (0 : Vec3) (R_c / 2)) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Vec3) (by positivity)).ne'
      (measure_ball_lt_top (x := (0 : Vec3)) (r := R_c / 2)).ne
  have hWs_pos : 0 < W_star := by dsimp only [W_star]; positivity
  have hMws_pos : 0 < Mw_star := by dsimp only [Mw_star]; positivity
  -- Continuous truncated core indicator `d_trunc = 1_{B(0, r_W + R_c)} * depInd`
  set B_big : Set Vec3 := Metric.ball (0 : Vec3) (r_W + R_c)
  let d_raw : Vec3 → ℝ := fun y => depInd P τ b_θ g_s y A
  let d_trunc : Vec3 → ℝ := B_big.indicator d_raw
  have hd_cont : Continuous d_raw :=
    continuous_uncurry_left_t (continuous_depInd_prod P hτ hbθ g_s) A
  have hd_trunc_int : Integrable d_trunc volume := by
    have hio : IntegrableOn d_raw B_big volume :=
      (hd_cont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Vec3) (r_W + R_c))).mono_set
        Metric.ball_subset_closedBall
    exact hio.integrable_indicator measurableSet_ball
  have hC_sub_big : C_box ⊆ B_big :=
    hC_sub.trans (Metric.ball_subset_ball (by linarith))
  have hC_mass_trunc : V_flat ≤ ∫ y in C_box, d_trunc y := by
    refine hC_mass.trans_eq ?_
    exact setIntegral_congr_fun hC_m fun y hy => (Set.indicator_of_mem (hC_sub_big hy) d_raw).symm
  -- On `‖Y‖ ≤ r_W`, `Metric.ball Y R_c ⊆ B_big`, so `coreBallMass` agrees with `d_trunc`
  have hball_sub_big : ∀ Y : Vec3, ‖Y‖ ≤ r_W → Metric.ball Y R_c ⊆ B_big := fun Y hY y hy => by
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖y - Y‖ < R_c := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    calc ‖y‖ = ‖Y + (y - Y)‖ := by abel_nf
      _ ≤ ‖Y‖ + ‖y - Y‖ := norm_add_le _ _
      _ < r_W + R_c := by linarith
  have hφ_cont : Continuous (fun Y => φM Y A) :=
    (phiWeight_contDiff M₀ (n := 0)).continuous.comp
      (continuous_uncurry_left_t (continuous_coreBallMass_prod P hτ hbθ g_s R_c) A)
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
  have hpt_trunc : ∀ Y : Vec3,
      χ_W Y * φM Y A = χ_W Y * phiWeight M₀ (volRc⁻¹ * ∫ y in Metric.ball Y R_c, d_trunc y) := fun Y => by
    by_cases hY : ‖Y‖ ≤ r_W
    · congr 1
      unfold φM coreWeight coreBallMass
      congr 2
      exact setIntegral_congr_fun measurableSet_ball fun y hy =>
        (Set.indicator_of_mem (hball_sub_big Y hY hy) d_raw).symm
    · dsimp only [χ_W]; rw [coreWindow_eq_zero hw (not_le.1 hY).le, zero_mul, zero_mul]
  -- Step 6(a): `8 W_* ≤ coreLocatorMass χ_W φM A`
  have hW_eq_trunc : coreLocatorMass χ_W φM A =
      ∫ Y : Vec3, χ_W Y * phiWeight M₀ (volRc⁻¹ * ∫ y in Metric.ball Y R_c, d_trunc y) := by
    unfold coreLocatorMass
    exact integral_congr_ae (Eventually.of_forall hpt_trunc)
  have h6a : 8 * W_star ≤ coreLocatorMass χ_W φM A := by
    rw [hW_eq_trunc]
    have hW_int' : Integrable (fun Y : Vec3 =>
        χ_W Y * phiWeight M₀ (volRc⁻¹ * ∫ y in Metric.ball Y R_c, d_trunc y)) volume :=
      hW_int.congr (Eventually.of_forall hpt_trunc)
    exact prop_massloc_step6a hRc hRc_eq hVf hC_m hC_sub
      (fun y => by
        dsimp only [d_trunc]; by_cases hy : y ∈ B_big
        · rw [Set.indicator_of_mem hy]; exact (depInd_mem_Icc P τ b_θ g_s y A).1
        · rw [Set.indicator_of_notMem hy])
      hd_trunc_int hC_mass_trunc
      (fun Y => (coreWindow_mem_Icc r_W w Y).1)
      (fun Y hY => coreWindow_eq_one hw (by
        have hlt : ‖Y‖ < R_c / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hY
        linarith))
      hW_int'
  -- Step 6(b): `‖X_c A‖ ≤ R_c + D_C / 2`
  have hw_supp : ∀ Y : Vec3, R_c + D_C / 2 < ‖Y‖ → χ_W Y * φM Y A = 0 := fun Y hY => by
    by_cases hYrW : ‖Y‖ ≤ r_W
    · have hsub : Metric.ball Y R_c ⊆ B_big \ Metric.ball (0 : Vec3) (D_C / 2) := fun y hy => by
        refine ⟨hball_sub_big Y hYrW hy, fun hyB => ?_⟩
        have h1 : ‖y - Y‖ < R_c := by simpa [Metric.mem_ball, dist_eq_norm] using hy
        have h2 : ‖y‖ < D_C / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hyB
        have htri : ‖Y‖ ≤ ‖y‖ + ‖y - Y‖ := by
          have := norm_sub_le y (y - Y); simpa [sub_sub_cancel] using this
        linarith
      have hio_far : IntegrableOn d_raw (B_big \ Metric.ball (0 : Vec3) (D_C / 2)) volume :=
        (hd_cont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Vec3) (r_W + R_c))).mono_set
          (Set.sdiff_subset.trans Metric.ball_subset_closedBall)
      have hint_le : ∫ y in Metric.ball Y R_c, d_raw y ≤ V_flat / 8 :=
        (setIntegral_mono_set hio_far
          (ae_of_all _ fun y => (depInd_mem_Icc P τ b_θ g_s y A).1)
          (Eventually.of_forall hsub)).trans hFar_mass
      have hM_le : coreBallMass P τ b_θ g_s R_c Y A ≤ M₀ := by
        unfold coreBallMass
        calc volRc⁻¹ * ∫ y in Metric.ball Y R_c, d_raw y
            ≤ volRc⁻¹ * (V_flat / 8) := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.2 hvolRc_pos.le)
          _ ≤ V_flat / (4 * volRc) := by
              rw [inv_mul_eq_div, div_div]; exact div_le_div_of_nonneg_left hVf.le (by positivity) (by linarith)
      have hφ0 : φM Y A = 0 := phiWeight_eq_zero hM₀_pos hM_le
      rw [hφ0, mul_zero]
    · dsimp only [χ_W]; rw [coreWindow_eq_zero hw (not_le.1 hYrW).le, zero_mul]
  have h6b : ‖X_c A‖ ≤ R_c + D_C / 2 :=
    prop_massloc_step6b (by linarith) hWs_pos
      (fun Y => mul_nonneg (coreWindow_mem_Icc r_W w Y).1 (coreWeight_range P hτ hbθ hRc Y A).1)
      hW_int hYw_int hw_supp h6a
  -- Step 6(c): `8 M^w_* ≤ levelKappaMass ... (X_c A) A`
  have hM_int : Integrable (fun Y : Vec3 => windowProfile ρ ‖Y - X_c A‖ * depInd P τ_w b g_w Y A) volume := by
    set Bx := Metric.closedBall (X_c A) ρ
    have hcont : Continuous (fun Y : Vec3 => windowProfile ρ ‖Y - X_c A‖ * depInd P τ_w b g_w Y A) :=
      ((windowCutoffVec_contDiff hρ (n := 0)).continuous.comp (continuous_id.sub continuous_const)).mul
        (continuous_uncurry_left_t (continuous_depInd_prod P hτw hb g_w) A)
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
  -- Conclusion: `Ξ₀(A) = 0`
  have hXi0 : concreteMassIndicatorXi0 P τ b_θ g_s R_c M₀ r_W w W_star τ_w b g_w ρ W_star Mw_star A = 0 := by
    have h4 := (prop_SM_step1_cutoffs hWs_pos hMws_pos).2.2.1 h6a h6c
    dsimp only [concreteMassIndicatorXi0]; rw [h4, sub_self]
  exact ⟨h6a, h6b, h6c, hXi0⟩

end BallTruncatedMassLoc

/-! ### 3. Rescaled Electron Wave Function `φ(y') = R_*^{3/2} |ψ(x + R_* y')|` -/

section RescaledElectronWaveFunction

/-- Rescaled real modulus wave function `φ(y') = R_*^{3/2} |ψ(x + R_* y')|` in units of `R_*`
centered at `x` (`sec8_constructive.tex`, Section 11.2). -/
def rescaledAbs {U : Set Vec3} (R_star : ℝ) (x : Vec3) (ψ : ElectronState U) (y' : Vec3) : ℝ :=
  R_star ^ ((3 : ℝ) / 2) * ‖ψ.val (x + R_star • y')‖

/-- Rescaled complex weak gradient `g_φ(y') = R_*^{5/2} (∇|ψ|)(x + R_* y')` of `rescaledAbs`. -/
def rescaledAbsGrad {U : Set Vec3} (R_star : ℝ) (x : Vec3) (ψ : ElectronState U) (y' : Vec3) : Vec3C :=
  (R_star ^ ((5 : ℝ) / 2) : ℝ) • absWeakGrad ψ.val ψ.grad (x + R_star • y')

lemma rescaledAbs_nonneg {U : Set Vec3} {R_star : ℝ} (hR : 0 < R_star) (x : Vec3)
    (ψ : ElectronState U) (y' : Vec3) :
    0 ≤ rescaledAbs R_star x ψ y' :=
  mul_nonneg (Real.rpow_pos_of_pos hR _).le (norm_nonneg _)

/-- Change-of-variables integral identity `∫ y', f (x + R_* • y') = R_*⁻³ ∫ z, f z` on `ℝ³`. -/
lemma integral_comp_add_smul_vec3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R_star : ℝ} (hR : 0 < R_star) (x : Vec3) (f : Vec3 → E) :
    ∫ y' : Vec3, f (x + R_star • y') = (R_star ^ 3)⁻¹ • ∫ z : Vec3, f z := by
  have hsmul := Measure.integral_comp_smul (volume : Measure Vec3) (fun w : Vec3 => f (x + w)) R_star
  rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.2 (pow_pos hR 3)),
    integral_add_left_eq_self f x] at hsmul
  exact hsmul

/-- Weak gradient identity for `y' ↦ (rescaledAbs R_star x ψ y' : ℂ)` on `Set.univ`. -/
theorem hasWeakGradOn_rescaledAbs {U : Set Vec3} {R_star : ℝ} (hR : 0 < R_star) (x : Vec3)
    (ψ : ElectronState U) :
    HasWeakGradOn Set.univ
      (fun y' => (rescaledAbs R_star x ψ y' : ℂ))
      (rescaledAbsGrad R_star x ψ) := by
  have habs := HasWeakGradOn.norm_abs isOpen_univ ψ.hasWeakGrad
  let c32 : ℝ := R_star ^ ((3 : ℝ) / 2)
  let c52 : ℝ := R_star ^ ((5 : ℝ) / 2)
  have hc32_pos : 0 < c32 := Real.rpow_pos_of_pos hR _
  have hc52_eq : c52 = c32 * R_star := by
    dsimp only [c52, c32]
    calc R_star ^ ((5 : ℝ) / 2) = R_star ^ ((3 : ℝ) / 2 + 1) := by congr 1; norm_num
      _ = R_star ^ ((3 : ℝ) / 2) * R_star ^ (1 : ℝ) := Real.rpow_add hR _ _
      _ = R_star ^ ((3 : ℝ) / 2) * R_star := by rw [Real.rpow_one]
  -- Measure scaling map `T(y') = x + R_* • y'`
  let T : Vec3 ≃ₜ Vec3 := (Homeomorph.smulOfNeZero R_star hR.ne').trans (Homeomorph.addLeft x)
  have hT_apply : ∀ y', T y' = x + R_star • y' := fun _ => rfl
  have hT_symm : ∀ z, T.symm z = R_star⁻¹ • (z - x) := fun z => by
    change R_star⁻¹ • (-x + z) = R_star⁻¹ • (z - x)
    rw [neg_add_eq_sub]
  have hT_map : Measure.map T (volume : Measure Vec3) = ENNReal.ofReal (R_star ^ 3)⁻¹ • volume := by
    have hsm : Measure.map (fun y' : Vec3 => R_star • y') (volume : Measure Vec3) =
        ENNReal.ofReal (R_star ^ 3)⁻¹ • volume := by
      ext s hs
      rw [Measure.map_apply (continuous_const_smul R_star).measurable hs]
      have hpre : (fun y' : Vec3 => R_star • y') ⁻¹' s = R_star⁻¹ • s := by
        ext y'; simp [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hR.ne')]
      rw [hpre, Measure.addHaar_smul volume R_star⁻¹ s, finrank_euclideanSpace_fin,
        abs_of_pos (pow_pos (inv_pos.2 hR) 3), inv_pow, Measure.smul_apply, smul_eq_mul]
    have hadd : Measure.map (fun w : Vec3 => x + w) (volume : Measure Vec3) = volume :=
      (measurePreserving_add_left volume x).map_eq
    have hm_add : Measurable (fun w : Vec3 => x + w) := (Homeomorph.addLeft x).continuous.measurable
    have hcomp : (T : Vec3 → Vec3) = (fun w : Vec3 => x + w) ∘ (fun y' : Vec3 => R_star • y') := rfl
    rw [hcomp, ← Measure.map_map hm_add
      (continuous_const_smul R_star).measurable, hsm, Measure.map_smul, hadd]
    exact hm_add.aemeasurable
  have hT_qmp : QuasiMeasurePreserving T volume volume := by
    refine ⟨T.continuous.measurable, ?_⟩
    rw [hT_map]
    exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
  -- MemLp 2 for `rescaledAbs` and `rescaledAbsGrad`
  have hu_mem : MemLp (fun y' => (rescaledAbs R_star x ψ y' : ℂ)) 2 (volume.restrict Set.univ) := by
    rw [Measure.restrict_univ]
    have hbase : MemLp (fun z => (‖ψ.val z‖ : ℂ)) 2 volume := by
      simpa only [Measure.restrict_univ] using habs.1
    have hcomp_meas : AEStronglyMeasurable (fun y' => (‖ψ.val (T y')‖ : ℂ)) volume :=
      hbase.aestronglyMeasurable.comp_quasiMeasurePreserving hT_qmp
    have hcomp_mem : MemLp (fun y' => (‖ψ.val (T y')‖ : ℂ)) 2 volume := by
      rw [memLp_two_iff_integrable_sq_norm hcomp_meas]
      have hint : Integrable (fun z => ‖(‖ψ.val z‖ : ℂ)‖ ^ 2) volume := hbase.norm.integrable_sq
      exact (hint.comp_add_left x).comp_smul hR.ne'
    simpa only [rescaledAbs, Complex.ofReal_mul, hT_apply] using hcomp_mem.const_mul (c32 : ℂ)
  have hg_mem : MemLp (rescaledAbsGrad R_star x ψ) 2 (volume.restrict Set.univ) := by
    rw [Measure.restrict_univ]
    have hbase : MemLp (absWeakGrad ψ.val ψ.grad) 2 volume := by
      have h1 : MemLp (absWeakGrad ψ.val ψ.grad) 2 (volume.restrict Set.univ) := habs.2.1
      rwa [Measure.restrict_univ] at h1
    have hcomp_meas : AEStronglyMeasurable (fun y' => absWeakGrad ψ.val ψ.grad (T y')) volume :=
      hbase.aestronglyMeasurable.comp_quasiMeasurePreserving hT_qmp
    have hcomp_mem : MemLp (fun y' => absWeakGrad ψ.val ψ.grad (T y')) 2 volume := by
      rw [memLp_two_iff_integrable_sq_norm hcomp_meas]
      have hint : Integrable (fun z => ‖absWeakGrad ψ.val ψ.grad z‖ ^ 2) volume := hbase.norm.integrable_sq
      exact (hint.comp_add_left x).comp_smul hR.ne'
    exact hcomp_mem.const_smul c52
  refine ⟨hu_mem, hg_mem, fun η hη_cd hη_cs _ i => ?_⟩
  rw [Measure.restrict_univ]
  let χ : Vec3 → ℝ := fun z => η (R_star⁻¹ • (z - x))
  have hχ_cd : ContDiff ℝ ∞ χ :=
    hη_cd.comp ((contDiff_id.sub contDiff_const).const_smul R_star⁻¹)
  have hχ_cs : HasCompactSupport χ := by
    have hts : tsupport χ = T '' tsupport η := by
      have hpre : Function.support χ = T.symm ⁻¹' Function.support η := by
        ext z; simp [χ, hT_symm]
      rw [tsupport, hpre, ← T.symm.preimage_closure]
      ext z; constructor
      · intro hz; exact ⟨T.symm z, hz, T.apply_symm_apply z⟩
      · rintro ⟨w, hw, rfl⟩; simpa [tsupport] using hw
    rw [HasCompactSupport, hts]
    exact hη_cs.image T.continuous
  have hfd : ∀ z : Vec3, fderiv ℝ χ z (stdBasis i) = R_star⁻¹ * fderiv ℝ η (R_star⁻¹ • (z - x)) (stdBasis i) :=
    fun z => by
      have h1 : HasFDerivAt (fun w : Vec3 => R_star⁻¹ • (w - x))
          (R_star⁻¹ • ContinuousLinearMap.id ℝ Vec3) z :=
        ((hasFDerivAt_id z).sub_const x).const_smul R_star⁻¹
      have h2 := ((hη_cd.differentiable (by simp) _).hasFDerivAt).comp z h1
      have h3 : fderiv ℝ χ z = (fderiv ℝ η (R_star⁻¹ • (z - x))).comp
          (R_star⁻¹ • ContinuousLinearMap.id ℝ Vec3) := h2.fderiv
      rw [h3, ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  have hibp : ∫ z : Vec3, (fderiv ℝ χ z (stdBasis i) : ℂ) * (‖ψ.val z‖ : ℂ) =
      -∫ z : Vec3, (χ z : ℂ) * absWeakGrad ψ.val ψ.grad z i := by
    have h0 := habs.2.2 χ hχ_cd hχ_cs (Set.subset_univ _) i
    rw [Measure.restrict_univ] at h0
    exact h0
  have hL : ∫ y' : Vec3, (fderiv ℝ η y' (stdBasis i) : ℂ) * (rescaledAbs R_star x ψ y' : ℂ) =
      ((R_star ^ 3)⁻¹ * c32 * R_star : ℂ) *
        ∫ z : Vec3, (fderiv ℝ χ z (stdBasis i) : ℂ) * (‖ψ.val z‖ : ℂ) := by
    have hrew : (fun y' : Vec3 => (fderiv ℝ η y' (stdBasis i) : ℂ) * (rescaledAbs R_star x ψ y' : ℂ)) =
        fun y' => (c32 * R_star : ℂ) *
          ((fderiv ℝ χ (x + R_star • y') (stdBasis i) : ℂ) * (‖ψ.val (x + R_star • y')‖ : ℂ)) := by
      funext y'
      rw [hfd (x + R_star • y'), add_sub_cancel_left, inv_smul_smul₀ hR.ne']
      unfold rescaledAbs
      dsimp only [c32]
      push_cast
      have hR_ne : (R_star : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
      field_simp [hR_ne]
    rw [hrew, integral_const_mul,
      integral_comp_add_smul_vec3 hR x (f := fun z => (fderiv ℝ χ z (stdBasis i) : ℂ) * (‖ψ.val z‖ : ℂ)),
      Complex.real_smul]
    push_cast; ring
  have hR_side : ∫ y' : Vec3, (η y' : ℂ) * rescaledAbsGrad R_star x ψ y' i =
      ((R_star ^ 3)⁻¹ * c52 : ℂ) * ∫ z : Vec3, (χ z : ℂ) * absWeakGrad ψ.val ψ.grad z i := by
    have hrew : (fun y' : Vec3 => (η y' : ℂ) * rescaledAbsGrad R_star x ψ y' i) =
        fun y' => (c52 : ℂ) * ((χ (x + R_star • y') : ℂ) * absWeakGrad ψ.val ψ.grad (x + R_star • y') i) := by
      funext y'
      have hχy : χ (x + R_star • y') = η y' := by
        dsimp only [χ]; rw [add_sub_cancel_left, inv_smul_smul₀ hR.ne']
      rw [hχy]
      dsimp only [rescaledAbsGrad, c52]
      simp only [PiLp.smul_apply, Complex.real_smul]; ring
    rw [hrew, integral_const_mul,
      integral_comp_add_smul_vec3 hR x (f := fun z => (χ z : ℂ) * absWeakGrad ψ.val ψ.grad z i),
      Complex.real_smul]
    push_cast; ring
  rw [hL, hR_side, hibp, hc52_eq]
  push_cast; ring

/-- `L²` normalization of `rescaledAbs`: `∫ y', (rescaledAbs R_star x ψ y')² = 1`. -/
theorem integral_sq_rescaledAbs {U : Set Vec3} {R_star : ℝ} (hR : 0 < R_star)
    (x : Vec3) (ψ : ElectronState U) :
    ∫ y' : Vec3, (rescaledAbs R_star x ψ y') ^ 2 = 1 := by
  have hsq : ∀ y' : Vec3, (rescaledAbs R_star x ψ y') ^ 2 = R_star ^ 3 * ‖ψ.val (x + R_star • y')‖ ^ 2 :=
    fun y' => by
      unfold rescaledAbs
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hR.le]
      have h3 : (3 : ℝ) / 2 * (2 : ℕ) = ((3 : ℕ) : ℝ) := by norm_num
      rw [h3, Real.rpow_natCast]
  simp_rw [hsq]
  rw [integral_const_mul,
    integral_comp_add_smul_vec3 hR x (f := fun z => ‖ψ.val z‖ ^ 2), smul_eq_mul,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by simp [ψ.vanish_outside z hz]),
    ψ.norm_sq_eq_one, mul_one, mul_inv_cancel₀ (pow_pos hR 3).ne']

/-- Gradient energy rescaling: `∫ y', ‖rescaledAbsGrad R_star x ψ y'‖² = R_*² ∫ z, ‖∇|ψ|(z)‖²`. -/
theorem integral_sq_rescaledAbsGrad {U : Set Vec3} {R_star : ℝ} (hR : 0 < R_star)
    (x : Vec3) (ψ : ElectronState U) :
    ∫ y' : Vec3, ‖rescaledAbsGrad R_star x ψ y'‖ ^ 2 =
      R_star ^ 2 * ∫ z : Vec3, ‖absWeakGrad ψ.val ψ.grad z‖ ^ 2 := by
  have hsq : ∀ y' : Vec3, ‖rescaledAbsGrad R_star x ψ y'‖ ^ 2 =
      R_star ^ 5 * ‖absWeakGrad ψ.val ψ.grad (x + R_star • y')‖ ^ 2 := fun y' => by
    unfold rescaledAbsGrad
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hR _).le, mul_pow,
      ← Real.rpow_natCast, ← Real.rpow_mul hR.le]
    have h5 : (5 : ℝ) / 2 * (2 : ℕ) = ((5 : ℕ) : ℝ) := by norm_num
    rw [h5, Real.rpow_natCast]
  simp_rw [hsq]
  rw [integral_const_mul,
    integral_comp_add_smul_vec3 hR x (f := fun z => ‖absWeakGrad ψ.val ψ.grad z‖ ^ 2), smul_eq_mul]
  have hpow : R_star ^ 5 * (R_star ^ 3)⁻¹ = R_star ^ 2 := by field_simp [hR.ne']
  rw [← mul_assoc, hpow]

/-- `L¹` norm rescaling: `R_*^{3/2} ∫ y', rescaledAbs R_star x ψ y' = ∫ z, ‖ψ.val z‖`. -/
theorem rpow_mul_integral_rescaledAbs {U : Set Vec3} {R_star : ℝ} (hR : 0 < R_star)
    (x : Vec3) (ψ : ElectronState U) :
    R_star ^ ((3 : ℝ) / 2) * ∫ y' : Vec3, rescaledAbs R_star x ψ y' =
      ∫ z : Vec3, ‖ψ.val z‖ := by
  unfold rescaledAbs
  rw [integral_const_mul,
    integral_comp_add_smul_vec3 hR x (f := fun z => ‖ψ.val z‖), smul_eq_mul]
  have hpow : R_star ^ ((3 : ℝ) / 2) * (R_star ^ ((3 : ℝ) / 2) * (R_star ^ 3)⁻¹) = 1 := by
    have h1 : R_star ^ ((3 : ℝ) / 2) * R_star ^ ((3 : ℝ) / 2) = R_star ^ 3 := by
      rw [← Real.rpow_add hR]
      have h3 : (3 : ℝ) / 2 + 3 / 2 = ((3 : ℕ) : ℝ) := by norm_num
      rw [h3, Real.rpow_natCast]
    calc R_star ^ ((3 : ℝ) / 2) * (R_star ^ ((3 : ℝ) / 2) * (R_star ^ 3)⁻¹)
        = (R_star ^ ((3 : ℝ) / 2) * R_star ^ ((3 : ℝ) / 2)) * (R_star ^ 3)⁻¹ := by ring
      _ = R_star ^ 3 * (R_star ^ 3)⁻¹ := by rw [h1]
      _ = 1 := mul_inv_cancel₀ (pow_pos hR 3).ne'
  calc R_star ^ ((3 : ℝ) / 2) * (R_star ^ ((3 : ℝ) / 2) * ((R_star ^ 3)⁻¹ * ∫ z : Vec3, ‖ψ.val z‖))
      = (R_star ^ ((3 : ℝ) / 2) * (R_star ^ ((3 : ℝ) / 2) * (R_star ^ 3)⁻¹)) *
          ∫ z : Vec3, ‖ψ.val z‖ := by ring
    _ = ∫ z : Vec3, ‖ψ.val z‖ := by rw [hpow, one_mul]

/-- Integrability of `rescaledAbs` when `U` has finite measure (such as `openCube 0 n_e`). -/
lemma integrable_rescaledAbs {U : Set Vec3} (hU_open : IsOpen U) (hU_fin : volume U < ⊤)
    {R_star : ℝ} (hR : 0 < R_star) (x : Vec3) (ψ : ElectronState U) :
    Integrable (rescaledAbs R_star x ψ) volume := by
  have : IsFiniteMeasure (volume.restrict U) := ⟨by rw [Measure.restrict_apply_univ]; exact hU_fin⟩
  have hwg1 : MemLp ψ.val 2 volume := by simpa only [Measure.restrict_univ] using ψ.hasWeakGrad.1
  have h1 : IntegrableOn ψ.val U volume :=
    memLp_one_iff_integrable.1 ((hwg1.mono_measure Measure.restrict_le_self).mono_exponent one_le_two)
  have h1_all : Integrable ψ.val volume := by
    refine ((integrable_indicator_iff hU_open.measurableSet).2 h1).congr (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ U <;> simp [hz, ψ.vanish_outside]
  have hnorm_int : Integrable (fun y' : Vec3 => ‖ψ.val (x + R_star • y')‖) volume :=
    (h1_all.norm.comp_add_left x).comp_smul hR.ne'
  exact hnorm_int.const_mul (R_star ^ ((3 : ℝ) / 2))

/-- Mean-field comparison lower bound `F1 ≤ (1/2) T_grad + l1Phi` for `rescaledAbs`. -/
theorem F1_le_rescaledAbs_energy {U : Set Vec3} (hU_open : IsOpen U) (hU_fin : volume U < ⊤)
    {R_star : ℝ} (hR : 0 < R_star) (x : Vec3) (ψ : ElectronState U) :
    F1 ≤ (1 / 2 : ℝ) * (∫ y' : Vec3, ‖rescaledAbsGrad R_star x ψ y'‖ ^ 2) +
      ∫ y' : Vec3, rescaledAbs R_star x ψ y' := by
  have hwg := hasWeakGradOn_rescaledAbs hR x ψ
  have hint := Complex.ofRealCLM.integrable_comp (integrable_rescaledAbs hU_open hU_fin hR x ψ)
  have hnorm : ∫ y' : Vec3, ‖(rescaledAbs R_star x ψ y' : ℂ)‖ ^ 2 = 1 := by
    have heq : (fun y' : Vec3 => ‖(rescaledAbs R_star x ψ y' : ℂ)‖ ^ 2) =
        fun y' => (rescaledAbs R_star x ψ y') ^ 2 := by
      funext y'; rw [Complex.norm_real, Real.norm_of_nonneg (rescaledAbs_nonneg hR x ψ y')]
    rw [heq]; exact integral_sq_rescaledAbs hR x ψ
  have hbdd : BddBelow { E : ℝ | ∃ (u : Vec3 → ℂ) (g : Vec3 → Vec3C),
      HasWeakGradOn Set.univ u g ∧ Integrable u volume ∧
      (∫ y' : Vec3, ‖u y'‖ ^ 2 = 1) ∧ E = pfCompEnergy 1 1 u g } := by
    refine ⟨0, ?_⟩
    rintro E ⟨u, g, _, _, _, rfl⟩
    unfold pfCompEnergy
    exact add_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))
      (mul_nonneg zero_le_one (integral_nonneg fun _ => norm_nonneg _))
  have hmem : pfCompEnergy 1 1 (fun y' => (rescaledAbs R_star x ψ y' : ℂ))
      (rescaledAbsGrad R_star x ψ) ∈ { E : ℝ | ∃ (u : Vec3 → ℂ) (g : Vec3 → Vec3C),
        HasWeakGradOn Set.univ u g ∧ Integrable u volume ∧
        (∫ y' : Vec3, ‖u y'‖ ^ 2 = 1) ∧ E = pfCompEnergy 1 1 u g } :=
    ⟨_, _, hwg, hint, hnorm, rfl⟩
  have hle : F1 ≤ pfCompEnergy 1 1 (fun y' => (rescaledAbs R_star x ψ y' : ℂ))
      (rescaledAbsGrad R_star x ψ) := csInf_le hbdd hmem
  refine hle.trans_eq ?_
  unfold pfCompEnergy
  have h1 : (fun y' : Vec3 => ‖(rescaledAbs R_star x ψ y' : ℂ)‖) = rescaledAbs R_star x ψ := by
    funext y'; rw [Complex.norm_real, Real.norm_of_nonneg (rescaledAbs_nonneg hR x ψ y')]
  rw [h1, one_mul]

/-- Support localization (Step 1 of `prop:massloc`): if `ψ : ElectronState (openCube 0 n_e)`,
`x ∈ closedCenteredCube n_e`, and `n_e / R_star ≤ K_e_bar`, then `rescaledAbs R_star x ψ y' = 0`
whenever `y' ∉ closedCenteredCube (2 * K_e_bar)` (in fact whenever `∃ i, K_e_bar ≤ |y' i|`). -/
lemma rescaledAbs_eq_zero_outside {n_e R_star K_e_bar : ℝ} (hR : 0 < R_star)
    (hne_le : n_e / R_star ≤ K_e_bar) {x : Vec3} (hx : x ∈ closedCenteredCube n_e)
    (ψ : ElectronState (openCube (0 : Vec3) n_e)) {y' : Vec3}
    (hy' : ∃ i : Fin 3, K_e_bar ≤ |y' i|) :
    rescaledAbs R_star x ψ y' = 0 := by
  rcases hy' with ⟨i, hi⟩
  have hnot : x + R_star • y' ∉ openCube (0 : Vec3) n_e := by
    intro hmem
    have hxi : |x i| ≤ n_e / 2 := abs_le.2 ⟨by linarith [((mem_closedCenteredCube_iff.1 hx) i).1],
      ((mem_closedCenteredCube_iff.1 hx) i).2⟩
    have hmi := hmem i
    simp only [PiLp.zero_apply, zero_sub, zero_add, Set.mem_Ioo, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul] at hmi
    have hab : |x i + R_star * y' i| < n_e / 2 := abs_lt.2 hmi
    have hRyi : R_star * |y' i| ≤ |x i + R_star * y' i| + |x i| := by
      have h1 : |R_star * y' i| = R_star * |y' i| := by rw [abs_mul, abs_of_pos hR]
      calc R_star * |y' i| = |R_star * y' i| := h1.symm
        _ = |(x i + R_star * y' i) - x i| := by congr 1; ring
        _ ≤ |x i + R_star * y' i| + |x i| := abs_sub _ _
    have hne : n_e ≤ R_star * K_e_bar := by linarith [(div_le_iff₀ hR).1 hne_le]
    have hRK : R_star * K_e_bar ≤ R_star * |y' i| := mul_le_mul_of_nonneg_left hi hR.le
    linarith
  unfold rescaledAbs
  rw [ψ.vanish_outside _ hnot, norm_zero, mul_zero]

end RescaledElectronWaveFunction

/-! ### 4. Lattice-Shift Averaging, Block Deficits, and Pointwise Torus `prop:massloc` -/

section TorusBlockDeficitAvg

/-- Base block-box integer corner `n₀(k_e, k_p, s) = (-(k_e + k_p + 1) s, ...)`. -/
def torusBaseCorner (k_e k_p s : ℕ) : Fin 3 → ℤ :=
  fun _ => -(((k_e + k_p + 1) * s : ℕ) : ℤ)

/-- Exact center-box characterization: shifting `blockBox (torusBaseCorner k_e k_p s) 0 m s` by
`originCubeCenter s` yields the symmetric open cube `openCube 0 (m * s)` for `m = 2 k_e + 2 k_p + 1`. -/
lemma mem_openCube_iff_sub_originCubeCenter_mem_blockBox {k_e k_p s : ℕ} (c : Vec3) :
    c ∈ openCube (0 : Vec3) (((2 * k_e + 2 * k_p + 1) * s : ℕ) : ℝ) ↔
      c - originCubeCenter (s : ℝ) ∈ blockBox (torusBaseCorner k_e k_p s) 0 (2 * k_e + 2 * k_p + 1) s := by
  simp only [openCube, openCubeD, blockBox, openBox, originCubeCenter, torusBaseCorner,
    Set.mem_ofPred_eq, Set.mem_Ioo, PiLp.zero_apply, PiLp.sub_apply,
    zero_sub, zero_add, add_zero]
  refine forall_congr' fun i => ?_
  push_cast
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Tile-to-integral identity on `uniformCubeMeasure s`: averaging a block-corner sum over
`τ ∈ (0, s)³` converts it to `s⁻³` times the Lebesgue integral over `blockBox n₀ 0 m s`. -/
lemma lintegral_sum_blkCorner_uniformCubeMeasure {m s : ℕ} (hs : 0 < s)
    (n₀ : Fin 3 → ℤ) {f : Vec3 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ τ, (∑ k : Fin 3 → Fin m, f (blkCorner n₀ τ s k)) ∂uniformCubeMeasure (s : ℝ) =
      (ENNReal.ofReal ((s : ℝ) ^ 3))⁻¹ * ∫⁻ a₀ in blockBox n₀ 0 m s, f a₀ ∂volume := by
  have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  unfold uniformCubeMeasure
  rw [lintegral_smul_measure, smul_eq_mul]
  congr 1
  rw [lintegral_finsetSum Finset.univ (f := fun k τ => f (blkCorner n₀ τ s k)) fun k _ =>
    hf.comp (by
      have hrew : (fun τ : Vec3 => blkCorner n₀ τ s k) = fun τ => blkCorner n₀ 0 s k + τ :=
        funext fun τ => blkCorner_add_shift n₀ τ s k
      rw [hrew]
      exact (Homeomorph.addLeft (blkCorner n₀ 0 s k)).continuous.measurable)]
  have hterm : ∀ k : Fin 3 → Fin m,
      ∫⁻ τ in openOriginCube (s : ℝ), f (blkCorner n₀ τ s k) ∂volume =
        ∫⁻ a₀ in blkCube n₀ 0 s k, f a₀ ∂volume := fun k => by
    have hpre : (fun τ : Vec3 => blkCorner n₀ 0 s k + τ) ⁻¹' blkCube n₀ 0 s k =
        openOriginCube (s : ℝ) := by
      ext τ
      rw [Set.mem_preimage, blkCube_eq_openBox]
      simp only [openOriginCube, openBox, Set.mem_ofPred_eq, Set.mem_Ioo, PiLp.add_apply]
      refine forall_congr' fun i => ?_
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have hmp : MeasurePreserving (fun τ : Vec3 => blkCorner n₀ 0 s k + τ)
        (volume.restrict (openOriginCube (s : ℝ))) (volume.restrict (blkCube n₀ 0 s k)) := by
      rw [← hpre]
      exact (measurePreserving_add_left (volume : Measure Vec3) (blkCorner n₀ 0 s k)).restrict_preimage
        (isOpen_blkCube n₀ 0 s k).measurableSet
    have heq := hmp.lintegral_comp hf
    have hrew : (fun τ : Vec3 => f (blkCorner n₀ τ s k)) = fun τ => f (blkCorner n₀ 0 s k + τ) :=
      funext fun τ => congrArg f (blkCorner_add_shift n₀ τ s k)
    rw [hrew]; exact heq
  simp_rw [hterm]
  have hbi_eq : ∫⁻ a₀ in ⋃ k ∈ (Finset.univ : Finset (Fin 3 → Fin m)), blkCube n₀ 0 s k, f a₀ ∂volume =
      ∑ k : Fin 3 → Fin m, ∫⁻ a₀ in blkCube n₀ 0 s k, f a₀ ∂volume :=
    lintegral_biUnion_finset (μ := volume) (f := f) (s := Finset.univ) (t := blkCube n₀ 0 s)
      (blkCube_pairwiseDisjoint n₀ 0 s) (fun k _ => (isOpen_blkCube n₀ 0 s k).measurableSet)
  rw [← hbi_eq]
  have hbi : (⋃ k ∈ (Finset.univ : Finset (Fin 3 → Fin m)), blkCube n₀ 0 s k) =
      ⋃ k : Fin 3 → Fin m, blkCube n₀ 0 s k := by ext x; simp
  rw [hbi, Measure.restrict_congr_set (blockBox_ae_eq_biUnion_blkCube hs n₀ 0)]

/-- Centered tile-to-integral identity on `uniformCubeMeasure s` for `n₀ = torusBaseCorner k_e k_p s`
and `m = 2 k_e + 2 k_p + 1`: expresses the averaged block sum as an integral over the symmetric
center cube `openCube 0 (m * s)`. -/
lemma lintegral_sum_blkCenter_uniformCubeMeasure {k_e k_p s : ℕ} (hs : 0 < s)
    {g : Vec3 → ℝ≥0∞} (hg : Measurable g) :
    let m := 2 * k_e + 2 * k_p + 1
    let n₀ := torusBaseCorner k_e k_p s
    ∫⁻ τ, (∑ k : Fin 3 → Fin m, g (blockCenter (blkCorner n₀ τ s k) s)) ∂uniformCubeMeasure (s : ℝ) =
      (ENNReal.ofReal ((s : ℝ) ^ 3))⁻¹ *
        ∫⁻ c in openCube (0 : Vec3) ((m * s : ℕ) : ℝ), g c ∂volume := by
  intro m n₀
  have hbc : ∀ a₀ : Vec3, blockCenter a₀ s = a₀ + originCubeCenter (s : ℝ) := fun a₀ => by
    ext i; simp [blockCenter, originCubeCenter]
  have hf_meas : Measurable (fun a₀ : Vec3 => g (a₀ + originCubeCenter (s : ℝ))) :=
    hg.comp (continuous_id.add continuous_const).measurable
  have h1 := lintegral_sum_blkCorner_uniformCubeMeasure (m := m) hs n₀ hf_meas
  simp_rw [← hbc] at h1
  rw [h1]
  congr 1
  have hpre : (fun a₀ : Vec3 => a₀ + originCubeCenter (s : ℝ)) ⁻¹'
      openCube (0 : Vec3) ((m * s : ℕ) : ℝ) = blockBox n₀ 0 m s := by
    ext a₀
    rw [Set.mem_preimage, mem_openCube_iff_sub_originCubeCenter_mem_blockBox, add_sub_cancel_right]
  have hmp : MeasurePreserving (fun a₀ : Vec3 => a₀ + originCubeCenter (s : ℝ))
      (volume.restrict (blockBox n₀ 0 m s))
      (volume.restrict (openCube (0 : Vec3) ((m * s : ℕ) : ℝ))) := by
    rw [← hpre]
    exact (measurePreserving_add_right (volume : Measure Vec3) (originCubeCenter (s : ℝ))).restrict_preimage
      (measurableSet_openCube _ _)
  exact hmp.lintegral_comp hg

/-- Continuity of the center-indexed projected torus block field mass
`c ↦ torusBlockFieldMass L τ₀ (c - originCubeCenter s) s hs q`. -/
lemma continuous_torusBlockFieldMass_center (L : ℕ) (τ₀ : Vec3) {s : ℕ} (hs : 0 < (s : ℝ))
    (q : EuclideanSpace ℝ (SincIdx L)) :
    Continuous (fun c : Vec3 => torusBlockFieldMass L τ₀ (c - originCubeCenter (s : ℝ)) s hs q) := by
  rw [continuous_iff_continuousAt]
  intro c₀
  let R_big : ℝ := ‖c₀‖ + 1 + Real.sqrt 3 * ((s : ℝ) / 2) + 1
  let n'_big : ℝ := 2 + 2 * R_big
  have hR_pos : 0 < R_big := by dsimp only [R_big]; positivity
  have hn'_pos : 0 < n'_big := by dsimp only [n'_big]; linarith
  let A_big : RealFieldL2 :=
    cubeTranslateCLM n'_big hn'_pos R_big (0 : Vec3) (torusFieldCont L τ₀ n'_big q)
  have h0_mem : (0 : Vec3) ∈ closedCenteredCube (2 : ℝ) := by
    rw [mem_closedCenteredCube_iff]; intro i; simp
  have hcont : ContinuousAt (fun c : Vec3 => (PartII.blockDivFreeProj (s : ℝ) hs).blockEnergy c A_big) c₀ :=
    ((PartII.blockDivFreeProj (s : ℝ) hs).continuous_blockEnergy_center A_big).continuousAt
  refine hcont.congr ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with c hc
  have hc_norm : ‖c‖ ≤ ‖c₀‖ + 1 := by
    have hd : ‖c - c₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hc
    calc ‖c‖ = ‖(c - c₀) + c₀‖ := by abel_nf
      _ ≤ ‖c - c₀‖ + ‖c₀‖ := norm_add_le _ _
      _ ≤ ‖c₀‖ + 1 := by linarith
  have hzR : ‖c‖ + Real.sqrt 3 * ((s : ℝ) / 2) ≤ R_big := by dsimp only [R_big]; linarith
  have heq := blockDivFreeProj_blockEnergy_cubeTranslateCLM_torus hn'_pos
    (show (2 : ℝ) + 2 * R_big ≤ n'_big from le_rfl) hs L τ₀ q h0_mem hzR
  simpa only [zero_add] using heq

/-- Continuity of the center-indexed electron block mass `c ↦ electronMass (openCube c s) ψ.val`. -/
lemma continuous_electronMass_openCube {U : Set Vec3} {s : ℕ} (ψ : ElectronState U) :
    Continuous (fun c : Vec3 => electronMass (openCube c (s : ℝ)) ψ.val) := by
  have hsq_int : Integrable (fun z : Vec3 => ‖ψ.val z‖ ^ 2) volume := by
    have h1 : MemLp ψ.val 2 volume := by simpa only [Measure.restrict_univ] using ψ.hasWeakGrad.1
    exact h1.norm.integrable_sq
  have hrew : (fun c : Vec3 => electronMass (openCube c (s : ℝ)) ψ.val) =
      fun c => ∫ z in closedCube c (s : ℝ), ‖ψ.val z‖ ^ 2 := by
    funext c
    unfold electronMass
    exact (setIntegral_closedCube_eq_openCube c (Nat.cast_nonneg s) _).symm
  rw [hrew]
  exact continuous_setIntegral_closedCube (Nat.cast_nonneg s) hsq_int

/-- Active-block count bound (`appC_core.tex`, Step c2): for `n_e = 2 k_e s`, `m = 2 k_e + 2 k_p + 1`,
`n₀ = torusBaseCorner k_e k_p s`, and `τ ∈ (0, s)³`, at most `(2 k_e + 1)³ ≤ ((n_e + 2 s) / s)³`
blocks `blkCube n₀ τ s k` intersect `openCube 0 n_e`. -/
lemma card_active_blocks_le {k_e k_p s : ℕ} (hs : 0 < s) {τ : Vec3}
    (hτ : τ ∈ openOriginCube (s : ℝ)) {u_b : ℝ}
    {u' x : (Fin 3 → Fin (2 * k_e + 2 * k_p + 1)) → ℝ}
    (hact : ∀ k, 0 < x k →
      (blkCube (torusBaseCorner k_e k_p s) τ s k ∩
        openCube (0 : Vec3) (((2 * k_e * s : ℕ) : ℝ))).Nonempty) :
    (((Finset.univ : Finset (Fin 3 → Fin (2 * k_e + 2 * k_p + 1))).filter
        fun k => u_b < u' k ∧ 0 < x k).card : ℝ) ≤
      ((((2 * k_e * s : ℕ) : ℝ) + 2 * (s : ℝ)) / (s : ℝ)) ^ 3 := by
  let m : ℕ := 2 * k_e + 2 * k_p + 1
  have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  let S1 : Finset (Fin m) := Finset.univ.filter fun j : Fin m => k_p ≤ (j : ℕ) ∧ (j : ℕ) ≤ 2 * k_e + k_p
  let S3 : Finset (Fin 3 → Fin m) := Fintype.piFinset fun _ : Fin 3 => S1
  have hsub : (Finset.univ.filter fun k : Fin 3 → Fin m => u_b < u' k ∧ 0 < x k) ⊆ S3 := by
    intro k hk
    have hxpos : 0 < x k := (Finset.mem_filter.1 hk).2.2
    obtain ⟨y, hy_blk, hy_ne⟩ := hact k hxpos
    rw [blkCube_eq_openBox] at hy_blk
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · have h1 : (y i) < blkCorner (torusBaseCorner k_e k_p s) τ s k i + (s : ℝ) := (hy_blk i).2
      have h2 : -(((2 * k_e * s : ℕ) : ℝ) / 2) < y i := by
        simpa [openCube, openCubeD, openBox] using (hy_ne i).1
      have hτi : τ i < (s : ℝ) := (hτ i).2
      have hne_eq : (((2 * k_e * s : ℕ) : ℝ) / 2) = (k_e : ℝ) * (s : ℝ) := by push_cast; ring
      have hcorner : blkCorner (torusBaseCorner k_e k_p s) τ s k i =
          -(((k_e : ℝ) + (k_p : ℝ) + 1) * (s : ℝ)) + ((k i : ℕ) : ℝ) * (s : ℝ) + τ i := by
        simp [blkCorner, torusBaseCorner]
      have hmul : ((k_p : ℝ) - 1) * (s : ℝ) < ((k i : ℕ) : ℝ) * (s : ℝ) := by linarith
      have hlt : (k_p : ℝ) - 1 < ((k i : ℕ) : ℝ) := lt_of_mul_lt_mul_right hmul hs0.le
      have hlt_int : (k_p : ℤ) - 1 < ((k i : ℕ) : ℤ) := by exact_mod_cast hlt
      omega
    · have h1 : blkCorner (torusBaseCorner k_e k_p s) τ s k i < y i := (hy_blk i).1
      have h2 : y i < (((2 * k_e * s : ℕ) : ℝ) / 2) := by
        simpa [openCube, openCubeD, openBox] using (hy_ne i).2
      have hτi : 0 < τ i := (hτ i).1
      have hne_eq : (((2 * k_e * s : ℕ) : ℝ) / 2) = (k_e : ℝ) * (s : ℝ) := by push_cast; ring
      have hcorner : blkCorner (torusBaseCorner k_e k_p s) τ s k i =
          -(((k_e : ℝ) + (k_p : ℝ) + 1) * (s : ℝ)) + ((k i : ℕ) : ℝ) * (s : ℝ) + τ i := by
        simp [blkCorner, torusBaseCorner]
      have hmul : ((k i : ℕ) : ℝ) * (s : ℝ) < (2 * (k_e : ℝ) + (k_p : ℝ) + 1) * (s : ℝ) := by linarith
      have hlt : ((k i : ℕ) : ℝ) < 2 * (k_e : ℝ) + (k_p : ℝ) + 1 := lt_of_mul_lt_mul_right hmul hs0.le
      have hlt_nat : (k i : ℕ) < 2 * k_e + k_p + 1 := by exact_mod_cast hlt
      omega
  have hcard1 : S1.card ≤ 2 * k_e + 1 := by
    have hinj : (S1.image (fun j : Fin m => (j : ℕ))) ⊆ Finset.Icc k_p (2 * k_e + k_p) := by
      intro n hn
      rcases Finset.mem_image.1 hn with ⟨j, hj, rfl⟩
      exact Finset.mem_Icc.2 (Finset.mem_filter.1 hj).2
    have heq_card : (S1.image (fun j : Fin m => (j : ℕ))).card = S1.card :=
      Finset.card_image_of_injective _ Fin.val_injective
    calc S1.card = (S1.image (fun j : Fin m => (j : ℕ))).card := heq_card.symm
      _ ≤ (Finset.Icc k_p (2 * k_e + k_p)).card := Finset.card_le_card hinj
      _ = 2 * k_e + 1 := by rw [Nat.card_Icc]; omega
  have hcard3 : S3.card ≤ (2 * k_e + 1) ^ 3 := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact Nat.pow_le_pow_left hcard1 3
  have hcard_le : ((Finset.univ.filter fun k : Fin 3 → Fin m => u_b < u' k ∧ 0 < x k).card : ℝ) ≤
      ((2 * k_e + 1 : ℕ) : ℝ) ^ 3 := by
    exact_mod_cast (Finset.card_le_card hsub).trans hcard3
  have hdiv_eq : (((2 * k_e * s : ℕ) : ℝ) + 2 * (s : ℝ)) / (s : ℝ) = 2 * (k_e : ℝ) + 2 := by
    push_cast; field_simp [hs0.ne']
  rw [hdiv_eq]
  refine hcard_le.trans (pow_le_pow_left₀ (by positivity) ?_ 3)
  push_cast; linarith

/-- Exact mean-field scaling identity `c / R_*² = β_MF * R_*^{3/2}` for `ConcreteDesign`. -/
lemma design_hscale {α κ : ℝ} (D : ConcreteDesign α κ) {lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    kinCoeff lam / (D.R_star lam) ^ 2 =
      ((Real.pi / 6) * Real.sqrt (4 * Real.pi * α) * Real.sqrt (kinCoeff lam)) *
        (D.R_star lam) ^ ((3 : ℝ) / 2) := by
  set ℓ := locLen α lam
  have hℓ0 : 0 < ℓ := locLen_pos hα hlam
  have hpi : 0 < Real.pi := Real.pi_pos
  have haBar : 0 < aBar α := aBar_pos hα
  have hc_eq : kinCoeff lam = aBar α * ℓ ^ (7 : ℝ) := (aBar_mul_locLen_pow_seven hα hlam).symm
  have hsqrt_c : Real.sqrt (4 * Real.pi * α) * Real.sqrt (kinCoeff lam) =
      aBar α * ℓ ^ ((7 : ℝ) / 2) := by
    have h4 : 4 * Real.pi * α = aBar α := rfl
    rw [h4, hc_eq, Real.sqrt_mul haBar.le, ← mul_assoc, Real.mul_self_sqrt haBar.le,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hℓ0.le]
    norm_num
  have hks_pos : 0 < designKappaStar := designKappaStar_pos
  have hks_sq : designKappaStar ^ 2 = (6 / Real.pi) ^ ((4 : ℝ) / 7) := by
    unfold designKappaStar; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hks_32 : designKappaStar ^ ((3 : ℝ) / 2) = (6 / Real.pi) ^ ((3 : ℝ) / 7) := by
    unfold designKappaStar; rw [← Real.rpow_mul (by positivity)]; norm_num
  have hR_32 : (D.R_star lam) ^ ((3 : ℝ) / 2) = (6 / Real.pi) ^ ((3 : ℝ) / 7) * ℓ ^ ((3 : ℝ) / 2) := by
    unfold ConcreteDesign.R_star
    rw [Real.mul_rpow hks_pos.le hℓ0.le, hks_32]
  have hpi_comb : (Real.pi / 6) * (6 / Real.pi) ^ ((3 : ℝ) / 7) = ((6 / Real.pi) ^ ((4 : ℝ) / 7))⁻¹ := by
    have h1 : Real.pi / 6 = (6 / Real.pi) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, inv_div]
    rw [h1, ← Real.rpow_add (by positivity), ← Real.rpow_neg (by positivity)]
    norm_num
  have hℓ_lhs : ℓ ^ (7 : ℝ) / ℓ ^ 2 = ℓ ^ (5 : ℝ) := by
    rw [← Real.rpow_natCast ℓ 2, ← Real.rpow_sub hℓ0]; norm_num
  have hℓ_rhs : ℓ ^ ((7 : ℝ) / 2) * ℓ ^ ((3 : ℝ) / 2) = ℓ ^ (5 : ℝ) := by
    rw [← Real.rpow_add hℓ0]; norm_num
  rw [hR_32, mul_assoc (Real.pi / 6), hsqrt_c]
  calc kinCoeff lam / (D.R_star lam) ^ 2
      = (aBar α * ℓ ^ (7 : ℝ)) / ((6 / Real.pi) ^ ((4 : ℝ) / 7) * ℓ ^ 2) := by
          unfold ConcreteDesign.R_star; rw [hc_eq, mul_pow, hks_sq]
    _ = ((6 / Real.pi) ^ ((4 : ℝ) / 7))⁻¹ * aBar α * (ℓ ^ (7 : ℝ) / ℓ ^ 2) := by ring
    _ = ((Real.pi / 6) * (6 / Real.pi) ^ ((3 : ℝ) / 7)) * aBar α * (ℓ ^ ((7 : ℝ) / 2) * ℓ ^ ((3 : ℝ) / 2)) := by
          rw [hpi_comb, hℓ_lhs, hℓ_rhs]
    _ = (Real.pi / 6) * (aBar α * ℓ ^ ((7 : ℝ) / 2)) * ((6 / Real.pi) ^ ((3 : ℝ) / 7) * ℓ ^ ((3 : ℝ) / 2)) := by
          ring

/-- Elementary upper bound `satInv τ y ≤ 2 y` on `0 ≤ y ≤ τ / 2`. -/
lemma satInv_le_two_mul {τ y : ℝ} (hτ : 0 < τ) (hy0 : 0 ≤ y) (hy : y ≤ τ / 2) :
    satInv τ y ≤ 2 * y := by
  set t : ℝ := y / τ
  have ht0 : 0 ≤ t := div_nonneg hy0 hτ.le
  have ht_half : t ≤ 1 / 2 := by
    rw [div_le_iff₀ hτ]; linarith
  have h1mt : (1 / 2 : ℝ) ≤ 1 - t := by linarith
  have h1mt_pos : 0 < 1 - t := by linarith
  have hlog : -Real.log (1 - t) ≤ 2 * t := by
    have h1 : -Real.log (1 - t) = Real.log ((1 - t)⁻¹) := (Real.log_inv (1 - t)).symm
    have h2 : Real.log ((1 - t)⁻¹) ≤ (1 - t)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.2 h1mt_pos)
    have h3 : (1 - t)⁻¹ - 1 = t / (1 - t) := by field_simp [h1mt_pos.ne']; ring
    have h4 : t / (1 - t) ≤ 2 * t := by
      rw [div_le_iff₀ h1mt_pos]; nlinarith
    linarith
  unfold satInv
  calc -τ * Real.log (1 - t) = τ * (-Real.log (1 - t)) := by ring
    _ ≤ τ * (2 * t) := mul_le_mul_of_nonneg_left hlog hτ.le
    _ = 2 * y := by dsimp only [t]; field_simp [hτ.ne']

/-- Explicit threshold bounds for `ϑ = ϑ' = f_+ = 1/4` and `ρ_* ≥ 8`:
`(9/16) g_s |Q| ≤ u'_s ≤ u_s ≤ (8/3) g_s |Q|`. -/
lemma coreThreshold_concrete_bounds {volQ ρ_star g_s : ℝ}
    (hvol : 0 < volQ) (hρ : 8 ≤ ρ_star) (hg : 0 < g_s) :
    volQ * ((9 / 16 : ℝ) * g_s) ≤ coreThresholdLow volQ (ρ_star * g_s) (1 / 4) (1 / 4) g_s ∧
    coreThresholdLow volQ (ρ_star * g_s) (1 / 4) (1 / 4) g_s ≤
      coreThresholdHigh volQ (ρ_star * g_s) (1 / 4) g_s ∧
    coreThresholdHigh volQ (ρ_star * g_s) (1 / 4) g_s ≤ volQ * ((8 / 3 : ℝ) * g_s) := by
  have hτ : 0 < ρ_star * g_s := by nlinarith
  have h916 : (1 - (1 / 4 : ℝ)) * (1 - (1 / 4 : ℝ)) * g_s = (9 / 16 : ℝ) * g_s := by ring
  have h43 : g_s / (1 - (1 / 4 : ℝ)) = (4 / 3 : ℝ) * g_s := by ring
  refine ⟨?_, ?_, ?_⟩
  · have h1 := coreThresholdLow_div_volQ_ge (volQ := volQ) (τ := ρ_star * g_s) (ϑ := 1 / 4)
      (ϑ' := 1 / 4) (g_s := g_s) hvol hτ (by rw [h916]; nlinarith)
    rw [h916, le_div_iff₀ hvol, mul_comm] at h1
    exact h1
  · unfold coreThresholdLow coreThresholdHigh
    refine mul_le_mul_of_nonneg_left ?_ hvol.le
    rw [h916, h43]
    unfold satInv
    have hle : (9 / 16 : ℝ) * g_s ≤ (4 / 3 : ℝ) * g_s := by linarith
    have hpos : 0 < 1 - ((4 / 3 : ℝ) * g_s) / (ρ_star * g_s) := by
      have : ((4 / 3 : ℝ) * g_s) / (ρ_star * g_s) ≤ 1 / 6 := by
        rw [div_le_iff₀ hτ]; nlinarith
      linarith
    have hdiv_le : ((9 / 16 : ℝ) * g_s) / (ρ_star * g_s) ≤ ((4 / 3 : ℝ) * g_s) / (ρ_star * g_s) :=
      div_le_div_of_nonneg_right hle hτ.le
    have hlog : Real.log (1 - ((4 / 3 : ℝ) * g_s) / (ρ_star * g_s)) ≤
        Real.log (1 - ((9 / 16 : ℝ) * g_s) / (ρ_star * g_s)) :=
      Real.log_le_log hpos (by linarith)
    nlinarith
  · unfold coreThresholdHigh
    refine mul_le_mul_of_nonneg_left ?_ hvol.le
    rw [h43]
    have hle := satInv_le_two_mul hτ (by positivity : 0 ≤ (4 / 3 : ℝ) * g_s) (by nlinarith)
    linarith

private lemma blockDeficit_eq_zero_of_self {h u_b : ℝ} (hh : 0 < h) (hub : 0 < u_b) :
    blockDeficit h u_b u_b (h ^ 2 / (8 * u_b ^ 2)) = 0 := by
  unfold blockDeficit
  have hx_ne : h ^ 2 / (8 * u_b ^ 2) ≠ 0 := by positivity
  simp only [hx_ne, ↓reduceIte, le_rfl, lowDeficit]
  have hsq : Real.sqrt (h ^ 2 / (8 * u_b ^ 2) * u_b) = h / Real.sqrt (8 * u_b) := by
    have h1 : h ^ 2 / (8 * u_b ^ 2) * u_b = (h / Real.sqrt (8 * u_b)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp [hub.ne']
    rw [h1, Real.sqrt_sq (by positivity)]
  rw [hsq, sub_self, zero_pow two_ne_zero]

private lemma measureReal_inter_of_sdiff_null {A B : Set Vec3}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hnull : volume (A \ B) = 0) :
    volume.real A = volume.real (A ∩ B) := by
  have hvol : volume A = volume (A ∩ B) := by
    have hun : A = (A ∩ B) ∪ (A \ B) := by ext c; by_cases hc : c ∈ B <;> simp
    have hdisj : Disjoint (A ∩ B) (A \ B) := Set.disjoint_left.2 fun _ h1 h2 => h2.2 h1.2
    conv_lhs => rw [hun]
    rw [measure_union hdisj (hA.diff hB), hnull, add_zero]
  rw [Measure.real, Measure.real, hvol]

private lemma torus_sigmaPrime_le_design {α κ : ℝ} (hα : 0 < α) (D : ConcreteDesign α κ)
    {lam s h_tor u'_s γ : ℝ} (hlam : 0 < lam) (hs : 0 < s) (hh0 : 0 ≤ h_tor)
    (hh_hi : h_tor ≤ Real.pi * s ^ 3)
    (hu'_lo : s ^ 3 * ((9 / 16 : ℝ) * D.g_s lam) ≤ u'_s)
    (hγ_ge : (1 / 4 : ℝ) * (aBar α) ^ 2 * locLen α lam ^ (7 : ℝ) ≤ γ) :
    h_tor ^ 2 / (8 * u'_s ^ 2) / γ ≤ designSigmaPrimeBar α D.C_g / (D.R_star lam) ^ 3 := by
  have hCg0 : 0 < D.C_g := lt_of_lt_of_le (designCgLower_pos hα) D.hCg_ge
  have hℓ0 : 0 < locLen α lam := locLen_pos hα hlam
  have hgs0 : 0 < D.g_s lam := by unfold ConcreteDesign.g_s; positivity
  have haBar : 0 < aBar α := aBar_pos hα
  have hks : 0 < designKappaStar := designKappaStar_pos
  have hu'_sq : (s ^ 3 * ((9 / 16 : ℝ) * D.g_s lam)) ^ 2 ≤ u'_s ^ 2 :=
    pow_le_pow_left₀ (by positivity) hu'_lo 2
  have htor_sq : h_tor ^ 2 ≤ (Real.pi * s ^ 3) ^ 2 := pow_le_pow_left₀ hh0 hh_hi 2
  have hstep1 : h_tor ^ 2 / (8 * u'_s ^ 2) / γ ≤
      (Real.pi * s ^ 3) ^ 2 / (8 * (s ^ 3 * ((9 / 16 : ℝ) * D.g_s lam)) ^ 2) /
        ((1 / 4 : ℝ) * (aBar α) ^ 2 * locLen α lam ^ (7 : ℝ)) := by
    refine div_le_div₀ (by positivity) ?_ (by positivity) hγ_ge
    exact div_le_div₀ (by positivity) htor_sq (by positivity) (by linarith)
  refine hstep1.trans_eq ?_
  unfold designSigmaPrimeBar ConcreteDesign.g_s ConcreteDesign.R_star
  have hs3 : s ^ 3 ≠ 0 := (pow_pos hs 3).ne'
  have hℓ_pow : (locLen α lam ^ (-2 : ℝ)) ^ 2 * locLen α lam ^ (7 : ℝ) = locLen α lam ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast (locLen α lam ^ (-2 : ℝ)) 2, ← Real.rpow_mul hℓ0.le,
      ← Real.rpow_add hℓ0, ← Real.rpow_natCast]; norm_num
  have hℓm2 : locLen α lam ^ (-2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hℓ0 _).ne'
  have hℓ7 : locLen α lam ^ (7 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hℓ0 _).ne'
  calc (Real.pi * s ^ 3) ^ 2 / (8 * (s ^ 3 * ((9 / 16 : ℝ) * (D.C_g * locLen α lam ^ (-2 : ℝ)))) ^ 2) /
        ((1 / 4 : ℝ) * (aBar α) ^ 2 * locLen α lam ^ (7 : ℝ))
      = Real.pi ^ 2 / (2 * (aBar α) ^ 2 * ((9 / 16 : ℝ) * D.C_g) ^ 2 *
          ((locLen α lam ^ (-2 : ℝ)) ^ 2 * locLen α lam ^ (7 : ℝ))) := by
        field_simp [hs3, haBar.ne', hCg0.ne', hℓm2, hℓ7]; ring
    _ = Real.pi ^ 2 / (2 * (aBar α) ^ 2 * ((9 / 16 : ℝ) * D.C_g) ^ 2 * locLen α lam ^ (3 : ℕ)) := by
        rw [hℓ_pow]
    _ = designKappaStar ^ 3 * Real.pi ^ 2 / (2 * (aBar α) ^ 2 * ((9 / 16 : ℝ) * D.C_g) ^ 2) /
          (designKappaStar * locLen α lam) ^ 3 := by
        rw [mul_pow]; field_simp [hks.ne', hℓ0.ne', haBar.ne', hCg0.ne']

private lemma torus_cDeltaB_le_design {α κ : ℝ} (hα : 0 < α) (D : ConcreteDesign α κ)
    {lam s h_tor u'_s : ℝ} (hlam : 0 < lam) (hs : 0 < s)
    (hh_lo : (Real.pi / 6) * s ^ 3 ≤ h_tor)
    (hu'_pos : 0 < u'_s) (hu'_hi : u'_s ≤ s ^ 3 * ((8 / 3 : ℝ) * D.g_s lam)) :
    cDeltaB (D.F_en lam) (s ^ 3) h_tor u'_s (D.R_star lam) ≤
      16 * c_F * aBar α * ((8 / 3 : ℝ) * D.C_g) /
        ((Real.pi / 6) ^ 2 * (Real.sqrt 2 - 1) ^ 2 * designKappaStar ^ 3) := by
  have hCg0 : 0 < D.C_g := lt_of_lt_of_le (designCgLower_pos hα) D.hCg_ge
  have hℓ0 : 0 < locLen α lam := locLen_pos hα hlam
  have hgs0 : 0 < D.g_s lam := by unfold ConcreteDesign.g_s; positivity
  have hR0 : 0 < D.R_star lam := mul_pos designKappaStar_pos hℓ0
  have hFen0 : 0 < D.F_en lam := by
    unfold ConcreteDesign.F_en c_F; have := F1_pos; have := aBar_pos hα; have := Real.pi_pos; positivity
  have hsqrt2 : 0 < Real.sqrt 2 - 1 := by
    have : 1 < Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    linarith
  unfold cDeltaB
  have hstep : 2 * D.F_en lam * s ^ 3 /
        (h_tor ^ 2 / (8 * u'_s) * (Real.sqrt 2 - 1) ^ 2 * (D.R_star lam) ^ 3) ≤
      2 * D.F_en lam * s ^ 3 /
        (((Real.pi / 6) * s ^ 3) ^ 2 / (8 * (s ^ 3 * ((8 / 3 : ℝ) * D.g_s lam))) *
          (Real.sqrt 2 - 1) ^ 2 * (D.R_star lam) ^ 3) := by
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have hh_sq : ((Real.pi / 6) * s ^ 3) ^ 2 ≤ h_tor ^ 2 := pow_le_pow_left₀ (by positivity) hh_lo 2
    have hdiv : ((Real.pi / 6) * s ^ 3) ^ 2 / (8 * (s ^ 3 * ((8 / 3 : ℝ) * D.g_s lam))) ≤
        h_tor ^ 2 / (8 * u'_s) := div_le_div₀ (by positivity) hh_sq (by positivity) (by linarith)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)) (pow_nonneg hR0.le 3)
  refine hstep.trans_eq ?_
  unfold ConcreteDesign.F_en ConcreteDesign.g_s ConcreteDesign.R_star
  have hs3 : s ^ 3 ≠ 0 := (pow_pos hs 3).ne'
  have hpi6 : (Real.pi / 6) ^ 2 ≠ 0 := by positivity
  have hks3 : designKappaStar ^ 3 ≠ 0 := (pow_pos designKappaStar_pos 3).ne'
  have hℓ5 : locLen α lam ^ (5 : ℝ) * locLen α lam ^ (-2 : ℝ) = locLen α lam ^ (3 : ℕ) := by
    rw [← Real.rpow_add hℓ0, ← Real.rpow_natCast]; norm_num
  have hℓm2 : locLen α lam ^ (-2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hℓ0 _).ne'
  calc 2 * (c_F * aBar α * locLen α lam ^ (5 : ℝ)) * s ^ 3 /
        (((Real.pi / 6) * s ^ 3) ^ 2 /
          (8 * (s ^ 3 * ((8 / 3 : ℝ) * (D.C_g * locLen α lam ^ (-2 : ℝ))))) *
          (Real.sqrt 2 - 1) ^ 2 * (designKappaStar * locLen α lam) ^ 3)
      = 16 * c_F * aBar α * ((8 / 3 : ℝ) * D.C_g) *
          (locLen α lam ^ (5 : ℝ) * locLen α lam ^ (-2 : ℝ)) /
          ((Real.pi / 6) ^ 2 * (Real.sqrt 2 - 1) ^ 2 * designKappaStar ^ 3 *
            locLen α lam ^ (3 : ℕ)) := by
        rw [mul_pow, mul_pow]
        field_simp [hs3, hpi6, hsqrt2.ne', hks3, (pow_pos hℓ0 3).ne', hℓm2, hCg0.ne']; ring
    _ = 16 * c_F * aBar α * ((8 / 3 : ℝ) * D.C_g) /
          ((Real.pi / 6) ^ 2 * (Real.sqrt 2 - 1) ^ 2 * designKappaStar ^ 3) := by
        rw [hℓ5]; field_simp [(pow_pos hℓ0 3).ne']

private lemma torus_cDeltaA_le_design {α κ : ℝ} (hα : 0 < α) (D : ConcreteDesign α κ)
    {lam s h_tor u_s : ℝ} (hlam : 0 < lam) (hs : 0 < s)
    (hh_lo : (Real.pi / 6) * s ^ 3 ≤ h_tor)
    (hu_hi : u_s ≤ s ^ 3 * ((8 / 3 : ℝ) * D.g_s lam)) :
    cDeltaA (D.F_en lam) (s ^ 3) h_tor u_s (D.R_star lam) ≤
      64 * c_F * aBar α * ((8 / 3 : ℝ) * D.C_g) / ((Real.pi / 6) ^ 2 * designKappaStar ^ 3) := by
  have hCg0 : 0 < D.C_g := lt_of_lt_of_le (designCgLower_pos hα) D.hCg_ge
  have hℓ0 : 0 < locLen α lam := locLen_pos hα hlam
  have hgs0 : 0 < D.g_s lam := by unfold ConcreteDesign.g_s; positivity
  have hR0 : 0 < D.R_star lam := mul_pos designKappaStar_pos hℓ0
  have hFen0 : 0 < D.F_en lam := by
    unfold ConcreteDesign.F_en c_F; have := F1_pos; have := aBar_pos hα; have := Real.pi_pos; positivity
  unfold cDeltaA
  have hstep : 64 * D.F_en lam * u_s * s ^ 3 / (h_tor ^ 2 * (D.R_star lam) ^ 3) ≤
      64 * D.F_en lam * (s ^ 3 * ((8 / 3 : ℝ) * D.g_s lam)) * s ^ 3 /
        (((Real.pi / 6) * s ^ 3) ^ 2 * (D.R_star lam) ^ 3) := by
    refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_hi (by positivity)) (by positivity)
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh_lo 2) (by positivity)
  refine hstep.trans_eq ?_
  unfold ConcreteDesign.F_en ConcreteDesign.g_s ConcreteDesign.R_star
  have hs3 : s ^ 3 ≠ 0 := (pow_pos hs 3).ne'
  have hpi6 : (Real.pi / 6) ^ 2 ≠ 0 := by positivity
  have hks3 : designKappaStar ^ 3 ≠ 0 := (pow_pos designKappaStar_pos 3).ne'
  have hℓ5 : locLen α lam ^ (5 : ℝ) * locLen α lam ^ (-2 : ℝ) = locLen α lam ^ (3 : ℕ) := by
    rw [← Real.rpow_add hℓ0, ← Real.rpow_natCast]; norm_num
  calc 64 * (c_F * aBar α * locLen α lam ^ (5 : ℝ)) *
        (s ^ 3 * ((8 / 3 : ℝ) * (D.C_g * locLen α lam ^ (-2 : ℝ)))) * s ^ 3 /
        (((Real.pi / 6) * s ^ 3) ^ 2 * (designKappaStar * locLen α lam) ^ 3)
      = 64 * c_F * aBar α * ((8 / 3 : ℝ) * D.C_g) *
          (locLen α lam ^ (5 : ℝ) * locLen α lam ^ (-2 : ℝ)) /
          ((Real.pi / 6) ^ 2 * designKappaStar ^ 3 * locLen α lam ^ (3 : ℕ)) := by
        rw [mul_pow, mul_pow]; field_simp [hs3, hpi6, hks3, (pow_pos hℓ0 3).ne']
    _ = 64 * c_F * aBar α * ((8 / 3 : ℝ) * D.C_g) / ((Real.pi / 6) ^ 2 * designKappaStar ^ 3) := by
        rw [hℓ5]; field_simp [(pow_pos hℓ0 3).ne']

private lemma blockHardyDensity_eq_ofReal {h u : ℝ} (hu : 0 < u) :
    blockHardyDensity h u = ENNReal.ofReal (h ^ 2 / (8 * u)) := by
  unfold blockHardyDensity
  rw [← ENNReal.ofReal_inv_of_pos hu, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- **Torus Configuration-Wise Lower Bound & Averaged Bad-Center Volume Extraction**
(`prop:MF(c)` + `lem:avg` on the torus `𝕋_L`):
1. Unconditional lower bound for EVERY `q` and EVERY `ψ : ElectronState (openCube 0 n_e)`:
   `ENNReal.ofReal ((1 - ε₁) * F_en - ceil_bound) ≤ ∫⁻ τ, torusBlockJShift ... τ q ψ ∂uniformCubeMeasure s`.
2. Under the low-energy hypothesis `∫⁻ τ, torusBlockJShift ... τ q ψ ∂ν_tr ≤ ENNReal.ofReal ((1 + t_*) F_en)`,
   yields `E₁ ≤ (1 + 2 t_*) F1` and the exact dimensionless bad-center volume bounds
   `volume.real S_b / R_*³ ≤ C_b * t_*` and `volume.real S_a / R_*³ ≤ C_a * t_*` for any measurable
   sets `S_b, S_a ⊆ openCube 0 (m * s)` meeting the Paper II Section 11 thresholds! -/
theorem torusBlockJShift_lower_and_avg_deficits {α κ : ℝ} (hα : 0 < α)
    (D : ConcreteDesign α κ) {lam : ℝ} (hlam : 0 < lam)
    {L k_p ν : ℕ} (hL : Odd L) (hL4 : 4 ≤ L) (hν : 1 ≤ ν)
    (hnbL : (2 * D.k_e lam + 2 * k_p + 1) * D.s_nat lam ≤ L)
    (hLG : gramThresholdL (D.s_nat lam) ≤ L)
    {η N_b : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hNb : 0 < N_b)
    (q : EuclideanSpace ℝ (SincIdx L)) (ψ : ElectronState (openCube (0 : Vec3) (D.n_e lam))) :
    let s_n := D.s_nat lam
    let hs0 : 0 < (s_n : ℝ) := by
      have : 2 ≤ s_n := le_max_left 2 _
      exact_mod_cast (by omega : 0 < s_n)
    let m := 2 * D.k_e lam + 2 * k_p + 1
    let n₀ := torusBaseCorner (D.k_e lam) k_p s_n
    let e := Real.sqrt (4 * Real.pi * α)
    let γ := (1 - η) * kinCoeff lam * e ^ 2 / 2
    let u_b := N_b / ((ν : ℝ) ^ 2 * e ^ 2)
    let κ₀ := max 0 (1 - 801 * Real.log (2 + (s_n : ℝ)) / (s_n : ℝ))
    let ε₁ := 1 - min (1 - 1 / (ν : ℝ) ^ 2) (Real.sqrt (1 - η) * κ₀)
    let ceil_bound := Real.pi ^ 2 / 2 * (ν : ℝ) ^ 2 * e ^ 2 * (D.n_e lam + 2 * D.s lam) ^ 3 *
      (D.s lam) ^ 3 / N_b
    let ν_tr := uniformCubeMeasure (s_n : ℝ)
    (ENNReal.ofReal ((1 - ε₁) * D.F_en lam - ceil_bound) ≤
      ∫⁻ τ, torusBlockJShift (m := m) hs0 L ν (kinCoeff lam) γ u_b n₀ halfVec τ q ψ ∂ν_tr) ∧
    (∀ (hlow : ∫⁻ τ, torusBlockJShift (m := m) hs0 L ν (kinCoeff lam) γ u_b n₀ halfVec τ q ψ ∂ν_tr ≤
        ENNReal.ofReal ((1 + D.t_star) * D.F_en lam))
      (herr : ε₁ + ceil_bound / D.F_en lam ≤ D.t_star / 4)
      (hη_half : η ≤ 1 / 2)
      (hh_lo : (Real.pi / 6) * (D.s lam) ^ 3 ≤ hardyGapTorus L 0 s_n hs0),
      let u'_s := coreThresholdLow ((D.s lam) ^ 3) (D.τ lam) (1 / 4) (1 / 4) (D.g_s lam)
      let u_s := coreThresholdHigh ((D.s lam) ^ 3) (D.τ lam) (1 / 4) (D.g_s lam)
      let C_a := 64 * c_F * aBar α * ((8 / 3 : ℝ) * D.C_g) /
        ((Real.pi / 6) ^ 2 * designKappaStar ^ 3)
      let C_b := 16 * c_F * aBar α * ((8 / 3 : ℝ) * D.C_g) /
        ((Real.pi / 6) ^ 2 * (Real.sqrt 2 - 1) ^ 2 * designKappaStar ^ 3)
      (∀ x : Vec3,
        (1 / 2 : ℝ) * (∫ y' : Vec3, ‖rescaledAbsGrad (D.R_star lam) x ψ y'‖ ^ 2) +
          (∫ y' : Vec3, rescaledAbs (D.R_star lam) x ψ y') ≤ (1 + 2 * D.t_star) * F1) ∧
      (∀ {S_b : Set Vec3}, MeasurableSet S_b →
        S_b ⊆ openCube (0 : Vec3) ((m * s_n : ℕ) : ℝ) →
        (∀ c ∈ S_b,
          2 * designSigmaPrimeBar α D.C_g / (D.R_star lam) ^ 3 ≤
            electronMass (openCube c (D.s lam)) ψ.val / (D.s lam) ^ 3 ∧
          u'_s ≤ torusBlockFieldMass L halfVec (c - originCubeCenter (D.s lam)) s_n hs0 q) →
        volume.real S_b / (D.R_star lam) ^ 3 ≤ C_b * D.t_star) ∧
      (∀ {S_a : Set Vec3}, MeasurableSet S_a →
        S_a ⊆ openCube (0 : Vec3) ((m * s_n : ℕ) : ℝ) →
        (∀ c ∈ S_a,
          electronMass (openCube c (D.s lam)) ψ.val = 0 ∧
          torusBlockFieldMass L halfVec (c - originCubeCenter (D.s lam)) s_n hs0 q ≤ u_s) →
        volume.real S_a / (D.R_star lam) ^ 3 ≤ C_a * D.t_star)) := by
  intro s_n hs0 m n₀ e γ u_b κ₀ ε₁ ceil_bound ν_tr
  have hs_ge2 : 2 ≤ s_n := le_max_left 2 _
  have hs1 : 1 ≤ s_n := by omega
  have hs_pos_nat : 0 < s_n := by omega
  have hm_pos : 0 < m := by dsimp only [m]; omega
  have hke_pos : 0 < D.k_e lam := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc0 : 0 < kinCoeff lam := kinCoeff_pos hlam
  have he0 : 0 < e := Real.sqrt_pos.2 (by positivity)
  have he_sq : e ^ 2 = aBar α := Real.sq_sqrt (by positivity)
  have hγ0 : 0 < γ := by dsimp only [γ]; have : 0 < 1 - η := sub_pos.2 hη1; positivity
  have hν0 : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast (by omega : 0 < ν)
  have hub0 : 0 < u_b := by dsimp only [u_b]; positivity
  have hR0 : 0 < D.R_star lam := mul_pos designKappaStar_pos (locLen_pos hα hlam)
  have hFen0 : 0 < D.F_en lam := by
    unfold ConcreteDesign.F_en c_F
    have := F1_pos; have := aBar_pos hα; have := Real.pi_pos; have := locLen_pos hα hlam; positivity
  have hF_eq : D.F_en lam = kinCoeff lam * F1 / (D.R_star lam) ^ 2 :=
    (design_F_en_eq_c_F1_div_Rstar_sq hα hlam).symm
  have hscale : kinCoeff lam / (D.R_star lam) ^ 2 =
      ((Real.pi / 6) * e * Real.sqrt (kinCoeff lam)) * (D.R_star lam) ^ ((3 : ℝ) / 2) :=
    design_hscale D hα hlam
  have hU_open : IsOpen (openCube (0 : Vec3) (D.n_e lam)) := isOpen_openCube _ _
  have hU_fin : volume (openCube (0 : Vec3) (D.n_e lam)) < ⊤ := volume_openCube_lt_top _ _
  have hν_ne : (ν : ℝ) ≠ 0 := by exact_mod_cast (by omega : ν ≠ 0)
  -- Fixed reference rescaled norms (independent of `x`, computed at `x = 0`)
  let grad0 : ℝ := ∫ y' : Vec3, ‖rescaledAbsGrad (D.R_star lam) 0 ψ y'‖ ^ 2
  let l1_0 : ℝ := ∫ y' : Vec3, rescaledAbs (D.R_star lam) 0 ψ y'
  let E₁ : ℝ := (1 / 2 : ℝ) * grad0 + l1_0
  have hE1_ge : F1 ≤ E₁ := F1_le_rescaledAbs_energy hU_open hU_fin hR0 0 ψ
  have hgrad_eq : ∀ x : Vec3,
      ∫ y' : Vec3, ‖rescaledAbsGrad (D.R_star lam) x ψ y'‖ ^ 2 = grad0 := fun x => by
    dsimp only [grad0]
    rw [integral_sq_rescaledAbsGrad hR0 x ψ, integral_sq_rescaledAbsGrad hR0 0 ψ]
  have hl1_eq : ∀ x : Vec3,
      ∫ y' : Vec3, rescaledAbs (D.R_star lam) x ψ y' = l1_0 := fun x => by
    dsimp only [l1_0]
    have h1 := rpow_mul_integral_rescaledAbs hR0 x ψ
    have h2 := rpow_mul_integral_rescaledAbs hR0 0 ψ
    exact mul_left_cancel₀ (Real.rpow_pos_of_pos hR0 _).ne' (h1.trans h2.symm)
  have hkin_eq : (kinCoeff lam / 2) * (grad0 / (D.R_star lam) ^ 2) = kineticAbsEnergy (kinCoeff lam) ψ := by
    dsimp only [grad0]
    rw [integral_sq_rescaledAbsGrad hR0 0 ψ]
    unfold kineticAbsEnergy
    have hR2 : (D.R_star lam) ^ 2 ≠ 0 := (pow_pos hR0 2).ne'
    have hrew : (D.R_star lam) ^ 2 * (∫ z : Vec3, ‖absWeakGrad ψ.val ψ.grad z‖ ^ 2) / (D.R_star lam) ^ 2 =
        ∫ z : Vec3, ‖absWeakGrad ψ.val ψ.grad z‖ ^ 2 := by field_simp [hR2]
    rw [hrew]
  have hT_nn : 0 ≤ (kinCoeff lam / 2) * (grad0 / (D.R_star lam) ^ 2) := by
    rw [hkin_eq]; unfold kineticAbsEnergy
    exact mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  have h1mν_nn : (0 : ℝ) ≤ 1 - 1 / (ν : ℝ) ^ 2 := by
    have hν1 : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
    have hsq : (1 : ℝ) ≤ (ν : ℝ) ^ 2 := one_le_pow₀ hν1
    have hdiv : 1 / (ν : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact hsq
    linarith
  have h1mε_nn : 0 ≤ 1 - ε₁ := by
    dsimp only [ε₁]
    have h2 : (0 : ℝ) ≤ Real.sqrt (1 - η) * κ₀ :=
      mul_nonneg (Real.sqrt_nonneg _) (le_max_left 0 _)
    linarith [le_min h1mν_nn h2]
  -- Constant Hardy gap `h_tor := hardyGapTorus L 0 s_n hs0`
  let h_tor : ℝ := hardyGapTorus L 0 s_n hs0
  have hh_eq : ∀ a₀ : Vec3, hardyGapTorus L a₀ s_n hs0 = h_tor := fun a₀ =>
    hardyGapTorus_eq_zero_corner L a₀ s_n hs0
  have hh_nn : 0 ≤ h_tor := hardyGapTorus_nonneg L 0 s_n hs0
  have hh_le_pi : h_tor ≤ Real.pi * (s_n : ℝ) ^ 3 := by
    have h69ii := (paperI_proposition_6_9_ii hL hL4 hm_pos hs1 hnbL hLG n₀ 0).2.2
    have h0 := (h69ii (fun _ => ⟨0, hm_pos⟩)).2
    rwa [hh_eq] at h0
  -- Pointwise assembly for every `τ ∈ openOriginCube s_n` with `∀ k, 0 < u'_Q k`
  have hpt_pos : ∀ (τ : Vec3), τ ∈ openOriginCube (s_n : ℝ) →
      (∀ k : Fin 3 → Fin m, 0 < torusBlockFieldMass L halfVec (blkCorner n₀ τ s_n k) s_n hs0 q) →
      ENNReal.ofReal ((1 - ε₁) * D.F_en lam * (E₁ / F1)) +
        ∑ k : Fin 3 → Fin m, ENNReal.ofReal (blockDeficit h_tor
          (torusBlockFieldMass L halfVec (blkCorner n₀ τ s_n k) s_n hs0 q) u_b
          (γ * (electronMass (blkCube n₀ τ s_n k) ψ.val / (s_n : ℝ) ^ 3))) ≤
        torusBlockJShift (m := m) hs0 L ν (kinCoeff lam) γ u_b n₀ halfVec τ q ψ +
          ENNReal.ofReal ceil_bound := by
    intro τ hτ hu_pos
    have hU_sub : openCube (0 : Vec3) (D.n_e lam) ⊆ blockBox n₀ τ m s_n := by
      have hsub := concentricBox_subset_blockBox (k_e := D.k_e lam) (k_p := k_p) (s := s_n) τ hτ
      exact hsub.1.trans hsub.2
    have h69iii := paperI_proposition_6_9_iii hL hL4 hm_pos hs1 hnbL hLG hν n₀ τ hU_sub
      hc0.le he0.le hη1.le hub0 q ψ
    have hMF_sum : (1 - ε₁) * (((Real.pi / 6) * e * Real.sqrt (kinCoeff lam)) *
          ((D.R_star lam) ^ ((3 : ℝ) / 2) * l1_0)) ≤
        ∑ k : Fin 3 → Fin m, h_tor *
          Real.sqrt (γ * (electronMass (blkCube n₀ τ s_n k) ψ.val / (s_n : ℝ) ^ 3) / 2) := by
      have h1 := h69iii.2.1
      simp_rw [hh_eq] at h1
      have h2 : (1 - ε₁) ≤ Real.sqrt (1 - η) * κ₀ := by
        dsimp only [ε₁]; linarith [min_le_right (1 - 1 / (ν : ℝ) ^ 2) (Real.sqrt (1 - η) * κ₀)]
      have hl1_id : (D.R_star lam) ^ ((3 : ℝ) / 2) * l1_0 = ∫ z : Vec3, ‖ψ.val z‖ :=
        rpow_mul_integral_rescaledAbs hR0 0 ψ
      rw [hl1_id]
      have hfac_nn : 0 ≤ ((Real.pi / 6) * e * Real.sqrt (kinCoeff lam)) * ∫ z : Vec3, ‖ψ.val z‖ :=
        mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
      calc (1 - ε₁) * (((Real.pi / 6) * e * Real.sqrt (kinCoeff lam)) * ∫ z : Vec3, ‖ψ.val z‖)
          ≤ (Real.sqrt (1 - η) * κ₀) *
              (((Real.pi / 6) * e * Real.sqrt (kinCoeff lam)) * ∫ z : Vec3, ‖ψ.val z‖) :=
            mul_le_mul_of_nonneg_right h2 hfac_nn
        _ = Real.sqrt (1 - η) * κ₀ * ((Real.pi / 6) * e * Real.sqrt (kinCoeff lam)) *
              ∫ z : Vec3, ‖ψ.val z‖ := by ring
        _ ≤ _ := h1
    have hcard : ((Finset.univ.filter fun k : Fin 3 → Fin m =>
          u_b < torusBlockFieldMass L halfVec (blkCorner n₀ τ s_n k) s_n hs0 q ∧
          0 < γ * (electronMass (blkCube n₀ τ s_n k) ψ.val / (s_n : ℝ) ^ 3)).card : ℝ) ≤
        ((D.n_e lam + 2 * D.s lam) / D.s lam) ^ 3 := by
      refine card_active_blocks_le hs_pos_nat hτ fun k hxk => ?_
      have hmass_pos : 0 < electronMass (blkCube n₀ τ s_n k) ψ.val := by
        by_contra hle; push Not at hle
        have hnonpos : γ * (electronMass (blkCube n₀ τ s_n k) ψ.val / (s_n : ℝ) ^ 3) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hγ0.le (div_nonpos_of_nonpos_of_nonneg hle (by positivity))
        linarith
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hzero : electronMass (blkCube n₀ τ s_n k) ψ.val = 0 := by
        unfold electronMass
        refine setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_
        have hzU : z ∉ openCube (0 : Vec3) (D.n_e lam) := fun hmem => by
          have : z ∈ (∅ : Set Vec3) := hemp ▸ ⟨hz, hmem⟩
          exact this
        simp [ψ.vanish_outside z hzU]
      linarith
    have hε_kin : 1 - ε₁ ≤ 1 - 1 / (ν : ℝ) ^ 2 := by
      dsimp only [ε₁]; linarith [min_le_left (1 - 1 / (ν : ℝ) ^ 2) (Real.sqrt (1 - η) * κ₀)]
    have hass := paperII_prop_MF_c_assembly (Finset.univ : Finset (Fin 3 → Fin m))
      (fun _ => h_tor)
      (fun k => torusBlockFieldMass L halfVec (blkCorner n₀ τ s_n k) s_n hs0 q)
      (fun k => γ * (electronMass (blkCube n₀ τ s_n k) ψ.val / (s_n : ℝ) ^ 3))
      (V₀ := 0) (D_θ := 0)
      (β_MF := (Real.pi / 6) * e * Real.sqrt (kinCoeff lam))
      (R_star := D.R_star lam) (F := D.F_en lam) (F₁ := F1)
      (gradPhiSq := grad0) (l1Phi := l1_0) (ε₁ := ε₁)
      hs0 hNb hν_ne he0.ne' hR0 F1_pos hT_nn rfl
      (fun k _ => hu_pos k)
      (fun k _ => mul_nonneg hγ0.le (div_nonneg
        (setIntegral_nonneg (isOpen_blkCube _ _ _ _).measurableSet fun _ _ => sq_nonneg _)
        (by positivity)))
      (fun _ _ => hh_nn) (fun _ _ => hh_le_pi) hcard hMF_sum hε_kin hscale hF_eq
    dsimp only at hass
    rw [zero_add, zero_add, sub_zero, sub_zero] at hass
    have hΔ_eq : ∀ k : Fin 3 → Fin m,
        (if γ * (electronMass (blkCube n₀ τ s_n k) ψ.val / (s_n : ℝ) ^ 3) = 0
          then h_tor ^ 2 / (8 * torusBlockFieldMass L halfVec (blkCorner n₀ τ s_n k) s_n hs0 q)
          else blockDeficit h_tor (torusBlockFieldMass L halfVec (blkCorner n₀ τ s_n k) s_n hs0 q) u_b
            (γ * (electronMass (blkCube n₀ τ s_n k) ψ.val / (s_n : ℝ) ^ 3))) =
        blockDeficit h_tor (torusBlockFieldMass L halfVec (blkCorner n₀ τ s_n k) s_n hs0 q) u_b
          (γ * (electronMass (blkCube n₀ τ s_n k) ψ.val / (s_n : ℝ) ^ 3)) := fun k => by
      by_cases hxk : γ * (electronMass (blkCube n₀ τ s_n k) ψ.val / (s_n : ℝ) ^ 3) = 0
      · simp [hxk, blockDeficit]
      · rw [ite_eq_right hxk]
    have hsum_Δ : (∑ k : Fin 3 → Fin m,
        if γ * (electronMass (blkCube n₀ τ s_n k) ψ.val / (s_n : ℝ) ^ 3) = 0
          then h_tor ^ 2 / (8 * torusBlockFieldMass L halfVec (blkCorner n₀ τ s_n k) s_n hs0 q)
          else blockDeficit h_tor (torusBlockFieldMass L halfVec (blkCorner n₀ τ s_n k) s_n hs0 q) u_b
            (γ * (electronMass (blkCube n₀ τ s_n k) ψ.val / (s_n : ℝ) ^ 3))) =
        ∑ k : Fin 3 → Fin m, blockDeficit h_tor
          (torusBlockFieldMass L halfVec (blkCorner n₀ τ s_n k) s_n hs0 q) u_b
          (γ * (electronMass (blkCube n₀ τ s_n k) ψ.val / (s_n : ℝ) ^ 3)) :=
      Finset.sum_congr rfl fun k _ => hΔ_eq k
    rw [hsum_Δ] at hass
    -- Match `J_q` in `hass` with `torusBlockJShift` (finite since `∀ k, u'_Q k > 0`)
    have hJ_eq : torusBlockJShift (m := m) hs0 L ν (kinCoeff lam) γ u_b n₀ halfVec τ q ψ =
        ENNReal.ofReal ((1 - 1 / (ν : ℝ) ^ 2) * ((kinCoeff lam / 2) * (grad0 / (D.R_star lam) ^ 2)) +
          ∑ k : Fin 3 → Fin m,
            (h_tor ^ 2 / (8 * torusBlockFieldMass L halfVec (blkCorner n₀ τ s_n k) s_n hs0 q) +
              (γ * (electronMass (blkCube n₀ τ s_n k) ψ.val / (s_n : ℝ) ^ 3)) *
                min (torusBlockFieldMass L halfVec (blkCorner n₀ τ s_n k) s_n hs0 q) u_b)) := by
      unfold torusBlockJShift
      rw [hkin_eq]
      have hem_nn : ∀ k : Fin 3 → Fin m, 0 ≤ electronMass (blkCube n₀ τ s_n k) ψ.val := fun k =>
        setIntegral_nonneg (isOpen_blkCube _ _ _ _).measurableSet fun _ _ => sq_nonneg _
      have hterm_eq : ∀ k : Fin 3 → Fin m,
          blockHardyDensity (hardyGapTorus L (blkCorner n₀ τ s_n k) s_n hs0)
              (torusBlockFieldMass L halfVec (blkCorner n₀ τ s_n k) s_n hs0 q) +
            ENNReal.ofReal (γ * (electronMass (blkCube n₀ τ s_n k) ψ.val / (s_n : ℝ) ^ 3) *
              min (torusBlockFieldMass L halfVec (blkCorner n₀ τ s_n k) s_n hs0 q) u_b) =
          ENNReal.ofReal (h_tor ^ 2 / (8 * torusBlockFieldMass L halfVec (blkCorner n₀ τ s_n k) s_n hs0 q) +
            (γ * (electronMass (blkCube n₀ τ s_n k) ψ.val / (s_n : ℝ) ^ 3)) *
              min (torusBlockFieldMass L halfVec (blkCorner n₀ τ s_n k) s_n hs0 q) u_b) := fun k => by
        rw [hh_eq, blockHardyDensity_eq_ofReal (hu_pos k)]
        exact (ENNReal.ofReal_add (by have := hu_pos k; positivity)
          (mul_nonneg (mul_nonneg hγ0.le (div_nonneg (hem_nn k) (by positivity)))
            (le_min (hu_pos k).le hub0.le))).symm
      simp_rw [hterm_eq]
      have hterm_nn : ∀ k : Fin 3 → Fin m,
          0 ≤ h_tor ^ 2 / (8 * torusBlockFieldMass L halfVec (blkCorner n₀ τ s_n k) s_n hs0 q) +
            (γ * (electronMass (blkCube n₀ τ s_n k) ψ.val / (s_n : ℝ) ^ 3)) *
              min (torusBlockFieldMass L halfVec (blkCorner n₀ τ s_n k) s_n hs0 q) u_b := fun k =>
        add_nonneg (by have := hu_pos k; positivity)
          (mul_nonneg (mul_nonneg hγ0.le (div_nonneg (hem_nn k) (by positivity)))
            (le_min (hu_pos k).le hub0.le))
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hterm_nn k),
        ← ENNReal.ofReal_add (mul_nonneg h1mν_nn (kineticAbsEnergy_nonneg (kinCoeff_pos hlam).le ψ))
          (Finset.sum_nonneg fun k _ => hterm_nn k)]
    rw [hJ_eq]
    have hΔ_nn : ∀ k : Fin 3 → Fin m, 0 ≤ blockDeficit h_tor
        (torusBlockFieldMass L halfVec (blkCorner n₀ τ s_n k) s_n hs0 q) u_b
        (γ * (electronMass (blkCube n₀ τ s_n k) ψ.val / (s_n : ℝ) ^ 3)) := fun k =>
      blockDeficit_nonneg (hu_pos k) hub0
    have hLHS_nn : 0 ≤ (1 - ε₁) * D.F_en lam * (E₁ / F1) :=
      mul_nonneg (mul_nonneg h1mε_nn hFen0.le) (div_nonneg (F1_pos.le.trans hE1_ge) F1_pos.le)
    have hceil_nn : 0 ≤ ceil_bound := by
      dsimp only [ceil_bound]
      have : 0 ≤ D.n_e lam := by unfold ConcreteDesign.n_e; positivity
      have : 0 ≤ D.s lam := by unfold ConcreteDesign.s; positivity
      positivity
    have hJ_nn : 0 ≤ (1 - 1 / (ν : ℝ) ^ 2) * ((kinCoeff lam / 2) * (grad0 / (D.R_star lam) ^ 2)) +
        ∑ k : Fin 3 → Fin m,
          (h_tor ^ 2 / (8 * torusBlockFieldMass L halfVec (blkCorner n₀ τ s_n k) s_n hs0 q) +
            (γ * (electronMass (blkCube n₀ τ s_n k) ψ.val / (s_n : ℝ) ^ 3)) *
              min (torusBlockFieldMass L halfVec (blkCorner n₀ τ s_n k) s_n hs0 q) u_b) :=
      add_nonneg (mul_nonneg h1mν_nn hT_nn) (Finset.sum_nonneg fun k _ =>
        add_nonneg (by have := hu_pos k; positivity) (mul_nonneg (mul_nonneg hγ0.le (div_nonneg
          (setIntegral_nonneg (isOpen_blkCube _ _ _ _).measurableSet fun _ _ => sq_nonneg _)
          (by positivity))) (le_min (hu_pos k).le hub0.le)))
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hΔ_nn k),
      ← ENNReal.ofReal_add hLHS_nn (Finset.sum_nonneg fun k _ => hΔ_nn k),
      ← ENNReal.ofReal_add hJ_nn hceil_nn]
    exact ENNReal.ofReal_le_ofReal (by
      have hceil_eq : Real.pi ^ 2 / 2 * (ν : ℝ) ^ 2 * e ^ 2 * (D.n_e lam + 2 * (s_n : ℝ)) ^ 3 *
          (s_n : ℝ) ^ 3 / N_b = ceil_bound := rfl
      rw [hceil_eq] at hass
      have hub_eq' : N_b / ((ν : ℝ) ^ 2 * e ^ 2) = u_b := rfl
      rw [hub_eq'] at hass
      linarith)
  have : IsProbabilityMeasure ν_tr := uniformCubeMeasure_isProbabilityMeasure hs0
  constructor
  · -- Part (1): Unconditional lower bound `ofReal ((1 - ε₁) * F_en - ceil_bound) ≤ ∫⁻ τ, J_shift ∂ν_tr`
    have hae : ∀ᵐ τ ∂ν_tr, ENNReal.ofReal ((1 - ε₁) * D.F_en lam - ceil_bound) ≤
        torusBlockJShift (m := m) hs0 L ν (kinCoeff lam) γ u_b n₀ halfVec τ q ψ := by
      filter_upwards [uniformCubeMeasure_ae_mem (s := (s_n : ℝ))] with τ hτ
      by_cases hall : ∀ k : Fin 3 → Fin m,
          0 < torusBlockFieldMass L halfVec (blkCorner n₀ τ s_n k) s_n hs0 q
      · have h1 := hpt_pos τ hτ hall
        have hE1_ratio : (1 : ℝ) ≤ E₁ / F1 := (one_le_div F1_pos).2 hE1_ge
        have hstep : (1 - ε₁) * D.F_en lam ≤ (1 - ε₁) * D.F_en lam * (E₁ / F1) :=
          le_mul_of_one_le_right (mul_nonneg h1mε_nn hFen0.le) hE1_ratio
        have h2 : ENNReal.ofReal ((1 - ε₁) * D.F_en lam) ≤
            torusBlockJShift (m := m) hs0 L ν (kinCoeff lam) γ u_b n₀ halfVec τ q ψ +
              ENNReal.ofReal ceil_bound :=
          (ENNReal.ofReal_le_ofReal hstep).trans (le_add_right le_rfl |>.trans h1)
        rcases le_total ((1 - ε₁) * D.F_en lam - ceil_bound) 0 with hle0 | hge0
        · rw [ENNReal.ofReal_of_nonpos hle0]; exact zero_le
        · have hceil_nn : 0 ≤ ceil_bound := by
            dsimp only [ceil_bound]
            have : 0 ≤ D.n_e lam := by unfold ConcreteDesign.n_e; positivity
            have : 0 ≤ D.s lam := by unfold ConcreteDesign.s; positivity
            positivity
          have hsum_eq : ENNReal.ofReal ((1 - ε₁) * D.F_en lam - ceil_bound) + ENNReal.ofReal ceil_bound =
              ENNReal.ofReal ((1 - ε₁) * D.F_en lam) := by
            rw [← ENNReal.ofReal_add hge0 hceil_nn]; congr 1; ring
          have h3 : ENNReal.ofReal ((1 - ε₁) * D.F_en lam - ceil_bound) + ENNReal.ofReal ceil_bound ≤
              torusBlockJShift (m := m) hs0 L ν (kinCoeff lam) γ u_b n₀ halfVec τ q ψ +
                ENNReal.ofReal ceil_bound := hsum_eq.symm ▸ h2
          exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h3
      · -- Some block has `u'_Q = 0`: if `h_tor = 0` then `1 - ε₁ = 0`? No, check both `h_tor = 0` and `h_tor > 0`!
        push Not at hall
        obtain ⟨k₀, hk₀⟩ := hall
        have hu0 : torusBlockFieldMass L halfVec (blkCorner n₀ τ s_n k₀) s_n hs0 q = 0 :=
          le_antisymm hk₀ (torusBlockFieldMass_nonneg _ _ _ _ _ _)
        by_cases hh0 : h_tor = 0
        · -- If `h_tor = 0`, then `κ₀ = 0` by `paperI_proposition_6_9_ii`, hence `1 - ε₁ = 0`, so LHS ≤ 0!
          have h69ii := (paperI_proposition_6_9_ii hL hL4 hm_pos hs1 hnbL hLG n₀ 0).2.2
          have hlo := (h69ii (fun _ => ⟨0, hm_pos⟩)).1
          rw [hh_eq, hh0] at hlo
          have hκ0 : κ₀ = 0 := by
            have hfac : 0 < (Real.pi / 3) * (s_n : ℝ) ^ 3 := by positivity
            have hle0 : κ₀ ≤ 0 := nonpos_of_mul_nonpos_left hlo hfac
            exact le_antisymm hle0 (le_max_left 0 _)
          have h1mε0 : 1 - ε₁ = 0 := by
            dsimp only [ε₁]
            rw [hκ0, mul_zero, min_eq_right h1mν_nn]; ring
          have hceil_nn : 0 ≤ ceil_bound := by
            dsimp only [ceil_bound]
            have : 0 ≤ D.n_e lam := by unfold ConcreteDesign.n_e; positivity
            have : 0 ≤ D.s lam := by unfold ConcreteDesign.s; positivity
            positivity
          rw [h1mε0, zero_mul, ENNReal.ofReal_of_nonpos (by linarith)]
          exact zero_le
        · -- `h_tor > 0` and `u'_Q k₀ = 0` ⇒ `blockHardyDensity = ⊤` ⇒ `torusBlockJShift = ⊤`!
          have hh_pos : 0 < h_tor := lt_of_le_of_ne hh_nn (Ne.symm hh0)
          have htop : torusBlockJShift (m := m) hs0 L ν (kinCoeff lam) γ u_b n₀ halfVec τ q ψ = ⊤ := by
            refine top_le_iff.1 ?_
            unfold torusBlockJShift
            refine le_add_left ?_
            have hterm_top : blockHardyDensity (hardyGapTorus L (blkCorner n₀ τ s_n k₀) s_n hs0)
                  (torusBlockFieldMass L halfVec (blkCorner n₀ τ s_n k₀) s_n hs0 q) +
                ENNReal.ofReal (γ * (electronMass (blkCube n₀ τ s_n k₀) ψ.val / (s_n : ℝ) ^ 3) *
                  min (torusBlockFieldMass L halfVec (blkCorner n₀ τ s_n k₀) s_n hs0 q) u_b) = ⊤ := by
              rw [ENNReal.add_eq_top]; left
              rw [hh_eq, hu0]; unfold blockHardyDensity
              rw [ENNReal.ofReal_zero, ENNReal.inv_zero,
                ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
            rw [← hterm_top]
            exact Finset.single_le_sum (f := fun k : Fin 3 → Fin m =>
              blockHardyDensity (hardyGapTorus L (blkCorner n₀ τ s_n k) s_n hs0)
                  (torusBlockFieldMass L halfVec (blkCorner n₀ τ s_n k) s_n hs0 q) +
                ENNReal.ofReal (γ * (electronMass (blkCube n₀ τ s_n k) ψ.val / (s_n : ℝ) ^ 3) *
                  min (torusBlockFieldMass L halfVec (blkCorner n₀ τ s_n k) s_n hs0 q) u_b))
              (fun _ _ => zero_le) (Finset.mem_univ k₀)
          rw [htop]
          exact le_top
    have hint := lintegral_mono_ae hae
    rwa [lintegral_const, measure_univ, mul_one] at hint
  · -- Part (2): Under low energy, extract `E₁ ≤ (1 + 2 t_*) F1` and bad-center volume bounds via `paperII_lem_avg`
    classical
    intro hlow herr hη_half hh_lo u'_s u_s C_a C_b
    have hh_pos : 0 < h_tor := lt_of_lt_of_le (by have := Real.pi_pos; change 0 < (Real.pi / 6) * (s_n : ℝ) ^ 3; positivity) hh_lo
    let boxC : Set Vec3 := openCube (0 : Vec3) ((m * s_n : ℕ) : ℝ)
    let u_raw : Vec3 → ℝ := fun c =>
      torusBlockFieldMass L halfVec (c - originCubeCenter (s_n : ℝ)) s_n hs0 q
    let ρ_raw : Vec3 → ℝ := fun c => electronMass (openCube c (s_n : ℝ)) ψ.val / (s_n : ℝ) ^ 3
    have hu_cont : Continuous u_raw := continuous_torusBlockFieldMass_center L halfVec hs0 q
    have hρ_cont : Continuous ρ_raw := (continuous_electronMass_openCube ψ).div_const _
    let G : Set Vec3 := boxC ∩ {c : Vec3 | 0 < u_raw c}
    have hG_m : MeasurableSet G :=
      (measurableSet_openCube _ _).inter (isOpen_lt continuous_const hu_cont).measurableSet
    let u_blk : Vec3 → ℝ := fun c => if c ∈ G then u_raw c else u_b
    let ρ_bar : Vec3 → ℝ := fun c => if c ∈ G then ρ_raw c else h_tor ^ 2 / (8 * u_b ^ 2 * γ)
    have hu_blk_pos : ∀ c, 0 < u_blk c := fun c => by
      dsimp only [u_blk]
      split_ifs with hc
      · exact hc.2
      · exact hub0
    have hρ_bar_nn : ∀ c, 0 ≤ ρ_bar c := fun c => by
      dsimp only [ρ_bar]
      split_ifs with hc
      · exact div_nonneg (setIntegral_nonneg (isOpen_openCube _ _).measurableSet fun _ _ => sq_nonneg _)
          (by positivity)
      · positivity
    have hΔ_out : ∀ c ∉ G, blockDeficit h_tor (u_blk c) u_b (γ * ρ_bar c) = 0 := fun c hc => by
      simp only [u_blk, ρ_bar, hc, ↓reduceIte]
      have hx_eq : γ * (h_tor ^ 2 / (8 * u_b ^ 2 * γ)) = h_tor ^ 2 / (8 * u_b ^ 2) := by
        field_simp [hγ0.ne', hub0.ne']
      rw [hx_eq]
      exact blockDeficit_eq_zero_of_self hh_pos hub0
    have hΔ_meas : Measurable (fun c : Vec3 => blockDeficit h_tor (u_blk c) u_b (γ * ρ_bar c)) := by
      have hu_m : Measurable u_blk := Measurable.ite hG_m hu_cont.measurable measurable_const
      have hρ_m : Measurable ρ_bar := Measurable.ite hG_m hρ_cont.measurable measurable_const
      have hx_m : Measurable (fun c => γ * ρ_bar c) := measurable_const.mul hρ_m
      unfold blockDeficit lowDeficit highDeficit
      refine Measurable.ite (hx_m (measurableSet_singleton 0))
        (measurable_const.div (measurable_const.mul hu_m))
        (Measurable.ite (measurableSet_le hu_m measurable_const) ?_ ?_)
      · exact ((measurable_const.div (Real.continuous_sqrt.measurable.comp (measurable_const.mul hu_m))).sub
          (Real.continuous_sqrt.measurable.comp (hx_m.mul hu_m))).pow_const 2
      · exact ((measurable_const.mul (((Real.continuous_sqrt.measurable.comp hx_m).sub measurable_const).pow_const 2)).add
          measurable_const).add (measurable_const.div (measurable_const.mul hu_m))
    -- From `∫⁻ τ, J_shift ∂ν_tr < ⊤`, get `∀ᵐ τ ∂ν_tr, ∀ k, 0 < u'_Q k` and `volume (boxC \ G) = 0`!
    have hJ_lt_top : ∫⁻ τ, torusBlockJShift (m := m) hs0 L ν (kinCoeff lam) γ u_b n₀ halfVec τ q ψ ∂ν_tr < ⊤ :=
      lt_of_le_of_lt hlow ENNReal.ofReal_lt_top
    have hJ_meas : Measurable (fun τ : Vec3 =>
        torusBlockJShift (m := m) hs0 L ν (kinCoeff lam) γ u_b n₀ halfVec τ q ψ) := by
      have hm1 : Measurable (fun _ : Vec3 => ENNReal.ofReal ((1 - 1 / (ν : ℝ) ^ 2) * kineticAbsEnergy (kinCoeff lam) ψ)) :=
        measurable_const
      refine hm1.add (Finset.measurable_sum Finset.univ fun k _ => Measurable.add ?_ ?_)
      · have htr : Continuous (fun τ : Vec3 => blockCenter (blkCorner n₀ τ s_n k) s_n) := by
          have hrew : (fun τ : Vec3 => blockCenter (blkCorner n₀ τ s_n k) s_n) =
              fun τ => blkCorner n₀ 0 s_n k + originCubeCenter (s_n : ℝ) + τ := by
            funext τ; ext i; simp [blockCenter, blkCorner, originCubeCenter]; ring
          rw [hrew]; exact continuous_const.add continuous_id
        have hfm : Measurable (fun τ : Vec3 =>
            torusBlockFieldMass L halfVec (blkCorner n₀ τ s_n k) s_n hs0 q) := by
          have hrew : (fun τ : Vec3 => torusBlockFieldMass L halfVec (blkCorner n₀ τ s_n k) s_n hs0 q) =
              fun τ => u_raw (blockCenter (blkCorner n₀ τ s_n k) s_n) := by
            funext τ; dsimp only [u_raw]; congr 1; ext i; simp [blockCenter, originCubeCenter]
          rw [hrew]; exact (hu_cont.comp htr).measurable
        have hbd_eq : (fun τ : Vec3 => blockHardyDensity (hardyGapTorus L (blkCorner n₀ τ s_n k) s_n hs0)
            (torusBlockFieldMass L halfVec (blkCorner n₀ τ s_n k) s_n hs0 q)) =
            fun τ => ENNReal.ofReal (h_tor ^ 2 / 8) *
              (ENNReal.ofReal (torusBlockFieldMass L halfVec (blkCorner n₀ τ s_n k) s_n hs0 q))⁻¹ := by
          funext τ; rw [hh_eq]; rfl
        rw [hbd_eq]
        exact measurable_const.mul ((ENNReal.continuous_ofReal.measurable.comp hfm).inv)
      · have htr : Continuous (fun τ : Vec3 => blockCenter (blkCorner n₀ τ s_n k) s_n) := by
          have hrew : (fun τ : Vec3 => blockCenter (blkCorner n₀ τ s_n k) s_n) =
              fun τ => blkCorner n₀ 0 s_n k + originCubeCenter (s_n : ℝ) + τ := by
            funext τ; ext i; simp [blockCenter, blkCorner, originCubeCenter]; ring
          rw [hrew]; exact continuous_const.add continuous_id
        have hfm : Measurable (fun τ : Vec3 =>
            torusBlockFieldMass L halfVec (blkCorner n₀ τ s_n k) s_n hs0 q) := by
          have hrew : (fun τ : Vec3 => torusBlockFieldMass L halfVec (blkCorner n₀ τ s_n k) s_n hs0 q) =
              fun τ => u_raw (blockCenter (blkCorner n₀ τ s_n k) s_n) := by
            funext τ; dsimp only [u_raw]; congr 1; ext i; simp [blockCenter, originCubeCenter]
          rw [hrew]; exact (hu_cont.comp htr).measurable
        have hρm : Measurable (fun τ : Vec3 =>
            electronMass (blkCube n₀ τ s_n k) ψ.val / (s_n : ℝ) ^ 3) := by
          have hrew : (fun τ : Vec3 => electronMass (blkCube n₀ τ s_n k) ψ.val / (s_n : ℝ) ^ 3) =
              fun τ => ρ_raw (blockCenter (blkCorner n₀ τ s_n k) s_n) := by
            funext τ; rfl
          rw [hrew]; exact (hρ_cont.comp htr).measurable
        exact ENNReal.continuous_ofReal.measurable.comp
          ((measurable_const.mul hρm).mul (hfm.min measurable_const))
    have hae_fin : ∀ᵐ τ ∂ν_tr,
        torusBlockJShift (m := m) hs0 L ν (kinCoeff lam) γ u_b n₀ halfVec τ q ψ < ⊤ :=
      ae_lt_top' hJ_meas.aemeasurable hJ_lt_top.ne
    have hae_pos : ∀ᵐ τ ∂ν_tr, τ ∈ openOriginCube (s_n : ℝ) ∧
        ∀ k : Fin 3 → Fin m, 0 < torusBlockFieldMass L halfVec (blkCorner n₀ τ s_n k) s_n hs0 q := by
      filter_upwards [uniformCubeMeasure_ae_mem (s := (s_n : ℝ)), hae_fin] with τ hτ hfin
      refine ⟨hτ, fun k => ?_⟩
      by_contra hle; push Not at hle
      have hu0 : torusBlockFieldMass L halfVec (blkCorner n₀ τ s_n k) s_n hs0 q = 0 :=
        le_antisymm hle (torusBlockFieldMass_nonneg _ _ _ _ _ _)
      have htop : torusBlockJShift (m := m) hs0 L ν (kinCoeff lam) γ u_b n₀ halfVec τ q ψ = ⊤ := by
        refine top_le_iff.1 ?_
        unfold torusBlockJShift
        refine le_add_left ?_
        have hterm_top : blockHardyDensity (hardyGapTorus L (blkCorner n₀ τ s_n k) s_n hs0)
              (torusBlockFieldMass L halfVec (blkCorner n₀ τ s_n k) s_n hs0 q) +
            ENNReal.ofReal (γ * (electronMass (blkCube n₀ τ s_n k) ψ.val / (s_n : ℝ) ^ 3) *
              min (torusBlockFieldMass L halfVec (blkCorner n₀ τ s_n k) s_n hs0 q) u_b) = ⊤ := by
          rw [ENNReal.add_eq_top]; left
          rw [hh_eq, hu0]; unfold blockHardyDensity
          rw [ENNReal.ofReal_zero, ENNReal.inv_zero,
            ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
        rw [← hterm_top]
        exact Finset.single_le_sum (f := fun k : Fin 3 → Fin m =>
          blockHardyDensity (hardyGapTorus L (blkCorner n₀ τ s_n k) s_n hs0)
              (torusBlockFieldMass L halfVec (blkCorner n₀ τ s_n k) s_n hs0 q) +
            ENNReal.ofReal (γ * (electronMass (blkCube n₀ τ s_n k) ψ.val / (s_n : ℝ) ^ 3) *
              min (torusBlockFieldMass L halfVec (blkCorner n₀ τ s_n k) s_n hs0 q) u_b))
          (fun _ _ => zero_le) (Finset.mem_univ k)
      exact hfin.ne htop
    -- Null set `boxC \ G` has volume 0
    have hnull_G : volume (boxC \ G) = 0 := by
      let ind0 : Vec3 → ℝ≥0∞ := (boxC \ G).indicator fun _ => 1
      have hind_meas : Measurable ind0 :=
        measurable_const.indicator ((measurableSet_openCube _ _).diff hG_m)
      have h0 : ∫⁻ τ, (∑ k : Fin 3 → Fin m, ind0 (blockCenter (blkCorner n₀ τ s_n k) s_n)) ∂ν_tr = 0 := by
        refine lintegral_eq_zero_iff (Finset.measurable_sum Finset.univ fun k _ =>
          hind_meas.comp (by
            have hrew : (fun τ : Vec3 => blockCenter (blkCorner n₀ τ s_n k) s_n) =
                fun τ => blkCorner n₀ 0 s_n k + originCubeCenter (s_n : ℝ) + τ := by
              funext τ; ext i; simp [blockCenter, blkCorner, originCubeCenter]; ring
            rw [hrew]; exact (continuous_const.add continuous_id).measurable)) |>.2 ?_
        filter_upwards [hae_pos] with τ ⟨hτ, hpos⟩
        refine Finset.sum_eq_zero fun k _ => ?_
        have hc_pos : 0 < u_raw (blockCenter (blkCorner n₀ τ s_n k) s_n) := by
          dsimp only [u_raw]
          have heq : blockCenter (blkCorner n₀ τ s_n k) s_n - originCubeCenter (s_n : ℝ) =
              blkCorner n₀ τ s_n k := by ext i; simp [blockCenter, originCubeCenter]
          rw [heq]; exact hpos k
        have hnot : blockCenter (blkCorner n₀ τ s_n k) s_n ∉ boxC \ G := fun hmem =>
          hmem.2 ⟨hmem.1, hc_pos⟩
        simp [ind0, hnot]
      rw [lintegral_sum_blkCenter_uniformCubeMeasure (k_e := D.k_e lam) (k_p := k_p) hs_pos_nat hind_meas] at h0
      have hvol_pos : (ENNReal.ofReal ((s_n : ℝ) ^ 3))⁻¹ ≠ 0 :=
        ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top
      have hint0 : ∫⁻ c in boxC, ind0 c ∂volume = 0 := (mul_eq_zero.1 h0).resolve_left hvol_pos
      have hsub : boxC \ G ⊆ boxC := Set.sdiff_subset
      rw [lintegral_indicator ((measurableSet_openCube _ _).diff hG_m),
        Measure.restrict_restrict ((measurableSet_openCube _ _).diff hG_m),
        Set.inter_eq_left.2 hsub, lintegral_const, one_mul, Measure.restrict_apply_univ] at hint0
      exact hint0
    -- Integrate `hpt_pos` over `ν_tr` and convert via `lintegral_sum_blkCenter_uniformCubeMeasure`
    have hΔ_lmeas : Measurable (fun c : Vec3 =>
        ENNReal.ofReal (blockDeficit h_tor (u_blk c) u_b (γ * ρ_bar c))) :=
      ENNReal.continuous_ofReal.measurable.comp hΔ_meas
    have hstep_ae : ∀ᵐ τ ∂ν_tr,
        ENNReal.ofReal ((1 - ε₁) * D.F_en lam * (E₁ / F1)) +
          ∑ k : Fin 3 → Fin m, ENNReal.ofReal (blockDeficit h_tor
            (u_blk (blockCenter (blkCorner n₀ τ s_n k) s_n)) u_b
            (γ * ρ_bar (blockCenter (blkCorner n₀ τ s_n k) s_n))) ≤
        torusBlockJShift (m := m) hs0 L ν (kinCoeff lam) γ u_b n₀ halfVec τ q ψ +
          ENNReal.ofReal ceil_bound := by
      filter_upwards [hae_pos] with τ ⟨hτ, hpos⟩
      have h1 := hpt_pos τ hτ hpos
      refine le_trans ?_ h1
      refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
      have hc_eq : blockCenter (blkCorner n₀ τ s_n k) s_n - originCubeCenter (s_n : ℝ) =
          blkCorner n₀ τ s_n k := by ext i; simp [blockCenter, originCubeCenter]
      have hmem_box : blockCenter (blkCorner n₀ τ s_n k) s_n ∈ boxC := by
        rw [mem_openCube_iff_sub_originCubeCenter_mem_blockBox, hc_eq]
        rw [blkCorner_add_shift]
        have hmem_blk : blkCorner n₀ 0 s_n k + τ ∈ blkCube n₀ 0 s_n k := by
          rw [blkCube_eq_openBox]
          intro i
          simp only [Set.mem_Ioo, PiLp.add_apply]
          exact ⟨by linarith [(hτ i).1], by linarith [(hτ i).2]⟩
        exact blkCube_subset_blockBox n₀ 0 s_n k hmem_blk
      have hmem_G : blockCenter (blkCorner n₀ τ s_n k) s_n ∈ G :=
        ⟨hmem_box, show 0 < u_raw (blockCenter (blkCorner n₀ τ s_n k) s_n) by
          dsimp only [u_raw]; rw [hc_eq]; exact hpos k⟩
      simp only [u_blk, ρ_bar, hmem_G, ↓reduceIte, u_raw, ρ_raw, hc_eq]
      rfl
    have hlint := lintegral_mono_ae hstep_ae
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_sum_blkCenter_uniformCubeMeasure (k_e := D.k_e lam) (k_p := k_p) hs_pos_nat hΔ_lmeas,
      lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one] at hlint
    have hlint_all : ∫⁻ c : Vec3, ENNReal.ofReal (blockDeficit h_tor (u_blk c) u_b (γ * ρ_bar c)) ∂volume =
        ∫⁻ c in boxC, ENNReal.ofReal (blockDeficit h_tor (u_blk c) u_b (γ * ρ_bar c)) ∂volume := by
      have hsupp : ∀ c ∉ boxC,
          ENNReal.ofReal (blockDeficit h_tor (u_blk c) u_b (γ * ρ_bar c)) = 0 := fun c hc => by
        rw [hΔ_out c (fun hG => hc hG.1), ENNReal.ofReal_zero]
      rw [← lintegral_indicator (show MeasurableSet boxC from measurableSet_openCube _ _)]
      refine lintegral_congr fun c => ?_
      by_cases hc : c ∈ boxC
      · rw [Set.indicator_of_mem hc]
      · rw [Set.indicator_of_notMem hc, hsupp c hc]
    rw [← hlint_all] at hlint
    have hceil_nn : 0 ≤ ceil_bound := by
      dsimp only [ceil_bound]
      have : 0 ≤ D.n_e lam := by unfold ConcreteDesign.n_e; positivity
      have : 0 ≤ D.s lam := by unfold ConcreteDesign.s; positivity
      positivity
    have hlint_le : ENNReal.ofReal ((1 - ε₁) * D.F_en lam * (E₁ / F1)) +
        (ENNReal.ofReal ((s_n : ℝ) ^ 3))⁻¹ *
          ∫⁻ c : Vec3, ENNReal.ofReal (blockDeficit h_tor (u_blk c) u_b (γ * ρ_bar c)) ∂volume ≤
        ENNReal.ofReal ((1 + D.t_star) * D.F_en lam + ceil_bound) := by
      calc ENNReal.ofReal ((1 - ε₁) * D.F_en lam * (E₁ / F1)) +
            (ENNReal.ofReal ((s_n : ℝ) ^ 3))⁻¹ *
              ∫⁻ c : Vec3, ENNReal.ofReal (blockDeficit h_tor (u_blk c) u_b (γ * ρ_bar c)) ∂volume
          ≤ (∫⁻ τ, torusBlockJShift (m := m) hs0 L ν (kinCoeff lam) γ u_b n₀ halfVec τ q ψ ∂ν_tr) +
              ENNReal.ofReal ceil_bound := hlint
        _ ≤ ENNReal.ofReal ((1 + D.t_star) * D.F_en lam) + ENNReal.ofReal ceil_bound :=
            add_le_add hlow le_rfl
        _ = ENNReal.ofReal ((1 + D.t_star) * D.F_en lam + ceil_bound) :=
            (ENNReal.ofReal_add (mul_nonneg (by linarith [D.ht_pos]) hFen0.le) hceil_nn).symm
    have hΔ_int_lt_top :
        ∫⁻ c : Vec3, ENNReal.ofReal (blockDeficit h_tor (u_blk c) u_b (γ * ρ_bar c)) ∂volume < ⊤ := by
      have hmul_lt : (ENNReal.ofReal ((s_n : ℝ) ^ 3))⁻¹ *
          ∫⁻ c : Vec3, ENNReal.ofReal (blockDeficit h_tor (u_blk c) u_b (γ * ρ_bar c)) ∂volume < ⊤ :=
        lt_of_le_of_lt (le_add_self.trans hlint_le) ENNReal.ofReal_lt_top
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)] at hmul_lt
      exact lt_irrefl _ hmul_lt
    have hΔ_nn_all : ∀ c : Vec3, 0 ≤ blockDeficit h_tor (u_blk c) u_b (γ * ρ_bar c) := fun c =>
      blockDeficit_nonneg (hu_blk_pos c) hub0
    have hΔ_int : Integrable (fun c : Vec3 => blockDeficit h_tor (u_blk c) u_b (γ * ρ_bar c)) volume := by
      refine ⟨hΔ_meas.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have heq : (∫⁻ c : Vec3, ‖blockDeficit h_tor (u_blk c) u_b (γ * ρ_bar c)‖ₑ ∂volume) =
          ∫⁻ c : Vec3, ENNReal.ofReal (blockDeficit h_tor (u_blk c) u_b (γ * ρ_bar c)) ∂volume :=
        lintegral_congr fun c => Real.enorm_eq_ofReal (hΔ_nn_all c)
      rw [heq]; exact hΔ_int_lt_top
    -- Convert `hlint_le` to real inequality `hJ_avg` for `paperII_lem_avg`
    have hJ_avg : (1 - ε₁) * D.F_en lam * (E₁ / F1) +
        ((D.s lam) ^ 3)⁻¹ * ∫ c : Vec3, blockDeficit h_tor (u_blk c) u_b (γ * ρ_bar c) ∂volume -
          ceil_bound ≤ (1 + D.t_star) * D.F_en lam := by
      rw [← ofReal_integral_eq_lintegral_ofReal hΔ_int (Eventually.of_forall hΔ_nn_all)] at hlint_le
      have hinv_eq : (ENNReal.ofReal ((s_n : ℝ) ^ 3))⁻¹ *
          ENNReal.ofReal (∫ c : Vec3, blockDeficit h_tor (u_blk c) u_b (γ * ρ_bar c) ∂volume) =
          ENNReal.ofReal (((s_n : ℝ) ^ 3)⁻¹ *
            ∫ c : Vec3, blockDeficit h_tor (u_blk c) u_b (γ * ρ_bar c) ∂volume) := by
        rw [← ENNReal.ofReal_inv_of_pos (pow_pos hs0 3), ← ENNReal.ofReal_mul (by positivity)]
      rw [hinv_eq, ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg h1mε_nn hFen0.le)
            (div_nonneg (F1_pos.le.trans hE1_ge) F1_pos.le))
          (mul_nonneg (inv_nonneg.2 (pow_nonneg hs0.le 3)) (integral_nonneg hΔ_nn_all))] at hlint_le
      have hreal := (ENNReal.ofReal_le_ofReal_iff
        (add_nonneg (mul_nonneg (by linarith [D.ht_pos]) hFen0.le) hceil_nn)).1 hlint_le
      change (1 - ε₁) * D.F_en lam * (E₁ / F1) +
          ((s_n : ℝ) ^ 3)⁻¹ * ∫ c : Vec3, blockDeficit h_tor (u_blk c) u_b (γ * ρ_bar c) ∂volume -
          ceil_bound ≤ (1 + D.t_star) * D.F_en lam
      linarith
    -- Threshold comparison helpers
    have hCg0 : 0 < D.C_g := lt_of_lt_of_le (designCgLower_pos hα) D.hCg_ge
    have hℓ0 : 0 < locLen α lam := locLen_pos hα hlam
    have hgs0 : 0 < D.g_s lam := by unfold ConcreteDesign.g_s; positivity
    obtain ⟨hu'_lo, hu'_le_u, hu_hi⟩ :=
      coreThreshold_concrete_bounds (pow_pos hs0 3) D.hρs hgs0
    have hu'_pos : 0 < u'_s :=
      lt_of_lt_of_le (mul_pos (pow_pos hs0 3) (mul_pos (by norm_num) hgs0)) hu'_lo
    have hu_pos' : 0 < u_s := lt_of_lt_of_le hu'_pos hu'_le_u
    -- Apply `paperII_lem_avg` to `∅, ∅` first for `E₁ ≤ (1 + 2 t_*) F1`
    have havg0 := paperII_lem_avg hFen0 F1_pos hE1_ge hceil_nn D.ht_pos.le (by linarith [D.ht_le])
      (pow_pos hs0 3) hh_pos hγ0 hub0 hu'_pos hu_pos' hR0 herr hu_blk_pos hρ_bar_nn hΔ_int hJ_avg
      MeasurableSet.empty MeasurableSet.empty (Set.empty_subset _) (Set.empty_subset _)
    refine ⟨fun x => by rw [hgrad_eq x, hl1_eq x]; exact havg0.1, ?_, ?_⟩
    · -- Bad-center bound `S_b`
      intro S_b hSb_m hSb_sub hSb_prop
      have hSb_vol_eq : volume.real S_b = volume.real (S_b ∩ G) :=
        measureReal_inter_of_sdiff_null hSb_m hG_m
          (measure_mono_null (s := S_b \ G) (t := boxC \ G) (fun c hc => ⟨hSb_sub hc.1, hc.2⟩) hnull_G)
      have hγ_ge : (1 / 4 : ℝ) * (aBar α) ^ 2 * locLen α lam ^ (7 : ℝ) ≤ γ := by
        dsimp only [γ]
        rw [he_sq, ← aBar_mul_locLen_pow_seven hα hlam]
        have hnn : 0 ≤ aBar α * locLen α lam ^ (7 : ℝ) * aBar α / 2 := by
          have := aBar_pos hα; positivity
        have hm := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ 1 - η by linarith) hnn
        calc (1 / 4 : ℝ) * (aBar α) ^ 2 * locLen α lam ^ (7 : ℝ)
            = (1 / 2 : ℝ) * (aBar α * locLen α lam ^ (7 : ℝ) * aBar α / 2) := by ring
          _ ≤ (1 - η) * (aBar α * locLen α lam ^ (7 : ℝ) * aBar α / 2) := hm
          _ = (1 - η) * (aBar α * locLen α lam ^ (7 : ℝ)) * aBar α / 2 := by ring
      have hσ_le : h_tor ^ 2 / (8 * u'_s ^ 2) / γ ≤ designSigmaPrimeBar α D.C_g / (D.R_star lam) ^ 3 :=
        torus_sigmaPrime_le_design hα D hlam hs0 hh_nn hh_le_pi hu'_lo hγ_ge
      have havg_b := paperII_lem_avg hFen0 F1_pos hE1_ge hceil_nn D.ht_pos.le (by linarith [D.ht_le])
        (pow_pos hs0 3) hh_pos hγ0 hub0 hu'_pos hu_pos' hR0 herr hu_blk_pos hρ_bar_nn hΔ_int hJ_avg
        (hSb_m.inter hG_m) MeasurableSet.empty
        (fun c ⟨hcS, hcG⟩ => by
          obtain ⟨hρc, huc⟩ := hSb_prop c hcS
          dsimp only [ConcreteDesign.s, s_n] at hρc ⊢
          simp only [Set.mem_ofPred_eq, u_blk, ρ_bar, hcG, ↓reduceIte, u_raw, ρ_raw, s_n]
          exact ⟨(mul_le_mul_of_nonneg_left hσ_le zero_le_two).trans
            (by simpa only [mul_div_assoc] using hρc), huc⟩)
        (Set.empty_subset _)
      have hCb_le : cDeltaB (D.F_en lam) ((D.s lam) ^ 3) h_tor u'_s (D.R_star lam) ≤ C_b :=
        torus_cDeltaB_le_design hα D hlam hs0 hh_lo hu'_pos (hu'_le_u.trans hu_hi)
      rw [hSb_vol_eq]
      exact havg_b.2.2.1.trans (mul_le_mul_of_nonneg_right hCb_le D.ht_pos.le)
    · -- Far bad-center bound `S_a`
      intro S_a hSa_m hSa_sub hSa_prop
      have hSa_vol_eq : volume.real S_a = volume.real (S_a ∩ G) :=
        measureReal_inter_of_sdiff_null hSa_m hG_m
          (measure_mono_null (s := S_a \ G) (t := boxC \ G) (fun c hc => ⟨hSa_sub hc.1, hc.2⟩) hnull_G)
      have havg_a := paperII_lem_avg hFen0 F1_pos hE1_ge hceil_nn D.ht_pos.le (by linarith [D.ht_le])
        (pow_pos hs0 3) hh_pos hγ0 hub0 hu'_pos hu_pos' hR0 herr hu_blk_pos hρ_bar_nn hΔ_int hJ_avg
        MeasurableSet.empty (hSa_m.inter hG_m) (Set.empty_subset _)
        (fun c ⟨hcS, hcG⟩ => by
          obtain ⟨hρ0, huc⟩ := hSa_prop c hcS
          dsimp only [ConcreteDesign.s, s_n] at hρ0 ⊢
          simp only [Set.mem_ofPred_eq, u_blk, ρ_bar, hcG, ↓reduceIte, u_raw, ρ_raw, s_n, hρ0]
          exact ⟨by rw [zero_div]; positivity, huc⟩)
      have hCa_le : cDeltaA (D.F_en lam) ((D.s lam) ^ 3) h_tor u_s (D.R_star lam) ≤ C_a :=
        torus_cDeltaA_le_design hα D hlam hs0 hh_lo hu_hi
      rw [hSa_vol_eq]
      exact havg_a.2.2.2.trans (mul_le_mul_of_nonneg_right hCa_le D.ht_pos.le)

end TorusBlockDeficitAvg

/-! ### 4B. Pointwise Torus Mass Localization (`prop:massloc` on `𝕋_L`) -/

section TorusMassLocTheorem

/-- Tonelli/Fubini bound for cube-averaged indicator fractions: for any `r > 0`, measurable `E`,
and measurable `S` with `volume S < ⊤`,
`∫ y' in E, r⁻³ * (∫ c' in closedCube y' r, S.indicator 1 c') ≤ volume.real S`. -/
lemma integral_cubeIndicatorAvg_le_volume {E S : Set Vec3} {r : ℝ} (hr : 0 < r)
    (_hE_m : MeasurableSet E) (hS_m : MeasurableSet S) (hS_fin : volume S < ⊤) :
    ∫ y' in E, ((r ^ 3)⁻¹ * ∫ c' in closedCube y' r, S.indicator (fun _ => (1 : ℝ)) c') ≤
      volume.real S := by
  let f : Vec3 → ℝ := S.indicator fun _ => (1 : ℝ)
  have hf_int : Integrable f volume :=
    (integrable_indicator_iff hS_m).2 (integrableOn_const hS_fin.ne)
  have hf_nn : ∀ c', 0 ≤ f c' := fun c' => Set.indicator_nonneg (fun _ _ => zero_le_one) c'
  have hcont : Continuous (fun y' : Vec3 => ∫ c' in closedCube y' r, f c') :=
    continuous_setIntegral_closedCube hr.le hf_int
  let K : Vec3 → Vec3 → ℝ≥0∞ := fun y' c' =>
    (closedCube 0 r).indicator (fun _ => (1 : ℝ≥0∞)) (c' - y') * ENNReal.ofReal (f c')
  have hK_meas : AEMeasurable (Function.uncurry K) ((volume.restrict E).prod volume) := by
    have h1 : Measurable (fun p : Vec3 × Vec3 =>
        (closedCube 0 r).indicator (fun _ => (1 : ℝ≥0∞)) (p.2 - p.1)) :=
      (measurable_const.indicator (measurableSet_closedCube 0 r)).comp
        (continuous_snd.sub continuous_fst).measurable
    have h2 : AEMeasurable (fun p : Vec3 × Vec3 => ENNReal.ofReal (f p.2))
        ((volume.restrict E).prod volume) :=
      hf_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
    exact h1.aemeasurable.mul h2
  have hinner : ∀ y' : Vec3,
      ENNReal.ofReal (∫ c' in closedCube y' r, f c') = ∫⁻ c' : Vec3, K y' c' := fun y' => by
    rw [← integral_indicator (measurableSet_closedCube y' r),
      ofReal_integral_eq_lintegral_ofReal (hf_int.indicator (measurableSet_closedCube y' r))
        (Eventually.of_forall fun c' => Set.indicator_nonneg (fun z _ => hf_nn z) c')]
    refine lintegral_congr fun c' => ?_
    dsimp only [K]
    have hmem : c' - y' ∈ closedCube 0 r ↔ c' ∈ closedCube y' r := by
      simpa [zero_add] using (mem_closedCube_sub_iff (c := (0 : Vec3)) (a := y') (x := c') (s := r))
    by_cases hc : c' ∈ closedCube y' r
    · rw [Set.indicator_of_mem hc, Set.indicator_of_mem (hmem.2 hc), one_mul]
    · rw [Set.indicator_of_notMem hc, Set.indicator_of_notMem (mt hmem.1 hc),
        ENNReal.ofReal_zero, zero_mul]
  have hton : ∫⁻ y' in E, ENNReal.ofReal (∫ c' in closedCube y' r, f c') ≤
      ENNReal.ofReal (r ^ 3 * volume.real S) := by
    calc ∫⁻ y' in E, ENNReal.ofReal (∫ c' in closedCube y' r, f c')
        = ∫⁻ y' in E, ∫⁻ c' : Vec3, K y' c' := lintegral_congr hinner
      _ = ∫⁻ c' : Vec3, ∫⁻ y' in E, K y' c' := lintegral_lintegral_swap hK_meas
      _ ≤ ∫⁻ c' : Vec3, ENNReal.ofReal (r ^ 3) * ENNReal.ofReal (f c') := by
          refine lintegral_mono fun c' => ?_
          dsimp only [K]
          have hind : ∀ y' : Vec3,
              (closedCube 0 r).indicator (fun _ => (1 : ℝ≥0∞)) (c' - y') =
                (closedCube c' r).indicator (fun _ => (1 : ℝ≥0∞)) y' := fun y' => by
            have hmem : c' - y' ∈ closedCube 0 r ↔ y' ∈ closedCube c' r := by
              simp only [mem_closedCube, PiLp.sub_apply, PiLp.zero_apply, sub_zero]
              exact forall_congr' fun i => by rw [abs_sub_comm]
            by_cases hy : y' ∈ closedCube c' r
            · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hmem.2 hy)]
            · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt hmem.1 hy)]
          simp_rw [hind]
          rw [lintegral_mul_const _ (measurable_const.indicator (measurableSet_closedCube c' r))]
          gcongr
          calc ∫⁻ y' in E, (closedCube c' r).indicator (fun _ => (1 : ℝ≥0∞)) y'
              ≤ ∫⁻ y' : Vec3, (closedCube c' r).indicator (fun _ => (1 : ℝ≥0∞)) y' :=
                (lintegral_mono_set (Set.subset_univ E)).trans_eq (by rw [Measure.restrict_univ])
            _ = volume (closedCube c' r) := by
                rw [lintegral_indicator (measurableSet_closedCube c' r), lintegral_const,
                  one_mul, Measure.restrict_apply_univ]
            _ = ENNReal.ofReal (r ^ 3) := volume_closedCube c' hr.le
      _ = ENNReal.ofReal (r ^ 3) * ∫⁻ c' : Vec3, ENNReal.ofReal (f c') :=
          lintegral_const_mul'' _ hf_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      _ = ENNReal.ofReal (r ^ 3) * ENNReal.ofReal (volume.real S) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall hf_nn)]
          dsimp only [f]
          rw [integral_indicator hS_m, setIntegral_const, smul_eq_mul, mul_one]
      _ = ENNReal.ofReal (r ^ 3 * volume.real S) := (ENNReal.ofReal_mul (pow_nonneg hr.le 3)).symm
  have hnn : ∀ y' : Vec3, 0 ≤ ∫ c' in closedCube y' r, f c' := fun y' =>
    setIntegral_nonneg (measurableSet_closedCube y' r) fun c' _ => hf_nn c'
  have hint_E : IntegrableOn (fun y' : Vec3 => ∫ c' in closedCube y' r, f c') E volume := by
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (∫⁻ y' in E, ‖∫ c' in closedCube y' r, f c'‖ₑ) =
        ∫⁻ y' in E, ENNReal.ofReal (∫ c' in closedCube y' r, f c') :=
      lintegral_congr fun y' => Real.enorm_eq_ofReal (hnn y')
    rw [heq]; exact lt_of_le_of_lt hton ENNReal.ofReal_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal hint_E (Eventually.of_forall hnn)] at hton
  have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pow_nonneg hr.le 3) ENNReal.toReal_nonneg)).1 hton
  rw [integral_const_mul]
  calc (r ^ 3)⁻¹ * ∫ y' in E, (∫ c' in closedCube y' r, f c')
      ≤ (r ^ 3)⁻¹ * (r ^ 3 * volume.real S) := mul_le_mul_of_nonneg_left hreal (by positivity)
    _ = volume.real S := by field_simp [(pow_pos hr 3).ne']

/-- Uniform probability measure on `closedCube y' r` for applying `core_T1`, `core_T2`, and
`levelW_fraction_strict` in rescaled coordinates. -/
def uniformClosedCubeMeasure (y' : Vec3) (r : ℝ) : Measure Vec3 :=
  (ENNReal.ofReal (r ^ 3))⁻¹ • (volume : Measure Vec3).restrict (closedCube y' r)

lemma uniformClosedCubeMeasure_isProbabilityMeasure (y' : Vec3) {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (uniformClosedCubeMeasure y' r) := by
  refine ⟨?_⟩
  unfold uniformClosedCubeMeasure
  rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, volume_closedCube y' hr.le]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (pow_pos hr 3)).ne' ENNReal.ofReal_ne_top

/-- Exact probability-integral representation of `(blockDivFreeProj s hs).localFieldLevel` on
`A_loc = cubeTranslateCLM ... x (torusFieldCont ... q)` in `R_*`-rescaled coordinates! -/
lemma localFieldLevel_cubeTranslateCLM_eq_prob_integral {n_e n'_e R_loc R_star τ b : ℝ}
    (hn' : 0 < n'_e) (hle : n_e + 2 * R_loc ≤ n'_e) (hR : 0 < R_star) (hb : 0 ≤ b)
    {s : ℕ} (hs : 0 < (s : ℝ)) (L : ℕ) (τ₀ : Vec3) (q : EuclideanSpace ℝ (SincIdx L))
    {x y' : Vec3} (hx : x ∈ closedCenteredCube n_e)
    (hyR : ‖R_star • y'‖ + Real.sqrt 3 * (b + (s : ℝ)) ≤ R_loc) :
    let r_u : ℝ := (2 * b + (s : ℝ)) / R_star
    let A_loc : RealFieldL2 := cubeTranslateCLM n'_e hn' R_loc x (torusFieldCont L τ₀ n'_e q)
    (PartII.blockDivFreeProj (s : ℝ) hs).localFieldLevel τ b (R_star • y') A_loc =
      ∫ c' : Vec3, sat τ (torusBlockFieldMass L τ₀
          (x + R_star • c' - originCubeCenter (s : ℝ)) s hs q / (s : ℝ) ^ 3)
        ∂uniformClosedCubeMeasure y' r_u := by
  intro r_u A_loc
  have h2bs : 0 < 2 * b + (s : ℝ) := by linarith
  have hru : 0 < r_u := div_pos h2bs hR
  unfold BlockProj.localFieldLevel uniformClosedCubeMeasure
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal (pow_nonneg hru.le 3),
    smul_eq_mul]
  -- Rescale `z = R_star • c'` from `closedCube y' r_u` onto `closedCube (R_star • y') (2 b + s)`
  have hpre : (fun c' : Vec3 => R_star • c') ⁻¹' closedCube (R_star • y') (2 * b + (s : ℝ)) =
      closedCube y' r_u := by
    ext c'
    simp only [Set.mem_preimage, mem_closedCube, PiLp.smul_apply, smul_eq_mul, ← mul_sub,
      abs_mul, abs_of_pos hR]
    refine forall_congr' fun i => ?_
    dsimp only [r_u]
    have hdiv : (2 * b + (s : ℝ)) / R_star / 2 = (2 * b + (s : ℝ)) / 2 / R_star := by ring
    rw [hdiv, le_div_iff₀ hR, mul_comm]
  have hchange : ∫ z in closedCube (R_star • y') (2 * b + (s : ℝ)),
        (PartII.blockDivFreeProj (s : ℝ) hs).satLevel τ z A_loc =
      R_star ^ 3 * ∫ c' in closedCube y' r_u,
        (PartII.blockDivFreeProj (s : ℝ) hs).satLevel τ (R_star • c') A_loc := by
    have h1 := integral_comp_add_smul_vec3 hR (0 : Vec3)
      (f := (closedCube (R_star • y') (2 * b + (s : ℝ))).indicator
        (fun z => (PartII.blockDivFreeProj (s : ℝ) hs).satLevel τ z A_loc))
    simp only [zero_add, smul_eq_mul] at h1
    rw [integral_indicator (measurableSet_closedCube _ _)] at h1
    have hind : (fun c' : Vec3 => (closedCube (R_star • y') (2 * b + (s : ℝ))).indicator
          (fun z => (PartII.blockDivFreeProj (s : ℝ) hs).satLevel τ z A_loc) (R_star • c')) =
        (closedCube y' r_u).indicator
          (fun c' => (PartII.blockDivFreeProj (s : ℝ) hs).satLevel τ (R_star • c') A_loc) := by
      funext c'
      by_cases hc : c' ∈ closedCube y' r_u
      · have hz : R_star • c' ∈ closedCube (R_star • y') (2 * b + (s : ℝ)) := by rwa [← hpre] at hc
        simp [hc, hz]
      · have hz : R_star • c' ∉ closedCube (R_star • y') (2 * b + (s : ℝ)) := by rwa [← hpre] at hc
        simp [hc, hz]
    rw [hind, integral_indicator (measurableSet_closedCube _ _)] at h1
    rw [h1, ← mul_assoc, mul_inv_cancel₀ (pow_pos hR 3).ne', one_mul]
  rw [hchange]
  have hcongr : ∫ c' in closedCube y' r_u,
        (PartII.blockDivFreeProj (s : ℝ) hs).satLevel τ (R_star • c') A_loc =
      ∫ c' in closedCube y' r_u,
        sat τ (torusBlockFieldMass L τ₀ (x + R_star • c' - originCubeCenter (s : ℝ)) s hs q / (s : ℝ) ^ 3) := by
    refine setIntegral_congr_fun (measurableSet_closedCube _ _) fun c' hc' => ?_
    have hz_mem : R_star • c' ∈ closedCube (R_star • y') (2 * b + (s : ℝ)) := by rwa [← hpre] at hc'
    have hdiff : ‖R_star • c' - R_star • y'‖ ≤ Real.sqrt 3 * (b + (s : ℝ) / 2) := by
      have hsq : ‖R_star • c' - R_star • y'‖ ^ 2 ≤ 3 * (b + (s : ℝ) / 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hle_i : ∀ i : Fin 3, ‖(R_star • c' - R_star • y') i‖ ^ 2 ≤ (b + (s : ℝ) / 2) ^ 2 := fun i => by
          have hi := mem_closedCube.1 hz_mem i
          rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
          have hhi : |(R_star • c') i - (R_star • y') i| ≤ b + (s : ℝ) / 2 := by linarith
          simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hhi
        calc ∑ i : Fin 3, ‖(R_star • c' - R_star • y') i‖ ^ 2
            ≤ ∑ _i : Fin 3, (b + (s : ℝ) / 2) ^ 2 := Finset.sum_le_sum fun i _ => hle_i i
          _ = 3 * (b + (s : ℝ) / 2) ^ 2 := by simp
      have hsq' : ‖R_star • c' - R_star • y'‖ ^ 2 ≤ (Real.sqrt 3 * (b + (s : ℝ) / 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; exact hsq
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq'
    have hzR : ‖R_star • c'‖ + Real.sqrt 3 * ((s : ℝ) / 2) ≤ R_loc := by
      have htri : ‖R_star • c'‖ ≤ ‖R_star • y'‖ + ‖R_star • c' - R_star • y'‖ := by
        calc ‖R_star • c'‖ = ‖R_star • y' + (R_star • c' - R_star • y')‖ := by abel_nf
          _ ≤ ‖R_star • y'‖ + ‖R_star • c' - R_star • y'‖ := norm_add_le _ _
      linarith
    unfold BlockProj.satLevel
    rw [blockDivFreeProj_blockEnergy_cubeTranslateCLM_torus hn' hle hs L τ₀ q hx hzR]
  rw [hcongr, ← mul_assoc]
  congr 1
  dsimp only [r_u]
  rw [div_pow]
  field_simp [h2bs.ne', hR.ne']

private lemma measureReal_affine_image (x : Vec3) {R : ℝ} (hR : 0 < R)
    {S' : Set Vec3} (hS'_m : MeasurableSet S') :
    MeasurableSet ((fun c' : Vec3 => x + R • c') '' S') ∧
      volume.real ((fun c' : Vec3 => x + R • c') '' S') / R ^ 3 = volume.real S' := by
  let T : Vec3 ≃ₜ Vec3 := (Homeomorph.smulOfNeZero R hR.ne').trans (Homeomorph.addLeft x)
  have himg : (fun c' : Vec3 => x + R • c') '' S' = T.symm ⁻¹' S' := by
    ext z; constructor
    · rintro ⟨c', hc', rfl⟩
      change R⁻¹ • (-x + (x + R • c')) ∈ S'
      rw [neg_add_cancel_left, inv_smul_smul₀ hR.ne']; exact hc'
    · intro hz; exact ⟨T.symm z, hz, T.apply_symm_apply z⟩
  have hm_img : MeasurableSet ((fun c' : Vec3 => x + R • c') '' S') := by
    rw [himg]; exact T.symm.continuous.measurable hS'_m
  refine ⟨hm_img, ?_⟩
  have hsmul_m : MeasurableSet (R • S') := by
    have heq : R • S' = (Homeomorph.smulOfNeZero R hR.ne') '' S' := rfl
    rw [heq]
    exact (Homeomorph.smulOfNeZero R hR.ne').measurableEmbedding.measurableSet_image.2 hS'_m
  have hvol : volume ((fun c' : Vec3 => x + R • c') '' S') = ENNReal.ofReal (R ^ 3) * volume S' := by
    have hrew : (fun c' : Vec3 => x + R • c') '' S' = (fun z : Vec3 => z - x) ⁻¹' (R • S') := by
      ext z; simp only [Set.mem_image, Set.mem_preimage, Set.mem_smul_set]
      constructor
      · rintro ⟨c', hc', rfl⟩; exact ⟨c', hc', by abel⟩
      · rintro ⟨c', hc', h⟩; exact ⟨c', hc', by rw [h]; abel⟩
    rw [hrew, (measurePreserving_sub_right (volume : Measure Vec3) x).measure_preimage
        hsmul_m.nullMeasurableSet,
      Measure.addHaar_smul volume R S', finrank_euclideanSpace_fin, abs_of_pos (pow_pos hR 3)]
  rw [Measure.real, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR.le 3)]
  change R ^ 3 * volume.real S' / R ^ 3 = volume.real S'
  field_simp [(pow_pos hR 3).ne']

private lemma setIntegral_scale_vec3 {R : ℝ} (hR : 0 < R) {S_phys S_u : Set Vec3} {f : Vec3 → ℝ}
    (hSm : MeasurableSet S_phys) (hpre : (fun y' : Vec3 => R • y') ⁻¹' S_phys = S_u) :
    ∫ y in S_phys, f y = R ^ 3 * ∫ y' in S_u, f (R • y') := by
  have hch := integral_comp_add_smul_vec3 hR (0 : Vec3) (f := S_phys.indicator f)
  simp only [zero_add, smul_eq_mul] at hch
  rw [integral_indicator hSm] at hch
  have hind : (fun y' : Vec3 => S_phys.indicator f (R • y')) =
      S_u.indicator (fun y' => f (R • y')) := by
    funext y'; by_cases hy : y' ∈ S_u
    · have hp : R • y' ∈ S_phys := by rwa [← hpre] at hy
      simp [hy, hp]
    · have hp : R • y' ∉ S_phys := by rwa [← hpre] at hy
      simp [hy, hp]
  have hSu_m : MeasurableSet S_u := hpre ▸ (continuous_const_smul R).measurable hSm
  rw [hind, integral_indicator hSu_m] at hch
  rw [hch, ← mul_assoc, mul_inv_cancel₀ (pow_pos hR 3).ne', one_mul]

private lemma torus_massloc_step4_helper {C_unit Bad_tot : Set Vec3} {H : Set (Fin 3 → ℤ)}
    {L_aux L_C r_m r_k R_star V_hi N_H p_k : ℝ} {d_k : Vec3 → ℝ}
    (hL_pos : 0 < L_aux) (_hR_pos : 0 < R_star) (hrm_nn : 0 ≤ r_m) (h2r : 2 * r_m < L_aux) (hrk_pos : 0 < r_k)
    (hp_pos : 0 < p_k)
    (hC_eq : C_unit = openCube (0 : Vec3) L_C)
    (hH_sub_C : ∀ z ∈ H, latticeCube L_aux z ⊆ C_unit)
    (hVhi_le : V_hi ≤ volume.real (⋃ z ∈ H, latticeCube L_aux z))
    (hBad_m : MeasurableSet Bad_tot) (hBad_fin : volume Bad_tot < ⊤)
    (hBad_le : volume.real Bad_tot ≤ N_H)
    (hd_cont : Continuous d_k) (hd_nn : ∀ y, 0 ≤ d_k y)
    (hT : ∀ z ∈ H, ∀ y' ∈ openCube (WithLp.toLp 2 fun i : Fin 3 => (z i : ℝ) * L_aux) (L_aux - 2 * r_m),
      ((r_k ^ 3)⁻¹ * ∫ c' in closedCube y' r_k, Bad_tot.indicator (fun _ => (1 : ℝ)) c') < p_k →
      d_k (R_star • y') = 1) :
    (1 - 2 * r_m / L_aux) ^ 3 * V_hi - N_H / p_k ≤ ∫ y' in C_unit, d_k (R_star • y') := by
  have hLm_pos : 0 < L_aux - 2 * r_m := by linarith
  have hC_m : MeasurableSet C_unit := hC_eq ▸ measurableSet_openCube _ _
  let E_int : Set Vec3 :=
    ⋃ z ∈ H, openCube (WithLp.toLp 2 fun i : Fin 3 => (z i : ℝ) * L_aux) (L_aux - 2 * r_m)
  have hsub_lat : ∀ z : Fin 3 → ℤ,
      openCube (WithLp.toLp 2 fun i : Fin 3 => (z i : ℝ) * L_aux) (L_aux - 2 * r_m) ⊆
        latticeCube L_aux z := fun z y' hy' i => by
    have hi := hy' i; simp only [Set.mem_Ioo] at hi ⊢; exact ⟨by linarith, by linarith⟩
  have hE_m : MeasurableSet E_int :=
    MeasurableSet.biUnion (Set.to_countable H) fun _ _ => measurableSet_openCube _ _
  have hE_sub : E_int ⊆ C_unit := Set.iUnion₂_subset fun z hz => (hsub_lat z).trans (hH_sub_C z hz)
  have hE_fin : volume E_int ≠ ⊤ :=
    ne_top_of_le_ne_top (hC_eq ▸ volume_openCube_lt_top _ _).ne (measure_mono hE_sub)
  have hdisjH : Pairwise (Function.onFun Disjoint fun z : H => latticeCube L_aux z.1) :=
    fun z₁ z₂ hne => pairwise_disjoint_latticeCube hL_pos fun heq => hne (Subtype.ext heq)
  have hdisjE : Pairwise (Function.onFun Disjoint fun z : H =>
      openCube (WithLp.toLp 2 fun i : Fin 3 => (z.1 i : ℝ) * L_aux) (L_aux - 2 * r_m)) :=
    fun z₁ z₂ hne => (hdisjH hne).mono (hsub_lat z₁.1) (hsub_lat z₂.1)
  have hvol_E : volume E_int = ENNReal.ofReal ((1 - 2 * r_m / L_aux) ^ 3) *
      volume (⋃ z ∈ H, latticeCube L_aux z) := by
    have hE_rew : E_int = ⋃ z : H,
        openCube (WithLp.toLp 2 fun i : Fin 3 => (z.1 i : ℝ) * L_aux) (L_aux - 2 * r_m) := by
      ext y'; simp [E_int]
    have hU_rew : (⋃ z ∈ H, latticeCube L_aux z) = ⋃ z : H, latticeCube L_aux z.1 := by ext y'; simp
    rw [hE_rew, hU_rew, measure_iUnion hdisjE (fun _ => measurableSet_openCube _ _),
      measure_iUnion hdisjH (fun z => measurableSet_latticeCube L_aux z.1), ← ENNReal.tsum_mul_left]
    refine tsum_congr fun z => ?_
    rw [volume_openCube _ hLm_pos.le, latticeCube, volume_openCube _ hL_pos.le,
      ← ENNReal.ofReal_mul (pow_nonneg (by rw [sub_nonneg, div_le_one hL_pos]; linarith) 3)]
    congr 1; rw [← mul_pow]; congr 1; field_simp [hL_pos.ne']
  have hE_vol : (1 - 2 * r_m / L_aux) ^ 3 * V_hi ≤ volume.real E_int := by
    rw [Measure.real, hvol_E, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg (by rw [sub_nonneg, div_le_one hL_pos]; linarith) 3)]
    exact mul_le_mul_of_nonneg_left hVhi_le
      (pow_nonneg (by rw [sub_nonneg, div_le_one hL_pos]; linarith) 3)
  let frac : Vec3 → ℝ := fun y' =>
    (r_k ^ 3)⁻¹ * ∫ c' in closedCube y' r_k, Bad_tot.indicator (fun _ => (1 : ℝ)) c'
  have hfrac_cont : Continuous frac :=
    continuous_const.mul (continuous_setIntegral_closedCube hrk_pos.le
      ((integrable_indicator_iff hBad_m).2 (integrableOn_const hBad_fin.ne)))
  have hfrac_nn : ∀ y' ∈ E_int, 0 ≤ frac y' := fun y' _ =>
    mul_nonneg (by positivity) (setIntegral_nonneg (measurableSet_closedCube _ _) fun _ _ =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have hfrac_int : IntegrableOn frac E_int volume :=
    (hfrac_cont.continuousOn.integrableOn_compact (isCompact_closedCube (0 : Vec3) L_C)).mono_set
      (hE_sub.trans (hC_eq ▸ openCube_subset_closedCube _ _))
  have hfrac_fub : ∫ y' in E_int, frac y' ≤ N_H :=
    (integral_cubeIndicatorAvg_le_volume hrk_pos hE_m hBad_m hBad_fin).trans hBad_le
  have hT_all : ∀ y' ∈ E_int, frac y' < p_k → d_k (R_star • y') = 1 := fun y' hy' hlt => by
    obtain ⟨z, hzH, hy'z⟩ := Set.mem_iUnion₂.1 hy'
    exact hT z hzH y' hy'z hlt
  have hd_int : IntegrableOn (fun y' => d_k (R_star • y')) C_unit volume :=
    ((hd_cont.comp (continuous_const_smul R_star)).continuousOn.integrableOn_compact
      (isCompact_closedCube (0 : Vec3) L_C)).mono_set (hC_eq ▸ openCube_subset_closedCube _ _)
  exact prop_massloc_step4_lower hC_m hE_m hE_sub hE_fin hp_pos (fun y' _ => hd_nn _) hd_int
    hfrac_cont.measurable hfrac_nn hfrac_int hT_all hE_vol hfrac_fub

private lemma torus_massloc_far_disjoint {n_e R_star D_C_unit K_e_bar L_aux b_θ s_r rb : ℝ}
    (hR_pos : 0 < R_star) (hL_pos : 0 < L_aux) (hbθ : 0 < b_θ) (hs0 : 0 < s_r)
    (hne_Ke : n_e / R_star ≤ K_e_bar) (hKe_pos : 0 < K_e_bar)
    (hrb_le : rb ≤ (1 / 5 : ℝ) * L_aux)
    (hDC_eq : D_C_unit = Real.sqrt 3 * (2 * K_e_bar + 2 * (1 + (1 / 5 : ℝ)) * L_aux))
    (hrb_eq : Real.sqrt 3 * ((b_θ + s_r) / R_star) = rb)
    {x y' c' : Vec3} (hx : x ∈ closedCenteredCube n_e)
    (hy'_out : y' ∉ Metric.ball (0 : Vec3) (D_C_unit / 2))
    (hc'Q : c' ∈ closedCube y' ((2 * b_θ + s_r) / R_star)) :
    ∀ w ∈ openCube (x + R_star • c') s_r, w ∉ openCube (0 : Vec3) n_e := by
  intro w hw hw_in
  have hwy' : ‖y'‖ < D_C_unit / 2 := by
    let w' : Vec3 := R_star⁻¹ • (w - x)
    have hw'_bd : ∀ i : Fin 3, |w' i| < K_e_bar := fun i => by
      have hwi : |w i| < n_e / 2 := abs_lt.2 (by simpa [openCube, openCubeD, openBox] using hw_in i)
      have hxi : |x i| ≤ n_e / 2 := abs_le.2 ⟨by linarith [((mem_closedCenteredCube_iff.1 hx) i).1],
        ((mem_closedCenteredCube_iff.1 hx) i).2⟩
      have h1 : |w i - x i| < n_e := by
        calc |w i - x i| ≤ |w i| + |x i| := abs_sub _ _
          _ < n_e := by linarith
      dsimp only [w']; rw [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, abs_mul,
        abs_of_pos (inv_pos.2 hR_pos)]
      calc R_star⁻¹ * |w i - x i| < R_star⁻¹ * n_e := mul_lt_mul_of_pos_left h1 (inv_pos.2 hR_pos)
        _ = n_e / R_star := by rw [div_eq_inv_mul]
        _ ≤ K_e_bar := hne_Ke
    have hw'_norm : ‖w'‖ < Real.sqrt 3 * K_e_bar := by
      have hsq : ‖w'‖ ^ 2 < (Real.sqrt 3 * K_e_bar) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
          (by rw [Real.norm_eq_abs, sq_abs]; simpa [sq_abs] using
            (sq_lt_sq₀ (abs_nonneg _) hKe_pos.le).2 (hw'_bd i) : ‖w' i‖ ^ 2 < K_e_bar ^ 2)
        simpa using hsum
      exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).1 hsq
    have hdist : ‖y' - w'‖ ≤ rb := by
      have hcoord : ∀ i : Fin 3, |(y' - w') i| ≤ (b_θ + s_r) / R_star := fun i => by
        have hc_i := mem_closedCube.1 hc'Q i
        have hw_i : |w i - (x i + R_star * c' i)| < s_r / 2 := abs_lt.2 (by
          have h := hw i
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Set.mem_Ioo] at h
          exact ⟨by linarith, by linarith⟩)
        have hcw : |c' i - w' i| < (s_r / R_star) / 2 := by
          dsimp only [w']
          rw [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
          have heq : c' i - R_star⁻¹ * (w i - x i) = -R_star⁻¹ * (w i - (x i + R_star * c' i)) := by
            field_simp [hR_pos.ne']; ring
          rw [heq, abs_mul, abs_neg, abs_of_pos (inv_pos.2 hR_pos)]
          calc R_star⁻¹ * |w i - (x i + R_star * c' i)| < R_star⁻¹ * (s_r / 2) :=
                mul_lt_mul_of_pos_left hw_i (inv_pos.2 hR_pos)
            _ = (s_r / R_star) / 2 := by ring
        rw [PiLp.sub_apply]
        have htri : |y' i - w' i| ≤ |y' i - c' i| + |c' i - w' i| := by
          calc |y' i - w' i| = |(y' i - c' i) + (c' i - w' i)| := by ring_nf
            _ ≤ |y' i - c' i| + |c' i - w' i| := abs_add_le _ _
        rw [abs_sub_comm (y' i) (c' i)] at htri
        have heq : ((2 * b_θ + s_r) / R_star) / 2 + (s_r / R_star) / 2 = (b_θ + s_r) / R_star := by ring
        linarith
      have hsq : ‖y' - w'‖ ^ 2 ≤ (Real.sqrt 3 * ((b_θ + s_r) / R_star)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        calc ∑ i : Fin 3, ‖(y' - w') i‖ ^ 2
            ≤ ∑ _i : Fin 3, ((b_θ + s_r) / R_star) ^ 2 := Finset.sum_le_sum fun i _ => by
              rw [Real.norm_eq_abs, sq_abs]
              simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 (hcoord i)
          _ = 3 * ((b_θ + s_r) / R_star) ^ 2 := by simp
      have h1 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
      linarith
    have htri : ‖y'‖ ≤ ‖w'‖ + ‖y' - w'‖ := by
      calc ‖y'‖ = ‖w' + (y' - w')‖ := by abel_nf
        _ ≤ ‖w'‖ + ‖y' - w'‖ := norm_add_le _ _
    have hsq3_ge1 : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hL_cmp : (1 / 5 : ℝ) * L_aux ≤ Real.sqrt 3 * ((1 + (1 / 5 : ℝ)) * L_aux) := by
      have h1 : (1 / 5 : ℝ) * L_aux ≤ (1 + (1 / 5 : ℝ)) * L_aux := by linarith
      exact h1.trans (le_mul_of_one_le_left (by linarith) hsq3_ge1)
    have hDC_half : D_C_unit / 2 = Real.sqrt 3 * K_e_bar + Real.sqrt 3 * ((1 + (1 / 5 : ℝ)) * L_aux) := by
      rw [hDC_eq]; ring
    linarith
  exact hy'_out (by simpa [Metric.mem_ball, dist_zero_right] using hwy')

private lemma uniformClosedCubeMeasure_toReal_le_indicator {y' : Vec3} {r : ℝ} (hr : 0 < r)
    {A B : Set Vec3} (hB_m : MeasurableSet B)
    (hsub : closedCube y' r ∩ A ⊆ closedCube y' r ∩ B) :
    (uniformClosedCubeMeasure y' r A).toReal ≤
      (r ^ 3)⁻¹ * ∫ c' in closedCube y' r, B.indicator (fun _ => (1 : ℝ)) c' := by
  unfold uniformClosedCubeMeasure
  rw [Measure.smul_apply, Measure.restrict_apply' (measurableSet_closedCube _ _), smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (pow_nonneg hr.le 3)]
  have hcomm : A ∩ closedCube y' r = closedCube y' r ∩ A := Set.inter_comm _ _
  rw [hcomm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [setIntegral_indicator hB_m, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  exact ENNReal.toReal_mono
    (ne_top_of_le_ne_top (volume_closedCube_lt_top y' r).ne (measure_mono Set.inter_subset_left))
    (measure_mono hsub)

private lemma torus_massloc_step4A_core {α κ : ℝ} (D : ConcreteDesign α κ) {lam : ℝ} {L : ℕ}
    (hs0 : 0 < (D.s_nat lam : ℝ)) (hn' : 0 < D.n'_e lam)
    (hR_pos : 0 < D.R_star lam) (hL_pos : 0 < D.L_aux)
    (hgs0 : 0 < D.g_s lam) (hbθ0 : 0 < D.b_θ lam)
    (hne_n' : D.n_e lam + 2 * D.R_loc lam ≤ D.n'_e lam)
    (hRloc1 : D.r_W lam + D.R_c lam + Real.sqrt 3 * (D.b_θ lam + (D.s_nat lam : ℝ)) ≤ D.R_loc lam)
    (hRc_far : D.R_c lam + D.R_c lam / 2 ≤ D.r_W lam + D.R_c lam)
    (hrb_le : (1 / 5 : ℝ) * D.L_aux / 2 + Real.sqrt 3 * ((D.s_nat lam : ℝ) / D.R_star lam) ≤
      (1 / 5 : ℝ) * D.L_aux)
    {H : Set (Fin 3 → ℤ)} {Bad_tot : Set Vec3} {V_hi N_H : ℝ}
    (hH_sub_C : ∀ z ∈ H, latticeCube D.L_aux z ⊆
      openCube (0 : Vec3) (2 * D.K_e_bar + 2 * (1 + (1 / 5 : ℝ)) * D.L_aux))
    (hC_unit_norm_R : ∀ {y' : Vec3},
      y' ∈ openCube (0 : Vec3) (2 * D.K_e_bar + 2 * (1 + (1 / 5 : ℝ)) * D.L_aux) →
      ‖D.R_star lam • y'‖ < D.R_c lam / 2)
    (hVhi_le : V_hi ≤ volume.real (⋃ z ∈ H, latticeCube D.L_aux z))
    (hBad_tot_m : MeasurableSet Bad_tot) (hBad_tot_fin : volume Bad_tot < ⊤)
    (hBad_tot_le : volume.real Bad_tot ≤ N_H)
    (hVd_ge : D.V_flat ≤
      (1 - 2 * ((1 / 5 : ℝ) * D.L_aux / 2 + Real.sqrt 3 * ((D.s_nat lam : ℝ) / D.R_star lam)) /
          D.L_aux) ^ 3 * V_hi - N_H / ((3 / 16 : ℝ) / D.ρ_star))
    (q : EuclideanSpace ℝ (SincIdx L)) {x : Vec3} (hx : x ∈ closedCenteredCube (D.n_e lam))
    (hBad_tot_mem : ∀ {z : Fin 3 → ℤ}, z ∈ H → ∀ {c' : Vec3},
      closedCube c' ((D.s_nat lam : ℝ) / D.R_star lam) ⊆ latticeCube D.L_aux z →
      coreThresholdLow ((D.s_nat lam : ℝ) ^ 3) (D.τ lam) (1 / 4) (1 / 4) (D.g_s lam) <
        torusBlockFieldMass L halfVec
          (x + D.R_star lam • c' - originCubeCenter (D.s_nat lam : ℝ)) (D.s_nat lam) hs0 q →
      c' ∈ Bad_tot) :
    D.V_flat ≤ ∫ y' in openCube (0 : Vec3) (2 * D.K_e_bar + 2 * (1 + (1 / 5 : ℝ)) * D.L_aux),
      depInd (PartII.blockDivFreeProj (D.s_nat lam : ℝ) hs0) (D.τ lam) (D.b_θ lam) (D.g_s lam)
        (D.R_star lam • y')
        (cubeTranslateCLM (D.n'_e lam) hn' (D.R_loc lam) x (torusFieldCont L halfVec (D.n'_e lam) q)) := by
  have hτ0 : 0 < D.τ lam := mul_pos (by linarith only [D.hρs]) hgs0
  have hsr_pos : 0 < (D.s_nat lam : ℝ) / D.R_star lam := div_pos hs0 hR_pos
  have hRc0 : 0 < D.R_c lam := mul_pos D.D_C_unit_pos hR_pos
  have hrb_nn : 0 ≤ (1 / 5 : ℝ) * D.L_aux / 2 + Real.sqrt 3 * ((D.s_nat lam : ℝ) / D.R_star lam) := by
    positivity
  have h2rb : 2 * ((1 / 5 : ℝ) * D.L_aux / 2 + Real.sqrt 3 * ((D.s_nat lam : ℝ) / D.R_star lam)) <
      D.L_aux := by linarith only [hrb_le, hL_pos]
  have hr_core_pos : 0 < (2 * D.b_θ lam + (D.s_nat lam : ℝ)) / D.R_star lam :=
    div_pos (by linarith only [hbθ0, hs0]) hR_pos
  have hρs0 : 0 < D.ρ_star := by linarith only [D.hρs]
  have hpd_pos : 0 < (3 / 16 : ℝ) / D.ρ_star := div_pos (by norm_num) hρs0
  have hu_cont : Continuous (fun c' : Vec3 =>
      torusBlockFieldMass L halfVec
        (x + D.R_star lam • c' - originCubeCenter (D.s_nat lam : ℝ)) (D.s_nat lam) hs0 q) :=
    (continuous_torusBlockFieldMass_center L halfVec hs0 q).comp
      (continuous_const.add (continuous_const_smul (D.R_star lam)))
  have hd_cont : Continuous (fun y : Vec3 =>
      depInd (PartII.blockDivFreeProj (D.s_nat lam : ℝ) hs0) (D.τ lam) (D.b_θ lam) (D.g_s lam) y
        (cubeTranslateCLM (D.n'_e lam) hn' (D.R_loc lam) x (torusFieldCont L halfVec (D.n'_e lam) q))) :=
    continuous_uncurry_left_t
      (continuous_depInd_prod (PartII.blockDivFreeProj (D.s_nat lam : ℝ) hs0) hτ0 hbθ0 (D.g_s lam))
      (cubeTranslateCLM (D.n'_e lam) hn' (D.R_loc lam) x (torusFieldCont L halfVec (D.n'_e lam) q))
  have hstep4 := torus_massloc_step4_helper hL_pos hR_pos hrb_nn h2rb hr_core_pos hpd_pos rfl
    hH_sub_C hVhi_le hBad_tot_m hBad_tot_fin hBad_tot_le hd_cont
    (fun y => (depInd_mem_Icc _ _ _ _ _ _).1) fun z hzH y' hy'z hfrac_lt => by
      by_contra hne1
      have hlt1 : depInd (PartII.blockDivFreeProj (D.s_nat lam : ℝ) hs0) (D.τ lam) (D.b_θ lam)
          (D.g_s lam) (D.R_star lam • y')
          (cubeTranslateCLM (D.n'_e lam) hn' (D.R_loc lam) x (torusFieldCont L halfVec (D.n'_e lam) q)) < 1 :=
        lt_of_le_of_ne (depInd_mem_Icc _ _ _ _ _ _).2 hne1
      have hgt : (3 / 4 : ℝ) * D.g_s lam <
          (PartII.blockDivFreeProj (D.s_nat lam : ℝ) hs0).localFieldLevel (D.τ lam) (D.b_θ lam)
            (D.R_star lam • y')
            (cubeTranslateCLM (D.n'_e lam) hn' (D.R_loc lam) x (torusFieldCont L halfVec (D.n'_e lam) q)) :=
        (chiProfile_lt_one_iff hgs0).1 hlt1
      have hy'_in_C := hH_sub_C z hzH fun i => by
        have hi := hy'z i
        simp only [Set.mem_Ioo] at hi
        change y' i ∈ Set.Ioo ((WithLp.toLp 2 fun j : Fin 3 => (z j : ℝ) * D.L_aux) i - D.L_aux / 2)
          ((WithLp.toLp 2 fun j : Fin 3 => (z j : ℝ) * D.L_aux) i + D.L_aux / 2)
        simp only [Set.mem_Ioo]
        exact ⟨by linarith only [hi.1, hrb_nn], by linarith only [hi.2, hrb_nn]⟩
      have hy'_norm : ‖D.R_star lam • y'‖ < D.R_c lam / 2 := hC_unit_norm_R hy'_in_C
      have hyR : ‖D.R_star lam • y'‖ + Real.sqrt 3 * (D.b_θ lam + (D.s_nat lam : ℝ)) ≤ D.R_loc lam := by
        linarith only [hy'_norm, hRc_far, hRloc1, hRc0]
      have hloc := localFieldLevel_cubeTranslateCLM_eq_prob_integral (τ := D.τ lam) hn' hne_n' hR_pos
        hbθ0.le hs0 L halfVec q hx hyR
      dsimp only at hloc
      rw [hloc] at hgt
      have : IsProbabilityMeasure
          (uniformClosedCubeMeasure y' ((2 * D.b_θ lam + (D.s_nat lam : ℝ)) / D.R_star lam)) :=
        uniformClosedCubeMeasure_isProbabilityMeasure y' hr_core_pos
      have hx'_lt : (1 - (1 / 4 : ℝ)) * (1 - (1 / 4 : ℝ)) * D.g_s lam < D.τ lam := by
        unfold ConcreteDesign.τ
        have hm := mul_le_mul_of_nonneg_right D.hρs hgs0.le; linarith only [hm, hgs0]
      have hgt' : (1 - (1 / 4 : ℝ)) * D.g_s lam <
          ∫ c' : Vec3, sat (D.τ lam) (torusBlockFieldMass L halfVec
              (x + D.R_star lam • c' - originCubeCenter (D.s_nat lam : ℝ)) (D.s_nat lam) hs0 q /
              (D.s_nat lam : ℝ) ^ 3)
            ∂uniformClosedCubeMeasure y' ((2 * D.b_θ lam + (D.s_nat lam : ℝ)) / D.R_star lam) := by
        rwa [show (1 - (1 / 4 : ℝ)) = 3 / 4 by norm_num]
      have hT1_prob := core_T1
        (μ := uniformClosedCubeMeasure y' ((2 * D.b_θ lam + (D.s_nat lam : ℝ)) / D.R_star lam))
        (volQ := (D.s_nat lam : ℝ) ^ 3) (τ := D.τ lam) (ϑ := 1 / 4) (ϑ' := 1 / 4) (g_s := D.g_s lam)
        (pow_pos hs0 3) hτ0 hgs0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx'_lt
        hu_cont.measurable.aemeasurable
        (Eventually.of_forall fun c' => torusBlockFieldMass_nonneg _ _ _ _ _ _) hgt'
      have hpd_eq : corePd (1 / 4) (1 / 4) (D.g_s lam) (D.τ lam) = (3 / 16 : ℝ) / D.ρ_star := by
        unfold corePd ConcreteDesign.τ
        field_simp [hgs0.ne', hρs0.ne']; ring
      rw [hpd_eq] at hT1_prob
      have hsub_bad :
          closedCube y' ((2 * D.b_θ lam + (D.s_nat lam : ℝ)) / D.R_star lam) ∩
            {c' : Vec3 | coreThresholdLow ((D.s_nat lam : ℝ) ^ 3) (D.τ lam) (1 / 4) (1 / 4) (D.g_s lam) <
              torusBlockFieldMass L halfVec
                (x + D.R_star lam • c' - originCubeCenter (D.s_nat lam : ℝ)) (D.s_nat lam) hs0 q} ⊆
          closedCube y' ((2 * D.b_θ lam + (D.s_nat lam : ℝ)) / D.R_star lam) ∩ Bad_tot := by
        intro c' hc'
        have hc'Q : c' ∈ closedCube y' ((2 * D.b_θ lam + (D.s_nat lam : ℝ)) / D.R_star lam) := hc'.1
        have hc'u : coreThresholdLow ((D.s_nat lam : ℝ) ^ 3) (D.τ lam) (1 / 4) (1 / 4) (D.g_s lam) <
            torusBlockFieldMass L halfVec
              (x + D.R_star lam • c' - originCubeCenter (D.s_nat lam : ℝ)) (D.s_nat lam) hs0 q := hc'.2
        have hsub_z : closedCube c' ((D.s_nat lam : ℝ) / D.R_star lam) ⊆ latticeCube D.L_aux z := by
          intro w' hw' i
          have hy_i := hy'z i; simp only [Set.mem_Ioo] at hy_i ⊢
          have hc_b := abs_le.1 (mem_closedCube.1 hc'Q i)
          have hw_b := abs_le.1 (mem_closedCube.1 hw' i)
          have hrb_ge : (2 * D.b_θ lam + (D.s_nat lam : ℝ)) / D.R_star lam / 2 +
              (D.s_nat lam : ℝ) / D.R_star lam / 2 ≤
              (1 / 5 : ℝ) * D.L_aux / 2 + Real.sqrt 3 * ((D.s_nat lam : ℝ) / D.R_star lam) := by
            have h1 : D.b_θ lam / D.R_star lam = (1 / 5 : ℝ) * D.L_aux / (2 * Real.sqrt 3) := by
              unfold ConcreteDesign.b_θ; field_simp [hR_pos.ne']
            have hsq3 : (1 : ℝ) ≤ Real.sqrt 3 := by
              rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
            have h2 : (1 / 5 : ℝ) * D.L_aux / (2 * Real.sqrt 3) ≤ (1 / 5 : ℝ) * D.L_aux / 2 :=
              div_le_div_of_nonneg_left (by positivity) two_pos (by linarith only [hsq3])
            have h3 : (2 * D.b_θ lam + (D.s_nat lam : ℝ)) / D.R_star lam / 2 +
                (D.s_nat lam : ℝ) / D.R_star lam / 2 =
                D.b_θ lam / D.R_star lam + (D.s_nat lam : ℝ) / D.R_star lam := by ring
            have h4 : (D.s_nat lam : ℝ) / D.R_star lam ≤
                Real.sqrt 3 * ((D.s_nat lam : ℝ) / D.R_star lam) :=
              le_mul_of_one_le_left hsr_pos.le hsq3
            rw [h3, h1]; linarith only [h2, h4]
          exact ⟨by linarith only [hy_i.1, hc_b.1, hw_b.1, hrb_ge],
            by linarith only [hy_i.2, hc_b.2, hw_b.2, hrb_ge]⟩
        exact And.intro hc'Q (hBad_tot_mem hzH hsub_z hc'u)
      have hmeas_le := uniformClosedCubeMeasure_toReal_le_indicator hr_core_pos hBad_tot_m hsub_bad
      exact not_lt_of_ge (lt_of_lt_of_le hT1_prob hmeas_le).le hfrac_lt
  exact hVd_ge.trans hstep4

private lemma torus_massloc_step4B_w {α κ : ℝ} (D : ConcreteDesign α κ) {lam : ℝ} {L : ℕ}
    (hs0 : 0 < (D.s_nat lam : ℝ)) (hn' : 0 < D.n'_e lam)
    (hR_pos : 0 < D.R_star lam) (hL_pos : 0 < D.L_aux)
    (hgs0 : 0 < D.g_s lam) (hgw0 : 0 < D.g_w lam)
    (hne_n' : D.n_e lam + 2 * D.R_loc lam ≤ D.n'_e lam)
    (hgw_sep : (8 / 3 : ℝ) * D.g_s lam ≤ (3 / 8 : ℝ) * D.g_w lam)
    (hRloc_C : D.R_c lam / 2 + Real.sqrt 3 * (D.b lam + (D.s_nat lam : ℝ)) ≤ D.R_loc lam)
    (hrw_ltL : 4 * ((D.s_nat lam : ℝ) / D.R_star lam) < D.L_aux)
    {H : Set (Fin 3 → ℤ)} {Bad_tot : Set Vec3} {V_hi N_H : ℝ}
    (hH_sub_C : ∀ z ∈ H, latticeCube D.L_aux z ⊆
      openCube (0 : Vec3) (2 * D.K_e_bar + 2 * (1 + (1 / 5 : ℝ)) * D.L_aux))
    (hC_unit_norm_R : ∀ {y' : Vec3},
      y' ∈ openCube (0 : Vec3) (2 * D.K_e_bar + 2 * (1 + (1 / 5 : ℝ)) * D.L_aux) →
      ‖D.R_star lam • y'‖ < D.R_c lam / 2)
    (hVhi_le : V_hi ≤ volume.real (⋃ z ∈ H, latticeCube D.L_aux z))
    (hBad_tot_m : MeasurableSet Bad_tot) (hBad_tot_fin : volume Bad_tot < ⊤)
    (hBad_tot_le : volume.real Bad_tot ≤ N_H)
    (hVdw_ge : D.Vw_flat ≤
      (1 - 2 * (2 * ((D.s_nat lam : ℝ) / D.R_star lam)) / D.L_aux) ^ 3 * V_hi - N_H / (3 / 16 : ℝ))
    (q : EuclideanSpace ℝ (SincIdx L)) {x : Vec3} (hx : x ∈ closedCenteredCube (D.n_e lam))
    (hBad_tot_mem : ∀ {z : Fin 3 → ℤ}, z ∈ H → ∀ {c' : Vec3},
      closedCube c' ((D.s_nat lam : ℝ) / D.R_star lam) ⊆ latticeCube D.L_aux z →
      coreThresholdLow ((D.s_nat lam : ℝ) ^ 3) (D.τ lam) (1 / 4) (1 / 4) (D.g_s lam) <
        torusBlockFieldMass L halfVec
          (x + D.R_star lam • c' - originCubeCenter (D.s_nat lam : ℝ)) (D.s_nat lam) hs0 q →
      c' ∈ Bad_tot) :
    D.Vw_flat ≤ ∫ y' in openCube (0 : Vec3) (2 * D.K_e_bar + 2 * (1 + (1 / 5 : ℝ)) * D.L_aux),
      depInd (PartII.blockDivFreeProj (D.s_nat lam : ℝ) hs0) (D.τ_w lam) (D.b lam) (D.g_w lam)
        (D.R_star lam • y')
        (cubeTranslateCLM (D.n'_e lam) hn' (D.R_loc lam) x (torusFieldCont L halfVec (D.n'_e lam) q)) := by
  have hτw0 : 0 < D.τ_w lam := mul_pos two_pos hgw0
  have hb0 : 0 < D.b lam := hs0
  have hrw_nn : 0 ≤ 2 * ((D.s_nat lam : ℝ) / D.R_star lam) := by positivity
  have h2rw : 2 * (2 * ((D.s_nat lam : ℝ) / D.R_star lam)) < D.L_aux := by linarith only [hrw_ltL]
  have hr_w_pos : 0 < (2 * D.b lam + (D.s_nat lam : ℝ)) / D.R_star lam :=
    div_pos (by linarith only [hb0, hs0]) hR_pos
  have hu_cont : Continuous (fun c' : Vec3 =>
      torusBlockFieldMass L halfVec
        (x + D.R_star lam • c' - originCubeCenter (D.s_nat lam : ℝ)) (D.s_nat lam) hs0 q) :=
    (continuous_torusBlockFieldMass_center L halfVec hs0 q).comp
      (continuous_const.add (continuous_const_smul (D.R_star lam)))
  have hd_w_cont : Continuous (fun y : Vec3 =>
      depInd (PartII.blockDivFreeProj (D.s_nat lam : ℝ) hs0) (D.τ_w lam) (D.b lam) (D.g_w lam) y
        (cubeTranslateCLM (D.n'_e lam) hn' (D.R_loc lam) x (torusFieldCont L halfVec (D.n'_e lam) q))) :=
    continuous_uncurry_left_t
      (continuous_depInd_prod (PartII.blockDivFreeProj (D.s_nat lam : ℝ) hs0) hτw0 hb0 (D.g_w lam))
      (cubeTranslateCLM (D.n'_e lam) hn' (D.R_loc lam) x (torusFieldCont L halfVec (D.n'_e lam) q))
  obtain ⟨_, hu'_le_u, hu_hi⟩ := coreThreshold_concrete_bounds (pow_pos hs0 3) D.hρs hgs0
  have hu'_div_le :
      coreThresholdLow ((D.s_nat lam : ℝ) ^ 3) (D.τ lam) (1 / 4) (1 / 4) (D.g_s lam) /
          (D.s_nat lam : ℝ) ^ 3 ≤
        (3 / 4 : ℝ) * D.g_w lam / 2 := by
    rw [div_le_iff₀ (pow_pos hs0 3)]
    have h1 : coreThresholdLow ((D.s_nat lam : ℝ) ^ 3) (D.τ lam) (1 / 4) (1 / 4) (D.g_s lam) ≤
        (D.s_nat lam : ℝ) ^ 3 * ((8 / 3 : ℝ) * D.g_s lam) := hu'_le_u.trans hu_hi
    have h2 : (8 / 3 : ℝ) * D.g_s lam ≤ (3 / 4 : ℝ) * D.g_w lam / 2 := by linarith only [hgw_sep]
    have h3 := mul_le_mul_of_nonneg_left h2 (pow_pos hs0 3).le
    linarith only [h1, h3]
  have hstep4w := torus_massloc_step4_helper hL_pos hR_pos hrw_nn h2rw hr_w_pos
    (by norm_num : (0 : ℝ) < 3 / 16) rfl hH_sub_C hVhi_le hBad_tot_m hBad_tot_fin hBad_tot_le
    hd_w_cont (fun y => (depInd_mem_Icc _ _ _ _ _ _).1) fun z hzH y' hy'z hfrac_lt => by
      by_contra hne1
      have hlt1 : depInd (PartII.blockDivFreeProj (D.s_nat lam : ℝ) hs0) (D.τ_w lam) (D.b lam)
          (D.g_w lam) (D.R_star lam • y')
          (cubeTranslateCLM (D.n'_e lam) hn' (D.R_loc lam) x (torusFieldCont L halfVec (D.n'_e lam) q)) < 1 :=
        lt_of_le_of_ne (depInd_mem_Icc _ _ _ _ _ _).2 hne1
      have hgt : (3 / 4 : ℝ) * D.g_w lam <
          (PartII.blockDivFreeProj (D.s_nat lam : ℝ) hs0).localFieldLevel (D.τ_w lam) (D.b lam)
            (D.R_star lam • y')
            (cubeTranslateCLM (D.n'_e lam) hn' (D.R_loc lam) x (torusFieldCont L halfVec (D.n'_e lam) q)) :=
        (chiProfile_lt_one_iff hgw0).1 hlt1
      have hy'_in_C := hH_sub_C z hzH fun i => by
        have hi := hy'z i
        simp only [Set.mem_Ioo] at hi
        change y' i ∈ Set.Ioo ((WithLp.toLp 2 fun j : Fin 3 => (z j : ℝ) * D.L_aux) i - D.L_aux / 2)
          ((WithLp.toLp 2 fun j : Fin 3 => (z j : ℝ) * D.L_aux) i + D.L_aux / 2)
        simp only [Set.mem_Ioo]
        exact ⟨by linarith only [hi.1, hrw_nn], by linarith only [hi.2, hrw_nn]⟩
      have hy'_norm : ‖D.R_star lam • y'‖ < D.R_c lam / 2 := hC_unit_norm_R hy'_in_C
      have hyR : ‖D.R_star lam • y'‖ + Real.sqrt 3 * (D.b lam + (D.s_nat lam : ℝ)) ≤ D.R_loc lam := by
        linarith only [hy'_norm, hRloc_C]
      have hloc := localFieldLevel_cubeTranslateCLM_eq_prob_integral (τ := D.τ_w lam) hn' hne_n' hR_pos
        hb0.le hs0 L halfVec q hx hyR
      dsimp only at hloc
      rw [hloc] at hgt
      have : IsProbabilityMeasure
          (uniformClosedCubeMeasure y' ((2 * D.b lam + (D.s_nat lam : ℝ)) / D.R_star lam)) :=
        uniformClosedCubeMeasure_isProbabilityMeasure y' hr_w_pos
      have hTw_prob := levelW_fraction_strict
        (μ := uniformClosedCubeMeasure y' ((2 * D.b lam + (D.s_nat lam : ℝ)) / D.R_star lam))
        (volQ := (D.s_nat lam : ℝ) ^ 3) (g_w := D.g_w lam) (c_τ := 2) (θ_w := 3 / 4)
        (u'_s := coreThresholdLow ((D.s_nat lam : ℝ) ^ 3) (D.τ lam) (1 / 4) (1 / 4) (D.g_s lam))
        (pow_pos hs0 3) hgw0 two_pos (by norm_num) hu'_div_le
        hu_cont.measurable.aemeasurable
        (Eventually.of_forall fun c' => torusBlockFieldMass_nonneg _ _ _ _ _ _)
        (by simpa only [ConcreteDesign.τ_w] using hgt)
      have hfw_eq : (3 / 4 : ℝ) / (2 * 2) = 3 / 16 := by norm_num
      rw [hfw_eq] at hTw_prob
      have hsub_bad :
          closedCube y' ((2 * D.b lam + (D.s_nat lam : ℝ)) / D.R_star lam) ∩
            {c' : Vec3 | coreThresholdLow ((D.s_nat lam : ℝ) ^ 3) (D.τ lam) (1 / 4) (1 / 4) (D.g_s lam) <
              torusBlockFieldMass L halfVec
                (x + D.R_star lam • c' - originCubeCenter (D.s_nat lam : ℝ)) (D.s_nat lam) hs0 q} ⊆
          closedCube y' ((2 * D.b lam + (D.s_nat lam : ℝ)) / D.R_star lam) ∩ Bad_tot := by
        intro c' hc'
        have hc'Q : c' ∈ closedCube y' ((2 * D.b lam + (D.s_nat lam : ℝ)) / D.R_star lam) := hc'.1
        have hc'u : coreThresholdLow ((D.s_nat lam : ℝ) ^ 3) (D.τ lam) (1 / 4) (1 / 4) (D.g_s lam) <
            torusBlockFieldMass L halfVec
              (x + D.R_star lam • c' - originCubeCenter (D.s_nat lam : ℝ)) (D.s_nat lam) hs0 q := hc'.2
        have hsub_z : closedCube c' ((D.s_nat lam : ℝ) / D.R_star lam) ⊆ latticeCube D.L_aux z := by
          intro w' hw' i
          have hy_i := hy'z i; simp only [Set.mem_Ioo] at hy_i ⊢
          have hc_b := abs_le.1 (mem_closedCube.1 hc'Q i)
          have hw_b := abs_le.1 (mem_closedCube.1 hw' i)
          have hrw_eq : (2 * D.b lam + (D.s_nat lam : ℝ)) / D.R_star lam / 2 +
              (D.s_nat lam : ℝ) / D.R_star lam / 2 =
              2 * ((D.s_nat lam : ℝ) / D.R_star lam) := by
            unfold ConcreteDesign.b ConcreteDesign.s; ring
          exact ⟨by linarith only [hy_i.1, hc_b.1, hw_b.1, hrw_eq],
            by linarith only [hy_i.2, hc_b.2, hw_b.2, hrw_eq]⟩
        exact And.intro hc'Q (hBad_tot_mem hzH hsub_z hc'u)
      have hmeas_le := uniformClosedCubeMeasure_toReal_le_indicator hr_w_pos hBad_tot_m hsub_bad
      exact not_lt_of_ge (lt_of_lt_of_le hTw_prob hmeas_le).le hfrac_lt
  exact hVdw_ge.trans hstep4w

private lemma torus_massloc_step5_far {α κ : ℝ} (D : ConcreteDesign α κ) {lam C_a : ℝ} {L m : ℕ}
    (hs0 : 0 < (D.s_nat lam : ℝ)) (hn' : 0 < D.n'_e lam)
    (hR_pos : 0 < D.R_star lam) (hL_pos : 0 < D.L_aux)
    (hgs0 : 0 < D.g_s lam) (hbθ0 : 0 < D.b_θ lam)
    (hne_Ke : D.n_e lam / D.R_star lam ≤ D.K_e_bar)
    (hne_n' : D.n_e lam + 2 * D.R_loc lam ≤ D.n'_e lam)
    (hRloc1 : D.r_W lam + D.R_c lam + Real.sqrt 3 * (D.b_θ lam + (D.s_nat lam : ℝ)) ≤ D.R_loc lam)
    (hrb_le : (1 / 5 : ℝ) * D.L_aux / 2 + Real.sqrt 3 * ((D.s_nat lam : ℝ) / D.R_star lam) ≤
      (1 / 5 : ℝ) * D.L_aux)
    (hVfar_le : 4 * (C_a * D.t_star) ≤ D.V_flat / 8)
    (q : EuclideanSpace ℝ (SincIdx L)) (ψ : ElectronState (openCube (0 : Vec3) (D.n_e lam)))
    {x : Vec3} (hx : x ∈ closedCenteredCube (D.n_e lam))
    (hball_to_boxC : ∀ {c' : Vec3}, ‖D.R_star lam • c'‖ ≤ D.R_loc lam →
      x + D.R_star lam • c' ∈ openCube (0 : Vec3) ((m * D.s_nat lam : ℕ) : ℝ))
    (hSa_bound : ∀ {S_a : Set Vec3}, MeasurableSet S_a →
      S_a ⊆ openCube (0 : Vec3) ((m * D.s_nat lam : ℕ) : ℝ) →
      (∀ c ∈ S_a, electronMass (openCube c (D.s_nat lam : ℝ)) ψ.val = 0 ∧
        torusBlockFieldMass L halfVec (c - originCubeCenter (D.s_nat lam : ℝ)) (D.s_nat lam) hs0 q ≤
          coreThresholdHigh ((D.s_nat lam : ℝ) ^ 3) (D.τ lam) (1 / 4) (D.g_s lam)) →
      volume.real S_a / (D.R_star lam) ^ 3 ≤ C_a * D.t_star) :
    ∫ y' in Metric.ball (0 : Vec3) ((D.r_W lam + D.R_c lam) / D.R_star lam) \
        Metric.ball (0 : Vec3) (D.D_C_unit / 2),
      depInd (PartII.blockDivFreeProj (D.s_nat lam : ℝ) hs0) (D.τ lam) (D.b_θ lam) (D.g_s lam)
        (D.R_star lam • y')
        (cubeTranslateCLM (D.n'_e lam) hn' (D.R_loc lam) x (torusFieldCont L halfVec (D.n'_e lam) q)) ≤
      D.V_flat / 8 := by
  have hτ0 : 0 < D.τ lam := mul_pos (by linarith only [D.hρs]) hgs0
  have hr_core_pos : 0 < (2 * D.b_θ lam + (D.s_nat lam : ℝ)) / D.R_star lam :=
    div_pos (by linarith only [hbθ0, hs0]) hR_pos
  have hu_cont : Continuous (fun c' : Vec3 =>
      torusBlockFieldMass L halfVec
        (x + D.R_star lam • c' - originCubeCenter (D.s_nat lam : ℝ)) (D.s_nat lam) hs0 q) :=
    (continuous_torusBlockFieldMass_center L halfVec hs0 q).comp
      (continuous_const.add (continuous_const_smul (D.R_star lam)))
  have hd_core_cont : Continuous (fun y : Vec3 =>
      depInd (PartII.blockDivFreeProj (D.s_nat lam : ℝ) hs0) (D.τ lam) (D.b_θ lam) (D.g_s lam) y
        (cubeTranslateCLM (D.n'_e lam) hn' (D.R_loc lam) x (torusFieldCont L halfVec (D.n'_e lam) q))) :=
    continuous_uncurry_left_t
      (continuous_depInd_prod (PartII.blockDivFreeProj (D.s_nat lam : ℝ) hs0) hτ0 hbθ0 (D.g_s lam))
      (cubeTranslateCLM (D.n'_e lam) hn' (D.R_loc lam) x (torusFieldCont L halfVec (D.n'_e lam) q))
  let Far_unit : Set Vec3 :=
    Metric.ball (0 : Vec3) ((D.r_W lam + D.R_c lam) / D.R_star lam) \
      Metric.ball (0 : Vec3) (D.D_C_unit / 2)
  have hFar_unit_m : MeasurableSet Far_unit :=
    Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
  let S_a_unit : Set Vec3 := {c' : Vec3 | c' ∈ Metric.ball (0 : Vec3) (D.R_loc lam / D.R_star lam) ∧
    electronMass (openCube (x + D.R_star lam • c') (D.s_nat lam : ℝ)) ψ.val = 0 ∧
    torusBlockFieldMass L halfVec
      (x + D.R_star lam • c' - originCubeCenter (D.s_nat lam : ℝ)) (D.s_nat lam) hs0 q ≤
      coreThresholdHigh ((D.s_nat lam : ℝ) ^ 3) (D.τ lam) (1 / 4) (D.g_s lam)}
  have hSa_u_m : MeasurableSet S_a_unit :=
    Metric.isOpen_ball.measurableSet.inter
      ((isClosed_eq ((continuous_electronMass_openCube ψ).comp
          (continuous_const.add (continuous_const_smul (D.R_star lam)))) continuous_const).measurableSet.inter
        (isClosed_le hu_cont continuous_const).measurableSet)
  have hSa_u_fin : volume S_a_unit < ⊤ :=
    lt_of_le_of_lt (measure_mono (fun _ h => h.1)) measure_ball_lt_top
  have hSa_u_le : volume.real S_a_unit ≤ C_a * D.t_star := by
    obtain ⟨hSa_m, hSa_vol⟩ := measureReal_affine_image x hR_pos hSa_u_m
    rw [← hSa_vol]
    refine hSa_bound hSa_m ?_ ?_
    · rintro c ⟨c', hc', rfl⟩
      have h1 : ‖c'‖ < D.R_loc lam / D.R_star lam := by
        simpa [Metric.mem_ball, dist_zero_right] using hc'.1
      have h2 : ‖D.R_star lam • c'‖ ≤ D.R_loc lam := by
        rw [norm_smul, Real.norm_of_nonneg hR_pos.le]
        have hmul := (lt_div_iff₀ hR_pos).1 h1; linarith only [hmul]
      exact hball_to_boxC h2
    · rintro c ⟨c', hc', rfl⟩; exact hc'.2
  let frac_plus : Vec3 → ℝ := fun y' =>
    (((2 * D.b_θ lam + (D.s_nat lam : ℝ)) / D.R_star lam) ^ 3)⁻¹ *
      ∫ c' in closedCube y' ((2 * D.b_θ lam + (D.s_nat lam : ℝ)) / D.R_star lam),
        S_a_unit.indicator (fun _ => (1 : ℝ)) c'
  have hfp_cont : Continuous frac_plus :=
    continuous_const.mul (continuous_setIntegral_closedCube hr_core_pos.le
      ((integrable_indicator_iff hSa_u_m).2 (integrableOn_const hSa_u_fin.ne)))
  have hfp_nn : ∀ y' ∈ Far_unit, 0 ≤ frac_plus y' := fun y' _ =>
    mul_nonneg (by positivity) (setIntegral_nonneg (measurableSet_closedCube _ _) fun _ _ =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have hfp_int : IntegrableOn frac_plus Far_unit volume :=
    (hfp_cont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Vec3) _)).mono_set
      (Set.sdiff_subset.trans Metric.ball_subset_closedBall)
  have hfp_fub : ∫ y' in Far_unit, frac_plus y' ≤ C_a * D.t_star :=
    (integral_cubeIndicatorAvg_le_volume hr_core_pos hFar_unit_m hSa_u_m hSa_u_fin).trans hSa_u_le
  have hT2 : ∀ y' ∈ Far_unit,
      0 < depInd (PartII.blockDivFreeProj (D.s_nat lam : ℝ) hs0) (D.τ lam) (D.b_θ lam) (D.g_s lam)
        (D.R_star lam • y')
        (cubeTranslateCLM (D.n'_e lam) hn' (D.R_loc lam) x (torusFieldCont L halfVec (D.n'_e lam) q)) →
      (1 / 4 : ℝ) ≤ frac_plus y' := by
    intro y' ⟨hy'_in, hy'_out⟩ hd_pos
    have hlt : (PartII.blockDivFreeProj (D.s_nat lam : ℝ) hs0).localFieldLevel (D.τ lam) (D.b_θ lam)
        (D.R_star lam • y')
        (cubeTranslateCLM (D.n'_e lam) hn' (D.R_loc lam) x (torusFieldCont L halfVec (D.n'_e lam) q)) <
        D.g_s lam := (chiProfile_pos_iff hgs0).1 hd_pos
    have hy'_norm : ‖D.R_star lam • y'‖ < D.r_W lam + D.R_c lam := by
      have h1 : ‖y'‖ < (D.r_W lam + D.R_c lam) / D.R_star lam := by
        simpa [Metric.mem_ball, dist_zero_right] using hy'_in
      rw [norm_smul, Real.norm_of_nonneg hR_pos.le]
      have hmul := (lt_div_iff₀ hR_pos).1 h1; linarith only [hmul]
    have hyR : ‖D.R_star lam • y'‖ + Real.sqrt 3 * (D.b_θ lam + (D.s_nat lam : ℝ)) ≤ D.R_loc lam := by
      linarith only [hy'_norm, hRloc1]
    have hloc := localFieldLevel_cubeTranslateCLM_eq_prob_integral (τ := D.τ lam) hn' hne_n' hR_pos
      hbθ0.le hs0 L halfVec q hx hyR
    dsimp only at hloc
    rw [hloc] at hlt
    have : IsProbabilityMeasure
        (uniformClosedCubeMeasure y' ((2 * D.b_θ lam + (D.s_nat lam : ℝ)) / D.R_star lam)) :=
      uniformClosedCubeMeasure_isProbabilityMeasure y' hr_core_pos
    have hx_lt2 : D.g_s lam / (1 - (1 / 4 : ℝ)) < D.τ lam := by
      unfold ConcreteDesign.τ
      have hm := mul_le_mul_of_nonneg_right D.hρs hgs0.le
      rw [show (1 - (1 / 4 : ℝ)) = 3 / 4 by norm_num]
      linarith only [hm, hgs0]
    have hT2_prob := core_T2
      (μ := uniformClosedCubeMeasure y' ((2 * D.b_θ lam + (D.s_nat lam : ℝ)) / D.R_star lam))
      (volQ := (D.s_nat lam : ℝ) ^ 3) (τ := D.τ lam) (f_plus := 1 / 4) (g_s := D.g_s lam)
      (pow_pos hs0 3) hτ0 hgs0 (by norm_num) (by norm_num) hx_lt2
      hu_cont.measurable.aemeasurable
      (Eventually.of_forall fun c' => torusBlockFieldMass_nonneg _ _ _ _ _ _) hlt
    have hsub_Sa :
        closedCube y' ((2 * D.b_θ lam + (D.s_nat lam : ℝ)) / D.R_star lam) ∩
          {c' : Vec3 | torusBlockFieldMass L halfVec
              (x + D.R_star lam • c' - originCubeCenter (D.s_nat lam : ℝ)) (D.s_nat lam) hs0 q ≤
            coreThresholdHigh ((D.s_nat lam : ℝ) ^ 3) (D.τ lam) (1 / 4) (D.g_s lam)} ⊆
        closedCube y' ((2 * D.b_θ lam + (D.s_nat lam : ℝ)) / D.R_star lam) ∩ S_a_unit := by
      intro c' hc'
      have hc'Q : c' ∈ closedCube y' ((2 * D.b_θ lam + (D.s_nat lam : ℝ)) / D.R_star lam) := hc'.1
      have hc'u : torusBlockFieldMass L halfVec
            (x + D.R_star lam • c' - originCubeCenter (D.s_nat lam : ℝ)) (D.s_nat lam) hs0 q ≤
          coreThresholdHigh ((D.s_nat lam : ℝ) ^ 3) (D.τ lam) (1 / 4) (D.g_s lam) := hc'.2
      have hc'_ball : c' ∈ Metric.ball (0 : Vec3) (D.R_loc lam / D.R_star lam) := by
        rw [Metric.mem_ball, dist_zero_right]
        have hdiff : ‖c' - y'‖ ≤
            Real.sqrt 3 * (((2 * D.b_θ lam + (D.s_nat lam : ℝ)) / D.R_star lam) / 2) := by
          have hsq : ‖c' - y'‖ ^ 2 ≤
              3 * (((2 * D.b_θ lam + (D.s_nat lam : ℝ)) / D.R_star lam) / 2) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            calc ∑ i : Fin 3, ‖(c' - y') i‖ ^ 2
                ≤ ∑ _i : Fin 3, (((2 * D.b_θ lam + (D.s_nat lam : ℝ)) / D.R_star lam) / 2) ^ 2 :=
                  Finset.sum_le_sum fun i _ => by
                    rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
                    simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 (mem_closedCube.1 hc'Q i)
              _ = 3 * (((2 * D.b_θ lam + (D.s_nat lam : ℝ)) / D.R_star lam) / 2) ^ 2 := by simp
          have hsq' : ‖c' - y'‖ ^ 2 ≤
              (Real.sqrt 3 * (((2 * D.b_θ lam + (D.s_nat lam : ℝ)) / D.R_star lam) / 2)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; exact hsq
          exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq'
        have htri : ‖c'‖ ≤ ‖y'‖ + ‖c' - y'‖ := by
          calc ‖c'‖ = ‖y' + (c' - y')‖ := by abel_nf
            _ ≤ ‖y'‖ + ‖c' - y'‖ := norm_add_le _ _
        rw [lt_div_iff₀ hR_pos]
        have hR_c' : ‖c'‖ * D.R_star lam <
            D.r_W lam + D.R_c lam + Real.sqrt 3 * (D.b_θ lam + (D.s_nat lam : ℝ) / 2) := by
          have h1 : ‖y'‖ * D.R_star lam < D.r_W lam + D.R_c lam := by
            simpa [norm_smul, Real.norm_of_nonneg hR_pos.le, mul_comm] using hy'_norm
          have h2 : Real.sqrt 3 * (((2 * D.b_θ lam + (D.s_nat lam : ℝ)) / D.R_star lam) / 2) *
              D.R_star lam = Real.sqrt 3 * (D.b_θ lam + (D.s_nat lam : ℝ) / 2) := by
            field_simp [hR_pos.ne']
          have h3 := mul_le_mul_of_nonneg_right htri hR_pos.le
          have h4 := mul_le_mul_of_nonneg_right hdiff hR_pos.le
          linarith only [h1, h2, h3, h4]
        have hhalf : 0 < Real.sqrt 3 * ((D.s_nat lam : ℝ) / 2) := by positivity
        linarith only [hR_c', hRloc1, hhalf]
      have hc'_em : electronMass (openCube (x + D.R_star lam • c') (D.s_nat lam : ℝ)) ψ.val = 0 := by
        unfold electronMass
        have hrb_eq : Real.sqrt 3 * ((D.b_θ lam + (D.s_nat lam : ℝ)) / D.R_star lam) =
            (1 / 5 : ℝ) * D.L_aux / 2 + Real.sqrt 3 * ((D.s_nat lam : ℝ) / D.R_star lam) := by
          unfold ConcreteDesign.b_θ
          have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne'
          field_simp [hR_pos.ne', hsq3]
        refine setIntegral_eq_zero_of_forall_eq_zero fun w hw => ?_
        have hw_not := torus_massloc_far_disjoint hR_pos hL_pos hbθ0 hs0 hne_Ke D.K_e_bar_pos
          hrb_le rfl hrb_eq hx hy'_out hc'Q w hw
        simp [ψ.vanish_outside w hw_not]
      exact And.intro hc'Q ⟨hc'_ball, hc'_em, hc'u⟩
    have hmeas_le := uniformClosedCubeMeasure_toReal_le_indicator hr_core_pos hSa_u_m hsub_Sa
    exact (lt_of_lt_of_le hT2_prob hmeas_le).le
  have hstep5 := prop_massloc_step5_upper hFar_unit_m (by norm_num : (0 : ℝ) < 1 / 4)
    (fun y' _ => (depInd_mem_Icc _ _ _ _ _ _).2)
    ((hd_core_cont.comp (continuous_const_smul (D.R_star lam))).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Vec3) _) |>.mono_set (Set.sdiff_subset.trans Metric.ball_subset_closedBall))
    hfp_nn hfp_int hT2 hfp_fub
  exact hstep5.trans (by linarith only [hVfar_le])

private lemma torus_massloc_step6_rescale {α κ : ℝ} (D : ConcreteDesign α κ) {lam : ℝ}
    (hs0 : 0 < (D.s_nat lam : ℝ)) (hR_pos : 0 < D.R_star lam)
    (hgs0 : 0 < D.g_s lam) (hgw0 : 0 < D.g_w lam) (hbθ0 : 0 < D.b_θ lam)
    (hw_lt : D.w lam < D.r_W lam)
    (hRc_rWw : D.R_c lam / 2 ≤ D.r_W lam - D.w lam)
    (hRc_rho : D.R_c lam + D.R_c lam ≤ D.ρ lam / 2)
    (A_loc : RealFieldL2)
    (hC_unit_sub_ball : openCube (0 : Vec3) (2 * D.K_e_bar + 2 * (1 + (1 / 5 : ℝ)) * D.L_aux) ⊆
      Metric.ball (0 : Vec3) (D.D_C_unit / 2))
    (hcore_unit_mass : D.V_flat ≤
      ∫ y' in openCube (0 : Vec3) (2 * D.K_e_bar + 2 * (1 + (1 / 5 : ℝ)) * D.L_aux),
        depInd (PartII.blockDivFreeProj (D.s_nat lam : ℝ) hs0) (D.τ lam) (D.b_θ lam) (D.g_s lam)
          (D.R_star lam • y') A_loc)
    (hlevelw_unit_mass : D.Vw_flat ≤
      ∫ y' in openCube (0 : Vec3) (2 * D.K_e_bar + 2 * (1 + (1 / 5 : ℝ)) * D.L_aux),
        depInd (PartII.blockDivFreeProj (D.s_nat lam : ℝ) hs0) (D.τ_w lam) (D.b lam) (D.g_w lam)
          (D.R_star lam • y') A_loc)
    (hfar_unit_mass :
      ∫ y' in Metric.ball (0 : Vec3) ((D.r_W lam + D.R_c lam) / D.R_star lam) \
          Metric.ball (0 : Vec3) (D.D_C_unit / 2),
        depInd (PartII.blockDivFreeProj (D.s_nat lam : ℝ) hs0) (D.τ lam) (D.b_θ lam) (D.g_s lam)
          (D.R_star lam • y') A_loc ≤ D.V_flat / 8) :
    concreteMassIndicatorXi0 (PartII.blockDivFreeProj (D.s_nat lam : ℝ) hs0)
      (D.τ lam) (D.b_θ lam) (D.g_s lam) (D.R_c lam) D.M₀ (D.r_W lam) (D.w lam) (D.W_star lam)
      (D.τ_w lam) (D.b lam) (D.g_w lam) (D.ρ lam) (D.W_star lam) (D.Mw_star lam) A_loc = 0 := by
  set R_star := D.R_star lam
  set L_aux := D.L_aux
  have hτ0 : 0 < D.τ lam := mul_pos (by linarith [D.hρs]) hgs0
  have hτw0 : 0 < D.τ_w lam := mul_pos two_pos hgw0
  have hb0 : 0 < D.b lam := hs0
  have hRc0 : 0 < D.R_c lam := mul_pos D.D_C_unit_pos hR_pos
  have hw0 : 0 < D.w lam := hRc0
  have hρ0 : 0 < D.ρ lam := by linarith
  let C_unit : Set Vec3 := openCube (0 : Vec3) (2 * D.K_e_bar + 2 * (1 + (1 / 5 : ℝ)) * L_aux)
  let Far_unit : Set Vec3 :=
    Metric.ball (0 : Vec3) ((D.r_W lam + D.R_c lam) / R_star) \ Metric.ball (0 : Vec3) (D.D_C_unit / 2)
  let C_box : Set Vec3 := openCube (0 : Vec3) (R_star * (2 * D.K_e_bar + 2 * (1 + (1 / 5 : ℝ)) * L_aux))
  have hC_box_m : MeasurableSet C_box := measurableSet_openCube _ _
  have hC_pre : (fun y' : Vec3 => R_star • y') ⁻¹' C_box = C_unit := by
    ext y'
    simp only [Set.mem_preimage, C_box, C_unit, openCube, openCubeD, openBox, Set.mem_ofPred_eq,
      PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, zero_sub, zero_add, Set.mem_Ioo]
    refine forall_congr' fun i => ?_
    have h1 : -(R_star * (2 * D.K_e_bar + 2 * (1 + (1 / 5 : ℝ)) * L_aux) / 2) =
        R_star * -((2 * D.K_e_bar + 2 * (1 + (1 / 5 : ℝ)) * L_aux) / 2) := by ring
    have h2 : R_star * (2 * D.K_e_bar + 2 * (1 + (1 / 5 : ℝ)) * L_aux) / 2 =
        R_star * ((2 * D.K_e_bar + 2 * (1 + (1 / 5 : ℝ)) * L_aux) / 2) := by ring
    rw [h1, h2, mul_lt_mul_iff_right₀ hR_pos, mul_lt_mul_iff_right₀ hR_pos]
  have hFar_pre : (fun y' : Vec3 => R_star • y') ⁻¹'
      (Metric.ball (0 : Vec3) (D.r_W lam + D.R_c lam) \ Metric.ball (0 : Vec3) (D.R_c lam / 2)) = Far_unit := by
    ext y'
    simp only [Set.mem_preimage, Set.mem_sdiff, Metric.mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg hR_pos.le, Far_unit, ConcreteDesign.R_c]
    have heq2 : D.D_C_unit * R_star / 2 = R_star * (D.D_C_unit / 2) := by ring
    rw [heq2, mul_lt_mul_iff_right₀ hR_pos]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(lt_div_iff₀ hR_pos).2 (by linarith), h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by have := (lt_div_iff₀ hR_pos).1 h1; linarith, h2⟩
  have hC_box_sub : C_box ⊆ Metric.ball (0 : Vec3) (D.R_c lam / 2) := by
    intro y hy
    have hy' : R_star⁻¹ • y ∈ C_unit := by
      rw [← hC_pre, Set.mem_preimage, smul_inv_smul₀ hR_pos.ne']; exact hy
    have h1 : ‖R_star⁻¹ • y‖ < D.D_C_unit / 2 := by
      simpa [Metric.mem_ball, dist_zero_right] using hC_unit_sub_ball hy'
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hR_pos).le] at h1
    rw [Metric.mem_ball, dist_zero_right]
    unfold ConcreteDesign.R_c
    have hmul := mul_lt_mul_of_pos_left h1 hR_pos
    rw [← mul_assoc, mul_inv_cancel₀ hR_pos.ne', one_mul] at hmul
    linarith
  have hcore_phys : R_star ^ 3 * D.V_flat ≤
      ∫ y in C_box, depInd (PartII.blockDivFreeProj (D.s_nat lam : ℝ) hs0) (D.τ lam) (D.b_θ lam) (D.g_s lam) y A_loc := by
    rw [setIntegral_scale_vec3 hR_pos hC_box_m hC_pre]
    exact mul_le_mul_of_nonneg_left hcore_unit_mass (pow_nonneg hR_pos.le 3)
  have hlevelw_phys : R_star ^ 3 * D.Vw_flat ≤
      ∫ y in C_box, depInd (PartII.blockDivFreeProj (D.s_nat lam : ℝ) hs0) (D.τ_w lam) (D.b lam) (D.g_w lam) y A_loc := by
    rw [setIntegral_scale_vec3 hR_pos hC_box_m hC_pre]
    exact mul_le_mul_of_nonneg_left hlevelw_unit_mass (pow_nonneg hR_pos.le 3)
  have hfar_phys : ∫ y in Metric.ball (0 : Vec3) (D.r_W lam + D.R_c lam) \
      Metric.ball (0 : Vec3) (D.R_c lam / 2),
      depInd (PartII.blockDivFreeProj (D.s_nat lam : ℝ) hs0) (D.τ lam) (D.b_θ lam) (D.g_s lam) y A_loc ≤
      (R_star ^ 3 * D.V_flat) / 8 := by
    rw [setIntegral_scale_vec3 hR_pos
      (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet) hFar_pre]
    have hmul := mul_le_mul_of_nonneg_left hfar_unit_mass (pow_nonneg hR_pos.le 3)
    linarith
  have hM0_eq : (R_star ^ 3 * D.V_flat) / (4 * volume.real (Metric.ball (0 : Vec3) (D.R_c lam))) = D.M₀ := by
    have hDC := D.D_C_unit_pos
    have hpi_pos := Real.pi_pos
    unfold ConcreteDesign.M₀ ConcreteDesign.R_c
    rw [Measure.real, Measure.real, volume_ball_vec3 (mul_pos hDC hR_pos).le,
      volume_ball_vec3 hDC.le, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity), mul_pow]
    field_simp [hpi_pos.ne', hDC.ne', hR_pos.ne']
  have hfinal := paperII_prop_massloc_ball (PartII.blockDivFreeProj (D.s_nat lam : ℝ) hs0)
    hτ0 hbθ0 hRc0 rfl hw0 hw_lt hRc_rWw hτw0 hb0 hρ0 hRc_rho
    (mul_pos (pow_pos hR_pos 3) D.hVf_pos) (mul_pos (pow_pos hR_pos 3) D.hVwf_pos)
    hC_box_m hC_box_sub A_loc hcore_phys hfar_phys hlevelw_phys
  dsimp only at hfinal
  rw [hM0_eq] at hfinal
  exact hfinal.2.2.2

/-- **Paper II, Proposition 11.6 (`prop:massloc`) on the Torus `𝕋_L`**:
under the explicit finite-`λ` geometric and error hypotheses (all proved eventually in Section 5),
for EVERY torus field configuration `q` and electron state `ψ : ElectronState (openCube 0 n_e)`
with averaged shifted functional `∫⁻ τ, torusBlockJShift ... τ q ψ ∂ν_tr ≤ ofReal ((1 + t_*) F_en)`,
and for EVERY `x ∈ closedCenteredCube n_e`, the smooth mass-localization indicator vanishes identically:
`concreteMassIndicatorXi0 (blockDivFreeProj s hs) ... (cubeTranslateCLM n'_e hn' R_loc x (torusFieldCont ... q)) = 0`! -/
theorem paperII_prop_massloc_torus {α κ : ℝ} (hα : 0 < α)
    (D : ConcreteDesign α κ) {lam : ℝ} (hlam : 0 < lam)
    {L k_p ν : ℕ} (hL : Odd L) (hL4 : 4 ≤ L) (hν : 1 ≤ ν)
    (hnbL : (2 * D.k_e lam + 2 * k_p + 1) * D.s_nat lam ≤ L)
    (hLG : gramThresholdL (D.s_nat lam) ≤ L)
    {η N_b : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hη_half : η ≤ 1 / 2) (hNb : 0 < N_b)
    (hs0 : 0 < D.s lam) (hn' : 0 < D.n'_e lam)
    (hgeom :
      D.n_e lam / D.R_star lam ≤ D.K_e_bar ∧
      D.s lam / D.R_star lam ≤ D.δ_sr ∧
      2 * (D.s lam / D.R_star lam) ≤ D.δ_sr ∧
      4 * (D.s lam / D.R_star lam) < D.L_aux ∧
      D.R_loc lam ≤ ((k_p * D.s_nat lam : ℕ) : ℝ) ∧
      (8 / 3 : ℝ) * D.g_s lam ≤ (3 / 8 : ℝ) * D.g_w lam ∧
      D.w lam < D.r_W lam ∧
      D.R_c lam / 2 ≤ D.r_W lam - D.w lam ∧
      D.R_c lam + D.R_c lam / 2 ≤ D.r_W lam + D.R_c lam ∧
      D.R_c lam + D.R_c lam ≤ D.ρ lam / 2 ∧
      D.r_W lam + D.R_c lam + Real.sqrt 3 * (D.b_θ lam + D.s lam) ≤ D.R_loc lam ∧
      D.r_W lam + D.ρ lam + Real.sqrt 3 * (D.b lam + D.s lam) ≤ D.R_loc lam ∧
      D.n_e lam + 2 * D.R_loc lam ≤ D.n'_e lam ∧
      D.R_c lam / 2 + Real.sqrt 3 * (D.b lam + D.s lam) ≤ D.R_loc lam)
    (herr :
      (1 - min (1 - 1 / (ν : ℝ) ^ 2)
          (Real.sqrt (1 - η) * max 0 (1 - 801 * Real.log (2 + D.s lam) / D.s lam))) +
        (Real.pi ^ 2 / 2 * (ν : ℝ) ^ 2 * (Real.sqrt (4 * Real.pi * α)) ^ 2 *
          (D.n_e lam + 2 * D.s lam) ^ 3 * (D.s lam) ^ 3 / N_b) / D.F_en lam ≤ D.t_star / 4)
    (hh_lo : (Real.pi / 6) * (D.s lam) ^ 3 ≤ hardyGapTorus L 0 (D.s_nat lam) hs0)
    (q : EuclideanSpace ℝ (SincIdx L)) (ψ : ElectronState (openCube (0 : Vec3) (D.n_e lam)))
    (hlow : ∫⁻ τ, torusBlockJShift (m := 2 * D.k_e lam + 2 * k_p + 1) hs0 L ν (kinCoeff lam)
        ((1 - η) * kinCoeff lam * (Real.sqrt (4 * Real.pi * α)) ^ 2 / 2)
        (N_b / ((ν : ℝ) ^ 2 * (Real.sqrt (4 * Real.pi * α)) ^ 2))
        (torusBaseCorner (D.k_e lam) k_p (D.s_nat lam)) halfVec τ q ψ
      ∂uniformCubeMeasure (D.s lam) ≤ ENNReal.ofReal ((1 + D.t_star) * D.F_en lam))
    {x : Vec3} (hx : x ∈ closedCenteredCube (D.n_e lam)) :
    concreteMassIndicatorXi0 (PartII.blockDivFreeProj (D.s lam) hs0)
      (D.τ lam) (D.b_θ lam) (D.g_s lam) (D.R_c lam) D.M₀ (D.r_W lam) (D.w lam) (D.W_star lam)
      (D.τ_w lam) (D.b lam) (D.g_w lam) (D.ρ lam) (D.W_star lam) (D.Mw_star lam)
      (cubeTranslateCLM (D.n'_e lam) hn' (D.R_loc lam) x (torusFieldCont L halfVec (D.n'_e lam) q)) = 0 := by
  dsimp only [ConcreteDesign.s] at hs0 hgeom herr hh_lo hlow ⊢
  rcases hgeom with ⟨hne_Ke, hsr_le, hrw_le, hrw_ltL, hRloc_kp, hgw_sep, hw_lt, hRc_rWw, hRc_far,
    hRc_rho, hRloc1, _hRloc2, hne_n', hRloc_C⟩
  have hR_pos : 0 < D.R_star lam := mul_pos designKappaStar_pos (locLen_pos hα hlam)
  have hL_pos : 0 < D.L_aux := D.hL_aux_pos
  have hCg0 : 0 < D.C_g := lt_of_lt_of_le (designCgLower_pos hα) D.hCg_ge
  have hℓ0 : 0 < locLen α lam := locLen_pos hα hlam
  have hgs0 : 0 < D.g_s lam := by unfold ConcreteDesign.g_s; positivity
  have hgw0 : 0 < D.g_w lam := by unfold ConcreteDesign.g_w; positivity
  have hbθ0 : 0 < D.b_θ lam := by
    unfold ConcreteDesign.b_θ; have := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3); positivity
  have hb0 : 0 < D.b lam := hs0
  have hsr_pos : 0 < (D.s_nat lam : ℝ) / D.R_star lam := div_pos hs0 hR_pos
  let s1 : ℝ := 2 * designSigmaPrimeBar α D.C_g
  let a_bar : ℝ := 2 * Real.sqrt s1
  have hs1_pos : 0 < s1 := mul_pos two_pos (designSigmaPrimeBar_pos hα hCg0)
  have hab_pos : 0 < a_bar := mul_pos two_pos (Real.sqrt_pos.2 hs1_pos)
  have hS3_eq : designS3 = sobolevS3 := by unfold designS3 sobolevS3; rw [inv_pow]
  obtain ⟨hμ_pos, hVd_ge, hVdw_ge, hVfar_le, hrb_le⟩ :=
    D.hdesign_pert ((D.s_nat lam : ℝ) / D.R_star lam) (2 * ((D.s_nat lam : ℝ) / D.R_star lam))
      hsr_pos.le hsr_le (by positivity) hrw_le
  have hdef := (torusBlockJShift_lower_and_avg_deficits hα D hlam hL hL4 hν hnbL hLG hη0 hη1 hNb q ψ).2
    hlow herr hη_half hh_lo
  obtain ⟨hE1_all, hSb_bound, hSa_bound⟩ := hdef
  let φ : Vec3 → ℝ := rescaledAbs (D.R_star lam) x ψ
  let g : Vec3 → Vec3C := rescaledAbsGrad (D.R_star lam) x ψ
  have hwg : HasWeakGradOn Set.univ (fun y' => (φ y' : ℂ)) g := hasWeakGradOn_rescaledAbs hR_pos x ψ
  have hφ_nn : ∀ y', 0 ≤ φ y' := rescaledAbs_nonneg hR_pos x ψ
  have hφ_sq : ∫ y' : Vec3, φ y' ^ 2 = 1 := integral_sq_rescaledAbs hR_pos x ψ
  have hφ_L1 : Integrable φ volume :=
    integrable_rescaledAbs (isOpen_openCube _ _) (volume_openCube_lt_top _ _) hR_pos x ψ
  have hE1_le : (1 / 2 : ℝ) * (∫ y' : Vec3, ‖g y'‖ ^ 2) + (∫ y' : Vec3, φ y') ≤
      (1 + 2 * D.t_star) * F1 := hE1_all x
  set T_grad : ℝ := ∫ y' : Vec3, ‖g y'‖ ^ 2
  set T_max : ℝ := designTmax F1 D.t_star
  have hT_nn : 0 ≤ T_grad := integral_nonneg fun _ => sq_nonneg _
  have hl1_nn : 0 ≤ ∫ y' : Vec3, φ y' := integral_nonneg hφ_nn
  have hT_le : T_grad ≤ T_max := by unfold T_max designTmax; linarith
  have hl1_le : ∫ y' : Vec3, φ y' ≤ T_max / 2 := by unfold T_max designTmax; linarith
  let C_unit : Set Vec3 := openCube (0 : Vec3) (2 * D.K_e_bar + 2 * (1 + (1 / 5 : ℝ)) * D.L_aux)
  have hC_unit_m : MeasurableSet C_unit := measurableSet_openCube _ _
  have hC_unit_sub_ball : C_unit ⊆ Metric.ball (0 : Vec3) (D.D_C_unit / 2) := by
    intro y' hy'
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖y'‖ ^ 2 < (D.D_C_unit / 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hlt_i : ∀ i : Fin 3, ‖y' i‖ ^ 2 < (D.K_e_bar + (1 + (1 / 5 : ℝ)) * D.L_aux) ^ 2 := fun i => by
        have hi := hy' i
        simp only [PiLp.zero_apply, zero_sub, zero_add, Set.mem_Ioo] at hi
        rw [Real.norm_eq_abs, sq_abs]
        have hab : |y' i| < D.K_e_bar + (1 + (1 / 5 : ℝ)) * D.L_aux := abs_lt.2 ⟨by linarith, by linarith⟩
        simpa [sq_abs] using (sq_lt_sq₀ (abs_nonneg _) (by have := D.K_e_bar_pos; positivity)).2 hab
      have hsum : ∑ i : Fin 3, ‖y' i‖ ^ 2 < ∑ _i : Fin 3, (D.K_e_bar + (1 + (1 / 5 : ℝ)) * D.L_aux) ^ 2 :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hlt_i i
      have h3 : (∑ _i : Fin 3, (D.K_e_bar + (1 + (1 / 5 : ℝ)) * D.L_aux) ^ 2) = (D.D_C_unit / 2) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
        unfold ConcreteDesign.D_C_unit
        have : (Real.sqrt 3 * (2 * D.K_e_bar + 2 * (1 + (1 / 5 : ℝ)) * D.L_aux) / 2) ^ 2 =
            Real.sqrt 3 ^ 2 * (D.K_e_bar + (1 + (1 / 5 : ℝ)) * D.L_aux) ^ 2 := by ring
        rw [this, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      linarith
    exact (sq_lt_sq₀ (norm_nonneg _) (half_pos D.D_C_unit_pos).le).1 hsq
  let H : Set (Fin 3 → ℤ) :=
    {z | a_bar ≤ (volume.real (latticeCube D.L_aux z))⁻¹ * ∫ y' in latticeCube D.L_aux z, φ y'}
  have hH_sub_C : ∀ z ∈ H, latticeCube D.L_aux z ⊆ C_unit := fun z hz => by
    have hint_pos : 0 < ∫ y' in latticeCube D.L_aux z, φ y' := by
      have hvol : 0 < volume.real (latticeCube D.L_aux z) := by
        unfold latticeCube; rw [volume_real_openCube _ hL_pos.le]; positivity
      have h1 : a_bar * volume.real (latticeCube D.L_aux z) ≤ ∫ y' in latticeCube D.L_aux z, φ y' := by
        calc a_bar * volume.real (latticeCube D.L_aux z)
            ≤ ((volume.real (latticeCube D.L_aux z))⁻¹ * ∫ y' in latticeCube D.L_aux z, φ y') *
                volume.real (latticeCube D.L_aux z) := mul_le_mul_of_nonneg_right hz hvol.le
          _ = ∫ y' in latticeCube D.L_aux z, φ y' := by field_simp [hvol.ne']
      linarith [mul_pos hab_pos hvol]
    have hex_y0 : ∃ y₀ ∈ latticeCube D.L_aux z, φ y₀ ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : ∫ y' in latticeCube D.L_aux z, φ y' = 0 := setIntegral_eq_zero_of_forall_eq_zero hall
      linarith
    obtain ⟨y₀, hy₀_mem, hy₀_ne⟩ := hex_y0
    have hy₀_bd : ∀ i : Fin 3, |y₀ i| < D.K_e_bar := fun i => by
      by_contra hge; push Not at hge
      exact hy₀_ne (rescaledAbs_eq_zero_outside hR_pos hne_Ke hx ψ ⟨i, hge⟩)
    intro y' hy' i
    have h1 := hy₀_mem i
    have h2 := hy' i
    simp only [Set.mem_Ioo] at h1 h2
    have h3 := abs_lt.1 (hy₀_bd i)
    simp only [PiLp.zero_apply, zero_sub, zero_add, Set.mem_Ioo]
    exact ⟨by linarith, by linarith⟩
  let UH : Set Vec3 := ⋃ z ∈ H, latticeCube D.L_aux z
  have hUH_m : MeasurableSet UH :=
    MeasurableSet.biUnion (Set.to_countable H) fun z _ => measurableSet_latticeCube D.L_aux z
  have hUH_sub_C : UH ⊆ C_unit := Set.iUnion₂_subset hH_sub_C
  have hUH_fin : volume UH < ⊤ :=
    lt_of_le_of_lt (measure_mono hUH_sub_C) (volume_openCube_lt_top _ _)
  have hT_pos : 0 < T_grad := by
    by_contra hle; push Not at hle
    have hT0 : T_grad = 0 := le_antisymm hle hT_nn
    have hmass := lem_cubes_high_mass hL_pos hab_pos.le hwg hφ_nn hφ_L1
    have hsob := lem_cubes_iii hwg hUH_m hUH_fin
    dsimp only [T_grad] at hT0
    rw [hT0, mul_zero, zero_mul] at hsob
    have hmu_le : designMuHi F1 a_bar D.L_aux D.t_star ≤ ∫ y' in UH, φ y' ^ 2 := by
      unfold designMuHi
      have h1a := mul_le_mul_of_nonneg_left hT_le (sq_nonneg (D.L_aux / Real.pi))
      have h1b := mul_le_mul_of_nonneg_left hl1_le hab_pos.le
      linarith [hφ_sq]
    linarith
  have hVhi_le : designVHi F1 designS3 a_bar D.L_aux D.t_star ≤ volume.real UH := by
    have hmass := lem_cubes_high_mass hL_pos hab_pos.le hwg hφ_nn hφ_L1
    have hmu_le : designMuHi F1 a_bar D.L_aux D.t_star ≤ ∫ y' in UH, φ y' ^ 2 := by
      unfold designMuHi
      have h1a := mul_le_mul_of_nonneg_left hT_le (sq_nonneg (D.L_aux / Real.pi))
      have h1b := mul_le_mul_of_nonneg_left hl1_le hab_pos.le
      linarith [hφ_sq]
    have hvol := lem_cubes_iii_volume_lower hwg hUH_m hUH_fin hμ_pos hT_pos hmu_le
    refine le_trans ?_ hvol
    unfold designVHi
    rw [hS3_eq]
    have hTmax_pos : 0 < T_max := lt_of_lt_of_le hT_pos hT_le
    refine Real.rpow_le_rpow (div_nonneg (mul_nonneg hμ_pos.le sobolevS3_pos.le) hTmax_pos.le) ?_ (by norm_num)
    exact div_le_div_of_nonneg_left (mul_nonneg hμ_pos.le sobolevS3_pos.le) hT_pos hT_le
  have hu_center_cont : Continuous (fun c' : Vec3 =>
      torusBlockFieldMass L halfVec
        (x + D.R_star lam • c' - originCubeCenter (D.s_nat lam : ℝ)) (D.s_nat lam) hs0 q) :=
    (continuous_torusBlockFieldMass_center L halfVec hs0 q).comp
      (continuous_const.add (continuous_const_smul (D.R_star lam)))
  have hblock_mean_eq : ∀ c' : Vec3,
      (volume.real (closedCube c' ((D.s_nat lam : ℝ) / D.R_star lam)))⁻¹ *
          ∫ y' in closedCube c' ((D.s_nat lam : ℝ) / D.R_star lam), φ y' ^ 2 =
        (D.R_star lam) ^ 3 *
          (electronMass (openCube (x + D.R_star lam • c') (D.s_nat lam : ℝ)) ψ.val /
            (D.s_nat lam : ℝ) ^ 3) := fun c' => by
    rw [volume_real_closedCube c' hsr_pos.le]
    have hsq_φ : ∀ y' : Vec3, φ y' ^ 2 = (D.R_star lam) ^ 3 * ‖ψ.val (x + D.R_star lam • y')‖ ^ 2 := fun y' => by
      dsimp only [φ]; unfold rescaledAbs
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]
      have h3 : (3 : ℝ) / 2 * (2 : ℕ) = ((3 : ℕ) : ℝ) := by norm_num
      rw [h3, Real.rpow_natCast]
    simp_rw [hsq_φ, integral_const_mul]
    have hpre : (fun y' : Vec3 => x + D.R_star lam • y') ⁻¹'
          closedCube (x + D.R_star lam • c') (D.s_nat lam : ℝ) =
        closedCube c' ((D.s_nat lam : ℝ) / D.R_star lam) := by
      ext y'
      simp only [Set.mem_preimage, mem_closedCube, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      refine forall_congr' fun i => ?_
      have h1 : x i + D.R_star lam * y' i - (x i + D.R_star lam * c' i) = D.R_star lam * (y' i - c' i) := by ring
      rw [h1, abs_mul, abs_of_pos hR_pos]
      have h2 : (D.s_nat lam : ℝ) / D.R_star lam / 2 = (D.s_nat lam : ℝ) / 2 / D.R_star lam := by ring
      rw [h2, le_div_iff₀ hR_pos, mul_comm]
    have hch := integral_comp_add_smul_vec3 hR_pos x
      (f := (closedCube (x + D.R_star lam • c') (D.s_nat lam : ℝ)).indicator (fun z => ‖ψ.val z‖ ^ 2))
    simp only [smul_eq_mul] at hch
    rw [integral_indicator (measurableSet_closedCube _ _)] at hch
    have hind : (fun y' : Vec3 => (closedCube (x + D.R_star lam • c') (D.s_nat lam : ℝ)).indicator
          (fun z => ‖ψ.val z‖ ^ 2) (x + D.R_star lam • y')) =
        (closedCube c' ((D.s_nat lam : ℝ) / D.R_star lam)).indicator
          (fun y' => ‖ψ.val (x + D.R_star lam • y')‖ ^ 2) := by
      funext y'
      by_cases hy : y' ∈ closedCube c' ((D.s_nat lam : ℝ) / D.R_star lam)
      · have hz : x + D.R_star lam • y' ∈ closedCube (x + D.R_star lam • c') (D.s_nat lam : ℝ) := by
          rwa [← hpre] at hy
        simp [hy, hz]
      · have hz : x + D.R_star lam • y' ∉ closedCube (x + D.R_star lam • c') (D.s_nat lam : ℝ) := by
          rwa [← hpre] at hy
        simp [hy, hz]
    rw [hind, integral_indicator (measurableSet_closedCube _ _)] at hch
    rw [hch, setIntegral_closedCube_eq_openCube _ hs0.le]
    unfold electronMass
    rw [div_pow]
    field_simp [hR_pos.ne', hs0.ne']
  let Bad_low : Set Vec3 := ⋃ z ∈ H,
    {c' : Vec3 | closedCube c' ((D.s_nat lam : ℝ) / D.R_star lam) ⊆ latticeCube D.L_aux z ∧
      (volume.real (closedCube c' ((D.s_nat lam : ℝ) / D.R_star lam)))⁻¹ *
        ∫ y' in closedCube c' ((D.s_nat lam : ℝ) / D.R_star lam), φ y' ^ 2 ≤ s1}
  have hsep_s1 : Real.sqrt s1 < a_bar := by dsimp only [a_bar]; linarith [Real.sqrt_pos.2 hs1_pos]
  have hBad_low_m : MeasurableSet Bad_low := by
    refine MeasurableSet.biUnion (Set.to_countable H) fun z hz => ?_
    exact (lem_cubes_ii_single_cube hL_pos hsr_pos hs1_pos.le hsep_s1
      (hwg.mono_open (Set.subset_univ _)) hz).1
  have hBad_low_bd := lem_cubes_ii_lattice hL_pos hsr_pos hs1_pos.le hsep_s1 hwg
  have hgap_sq : (a_bar - Real.sqrt s1) ^ 2 = s1 := by
    have : a_bar - Real.sqrt s1 = Real.sqrt s1 := by dsimp only [a_bar]; ring
    rw [this, Real.sq_sqrt hs1_pos.le]
  have hBad_low_le : volume.real Bad_low ≤ (D.L_aux / Real.pi) ^ 2 * T_max / s1 := by
    have h1 : volume.real Bad_low ≤ (D.L_aux / Real.pi) ^ 2 * T_grad / s1 := by
      simpa only [Bad_low, hgap_sq] using hBad_low_bd.2
    exact h1.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hT_le (sq_nonneg (D.L_aux / Real.pi))) hs1_pos.le)
  let Bad_hi : Set Vec3 := {c' : Vec3 | c' ∈ C_unit ∧
    s1 < (volume.real (closedCube c' ((D.s_nat lam : ℝ) / D.R_star lam)))⁻¹ *
      ∫ y' in closedCube c' ((D.s_nat lam : ℝ) / D.R_star lam), φ y' ^ 2 ∧
    coreThresholdLow ((D.s_nat lam : ℝ) ^ 3) (D.τ lam) (1 / 4) (1 / 4) (D.g_s lam) <
      torusBlockFieldMass L halfVec
        (x + D.R_star lam • c' - originCubeCenter (D.s_nat lam : ℝ)) (D.s_nat lam) hs0 q}
  have hBad_hi_m : MeasurableSet Bad_hi := by
    have hφ2_int : Integrable (fun y' : Vec3 => φ y' ^ 2) volume := by
      have h1 : MemLp (fun y' => (φ y' : ℂ)) 2 volume := by
        simpa only [Measure.restrict_univ] using hwg.1
      refine h1.norm.integrable_sq.congr (Eventually.of_forall fun y' => ?_)
      simp [Complex.norm_real, Real.norm_of_nonneg (hφ_nn y')]
    have hcont_m : Continuous (fun c' : Vec3 =>
        (volume.real (closedCube c' ((D.s_nat lam : ℝ) / D.R_star lam)))⁻¹ *
          ∫ y' in closedCube c' ((D.s_nat lam : ℝ) / D.R_star lam), φ y' ^ 2) := by
      simp_rw [volume_real_closedCube _ hsr_pos.le]
      exact continuous_const.mul (continuous_setIntegral_closedCube hsr_pos.le hφ2_int)
    exact hC_unit_m.inter ((isOpen_lt continuous_const hcont_m).measurableSet.inter
      (isOpen_lt continuous_const hu_center_cont).measurableSet)
  have hBad_hi_fin : volume Bad_hi < ⊤ :=
    lt_of_le_of_lt (measure_mono (fun _ h => h.1)) (volume_openCube_lt_top _ _)
  have hball_to_boxC : ∀ {c' : Vec3}, ‖D.R_star lam • c'‖ ≤ D.R_loc lam →
      x + D.R_star lam • c' ∈
        openCube (0 : Vec3) (((2 * D.k_e lam + 2 * k_p + 1) * D.s_nat lam : ℕ) : ℝ) := fun {c'} hc' i => by
    have hxi : |x i| ≤ D.n_e lam / 2 := abs_le.2 ⟨by linarith [((mem_closedCenteredCube_iff.1 hx) i).1],
      ((mem_closedCenteredCube_iff.1 hx) i).2⟩
    have hci : |(D.R_star lam • c') i| ≤ D.R_loc lam :=
      (PiLp.norm_apply_le (D.R_star lam • c') i).trans hc'
    have hms : (((2 * D.k_e lam + 2 * k_p + 1) * D.s_nat lam : ℕ) : ℝ) / 2 =
        D.n_e lam / 2 + ((k_p * D.s_nat lam : ℕ) : ℝ) + (D.s_nat lam : ℝ) / 2 := by
      unfold ConcreteDesign.n_e; push_cast; ring
    have habs : |(x + D.R_star lam • c') i| <
        (((2 * D.k_e lam + 2 * k_p + 1) * D.s_nat lam : ℕ) : ℝ) / 2 := by
      rw [PiLp.add_apply]
      calc |x i + (D.R_star lam • c') i| ≤ |x i| + |(D.R_star lam • c') i| := abs_add_le _ _
        _ ≤ D.n_e lam / 2 + D.R_loc lam := add_le_add hxi hci
        _ < (((2 * D.k_e lam + 2 * k_p + 1) * D.s_nat lam : ℕ) : ℝ) / 2 := by linarith
    simp only [PiLp.zero_apply, zero_sub, zero_add, Set.mem_Ioo]
    exact abs_lt.1 habs
  have hC_unit_norm_R : ∀ {y' : Vec3}, y' ∈ C_unit → ‖D.R_star lam • y'‖ < D.R_c lam / 2 := fun {y'} hy' => by
    have h1 : ‖y'‖ < D.D_C_unit / 2 := by
      simpa [Metric.mem_ball, dist_zero_right] using hC_unit_sub_ball hy'
    rw [norm_smul, Real.norm_of_nonneg hR_pos.le]
    calc D.R_star lam * ‖y'‖ < D.R_star lam * (D.D_C_unit / 2) := mul_lt_mul_of_pos_left h1 hR_pos
      _ = D.R_c lam / 2 := by unfold ConcreteDesign.R_c; ring
  let C_b : ℝ := 16 * c_F * aBar α * ((8 / 3 : ℝ) * D.C_g) /
    ((Real.pi / 6) ^ 2 * (Real.sqrt 2 - 1) ^ 2 * designKappaStar ^ 3)
  have hBad_hi_le : volume.real Bad_hi ≤ C_b * D.t_star := by
    obtain ⟨hSb_m, hSb_vol⟩ := measureReal_affine_image x hR_pos hBad_hi_m
    rw [← hSb_vol]
    refine hSb_bound hSb_m ?_ ?_
    · rintro c ⟨c', hc', rfl⟩
      have hc_ball := hC_unit_norm_R hc'.1
      have hnn : 0 ≤ Real.sqrt 3 * (D.b lam + (D.s_nat lam : ℝ)) :=
        mul_nonneg (Real.sqrt_nonneg 3) (by linarith)
      exact hball_to_boxC (by linarith)
    · rintro c ⟨c', hc', rfl⟩
      have hbm := hblock_mean_eq c'
      have hgt : s1 < (D.R_star lam) ^ 3 *
          (electronMass (openCube (x + D.R_star lam • c') (D.s_nat lam : ℝ)) ψ.val /
            (D.s_nat lam : ℝ) ^ 3) := hbm ▸ hc'.2.1
      refine ⟨?_, hc'.2.2.le⟩
      dsimp only [ConcreteDesign.s]
      rw [div_le_iff₀ (pow_pos hR_pos 3)]
      dsimp only [s1] at hgt
      linarith
  let Bad_tot : Set Vec3 := Bad_low ∪ Bad_hi
  have hBad_tot_m : MeasurableSet Bad_tot := hBad_low_m.union hBad_hi_m
  have hBad_tot_fin : volume Bad_tot < ⊤ :=
    lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.2 ⟨hBad_low_bd.1, hBad_hi_fin⟩)
  have hBad_tot_le : volume.real Bad_tot ≤ designNH F1 s1 C_b D.L_aux D.t_star := by
    unfold designNH
    have hun := measureReal_union_le (μ := volume) Bad_low Bad_hi
    linarith
  have hBad_tot_mem : ∀ {z : Fin 3 → ℤ}, z ∈ H → ∀ {c' : Vec3},
      closedCube c' ((D.s_nat lam : ℝ) / D.R_star lam) ⊆ latticeCube D.L_aux z →
      coreThresholdLow ((D.s_nat lam : ℝ) ^ 3) (D.τ lam) (1 / 4) (1 / 4) (D.g_s lam) <
        torusBlockFieldMass L halfVec
          (x + D.R_star lam • c' - originCubeCenter (D.s_nat lam : ℝ)) (D.s_nat lam) hs0 q →
      c' ∈ Bad_tot := by
    intro z hz c' hsub hu_gt
    by_cases hlow_ρ :
        (volume.real (closedCube c' ((D.s_nat lam : ℝ) / D.R_star lam)))⁻¹ *
          ∫ y' in closedCube c' ((D.s_nat lam : ℝ) / D.R_star lam), φ y' ^ 2 ≤ s1
    · exact Or.inl (Set.mem_biUnion hz ⟨hsub, hlow_ρ⟩)
    · push Not at hlow_ρ
      have hc'_in_z : c' ∈ latticeCube D.L_aux z :=
        hsub (fun i => by simp only [Set.mem_Icc]; exact ⟨by linarith, by linarith⟩)
      exact Or.inr ⟨hH_sub_C z hz hc'_in_z, hlow_ρ, hu_gt⟩
  -- Assemble Steps 4A, 4B, 5, 6 cleanly via dedicated helpers
  have hcore_unit_mass := torus_massloc_step4A_core D hs0 hn' hR_pos hL_pos hgs0 hbθ0
    hne_n' hRloc1 hRc_far hrb_le hH_sub_C hC_unit_norm_R hVhi_le hBad_tot_m hBad_tot_fin
    hBad_tot_le hVd_ge q hx hBad_tot_mem
  have hlevelw_unit_mass := torus_massloc_step4B_w D hs0 hn' hR_pos hL_pos hgs0 hgw0
    hne_n' hgw_sep hRloc_C hrw_ltL hH_sub_C hC_unit_norm_R hVhi_le hBad_tot_m hBad_tot_fin
    hBad_tot_le hVdw_ge q hx hBad_tot_mem
  have hfar_unit_mass := torus_massloc_step5_far D hs0 hn' hR_pos hL_pos hgs0 hbθ0
    hne_Ke hne_n' hRloc1 hrb_le
    (by unfold designVfar at hVfar_le; linarith only [hVfar_le])
    q ψ hx hball_to_boxC hSa_bound
  exact torus_massloc_step6_rescale D hs0 hR_pos hgs0 hgw0 hbθ0 hw_lt hRc_rWw hRc_rho
    (cubeTranslateCLM (D.n'_e lam) hn' (D.R_loc lam) x (torusFieldCont L halfVec (D.n'_e lam) q))
    hC_unit_sub_ball hcore_unit_mass hlevelw_unit_mass hfar_unit_mass

end TorusMassLocTheorem

/-! ### 5. Perturbed Torus Form Lower Bound (`paperII_torus_perturbed_ground_energy_lower`) -/

section TorusPerturbedFormLower

/-! #### 5.1 `L`-Independent Torus Parameters and Asymptotics -/

/-- Padding block count `k_p(λ) := ⌈R_loc(λ) / s(λ)⌉₊ + 1` ensuring `R_loc ≤ k_p s`. -/
def torusKp {α κ : ℝ} (D : ConcreteDesign α κ) (lam : ℝ) : ℕ :=
  Nat.ceil (D.R_loc lam / D.s lam) + 1

/-- Phase-splitting integer `ν(λ) := s_nat(λ) ≥ 2`. -/
def torusNu {α κ : ℝ} (D : ConcreteDesign α κ) (lam : ℝ) : ℕ :=
  D.s_nat lam

/-- Neumann-splitting parameter `η(λ) := s(λ)⁻¹ ∈ (0, 1/2]`. -/
def torusEta {α κ : ℝ} (D : ConcreteDesign α κ) (lam : ℝ) : ℝ :=
  (D.s lam)⁻¹

/-- Total block grid side `m(λ) := 2 k_e(λ) + 2 k_p(λ) + 1`. -/
def torusMBlk {α κ : ℝ} (D : ConcreteDesign α κ) (lam : ℝ) : ℕ :=
  2 * D.k_e lam + 2 * torusKp D lam + 1

/-- Real side length `n_b(λ) := m(λ) s(λ)` of the padded torus block box. -/
def torusNbBlk {α κ : ℝ} (D : ConcreteDesign α κ) (lam : ℝ) : ℝ :=
  ((torusMBlk D lam * D.s_nat lam : ℕ) : ℝ)

/-- Torus Neumann gradient parameter `Υ(λ) := 2 C_w (1 - η) c e² / s³`. -/
def torusUpsilon (α : ℝ) {κ : ℝ} (D : ConcreteDesign α κ) (lam : ℝ) : ℝ :=
  2 * Cw * (1 - torusEta D lam) * kinCoeff lam * (Real.sqrt (4 * Real.pi * α)) ^ 2 / (D.s lam) ^ 3

/-- Paper I Theorem 7.1 cutoff degree `D_N(λ) := ⌈C_1 (1 + s + log(1 + Υ))⌉₊`. -/
def torusDN (α : ℝ) {κ : ℝ} (D : ConcreteDesign α κ) (lam : ℝ) : ℕ :=
  Nat.ceil (neumannC1 * (1 + D.s lam + Real.log (1 + torusUpsilon α D lam)))

/-- Paper I Theorem 7.1 block threshold numerator `N_b(λ) := C' η s / (17 D_N⁶)`. -/
def torusNb (α : ℝ) {κ : ℝ} (D : ConcreteDesign α κ) (lam : ℝ) : ℝ :=
  neumannCPrime * torusEta D lam * D.s lam / (17 * (torusDN α D lam : ℝ) ^ 6)

/-- Paper I Theorem 7.1 block threshold `u_b(λ) := N_b(λ) / (ν(λ)² e²)`. -/
def torusUb (α : ℝ) {κ : ℝ} (D : ConcreteDesign α κ) (lam : ℝ) : ℝ :=
  torusNb α D lam / ((torusNu D lam : ℝ) ^ 2 * (Real.sqrt (4 * Real.pi * α)) ^ 2)

/-- Relative error `ε₁(λ) → 0` in the torus Born–Oppenheimer lower bound. -/
def torusEps1 {α κ : ℝ} (D : ConcreteDesign α κ) (lam : ℝ) : ℝ :=
  1 - min (1 - 1 / (torusNu D lam : ℝ) ^ 2)
    (Real.sqrt (1 - torusEta D lam) * max 0 (1 - 801 * Real.log (2 + D.s lam) / D.s lam))

/-- Ceiling-loss bound `ceil_bound(λ)` from `paperII_prop_MF_c_assembly`. -/
def torusCeilBound (α : ℝ) {κ : ℝ} (D : ConcreteDesign α κ) (lam : ℝ) : ℝ :=
  Real.pi ^ 2 / 2 * (torusNu D lam : ℝ) ^ 2 * (Real.sqrt (4 * Real.pi * α)) ^ 2 *
    (D.n_e lam + 2 * D.s lam) ^ 3 * (D.s lam) ^ 3 / torusNb α D lam

/-- Combined `L`-independent additive Born–Oppenheimer error `c_BO(λ) = (3√3 π/2 + 30) n_b³ + ceil_bound`. -/
def torusCBO (α : ℝ) {κ : ℝ} (D : ConcreteDesign α κ) (lam : ℝ) : ℝ :=
  (3 * Real.sqrt 3 * Real.pi / 2 + 30) * (torusNbBlk D lam) ^ 3 + torusCeilBound α D lam

lemma two_le_s_nat {α κ : ℝ} (D : ConcreteDesign α κ) (lam : ℝ) : 2 ≤ D.s_nat lam :=
  le_max_left 2 _

lemma two_le_s {α κ : ℝ} (D : ConcreteDesign α κ) (lam : ℝ) : (2 : ℝ) ≤ D.s lam := by
  unfold ConcreteDesign.s; exact_mod_cast two_le_s_nat D lam

lemma torusEta_pos {α κ : ℝ} (D : ConcreteDesign α κ) (lam : ℝ) : 0 < torusEta D lam :=
  inv_pos.2 (lt_of_lt_of_le (by norm_num) (two_le_s D lam))

lemma torusEta_le_half {α κ : ℝ} (D : ConcreteDesign α κ) (lam : ℝ) : torusEta D lam ≤ 1 / 2 := by
  unfold torusEta
  rw [one_div]
  exact inv_anti₀ (by norm_num) (two_le_s D lam)

lemma torusEta_lt_one {α κ : ℝ} (D : ConcreteDesign α κ) (lam : ℝ) : torusEta D lam < 1 :=
  lt_of_le_of_lt (torusEta_le_half D lam) (by norm_num)

lemma one_le_torusNu {α κ : ℝ} (D : ConcreteDesign α κ) (lam : ℝ) : 1 ≤ torusNu D lam :=
  le_trans (by omega : 1 ≤ 2) (two_le_s_nat D lam)

lemma torusUpsilon_nonneg {α κ : ℝ} (D : ConcreteDesign α κ) {lam : ℝ} (hlam : 0 < lam) :
    0 ≤ torusUpsilon α D lam := by
  unfold torusUpsilon
  have h1 : 0 ≤ 1 - torusEta D lam := by linarith [torusEta_lt_one D lam]
  have h2 : 0 < kinCoeff lam := kinCoeff_pos hlam
  have h3 : 0 < D.s lam := lt_of_lt_of_le (by norm_num) (two_le_s D lam)
  have hCw : 0 ≤ Cw := by norm_num [Cw]
  positivity

lemma one_le_torusDN {α κ : ℝ} (D : ConcreteDesign α κ) {lam : ℝ} (hlam : 0 < lam) :
    1 ≤ torusDN α D lam := by
  unfold torusDN
  have hC1 : (2 : ℝ) ≤ neumannC1 := two_le_neumannC1
  have hs : (2 : ℝ) ≤ D.s lam := two_le_s D lam
  have hlog : 0 ≤ Real.log (1 + torusUpsilon α D lam) :=
    Real.log_nonneg (by linarith [torusUpsilon_nonneg D hlam])
  have hge1 : (1 : ℝ) ≤ neumannC1 * (1 + D.s lam + Real.log (1 + torusUpsilon α D lam)) := by
    nlinarith
  exact_mod_cast hge1.trans (Nat.le_ceil _)

lemma torusNb_pos {α κ : ℝ} (D : ConcreteDesign α κ) {lam : ℝ} (hlam : 0 < lam) :
    0 < torusNb α D lam := by
  unfold torusNb
  have hCp := neumannCPrime_pos
  have hη := torusEta_pos D lam
  have hs : 0 < D.s lam := lt_of_lt_of_le (by norm_num) (two_le_s D lam)
  have hD : (0 : ℝ) < (torusDN α D lam : ℝ) := by exact_mod_cast (one_le_torusDN D hlam)
  positivity

lemma torusCeilBound_nonneg {α κ : ℝ} (D : ConcreteDesign α κ) {lam : ℝ} (hlam : 0 < lam) :
    0 ≤ torusCeilBound α D lam := by
  unfold torusCeilBound
  have hNb := torusNb_pos D hlam
  have hne : 0 ≤ D.n_e lam := by unfold ConcreteDesign.n_e; positivity
  have hs : 0 ≤ D.s lam := by unfold ConcreteDesign.s; positivity
  positivity

lemma torusEps1_nonneg {α κ : ℝ} (D : ConcreteDesign α κ) (lam : ℝ) : 0 ≤ torusEps1 D lam := by
  unfold torusEps1
  have h1 : min (1 - 1 / (torusNu D lam : ℝ) ^ 2)
      (Real.sqrt (1 - torusEta D lam) * max 0 (1 - 801 * Real.log (2 + D.s lam) / D.s lam)) ≤
      1 - 1 / (torusNu D lam : ℝ) ^ 2 := min_le_left _ _
  have hpos : 0 ≤ 1 / (torusNu D lam : ℝ) ^ 2 := by positivity
  linarith

lemma tendsto_design_s_atTop {α κ : ℝ} (hα : 0 < α) (D : ConcreteDesign α κ) :
    Tendsto D.s atTop atTop := by
  have hlog : Tendsto (fun lam : ℝ => Real.log (locLen α lam) - 1) atTop atTop :=
    (tendsto_atTop_add_const_right _ (-1) (Real.tendsto_log_atTop.comp (tendsto_locLen_atTop hα)))
  refine tendsto_atTop_mono' atTop ?_ hlog
  filter_upwards [(tendsto_locLen_atTop hα).eventually (eventually_ge_atTop (1 : ℝ))] with lam hℓ1
  have hfl : Real.log (locLen α lam) - 1 ≤ (⌊Real.log (locLen α lam)⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one (Real.log (locLen α lam))]
  have hle : (⌊Real.log (locLen α lam)⌋₊ : ℝ) ≤ D.s lam := by
    unfold ConcreteDesign.s ConcreteDesign.s_nat; exact_mod_cast le_max_right 2 _
  linarith

lemma tendsto_log_two_add_div_self :
    Tendsto (fun x : ℝ => Real.log (2 + x) / x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) := by
    have h0 := (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y _
    rw [Real.rpow_one]
  have h2 : Tendsto (fun x : ℝ => Real.log (2 + x) / (2 + x)) atTop (𝓝 0) :=
    h1.comp (tendsto_atTop_add_const_left _ 2 tendsto_id)
  have h3 : Tendsto (fun x : ℝ => (2 + x) / x) atTop (𝓝 1) := by
    have hinv : Tendsto (fun x : ℝ => 2 * x⁻¹ + 1) atTop (𝓝 (2 * 0 + 1)) :=
      (tendsto_inv_atTop_zero.const_mul 2).add tendsto_const_nhds
    rw [mul_zero, zero_add] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp [hx.ne']
  have hprod := h2.mul h3
  rw [zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have h2x : (2 + x : ℝ) ≠ 0 := by linarith
  field_simp [hx.ne', h2x]

/-- `torusEps1 D lam → 0` as `lam → ∞`. -/
theorem tendsto_torusEps1 {α κ : ℝ} (hα : 0 < α) (D : ConcreteDesign α κ) :
    Tendsto (torusEps1 D) atTop (𝓝 0) := by
  have hs_top : Tendsto D.s atTop atTop := tendsto_design_s_atTop hα D
  have h1 : Tendsto (fun lam : ℝ => 1 - 1 / (torusNu D lam : ℝ) ^ 2) atTop (𝓝 1) := by
    change Tendsto (fun lam : ℝ => 1 - 1 / (D.s lam) ^ 2) atTop (𝓝 1)
    have hsq : Tendsto (fun lam : ℝ => 1 / (D.s lam) ^ 2) atTop (𝓝 0) := by
      have h0 := tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hs_top)
      simpa only [Function.comp_def, one_div] using h0
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hsq
  have hη_zero : Tendsto (torusEta D) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hs_top
  have hsqrt : Tendsto (fun lam : ℝ => Real.sqrt (1 - torusEta D lam)) atTop (𝓝 1) := by
    have h0 := (Real.continuous_sqrt.tendsto (1 - 0)).comp
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hη_zero)
    simpa only [Function.comp_def, sub_zero, Real.sqrt_one] using h0
  have hlog : Tendsto (fun lam : ℝ => Real.log (2 + D.s lam) / D.s lam) atTop (𝓝 0) :=
    tendsto_log_two_add_div_self.comp hs_top
  have hκ0 : Tendsto (fun lam : ℝ => max 0 (1 - 801 * Real.log (2 + D.s lam) / D.s lam)) atTop (𝓝 1) := by
    have hmul : Tendsto (fun lam : ℝ => 1 - 801 * (Real.log (2 + D.s lam) / D.s lam)) atTop (𝓝 1) := by
      simpa only [mul_zero, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hlog.const_mul 801)
    have hmul' : Tendsto (fun lam : ℝ => 1 - 801 * Real.log (2 + D.s lam) / D.s lam) atTop (𝓝 1) :=
      hmul.congr fun lam => by ring
    simpa only [max_eq_right zero_le_one] using (tendsto_const_nhds (x := (0 : ℝ))).max hmul'
  have hmin : Tendsto (fun lam : ℝ =>
      min (1 - 1 / (torusNu D lam : ℝ) ^ 2)
        (Real.sqrt (1 - torusEta D lam) * max 0 (1 - 801 * Real.log (2 + D.s lam) / D.s lam)))
      atTop (𝓝 1) := by
    have hprod := hsqrt.mul hκ0
    rw [mul_one] at hprod
    simpa only [min_self] using h1.min hprod
  unfold torusEps1
  simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hmin

/-- `torusCBO α D lam / D.F_en lam → 0` as `lam → ∞` (`O((log λ)¹¹ / ℓ²)`). -/
theorem tendsto_torusCBO_div_Fen {α κ : ℝ} (hα : 0 < α) (D : ConcreteDesign α κ) :
    Tendsto (fun lam : ℝ => torusCBO α D lam / D.F_en lam) atTop (𝓝 0) := by
  have haBar0 : 0 < aBar α := aBar_pos hα
  have hcF0 : 0 < c_F := by unfold c_F; have := F1_pos; have := Real.pi_pos; positivity
  have hCp0 : 0 < neumannCPrime := neumannCPrime_pos
  have hC1_ge2 : (2 : ℝ) ≤ neumannC1 := two_le_neumannC1
  have hKe0 : 0 < D.K_e := D.K_e_pos
  have hKwin0 : 0 < D.K_win := by linarith only [D.hKwin]
  have hKsh0 : 0 < D.K_shell := by linarith only [D.hKshell]
  have hDC0 : 0 < D.D_C_unit := D.D_C_unit_pos
  have hks0 : 0 < designKappaStar := designKappaStar_pos
  have hLaux0 : 0 < D.L_aux := D.hL_aux_pos
  -- Uniform polynomial-log envelope constants
  let C_Rloc : ℝ := (D.K_win + 2) + D.K_shell + D.D_C_unit * designKappaStar +
    Real.sqrt 3 * ((1 / 5 : ℝ) * D.L_aux / (2 * Real.sqrt 3) * designKappaStar + 6)
  let C_nb : ℝ := 2 * D.K_e + 2 * C_Rloc + 15
  let K_vol : ℝ := (3 * Real.sqrt 3 * Real.pi / 2 + 30) * C_nb ^ 3 / (c_F * aBar α)
  let K_ceil : ℝ := (Real.pi ^ 2 / 2) * 9 * aBar α * (3 * D.K_e) ^ 3 * 27 *
    (17 * (6 * neumannC1 + 1) ^ 6) / (neumannCPrime * (c_F * aBar α))
  let K_tot : ℝ := K_vol + K_ceil
  have hCRloc0 : 0 < C_Rloc := by dsimp only [C_Rloc]; positivity
  have hCnb0 : 0 < C_nb := by dsimp only [C_nb]; positivity
  have hKvol0 : 0 ≤ K_vol := by dsimp only [K_vol]; positivity
  have hKceil0 : 0 ≤ K_ceil := by dsimp only [K_ceil]; positivity
  have hKtot0 : 0 ≤ K_tot := add_nonneg hKvol0 hKceil0
  have hev_dom : ∀ᶠ lam : ℝ in atTop,
      1 < lam ∧ 0 < locLen α lam ∧ 1 ≤ Real.log lam ∧
      0 ≤ torusCBO α D lam / D.F_en lam ∧
      torusCBO α D lam / D.F_en lam ≤ K_tot * (Real.log lam) ^ 11 / locLen α lam := by
    have hlogℓ_ev : ∀ᶠ lam : ℝ in atTop, Real.log (locLen α lam) ≤ Real.log lam := by
      filter_upwards [eventually_gt_atTop (1 : ℝ),
        (tendsto_locLen_atTop hα).eventually (eventually_ge_atTop (1 : ℝ)),
        (tendsto_locLen_atTop hα).eventually (eventually_ge_atTop (Real.exp (|Real.log (Real.pi * aBar α)|)))]
        with lam hlam1 hℓ1 hℓ_big
      have hlam0 : 0 < lam := zero_lt_one.trans hlam1
      rw [log_lam_eq_seven_log_locLen hα hlam0]
      have hlog_ge : |Real.log (Real.pi * aBar α)| ≤ Real.log (locLen α lam) := by
        have h1 := Real.log_le_log (Real.exp_pos _) hℓ_big
        rwa [Real.log_exp] at h1
      linarith only [neg_abs_le (Real.log (Real.pi * aBar α)), Real.log_nonneg hℓ1, hlog_ge]
    have hlog1_ev : ∀ᶠ lam : ℝ in atTop, 1 ≤ Real.log lam :=
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))
    have hℓ1_ev : ∀ᶠ lam : ℝ in atTop, 1 ≤ locLen α lam :=
      (tendsto_locLen_atTop hα).eventually (eventually_ge_atTop (1 : ℝ))
    have hs_small_ev : ∀ᶠ lam : ℝ in atTop, 6 * Real.log lam ≤ D.K_e * locLen α lam := by
      filter_upwards [eventually_mul_log_pow_le_locLen (C := 6 / D.K_e) hα 1] with lam h
      rw [pow_one] at h
      have hmul := mul_le_mul_of_nonneg_left h hKe0.le
      rwa [← mul_assoc, mul_div_cancel₀ _ hKe0.ne'] at hmul
    have hlam_big_ev : ∀ᶠ lam : ℝ in atTop,
        1 + 2 * Cw * aBar α / Real.pi ≤ lam :=
      eventually_ge_atTop _
    filter_upwards [eventually_gt_atTop (1 : ℝ), hℓ1_ev, hlog1_ev, hlogℓ_ev, hs_small_ev,
      hlam_big_ev] with lam hlam1 hℓ1 hlog1 hlogℓ hs_sm hlam_big
    have hlam0 : 0 < lam := zero_lt_one.trans hlam1
    set ℓ := locLen α lam
    set L := Real.log lam
    have hℓ0 : 0 < ℓ := locLen_pos hα hlam0
    have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hlog1
    have hs2 : (2 : ℝ) ≤ D.s lam := two_le_s D lam
    have hs0 : 0 < D.s lam := by linarith only [hs2]
    have hFen0 : 0 < D.F_en lam := by unfold ConcreteDesign.F_en; positivity
    have hNbBlk_nn : 0 ≤ torusNbBlk D lam := by unfold torusNbBlk; positivity
    have hcBO_nn : 0 ≤ torusCBO α D lam :=
      add_nonneg (mul_nonneg (by positivity) (pow_nonneg hNbBlk_nn 3))
        (torusCeilBound_nonneg D hlam0)
    refine ⟨hlam1, hℓ0, hlog1, div_nonneg hcBO_nn hFen0.le, ?_⟩
    -- Elementary bounds: `s ≤ 3 L`, `n_e ≤ 2 K_e ℓ`, `R_loc ≤ C_Rloc ℓ L`, `torusNbBlk ≤ C_nb ℓ L`
    have hs_le_3L : D.s lam ≤ 3 * L := by
      have h1 := D.s_le_log_add_two hℓ1
      linarith only [h1, hlogℓ, hlog1]
    have h2s_le_Ke : 2 * D.s lam ≤ D.K_e * ℓ := by linarith only [hs_le_3L, hs_sm]
    have hne_le : D.n_e lam ≤ 2 * D.K_e * ℓ := by
      unfold ConcreteDesign.n_e ConcreteDesign.k_e
      have hceil_ge1 : 1 ≤ ⌈D.K_e * ℓ / (2 * D.s lam)⌉₊ := by
        have h1 : (1 : ℝ) ≤ D.K_e * ℓ / (2 * D.s lam) := (one_le_div (by positivity)).2 h2s_le_Ke
        exact_mod_cast h1.trans (Nat.le_ceil _)
      rw [max_eq_right hceil_ge1]
      have hcast : ((2 * ⌈D.K_e * ℓ / (2 * D.s lam)⌉₊ * D.s_nat lam : ℕ) : ℝ) =
          (⌈D.K_e * ℓ / (2 * D.s lam)⌉₊ : ℝ) * (2 * D.s lam) := by
        unfold ConcreteDesign.s; push_cast; ring
      rw [hcast]
      have hlt := (Nat.ceil_lt_add_one (by positivity : 0 ≤ D.K_e * ℓ / (2 * D.s lam))).le
      have hmul := mul_le_mul_of_nonneg_right hlt (by positivity : 0 ≤ 2 * D.s lam)
      rw [add_mul, one_mul, div_mul_cancel₀ _ (by positivity)] at hmul
      linarith only [hmul, h2s_le_Ke]
    have hℓL : ℓ ≤ ℓ * L := le_mul_of_one_le_right hℓ0.le hlog1
    have hL_le_ℓL : L ≤ ℓ * L := le_mul_of_one_le_left hL0.le hℓ1
    have hRloc_le : D.R_loc lam ≤ C_Rloc * ℓ * L := by
      unfold ConcreteDesign.R_loc
      have h1 : D.r_W lam + D.R_c lam + Real.sqrt 3 * (D.b_θ lam + D.s lam) ≤ C_Rloc * ℓ * L := by
        unfold ConcreteDesign.r_W ConcreteDesign.R_c ConcreteDesign.b_θ ConcreteDesign.R_star
        have hpart1 : D.D_C_unit * (designKappaStar * ℓ) ≤ D.D_C_unit * designKappaStar * (ℓ * L) := by
          have hm := mul_le_mul_of_nonneg_left hℓL (mul_nonneg hDC0.le hks0.le); linarith only [hm]
        have hpart2 : (1 / 5 : ℝ) * D.L_aux / (2 * Real.sqrt 3) * (designKappaStar * ℓ) ≤
            (1 / 5 : ℝ) * D.L_aux / (2 * Real.sqrt 3) * designKappaStar * (ℓ * L) := by
          have hm := mul_le_mul_of_nonneg_left hℓL
            (by positivity : 0 ≤ (1 / 5 : ℝ) * D.L_aux / (2 * Real.sqrt 3) * designKappaStar)
          linarith only [hm]
        have hpart3 : Real.sqrt 3 * ((1 / 5 : ℝ) * D.L_aux / (2 * Real.sqrt 3) * (designKappaStar * ℓ) + D.s lam) ≤
            Real.sqrt 3 * ((1 / 5 : ℝ) * D.L_aux / (2 * Real.sqrt 3) * designKappaStar + 6) * (ℓ * L) := by
          have hs6 : D.s lam ≤ 6 * (ℓ * L) := by linarith only [hs_le_3L, hL_le_ℓL, hL0]
          have hm := mul_le_mul_of_nonneg_left (add_le_add hpart2 hs6) (Real.sqrt_nonneg 3)
          linarith only [hm]
        have hKsh_nn : 0 ≤ D.K_shell * (ℓ * L) := by positivity
        dsimp only [C_Rloc]; linarith only [hpart1, hpart3, hKsh_nn]
      have h2 : D.r_W lam + D.ρ lam + Real.sqrt 3 * (D.b lam + D.s lam) ≤ C_Rloc * ℓ * L := by
        unfold ConcreteDesign.r_W ConcreteDesign.ρ ConcreteDesign.b
        have h2s : D.s lam + D.s lam ≤ 6 * (ℓ * L) := by linarith only [hs_le_3L, hL_le_ℓL]
        have hpart : Real.sqrt 3 * (D.s lam + D.s lam) ≤
            Real.sqrt 3 * ((1 / 5 : ℝ) * D.L_aux / (2 * Real.sqrt 3) * designKappaStar + 6) * (ℓ * L) := by
          have hnn : 0 ≤ (1 / 5 : ℝ) * D.L_aux / (2 * Real.sqrt 3) * designKappaStar * (ℓ * L) := by positivity
          have h2s' : D.s lam + D.s lam ≤
              ((1 / 5 : ℝ) * D.L_aux / (2 * Real.sqrt 3) * designKappaStar + 6) * (ℓ * L) := by
            linarith only [h2s, hnn]
          have hm := mul_le_mul_of_nonneg_left h2s' (Real.sqrt_nonneg 3)
          linarith only [hm]
        have hDC_nn : 0 ≤ D.D_C_unit * designKappaStar * (ℓ * L) := by positivity
        dsimp only [C_Rloc]; linarith only [hpart, hDC_nn]
      exact max_le h1 h2
    have hRloc_nn : 0 ≤ D.R_loc lam := by
      unfold ConcreteDesign.R_loc ConcreteDesign.r_W ConcreteDesign.R_c ConcreteDesign.b_θ ConcreteDesign.R_star
      exact le_trans (by positivity) (le_max_left _ _)
    have hNbBlk_le : torusNbBlk D lam ≤ C_nb * (ℓ * L) := by
      unfold torusNbBlk torusMBlk torusKp
      have hcast : (((2 * D.k_e lam + 2 * (⌈D.R_loc lam / D.s lam⌉₊ + 1) + 1) * D.s_nat lam : ℕ) : ℝ) =
          D.n_e lam + 2 * ((⌈D.R_loc lam / D.s lam⌉₊ : ℝ) * D.s lam) + 3 * D.s lam := by
        unfold ConcreteDesign.n_e ConcreteDesign.s; push_cast; ring
      rw [hcast]
      have hceil_lt := (Nat.ceil_lt_add_one (div_nonneg hRloc_nn hs0.le)).le
      have hkp_mul : (⌈D.R_loc lam / D.s lam⌉₊ : ℝ) * D.s lam ≤ D.R_loc lam + D.s lam := by
        have hm := mul_le_mul_of_nonneg_right hceil_lt hs0.le
        rwa [add_mul, one_mul, div_mul_cancel₀ _ hs0.ne'] at hm
      have hne_mul : D.n_e lam ≤ 2 * D.K_e * (ℓ * L) := by
        have hm := mul_le_mul_of_nonneg_left hℓL (mul_nonneg zero_le_two hKe0.le)
        linarith only [hne_le, hm]
      have hs5 : 5 * D.s lam ≤ 15 * (ℓ * L) := by linarith only [hs_le_3L, hL_le_ℓL]
      dsimp only [C_nb]; linarith only [hkp_mul, hRloc_le, hne_mul, hs5]
    -- Term 1: `(3√3 π/2 + 30) * torusNbBlk^3 / F_en ≤ K_vol * L^11 / ℓ`
    have hℓ5_eq : ℓ ^ (5 : ℝ) = ℓ ^ 3 * ℓ ^ 2 := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    have hℓsq : ℓ ≤ ℓ ^ 2 := (le_mul_of_one_le_right hℓ0.le hℓ1).trans_eq (sq ℓ).symm
    have hterm1 : (3 * Real.sqrt 3 * Real.pi / 2 + 30) * (torusNbBlk D lam) ^ 3 / D.F_en lam ≤
        K_vol * L ^ 11 / ℓ := by
      have hcube : (torusNbBlk D lam) ^ 3 ≤ C_nb ^ 3 * ℓ ^ 3 * L ^ 3 := by
        have h1 := pow_le_pow_left₀ hNbBlk_nn hNbBlk_le 3
        refine h1.trans_eq ?_; ring
      have h1 : (3 * Real.sqrt 3 * Real.pi / 2 + 30) * (torusNbBlk D lam) ^ 3 / D.F_en lam ≤
          K_vol * L ^ 3 / ℓ ^ 2 := by
        unfold ConcreteDesign.F_en
        rw [hℓ5_eq]
        have hmul := mul_le_mul_of_nonneg_left hcube
          (by positivity : 0 ≤ (3 * Real.sqrt 3 * Real.pi / 2 + 30))
        refine (div_le_div_of_nonneg_right hmul (by positivity)).trans_eq ?_
        dsimp only [K_vol]
        field_simp [hcF0.ne', haBar0.ne', hℓ0.ne']
      have hL3 : L ^ 3 ≤ L ^ 11 := pow_le_pow_right₀ hlog1 (by norm_num)
      calc (3 * Real.sqrt 3 * Real.pi / 2 + 30) * (torusNbBlk D lam) ^ 3 / D.F_en lam
          ≤ K_vol * L ^ 3 / ℓ ^ 2 := h1
        _ ≤ K_vol * L ^ 11 / ℓ ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL3 hKvol0) (sq_nonneg ℓ)
        _ ≤ K_vol * L ^ 11 / ℓ :=
            div_le_div_of_nonneg_left (by positivity) hℓ0 hℓsq
    -- Term 2: `torusCeilBound / F_en ≤ K_ceil * L^11 / ℓ`
    have hDN_le : (torusDN α D lam : ℝ) ≤ (6 * neumannC1 + 1) * L := by
      have he_sq : (Real.sqrt (4 * Real.pi * α)) ^ 2 = aBar α := by
        unfold aBar; exact Real.sq_sqrt (by positivity)
      have hUps_le : torusUpsilon α D lam ≤ 2 * Cw * aBar α / Real.pi * lam := by
        unfold torusUpsilon kinCoeff
        rw [he_sq]
        have hs3 : (1 : ℝ) ≤ (D.s lam) ^ 3 := one_le_pow₀ (by linarith only [hs2])
        have h1m : 1 - torusEta D lam ≤ 1 := by linarith only [torusEta_pos D lam]
        have hCw0 : 0 ≤ Cw := by norm_num [Cw]
        have hnum : 2 * Cw * (1 - torusEta D lam) * (lam / Real.pi) * aBar α ≤
            2 * Cw * 1 * (lam / Real.pi) * aBar α := by
          have hnn : 0 ≤ (lam / Real.pi) * aBar α := by positivity
          have h1 := mul_le_mul_of_nonneg_left h1m (by positivity : 0 ≤ 2 * Cw)
          have h2 := mul_le_mul_of_nonneg_right h1 hnn
          linarith only [h2]
        refine (div_le_div₀ (by positivity) hnum one_pos hs3).trans_eq ?_
        ring
      have h1Ups_le : 1 + torusUpsilon α D lam ≤ lam ^ 2 := by
        have h1 : 1 + torusUpsilon α D lam ≤ (1 + 2 * Cw * aBar α / Real.pi) * lam := by
          linarith only [hUps_le, hlam1]
        have h2 : (1 + 2 * Cw * aBar α / Real.pi) * lam ≤ lam * lam :=
          mul_le_mul_of_nonneg_right hlam_big hlam0.le
        exact h1.trans (h2.trans_eq (sq lam).symm)
      have hlogUps : Real.log (1 + torusUpsilon α D lam) ≤ 2 * L := by
        have h1 := Real.log_le_log (by linarith only [torusUpsilon_nonneg D hlam0]) h1Ups_le
        rw [Real.log_pow, Nat.cast_ofNat] at h1
        exact h1
      have harg_le : neumannC1 * (1 + D.s lam + Real.log (1 + torusUpsilon α D lam)) ≤
          neumannC1 * (6 * L) :=
        mul_le_mul_of_nonneg_left (by linarith only [hlog1, hs_le_3L, hlogUps]) (by linarith only [hC1_ge2])
      have harg_nn : 0 ≤ neumannC1 * (1 + D.s lam + Real.log (1 + torusUpsilon α D lam)) := by
        have hlog0 : 0 ≤ Real.log (1 + torusUpsilon α D lam) :=
          Real.log_nonneg (by linarith only [torusUpsilon_nonneg D hlam0])
        positivity
      unfold torusDN
      have hlt := (Nat.ceil_lt_add_one harg_nn).le
      linarith only [hlt, harg_le, hlog1]
    have hterm2 : torusCeilBound α D lam / D.F_en lam ≤ K_ceil * L ^ 11 / ℓ := by
      have he_sq : (Real.sqrt (4 * Real.pi * α)) ^ 2 = aBar α := by
        unfold aBar; exact Real.sq_sqrt (by positivity)
      have hNb_eq : torusNb α D lam = neumannCPrime / (17 * (torusDN α D lam : ℝ) ^ 6) := by
        unfold torusNb torusEta
        rw [mul_assoc, inv_mul_cancel₀ hs0.ne', mul_one]
      have hceil_eq : torusCeilBound α D lam =
          (Real.pi ^ 2 / 2) * (D.s lam) ^ 2 * aBar α * (D.n_e lam + 2 * D.s lam) ^ 3 *
            (D.s lam) ^ 3 * (17 * (torusDN α D lam : ℝ) ^ 6) / neumannCPrime := by
        unfold torusCeilBound
        change Real.pi ^ 2 / 2 * (D.s lam) ^ 2 * (Real.sqrt (4 * Real.pi * α)) ^ 2 *
          (D.n_e lam + 2 * D.s lam) ^ 3 * (D.s lam) ^ 3 / torusNb α D lam = _
        rw [he_sq, hNb_eq, div_div_eq_mul_div]
      have hs_sq : (D.s lam) ^ 2 ≤ 9 * L ^ 2 := by
        have h := pow_le_pow_left₀ hs0.le hs_le_3L 2; linarith only [h]
      have hs_cu : (D.s lam) ^ 3 ≤ 27 * L ^ 3 := by
        have h := pow_le_pow_left₀ hs0.le hs_le_3L 3; linarith only [h]
      have hne_cu : (D.n_e lam + 2 * D.s lam) ^ 3 ≤ (3 * D.K_e) ^ 3 * ℓ ^ 3 := by
        have h1 : D.n_e lam + 2 * D.s lam ≤ 3 * D.K_e * ℓ := by linarith only [hne_le, h2s_le_Ke]
        have h2 := pow_le_pow_left₀ (by unfold ConcreteDesign.n_e; positivity) h1 3
        refine h2.trans_eq ?_; ring
      have hDN_6 : (torusDN α D lam : ℝ) ^ 6 ≤ (6 * neumannC1 + 1) ^ 6 * L ^ 6 := by
        have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hDN_le 6
        refine h.trans_eq ?_; ring
      have hceil_bd : torusCeilBound α D lam ≤
          (Real.pi ^ 2 / 2 * 9 * aBar α * (3 * D.K_e) ^ 3 * 27 *
            (17 * (6 * neumannC1 + 1) ^ 6) / neumannCPrime) * (ℓ ^ 3 * L ^ 11) := by
        rw [hceil_eq]
        have hne_nn : 0 ≤ D.n_e lam + 2 * D.s lam := by unfold ConcreteDesign.n_e; positivity
        have hp1 := mul_le_mul_of_nonneg_left hs_sq (by positivity : 0 ≤ Real.pi ^ 2 / 2)
        have hp2 := mul_le_mul_of_nonneg_right hp1 haBar0.le
        have hp3 := mul_le_mul hp2 hne_cu (pow_nonneg hne_nn 3) (by positivity)
        have hp4 := mul_le_mul hp3 hs_cu (pow_nonneg hs0.le 3) (by positivity)
        have hp5 := mul_le_mul hp4 (mul_le_mul_of_nonneg_left hDN_6 (by norm_num : (0 : ℝ) ≤ 17))
          (by positivity) (by positivity)
        refine (div_le_div_of_nonneg_right hp5 hCp0.le).trans_eq ?_
        ring
      have h1 : torusCeilBound α D lam / D.F_en lam ≤ K_ceil * L ^ 11 / ℓ ^ 2 := by
        unfold ConcreteDesign.F_en
        rw [hℓ5_eq]
        refine (div_le_div_of_nonneg_right hceil_bd (by positivity)).trans_eq ?_
        dsimp only [K_ceil]
        field_simp [hcF0.ne', haBar0.ne', hCp0.ne', hℓ0.ne']
      exact h1.trans (div_le_div_of_nonneg_left (by positivity) hℓ0 hℓsq)
    unfold torusCBO
    rw [add_div]
    calc (3 * Real.sqrt 3 * Real.pi / 2 + 30) * (torusNbBlk D lam) ^ 3 / D.F_en lam +
          torusCeilBound α D lam / D.F_en lam
        ≤ K_vol * L ^ 11 / ℓ + K_ceil * L ^ 11 / ℓ := add_le_add hterm1 hterm2
      _ = K_tot * L ^ 11 / ℓ := by dsimp only [K_tot]; ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
    (hev_dom.and (eventually_mul_log_pow_le_locLen (C := (K_tot + 1) / ε) hα 11))
  refine ⟨M, fun lam hlam => ?_⟩
  obtain ⟨⟨hlam1, hℓ0, hlog1, hnn, hle⟩, hdom⟩ := hM lam hlam
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hLpos : 0 < Real.log lam ^ 11 := pow_pos (lt_of_lt_of_le zero_lt_one hlog1) 11
  have hstrict : K_tot * Real.log lam ^ 11 / locLen α lam <
      (K_tot + 1) * Real.log lam ^ 11 / locLen α lam := by
    refine div_lt_div_of_pos_right ?_ hℓ0
    linarith only [hLpos]
  have hε_le : (K_tot + 1) * Real.log lam ^ 11 / locLen α lam ≤ ε := by
    rw [div_le_iff₀ hℓ0]
    have hmul := mul_le_mul_of_nonneg_left hdom hε.le
    have hrew : ε * ((K_tot + 1) / ε * Real.log lam ^ 11) = (K_tot + 1) * Real.log lam ^ 11 := by
      field_simp [hε.ne']
    linarith only [hmul, hrew]
  exact lt_of_le_of_lt hle (lt_of_lt_of_le hstrict hε_le)

/-- Eventual validity of ALL geometric, error, and Hardy-gap hypotheses needed to invoke
`paperII_prop_massloc_torus` and `paperII_prop_MF_a_b_torus` uniformly for all large odd `L`. -/
theorem ev_torusMassLocHyp {α κ : ℝ} (hα : 0 < α) (hκ1 : κ < 1) (D : ConcreteDesign α κ) :
    ∀ᶠ lam : ℝ in atTop,
      0 < lam ∧ 0 < D.s lam ∧ 0 < D.n_e lam ∧ 0 < D.n'_e lam ∧ 0 < D.F_en lam ∧
      (D.n_e lam / D.R_star lam ≤ D.K_e_bar ∧
        D.s lam / D.R_star lam ≤ D.δ_sr ∧
        2 * (D.s lam / D.R_star lam) ≤ D.δ_sr ∧
        4 * (D.s lam / D.R_star lam) < D.L_aux ∧
        D.R_loc lam ≤ ((torusKp D lam * D.s_nat lam : ℕ) : ℝ) ∧
        (8 / 3 : ℝ) * D.g_s lam ≤ (3 / 8 : ℝ) * D.g_w lam ∧
        D.w lam < D.r_W lam ∧
        D.R_c lam / 2 ≤ D.r_W lam - D.w lam ∧
        D.R_c lam + D.R_c lam / 2 ≤ D.r_W lam + D.R_c lam ∧
        D.R_c lam + D.R_c lam ≤ D.ρ lam / 2 ∧
        D.r_W lam + D.R_c lam + Real.sqrt 3 * (D.b_θ lam + D.s lam) ≤ D.R_loc lam ∧
        D.r_W lam + D.ρ lam + Real.sqrt 3 * (D.b lam + D.s lam) ≤ D.R_loc lam ∧
        D.n_e lam + 2 * D.R_loc lam ≤ D.n'_e lam ∧
        D.R_c lam / 2 + Real.sqrt 3 * (D.b lam + D.s lam) ≤ D.R_loc lam) ∧
      (torusEps1 D lam + torusCeilBound α D lam / D.F_en lam ≤ D.t_star / 4) ∧
      ((1 / 2 : ℝ) ≤ max 0 (1 - 801 * Real.log (2 + D.s lam) / D.s lam)) := by
  have hKe0 : 0 < D.K_e := D.K_e_pos
  have hks0 : 0 < designKappaStar := designKappaStar_pos
  have hδ0 : 0 < D.δ_sr := D.hδsr_pos
  have hLaux0 : 0 < D.L_aux := D.hL_aux_pos
  have h2mκ : 0 < 2 - κ := by linarith
  have hlogℓ_ev : ∀ᶠ lam : ℝ in atTop, Real.log (locLen α lam) ≤ Real.log lam := by
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      (tendsto_locLen_atTop hα).eventually (eventually_ge_atTop (1 : ℝ)),
      (tendsto_locLen_atTop hα).eventually (eventually_ge_atTop (Real.exp (|Real.log (Real.pi * aBar α)|)))]
      with lam hlam1 hℓ1 hℓ_big
    have hlam0 : 0 < lam := zero_lt_one.trans hlam1
    rw [log_lam_eq_seven_log_locLen hα hlam0]
    have hlog_ge : |Real.log (Real.pi * aBar α)| ≤ Real.log (locLen α lam) := by
      have h1 := Real.log_le_log (Real.exp_pos _) hℓ_big
      rwa [Real.log_exp] at h1
    linarith [neg_abs_le (Real.log (Real.pi * aBar α)), Real.log_nonneg hℓ1]
  have hs_ke_ev : ∀ᶠ lam : ℝ in atTop, 6 * Real.log lam ≤ D.K_e * locLen α lam := by
    filter_upwards [eventually_mul_log_pow_le_locLen (C := 6 / D.K_e) hα 1] with lam h
    rw [pow_one] at h
    have hmul := mul_le_mul_of_nonneg_left h hKe0.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hKe0.ne'] at hmul
  let δ_min : ℝ := min (D.δ_sr / 2) (D.L_aux / 5)
  have hδmin0 : 0 < δ_min := lt_min (half_pos hδ0) (div_pos hLaux0 (by norm_num))
  have hs_sr_ev : ∀ᶠ lam : ℝ in atTop, 3 * Real.log lam ≤ δ_min * (designKappaStar * locLen α lam) := by
    filter_upwards [eventually_mul_log_pow_le_locLen (C := 3 / (δ_min * designKappaStar)) hα 1] with lam h
    rw [pow_one] at h
    have hmul := mul_le_mul_of_nonneg_left h (mul_pos hδmin0 hks0).le
    rw [← mul_assoc, mul_div_cancel₀ _ (mul_pos hδmin0 hks0).ne'] at hmul
    linarith
  have hgw_ev : ∀ᶠ lam : ℝ in atTop, (64 / 9 : ℝ) ≤ locLen α lam ^ (2 - κ) :=
    ((tendsto_rpow_atTop h2mκ).comp (tendsto_locLen_atTop hα)).eventually (eventually_ge_atTop _)
  have hlog_rc_ev : ∀ᶠ lam : ℝ in atTop,
      max (4 * D.D_C_unit * designKappaStar) 1 ≤ Real.log lam :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  have hε1_ev : ∀ᶠ lam : ℝ in atTop, torusEps1 D lam ≤ D.t_star / 8 :=
    (tendsto_torusEps1 hα D).eventually (Iic_mem_nhds (div_pos D.ht_pos (by norm_num)))
  have hcBO_ev : ∀ᶠ lam : ℝ in atTop, torusCBO α D lam / D.F_en lam ≤ D.t_star / 8 :=
    (tendsto_torusCBO_div_Fen hα D).eventually (Iic_mem_nhds (div_pos D.ht_pos (by norm_num)))
  have hlog_s_ev : ∀ᶠ lam : ℝ in atTop, 801 * Real.log (2 + D.s lam) / D.s lam ≤ 1 / 2 := by
    have ht : Tendsto (fun lam : ℝ => 801 * Real.log (2 + D.s lam) / D.s lam) atTop (𝓝 0) := by
      have h0 := (tendsto_log_two_add_div_self.comp (tendsto_design_s_atTop hα D)).const_mul 801
      rw [mul_zero] at h0
      exact h0.congr fun lam => by dsimp only [Function.comp_def]; ring
    exact ht.eventually (Iic_mem_nhds (by norm_num))
  filter_upwards [D.ev_geom hα, eventually_gt_atTop (1 : ℝ),
    (tendsto_locLen_atTop hα).eventually (eventually_ge_atTop (1 : ℝ)),
    hlogℓ_ev, hs_ke_ev, hs_sr_ev, hgw_ev, hlog_rc_ev, hε1_ev, hcBO_ev, hlog_s_ev] with
    lam hgeom hlam1 hℓ1 hlogℓ hs_ke hs_sr hgw_pow hlog_rc hε1 hcBO hlogs
  rcases hgeom with ⟨hs0, _, hne0, hn'0, _, _, _, _, _, _, _, hw_lt, _, _, _, _, _, _, _, _, hRloc_nn,
    hRloc1, hRloc2, hne_n', _, _, hFen0, _⟩
  have hlam0 : 0 < lam := zero_lt_one.trans hlam1
  set ℓ := locLen α lam
  have hℓ0 : 0 < ℓ := locLen_pos hα hlam0
  have hR0 : 0 < D.R_star lam := mul_pos hks0 hℓ0
  have hlog1 : 1 ≤ Real.log lam := (le_max_right _ _).trans hlog_rc
  have hlog4 : 4 * D.D_C_unit * designKappaStar ≤ Real.log lam := (le_max_left _ _).trans hlog_rc
  have hs_le_3L : D.s lam ≤ 3 * Real.log lam := by linarith only [D.s_le_log_add_two hℓ1, hlogℓ, hlog1]
  have h2s_le_Ke : 2 * D.s lam ≤ D.K_e * ℓ := by linarith only [hs_le_3L, hs_ke]
  have hne_le : D.n_e lam ≤ 2 * D.K_e * ℓ := by
    unfold ConcreteDesign.n_e ConcreteDesign.k_e
    have hceil_ge1 : 1 ≤ ⌈D.K_e * ℓ / (2 * D.s lam)⌉₊ := by
      have h1 : (1 : ℝ) ≤ D.K_e * ℓ / (2 * D.s lam) := (one_le_div (by positivity)).2 h2s_le_Ke
      exact_mod_cast h1.trans (Nat.le_ceil _)
    rw [max_eq_right hceil_ge1]
    have hcast : ((2 * ⌈D.K_e * ℓ / (2 * D.s lam)⌉₊ * D.s_nat lam : ℕ) : ℝ) =
        (⌈D.K_e * ℓ / (2 * D.s lam)⌉₊ : ℝ) * (2 * D.s lam) := by
      unfold ConcreteDesign.s; push_cast; ring
    rw [hcast]
    have hlt := (Nat.ceil_lt_add_one (by positivity : 0 ≤ D.K_e * ℓ / (2 * D.s lam))).le
    have hmul := mul_le_mul_of_nonneg_right hlt (by positivity : 0 ≤ 2 * D.s lam)
    rw [add_mul, one_mul, div_mul_cancel₀ _ (by positivity)] at hmul
    linarith only [hmul, h2s_le_Ke]
  have hne_bar : D.n_e lam / D.R_star lam ≤ D.K_e_bar := by
    unfold ConcreteDesign.K_e_bar
    rw [div_le_div_iff₀ hR0 hks0]
    unfold ConcreteDesign.R_star
    calc D.n_e lam * designKappaStar ≤ (2 * D.K_e * ℓ) * designKappaStar :=
          mul_le_mul_of_nonneg_right hne_le hks0.le
      _ = 2 * D.K_e * (designKappaStar * ℓ) := by ring
  have hsr_min : D.s lam / D.R_star lam ≤ δ_min := by
    rw [div_le_iff₀ hR0]
    unfold ConcreteDesign.R_star
    exact hs_le_3L.trans hs_sr
  have hsr_half : D.s lam / D.R_star lam ≤ D.δ_sr / 2 := hsr_min.trans (min_le_left _ _)
  have hsr_L : D.s lam / D.R_star lam ≤ D.L_aux / 5 := hsr_min.trans (min_le_right _ _)
  have hRloc_kp : D.R_loc lam ≤ ((torusKp D lam * D.s_nat lam : ℕ) : ℝ) := by
    unfold torusKp
    have hcast : (((⌈D.R_loc lam / D.s lam⌉₊ + 1) * D.s_nat lam : ℕ) : ℝ) =
        ((⌈D.R_loc lam / D.s lam⌉₊ : ℝ) + 1) * D.s lam := by
      unfold ConcreteDesign.s; push_cast; ring
    rw [hcast]
    have h1 : D.R_loc lam / D.s lam ≤ (⌈D.R_loc lam / D.s lam⌉₊ : ℝ) + 1 :=
      (Nat.le_ceil _).trans (by linarith only)
    have hm := mul_le_mul_of_nonneg_right h1 hs0.le
    rwa [div_mul_cancel₀ _ hs0.ne'] at hm
  have hgw_sep : (8 / 3 : ℝ) * D.g_s lam ≤ (3 / 8 : ℝ) * D.g_w lam := by
    unfold ConcreteDesign.g_s ConcreteDesign.g_w
    have hCg0 : 0 < D.C_g := lt_of_lt_of_le (designCgLower_pos hα) D.hCg_ge
    have hpow : ℓ ^ (-2 : ℝ) * ℓ ^ (2 - κ) = ℓ ^ (-κ) := by
      rw [← Real.rpow_add hℓ0]; congr 1; ring
    have h1 : (64 / 9 : ℝ) * ℓ ^ (-2 : ℝ) ≤ ℓ ^ (-κ) := by
      rw [← hpow]
      have hm := mul_le_mul_of_nonneg_right hgw_pow (Real.rpow_pos_of_pos hℓ0 (-2 : ℝ)).le
      linarith only [hm]
    have h2 := mul_le_mul_of_nonneg_left h1 hCg0.le
    linarith only [h2]
  have hRc_le_rW : 4 * D.R_c lam ≤ D.r_W lam := by
    unfold ConcreteDesign.R_c ConcreteDesign.R_star ConcreteDesign.r_W
    have hKw : (1 : ℝ) ≤ D.K_win + 2 := by linarith only [D.hKwin]
    have h1 : 4 * D.D_C_unit * designKappaStar ≤ (D.K_win + 2) * Real.log lam := by
      calc 4 * D.D_C_unit * designKappaStar ≤ 1 * Real.log lam := by linarith only [hlog4]
        _ ≤ (D.K_win + 2) * Real.log lam := mul_le_mul_of_nonneg_right hKw (by linarith only [hlog1])
    have h2 := mul_le_mul_of_nonneg_right h1 hℓ0.le
    linarith only [h2]
  have hRc_le_rho : 4 * D.R_c lam ≤ D.ρ lam := by
    unfold ConcreteDesign.R_c ConcreteDesign.R_star ConcreteDesign.ρ
    have h1 : 4 * D.D_C_unit * designKappaStar ≤ D.K_shell * Real.log lam := by
      calc 4 * D.D_C_unit * designKappaStar ≤ 1 * Real.log lam := by linarith only [hlog4]
        _ ≤ D.K_shell * Real.log lam := mul_le_mul_of_nonneg_right D.hKshell (by linarith only [hlog1])
    have h2 := mul_le_mul_of_nonneg_right h1 hℓ0.le
    linarith only [h2]
  have hRc0 : 0 < D.R_c lam := mul_pos D.D_C_unit_pos hR0
  have hρ0 : 0 ≤ D.ρ lam := by linarith only [hRc0, hRc_le_rho]
  have hceil_le_cBO : torusCeilBound α D lam ≤ torusCBO α D lam := by
    unfold torusCBO
    have hnn : 0 ≤ (3 * Real.sqrt 3 * Real.pi / 2 + 30) * (torusNbBlk D lam) ^ 3 := by
      unfold torusNbBlk; positivity
    linarith only [hnn]
  have hceil_div : torusCeilBound α D lam / D.F_en lam ≤ D.t_star / 8 :=
    (div_le_div_of_nonneg_right hceil_le_cBO hFen0.le).trans hcBO
  refine ⟨hlam0, hs0, hne0, hn'0, hFen0,
    ⟨hne_bar, by linarith only [hsr_half, hδ0], by linarith only [hsr_half],
      by linarith only [hsr_L, hLaux0], hRloc_kp, hgw_sep, hw_lt,
      by unfold ConcreteDesign.w; linarith only [hRc_le_rW, hRc0],
      by linarith only [hRc_le_rW, hRc0], by linarith only [hRc_le_rho, hRc0],
      hRloc1, hRloc2, hne_n', by linarith only [hRloc2, hRc_le_rW, hRc0, hρ0]⟩,
    by linarith only [hε1, hceil_div],
    le_max_of_le_right (by linarith only [hlogs])⟩

/-! #### 5.2 Perturbed Torus Electron Energy `W̃_U(q)` and Torus Schrödinger Lower Bound -/

/-- Continuity of `q ↦ torusFieldCont L τ n'_e q : C(closedCenteredCube n'_e, Vec3)`. -/
lemma continuous_torusFieldCont (L : ℕ) (τ : Vec3) (n'_e : ℝ) :
    Continuous (torusFieldCont L τ n'_e) := by
  let b : SincIdx L → C(closedCenteredCube n'_e, Vec3) := fun p =>
    torusFieldCont L τ n'_e (WithLp.toLp 2 (Pi.single p (1 : ℝ)))
  have hsum : torusFieldCont L τ n'_e =
      fun q : EuclideanSpace ℝ (SincIdx L) => ∑ p : SincIdx L, q.ofLp p • b p := by
    funext q; ext y i
    simp only [torusFieldCont_apply, ContinuousMap.coe_sum, Finset.sum_apply, WithLp.ofLp_sum,
      ContinuousMap.coe_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, b]
    exact torusPhysFieldVecReal_linear L τ q.ofLp y.1 i
  rw [hsum]
  exact continuous_finsetSum Finset.univ fun p _ =>
    ((PiLp.continuous_apply 2 (fun _ : SincIdx L => ℝ) p).smul continuous_const)

/-- Concrete mass-localization indicator `Ξ₀(T_x A_L(q))` on the torus `𝕋_L`. -/
def torusMassIndicator {α κ : ℝ} (D : ConcreteDesign α κ) {lam : ℝ}
    (hs0 : 0 < D.s lam) (hn' : 0 < D.n'_e lam) (L : ℕ)
    (q : EuclideanSpace ℝ (SincIdx L)) (x : Vec3) : ℝ :=
  concreteMassIndicatorXi0 (PartII.blockDivFreeProj (D.s lam) hs0)
    (D.τ lam) (D.b_θ lam) (D.g_s lam) (D.R_c lam) D.M₀ (D.r_W lam) (D.w lam) (D.W_star lam)
    (D.τ_w lam) (D.b lam) (D.g_w lam) (D.ρ lam) (D.W_star lam) (D.Mw_star lam)
    (cubeTranslateCLM (D.n'_e lam) hn' (D.R_loc lam) x (torusFieldCont L halfVec (D.n'_e lam) q))

/-- Perturbed electronic energy on `openCube 0 (D.n_e lam)` for torus field configuration `q`:
`Ẽ_q(ψ) = E_q(ψ) + ∫_U ((t_*/2) F_en (1 - Ξ₀(T_x A_L(q)))) |ψ(x)|² dx`. -/
def torusPerturbedElectronEnergy (α : ℝ) {κ : ℝ} (D : ConcreteDesign α κ) {lam : ℝ}
    (hs0 : 0 < D.s lam) (hn' : 0 < D.n'_e lam) (L : ℕ)
    (q : EuclideanSpace ℝ (SincIdx L))
    (ψ : ElectronState (openCube (0 : Vec3) (D.n_e lam))) : ℝ :=
  electronEnergy (openCube (0 : Vec3) (D.n_e lam)) (kinCoeff lam) (Real.sqrt (4 * Real.pi * α))
      L halfVec q ψ +
    ∫ x in openCube (0 : Vec3) (D.n_e lam),
      ((D.t_star / 2) * D.F_en lam * (1 - torusMassIndicator D hs0 hn' L q x)) * ‖ψ.val x‖ ^ 2

/-- Perturbed electronic ground-state energy `W̃_U(q) := inf_{ψ ∈ H¹_0(U), ‖ψ‖ = 1} Ẽ_q(ψ)`. -/
def torusPerturbedGroundEnergy (α : ℝ) {κ : ℝ} (D : ConcreteDesign α κ) {lam : ℝ}
    (hs0 : 0 < D.s lam) (hn' : 0 < D.n'_e lam) (L : ℕ)
    (q : EuclideanSpace ℝ (SincIdx L)) : ℝ :=
  ⨅ ψ : ElectronState (openCube (0 : Vec3) (D.n_e lam)),
    torusPerturbedElectronEnergy α D hs0 hn' L q ψ

private lemma torusMassIndicator_xi0_props {α κ : ℝ} (hα : 0 < α) (D : ConcreteDesign α κ)
    {lam : ℝ} (hlam : 0 < lam) (hs0 : 0 < D.s lam) (hw_lt : D.w lam < D.r_W lam)
    (hRloc1 : D.r_W lam + D.R_c lam + Real.sqrt 3 * (D.b_θ lam + D.s lam) ≤ D.R_loc lam)
    (hRloc2 : D.r_W lam + D.ρ lam + Real.sqrt 3 * (D.b lam + D.s lam) ≤ D.R_loc lam) :
    let Ξ := concreteMassIndicatorXi0 (PartII.blockDivFreeProj (D.s lam) hs0)
      (D.τ lam) (D.b_θ lam) (D.g_s lam) (D.R_c lam) D.M₀ (D.r_W lam) (D.w lam) (D.W_star lam)
      (D.τ_w lam) (D.b lam) (D.g_w lam) (D.ρ lam) (D.W_star lam) (D.Mw_star lam)
    (∀ A, 0 ≤ Ξ A ∧ Ξ A ≤ 1) ∧ Continuous Ξ := by
  have hℓ0 : 0 < locLen α lam := locLen_pos hα hlam
  have hR0 : 0 < D.R_star lam := mul_pos designKappaStar_pos hℓ0
  have hCg0 : 0 < D.C_g := lt_of_lt_of_le (designCgLower_pos hα) D.hCg_ge
  have hgs0 : 0 < D.g_s lam := by unfold ConcreteDesign.g_s; positivity
  have hgw0 : 0 < D.g_w lam := by unfold ConcreteDesign.g_w; positivity
  have hτ0 : 0 < D.τ lam := mul_pos (by linarith only [D.hρs]) hgs0
  have hτw0 : 0 < D.τ_w lam := mul_pos two_pos hgw0
  have hbθ0 : 0 < D.b_θ lam := by
    unfold ConcreteDesign.b_θ; have := D.hL_aux_pos; positivity
  have hb0 : 0 < D.b lam := hs0
  have hRc0 : 0 < D.R_c lam := mul_pos D.D_C_unit_pos hR0
  have hw0 : 0 < D.w lam := hRc0
  have hρ0 : 0 < D.ρ lam := by
    unfold ConcreteDesign.ρ
    have hKsh0 : 0 < D.K_shell := by linarith only [D.hKshell]
    have hlog0 : 0 < Real.log lam := by
      have hrW0 : 0 < D.r_W lam := hw0.trans hw_lt
      unfold ConcreteDesign.r_W at hrW0
      have hKwin0 : 0 < D.K_win := by linarith only [D.hKwin]
      have hKw0 : 0 < (D.K_win + 2) * locLen α lam := by positivity
      exact pos_of_mul_pos_right (by linarith only [hrW0]) hKw0.le
    positivity
  have hWs0 : 0 < D.W_star lam := by
    rw [D.W_star_eq_const_mul_pow_three hα hlam]
    have := D.D_C_unit_pos; have := designKappaStar_pos; have := Real.pi_pos; positivity
  have hMws0 : 0 < D.Mw_star lam := by
    unfold ConcreteDesign.Mw_star; have := D.hVwf_pos; positivity
  have hprops := paperII_massIndicatorXi0_props (PartII.blockDivFreeProj (D.s lam) hs0)
    hτ0 hbθ0 hgs0 hRc0 D.M₀_pos hw0 hw_lt hWs0 hτw0 hb0 hgw0 hρ0 hWs0 hMws0
    hRloc1 hRloc2
  exact ⟨hprops.1, hprops.2.1.continuous⟩

lemma torusMassIndicator_mem_Icc {α κ : ℝ} (hα : 0 < α) (D : ConcreteDesign α κ) {lam : ℝ}
    (hlam : 0 < lam) (hs0 : 0 < D.s lam) (hn' : 0 < D.n'_e lam)
    (hw_lt : D.w lam < D.r_W lam)
    (hRloc1 : D.r_W lam + D.R_c lam + Real.sqrt 3 * (D.b_θ lam + D.s lam) ≤ D.R_loc lam)
    (hRloc2 : D.r_W lam + D.ρ lam + Real.sqrt 3 * (D.b lam + D.s lam) ≤ D.R_loc lam)
    (L : ℕ) (q : EuclideanSpace ℝ (SincIdx L)) (x : Vec3) :
    0 ≤ torusMassIndicator D hs0 hn' L q x ∧ torusMassIndicator D hs0 hn' L q x ≤ 1 :=
  (torusMassIndicator_xi0_props hα D hlam hs0 hw_lt hRloc1 hRloc2).1 _

lemma continuous_torusMassIndicator_prod {α κ : ℝ} (hα : 0 < α) (D : ConcreteDesign α κ) {lam : ℝ}
    (hlam : 0 < lam) (hs0 : 0 < D.s lam) (hn' : 0 < D.n'_e lam)
    (hw_lt : D.w lam < D.r_W lam)
    (hRloc1 : D.r_W lam + D.R_c lam + Real.sqrt 3 * (D.b_θ lam + D.s lam) ≤ D.R_loc lam)
    (hRloc2 : D.r_W lam + D.ρ lam + Real.sqrt 3 * (D.b lam + D.s lam) ≤ D.R_loc lam)
    (L : ℕ) :
    Continuous (fun p : EuclideanSpace ℝ (SincIdx L) × Vec3 =>
      torusMassIndicator D hs0 hn' L p.1 p.2) := by
  unfold torusMassIndicator
  exact continuous_comp_cubeTranslate_prod hn'
    (torusMassIndicator_xi0_props hα D hlam hs0 hw_lt hRloc1 hRloc2).2
    (continuous_torusFieldCont L halfVec (D.n'_e lam))

lemma continuous_torusPerturbedElectronEnergy {α κ : ℝ} (hα : 0 < α) (D : ConcreteDesign α κ)
    {lam : ℝ} (hlam : 0 < lam) (hs0 : 0 < D.s lam) (hn' : 0 < D.n'_e lam)
    (hw_lt : D.w lam < D.r_W lam)
    (hRloc1 : D.r_W lam + D.R_c lam + Real.sqrt 3 * (D.b_θ lam + D.s lam) ≤ D.R_loc lam)
    (hRloc2 : D.r_W lam + D.ρ lam + Real.sqrt 3 * (D.b lam + D.s lam) ≤ D.R_loc lam)
    (L : ℕ) (ψ : ElectronState (openCube (0 : Vec3) (D.n_e lam))) :
    Continuous (fun q : EuclideanSpace ℝ (SincIdx L) =>
      torusPerturbedElectronEnergy α D hs0 hn' L q ψ) := by
  have h1 := continuous_electronEnergy (measurableSet_openCube (0 : Vec3) (D.n_e lam))
    (kinCoeff lam) (Real.sqrt (4 * Real.pi * α)) L halfVec ψ
  have hXi_prod := continuous_torusMassIndicator_prod hα D hlam hs0 hn' hw_lt hRloc1 hRloc2 L
  have hFen0 : 0 < D.F_en lam := by
    unfold ConcreteDesign.F_en c_F
    have := F1_pos; have := aBar_pos hα; have := Real.pi_pos; have := locLen_pos hα hlam; positivity
  have hwg1 : MemLp ψ.val 2 volume := by simpa only [Measure.restrict_univ] using ψ.hasWeakGrad.1
  have hdom : Integrable (fun x : Vec3 => ((D.t_star / 2) * D.F_en lam) * ‖ψ.val x‖ ^ 2)
      (volume.restrict (openCube (0 : Vec3) (D.n_e lam))) :=
    (hwg1.norm.integrable_sq.const_mul _).mono_measure Measure.restrict_le_self
  have h2 : Continuous (fun q : EuclideanSpace ℝ (SincIdx L) =>
      ∫ x in openCube (0 : Vec3) (D.n_e lam),
        ((D.t_star / 2) * D.F_en lam * (1 - torusMassIndicator D hs0 hn' L q x)) * ‖ψ.val x‖ ^ 2) := by
    refine continuous_of_dominated (bound := fun x => ((D.t_star / 2) * D.F_en lam) * ‖ψ.val x‖ ^ 2)
      ?_ ?_ hdom ?_
    · intro q
      have hXc : Continuous (fun x : Vec3 => torusMassIndicator D hs0 hn' L q x) :=
        continuous_uncurry_right_t hXi_prod q
      exact ((continuous_const.mul (continuous_const.sub hXc)).aestronglyMeasurable.mul
        ((hwg1.aestronglyMeasurable.mono_measure Measure.restrict_le_self).norm.pow 2))
    · intro q
      refine Eventually.of_forall fun x => ?_
      have hI := torusMassIndicator_mem_Icc hα D hlam hs0 hn' hw_lt hRloc1 hRloc2 L q x
      have hc_nn : 0 ≤ (D.t_star / 2) * D.F_en lam := mul_nonneg (div_nonneg D.ht_pos.le zero_le_two) hFen0.le
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hc_nn (by linarith only [hI.2])) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (by linarith only [hI.1] : 1 - torusMassIndicator D hs0 hn' L q x ≤ 1) hc_nn).trans_eq (mul_one _))
        (sq_nonneg _)
    · refine Eventually.of_forall fun x => ?_
      have hXq : Continuous (fun q : EuclideanSpace ℝ (SincIdx L) => torusMassIndicator D hs0 hn' L q x) :=
        continuous_uncurry_left_t hXi_prod x
      exact (continuous_const.mul (continuous_const.sub hXq)).mul continuous_const
  exact h1.add h2

lemma measurable_torusPerturbedGroundEnergy {α κ : ℝ} (hα : 0 < α) (D : ConcreteDesign α κ)
    {lam : ℝ} (hlam : 0 < lam) (hs0 : 0 < D.s lam) (hn' : 0 < D.n'_e lam)
    (hw_lt : D.w lam < D.r_W lam)
    (hRloc1 : D.r_W lam + D.R_c lam + Real.sqrt 3 * (D.b_θ lam + D.s lam) ≤ D.R_loc lam)
    (hRloc2 : D.r_W lam + D.ρ lam + Real.sqrt 3 * (D.b lam + D.s lam) ≤ D.R_loc lam)
    (L : ℕ) :
    Measurable (torusPerturbedGroundEnergy α D hs0 hn' L) := by
  have hne : 0 < D.n_e lam := by
    unfold ConcreteDesign.n_e
    have hke : 0 < D.k_e lam := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hsn : 0 < D.s_nat lam := lt_of_lt_of_le (by omega : 0 < 2) (two_le_s_nat D lam)
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (by norm_num) hke) hsn
  have hU_ne : (openCube (0 : Vec3) (D.n_e lam)).Nonempty :=
    ⟨0, fun i => by simp only [PiLp.zero_apply, zero_sub, zero_add, Set.mem_Ioo]; exact ⟨by linarith only [hne], by linarith only [hne]⟩⟩
  have : Nonempty (ElectronState (openCube (0 : Vec3) (D.n_e lam))) :=
    electronState_nonempty (isOpen_openCube _ _) hU_ne
  have hFen0 : 0 < D.F_en lam := by
    unfold ConcreteDesign.F_en c_F
    have := F1_pos; have := aBar_pos hα; have := Real.pi_pos; have := locLen_pos hα hlam; positivity
  refine measurable_of_Iio fun c => ?_
  have hpre : torusPerturbedGroundEnergy α D hs0 hn' L ⁻¹' Set.Iio c =
      ⋃ ψ : ElectronState (openCube (0 : Vec3) (D.n_e lam)),
        {q | torusPerturbedElectronEnergy α D hs0 hn' L q ψ < c} := by
    ext q
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion]
    change torusPerturbedGroundEnergy α D hs0 hn' L q < c ↔
      ∃ ψ, torusPerturbedElectronEnergy α D hs0 hn' L q ψ < c
    have hbdd : BddBelow (Set.range (torusPerturbedElectronEnergy α D hs0 hn' L q)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨ψ, rfl⟩
      unfold torusPerturbedElectronEnergy
      refine add_nonneg (electronEnergy_nonneg (kinCoeff_pos hlam).le _ _ _ _ _)
        (setIntegral_nonneg (measurableSet_openCube _ _) fun x _ => ?_)
      have hI := torusMassIndicator_mem_Icc hα D hlam hs0 hn' hw_lt hRloc1 hRloc2 L q x
      exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg D.ht_pos.le zero_le_two) hFen0.le) (by linarith only [hI.2]))
        (sq_nonneg _)
    exact ciInf_lt_iff hbdd
  rw [hpre]
  exact (isOpen_iUnion fun ψ => isOpen_lt
    (continuous_torusPerturbedElectronEnergy hα D hlam hs0 hn' hw_lt hRloc1 hRloc2 L ψ)
    continuous_const).measurableSet

lemma electronGroundEnergy_le_torusPerturbedGroundEnergy {α κ : ℝ} (hα : 0 < α)
    (D : ConcreteDesign α κ) {lam : ℝ} (hlam : 0 < lam) (hs0 : 0 < D.s lam) (hn' : 0 < D.n'_e lam)
    (hw_lt : D.w lam < D.r_W lam)
    (hRloc1 : D.r_W lam + D.R_c lam + Real.sqrt 3 * (D.b_θ lam + D.s lam) ≤ D.R_loc lam)
    (hRloc2 : D.r_W lam + D.ρ lam + Real.sqrt 3 * (D.b lam + D.s lam) ≤ D.R_loc lam)
    (L : ℕ) (q : EuclideanSpace ℝ (SincIdx L)) :
    electronGroundEnergy (openCube (0 : Vec3) (D.n_e lam)) (kinCoeff lam)
        (Real.sqrt (4 * Real.pi * α)) L halfVec q ≤
      torusPerturbedGroundEnergy α D hs0 hn' L q ∧
    torusPerturbedGroundEnergy α D hs0 hn' L q ≤
      electronGroundEnergy (openCube (0 : Vec3) (D.n_e lam)) (kinCoeff lam)
        (Real.sqrt (4 * Real.pi * α)) L halfVec q + (D.t_star / 2) * D.F_en lam := by
  have hne : 0 < D.n_e lam := by
    unfold ConcreteDesign.n_e
    have hke : 0 < D.k_e lam := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hsn : 0 < D.s_nat lam := lt_of_lt_of_le (by omega : 0 < 2) (two_le_s_nat D lam)
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (by norm_num) hke) hsn
  have hU_ne : (openCube (0 : Vec3) (D.n_e lam)).Nonempty :=
    ⟨0, fun i => by simp only [PiLp.zero_apply, zero_sub, zero_add, Set.mem_Ioo]; exact ⟨by linarith only [hne], by linarith only [hne]⟩⟩
  have : Nonempty (ElectronState (openCube (0 : Vec3) (D.n_e lam))) :=
    electronState_nonempty (isOpen_openCube _ _) hU_ne
  have hFen0 : 0 < D.F_en lam := by
    unfold ConcreteDesign.F_en c_F
    have := F1_pos; have := aBar_pos hα; have := Real.pi_pos; have := locLen_pos hα hlam; positivity
  have hc_nn : 0 ≤ (D.t_star / 2) * D.F_en lam := mul_nonneg (div_nonneg D.ht_pos.le zero_le_two) hFen0.le
  have hXi_prod := continuous_torusMassIndicator_prod hα D hlam hs0 hn' hw_lt hRloc1 hRloc2 L
  have hbddW : BddBelow (Set.range (electronEnergy (openCube (0 : Vec3) (D.n_e lam))
      (kinCoeff lam) (Real.sqrt (4 * Real.pi * α)) L halfVec q)) :=
    ⟨0, by rintro _ ⟨ψ, rfl⟩; exact electronEnergy_nonneg (kinCoeff_pos hlam).le _ _ _ _ _⟩
  have hbddWt : BddBelow (Set.range (torusPerturbedElectronEnergy α D hs0 hn' L q)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨ψ, rfl⟩
    refine add_nonneg (electronEnergy_nonneg (kinCoeff_pos hlam).le _ _ _ _ _)
      (setIntegral_nonneg (measurableSet_openCube _ _) fun x _ => ?_)
    have hI := torusMassIndicator_mem_Icc hα D hlam hs0 hn' hw_lt hRloc1 hRloc2 L q x
    exact mul_nonneg (mul_nonneg hc_nn (by linarith only [hI.2])) (sq_nonneg _)
  constructor
  · refine ciInf_mono hbddW fun ψ => ?_
    unfold torusPerturbedElectronEnergy
    refine le_add_of_nonneg_right (setIntegral_nonneg (measurableSet_openCube _ _) fun x _ => ?_)
    have hI := torusMassIndicator_mem_Icc hα D hlam hs0 hn' hw_lt hRloc1 hRloc2 L q x
    exact mul_nonneg (mul_nonneg hc_nn (by linarith only [hI.2])) (sq_nonneg _)
  · suffices hsub : torusPerturbedGroundEnergy α D hs0 hn' L q - (D.t_star / 2) * D.F_en lam ≤
        electronGroundEnergy (openCube (0 : Vec3) (D.n_e lam)) (kinCoeff lam)
          (Real.sqrt (4 * Real.pi * α)) L halfVec q by
      linarith only [hsub]
    refine le_ciInf fun ψ => ?_
    suffices hψ : torusPerturbedElectronEnergy α D hs0 hn' L q ψ ≤
        electronEnergy (openCube (0 : Vec3) (D.n_e lam)) (kinCoeff lam)
          (Real.sqrt (4 * Real.pi * α)) L halfVec q ψ + (D.t_star / 2) * D.F_en lam by
      have hle := ciInf_le hbddWt ψ
      change torusPerturbedGroundEnergy α D hs0 hn' L q ≤ _ at hle
      linarith only [hle, hψ]
    unfold torusPerturbedElectronEnergy
    refine add_le_add le_rfl ?_
    have hwg1 : MemLp ψ.val 2 volume := by simpa only [Measure.restrict_univ] using ψ.hasWeakGrad.1
    have hdom : IntegrableOn (fun x : Vec3 => ((D.t_star / 2) * D.F_en lam) * ‖ψ.val x‖ ^ 2)
        (openCube (0 : Vec3) (D.n_e lam)) volume :=
      (hwg1.norm.integrable_sq.const_mul _).mono_measure Measure.restrict_le_self
    have hpot_int : IntegrableOn (fun x : Vec3 =>
        ((D.t_star / 2) * D.F_en lam * (1 - torusMassIndicator D hs0 hn' L q x)) * ‖ψ.val x‖ ^ 2)
        (openCube (0 : Vec3) (D.n_e lam)) volume := by
      refine hdom.mono' ?_ (Eventually.of_forall fun x => ?_)
      · have hXc : Continuous (fun x : Vec3 => torusMassIndicator D hs0 hn' L q x) :=
          continuous_uncurry_right_t hXi_prod q
        exact ((continuous_const.mul (continuous_const.sub hXc)).aestronglyMeasurable.mul
          ((hwg1.aestronglyMeasurable.mono_measure Measure.restrict_le_self).norm.pow 2))
      · have hI := torusMassIndicator_mem_Icc hα D hlam hs0 hn' hw_lt hRloc1 hRloc2 L q x
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hc_nn (by linarith only [hI.2])) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left (by linarith only [hI.1] : 1 - torusMassIndicator D hs0 hn' L q x ≤ 1) hc_nn).trans_eq (mul_one _))
          (sq_nonneg _)
    calc ∫ x in openCube (0 : Vec3) (D.n_e lam),
          ((D.t_star / 2) * D.F_en lam * (1 - torusMassIndicator D hs0 hn' L q x)) * ‖ψ.val x‖ ^ 2
        ≤ ∫ x in openCube (0 : Vec3) (D.n_e lam),
            ((D.t_star / 2) * D.F_en lam) * ‖ψ.val x‖ ^ 2 := by
          refine setIntegral_mono_on hpot_int hdom (measurableSet_openCube _ _) fun x _ => ?_
          have hI := torusMassIndicator_mem_Icc hα D hlam hs0 hn' hw_lt hRloc1 hRloc2 L q x
          exact mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_left (by linarith only [hI.1] : 1 - torusMassIndicator D hs0 hn' L q x ≤ 1) hc_nn).trans_eq (mul_one _))
            (sq_nonneg _)
      _ = ((D.t_star / 2) * D.F_en lam) * ∫ x in openCube (0 : Vec3) (D.n_e lam), ‖ψ.val x‖ ^ 2 :=
          integral_const_mul _ _
      _ = (D.t_star / 2) * D.F_en lam := by rw [ψ.norm_sq_eq_one, mul_one]

/-- Pointwise per-state upper bound for `torusBlockJShift` averaged over `τ ∈ (0, s)³`
(extracted from `ConfigBO.paperI_proposition_6_9_v`). -/
lemma torusBlockJShift_lintegral_le_electronEnergy_add_hardy
    {U : Set Vec3} (hU_open : IsOpen U)
    {L m s ν : ℕ} (hs : 1 ≤ s)
    (hν : 1 ≤ ν) (n₀ : Fin 3 → ℤ)
    {ν_tr : Measure Vec3} [IsProbabilityMeasure ν_tr]
    (hU_ae : ∀ᵐ τ ∂ν_tr, U ⊆ blockBox n₀ τ m s)
    {lam e η u_b : ℝ} (hlam : 0 < lam) (he : 0 < e) (hη1 : η < 1) (hub : 0 < u_b)
    (hF : NeumannLowerBoundCond L s ν η e u_b (2 * Cw * (1 - η) * lam * e ^ 2 / (s : ℝ) ^ 3) halfVec)
    (q : EuclideanSpace ℝ (Fin (3 * L ^ 3))) (ψ : ElectronState U) :
    let hs0 : 0 < (s : ℝ) := by exact_mod_cast hs
    let γ : ℝ := (1 - η) * lam * e ^ 2 / 2
    ∫⁻ τ, torusBlockJShift (m := m) hs0 L ν lam γ u_b n₀ halfVec τ ((sincVecEquiv L).symm q) ψ ∂ν_tr ≤
      ENNReal.ofReal (electronEnergy U lam e L halfVec ((sincVecEquiv L).symm q) ψ) +
        ∫⁻ τ, torusBlockHardyWeight (m := m) hs0 L n₀ halfVec τ ((sincVecEquiv L).symm q) ∂ν_tr := by
  intro hs0 γ
  have hae : ∀ᵐ τ ∂ν_tr,
      torusBlockJShift (m := m) hs0 L ν lam γ u_b n₀ halfVec τ ((sincVecEquiv L).symm q) ψ ≤
        ENNReal.ofReal (electronEnergy U lam e L halfVec ((sincVecEquiv L).symm q) ψ) +
          torusBlockHardyWeight (m := m) hs0 L n₀ halfVec τ ((sincVecEquiv L).symm q) := by
    filter_upwards [hU_ae] with τ hU_sub
    have hpb := electronEnergy_ge_phase_blocks hU_open hν n₀ τ hU_sub hlam.le e L halfVec
      ((sincVecEquiv L).symm q) ψ
    have hT_nn : 0 ≤ (1 - 1 / (ν : ℝ) ^ 2) * kineticAbsEnergy lam ψ := by
      have hν1 : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
      have hsub : 0 ≤ 1 - 1 / (ν : ℝ) ^ 2 := by
        rw [sub_nonneg, div_le_one (by positivity)]; exact one_le_pow₀ hν1
      exact mul_nonneg hsub (kineticAbsEnergy_nonneg hlam.le ψ)
    have hnn_blk : ∀ k : Fin 3 → Fin m,
        0 ≤ electronMass (blkCube n₀ τ s k) ψ.val *
          ((lam / (2 * (ν : ℝ) ^ 2)) *
            neumannMagEnergy (blkCube n₀ τ s k)
              (fun y => ((ν : ℝ) * e) • torusPhysFieldVecReal L halfVec ((sincVecEquiv L).symm q).ofLp y)) := fun k =>
      mul_nonneg (setIntegral_nonneg_of_ae (Eventually.of_forall fun _ => sq_nonneg _))
        (mul_nonneg (by positivity) (neumannMagEnergy_nonneg _ _))
    have hsum_nn : 0 ≤ ∑ k : Fin 3 → Fin m, electronMass (blkCube n₀ τ s k) ψ.val *
        ((lam / (2 * (ν : ℝ) ^ 2)) *
          neumannMagEnergy (blkCube n₀ τ s k)
            (fun y => ((ν : ℝ) * e) • torusPhysFieldVecReal L halfVec ((sincVecEquiv L).symm q).ofLp y)) :=
      Finset.sum_nonneg fun k _ => hnn_blk k
    have hstep3 : ∀ k : Fin 3 → Fin m,
        γ * (electronMass (blkCube n₀ τ s k) ψ.val / (s : ℝ) ^ 3) *
          min (torusBlockFieldMass L halfVec (blkCorner n₀ τ s k) s hs0 ((sincVecEquiv L).symm q)) u_b ≤
        electronMass (blkCube n₀ τ s k) ψ.val *
          ((lam / (2 * (ν : ℝ) ^ 2)) *
            neumannMagEnergy (blkCube n₀ τ s k)
              (fun y => ((ν : ℝ) * e) • torusPhysFieldVecReal L halfVec ((sincVecEquiv L).symm q).ofLp y)) +
          (1 / (4 * Cw)) * torusBlockGradEnergy L halfVec (blkCorner n₀ τ s k) s ((sincVecEquiv L).symm q) := fun k => by
      have h1η : 0 < 1 - η := sub_pos.2 hη1
      have hγ_nn : 0 ≤ γ := by dsimp only [γ]; positivity
      have hCw0 : (0 : ℝ) < Cw := by norm_num [Cw]
      have hν0 : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast hν
      have hmk_nn : 0 ≤ electronMass (blkCube n₀ τ s k) ψ.val :=
        setIntegral_nonneg_of_ae (Eventually.of_forall fun _ => sq_nonneg _)
      have hmk_le : electronMass (blkCube n₀ τ s k) ψ.val ≤ 1 := by
        have hwg1 : MemLp ψ.val 2 volume := by simpa only [Measure.restrict_univ] using ψ.hasWeakGrad.1
        have h1 : ∫ x in blkCube n₀ τ s k, ‖ψ.val x‖ ^ 2 ≤ ∫ x, ‖ψ.val x‖ ^ 2 :=
          setIntegral_le_integral hwg1.norm.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)
        have h2 : ∫ x, ‖ψ.val x‖ ^ 2 = ∫ x in U, ‖ψ.val x‖ ^ 2 := by
          rw [← integral_indicator hU_open.measurableSet]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          by_cases hx : x ∈ U
          · simp [hx]
          · simp [hx, ψ.vanish_outside x hx]
        exact h1.trans (h2.trans ψ.norm_sq_eq_one).le
      have hmin_nn : 0 ≤ min (torusBlockFieldMass L halfVec (blkCorner n₀ τ s k) s hs0 ((sincVecEquiv L).symm q)) u_b :=
        le_min (torusBlockFieldMass_nonneg _ _ _ _ _ _) hub.le
      by_cases hgrad : torusBlockGradEnergy L halfVec (blkCorner n₀ τ s k) s ((sincVecEquiv L).symm q) ≤
          (2 * Cw * (1 - η) * lam * e ^ 2 / (s : ℝ) ^ 3) *
            min (torusBlockFieldMass L halfVec (blkCorner n₀ τ s k) s hs0 ((sincVecEquiv L).symm q)) u_b
      · have hFk := hF (blkCorner n₀ τ s k) hs0 ((sincVecEquiv L).symm q)
          (hgrad.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)))
        have hmag : γ * (electronMass (blkCube n₀ τ s k) ψ.val / (s : ℝ) ^ 3) *
              min (torusBlockFieldMass L halfVec (blkCorner n₀ τ s k) s hs0 ((sincVecEquiv L).symm q)) u_b ≤
            electronMass (blkCube n₀ τ s k) ψ.val *
              ((lam / (2 * (ν : ℝ) ^ 2)) *
                neumannMagEnergy (blkCube n₀ τ s k)
                  (fun y => ((ν : ℝ) * e) • torusPhysFieldVecReal L halfVec ((sincVecEquiv L).symm q).ofLp y)) := by
          have hlhs : γ * (electronMass (blkCube n₀ τ s k) ψ.val / (s : ℝ) ^ 3) *
                min (torusBlockFieldMass L halfVec (blkCorner n₀ τ s k) s hs0 ((sincVecEquiv L).symm q)) u_b =
              electronMass (blkCube n₀ τ s k) ψ.val *
                ((lam / (2 * (ν : ℝ) ^ 2)) *
                  (((ν : ℝ) ^ 2) * (1 - η) * e ^ 2 *
                    min (torusBlockFieldMass L halfVec (blkCorner n₀ τ s k) s hs0 ((sincVecEquiv L).symm q)) u_b /
                    (s : ℝ) ^ 3)) := by
            dsimp only [γ]; field_simp [hν0.ne']
          rw [hlhs]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hFk (by positivity)) hmk_nn
        exact le_add_of_le_of_nonneg hmag
          (mul_nonneg (by positivity) (torusBlockGradEnergy_nonneg _ _ _ _ _))
      · push Not at hgrad
        have hgrad_lb : γ * (electronMass (blkCube n₀ τ s k) ψ.val / (s : ℝ) ^ 3) *
              min (torusBlockFieldMass L halfVec (blkCorner n₀ τ s k) s hs0 ((sincVecEquiv L).symm q)) u_b ≤
            (1 / (4 * Cw)) * torusBlockGradEnergy L halfVec (blkCorner n₀ τ s k) s ((sincVecEquiv L).symm q) := by
          have hm1 : γ * (electronMass (blkCube n₀ τ s k) ψ.val / (s : ℝ) ^ 3) *
                min (torusBlockFieldMass L halfVec (blkCorner n₀ τ s k) s hs0 ((sincVecEquiv L).symm q)) u_b ≤
              γ * (1 / (s : ℝ) ^ 3) *
                min (torusBlockFieldMass L halfVec (blkCorner n₀ τ s k) s hs0 ((sincVecEquiv L).symm q)) u_b := by
            have heq1 : γ * (electronMass (blkCube n₀ τ s k) ψ.val / (s : ℝ) ^ 3) *
                  min (torusBlockFieldMass L halfVec (blkCorner n₀ τ s k) s hs0 ((sincVecEquiv L).symm q)) u_b =
                electronMass (blkCube n₀ τ s k) ψ.val *
                  (γ / (s : ℝ) ^ 3 * min (torusBlockFieldMass L halfVec (blkCorner n₀ τ s k) s hs0 ((sincVecEquiv L).symm q)) u_b) := by ring
            have heq2 : γ * (1 / (s : ℝ) ^ 3) *
                  min (torusBlockFieldMass L halfVec (blkCorner n₀ τ s k) s hs0 ((sincVecEquiv L).symm q)) u_b =
                1 * (γ / (s : ℝ) ^ 3 * min (torusBlockFieldMass L halfVec (blkCorner n₀ τ s k) s hs0 ((sincVecEquiv L).symm q)) u_b) := by ring
            rw [heq1, heq2]
            exact mul_le_mul_of_nonneg_right hmk_le (mul_nonneg (div_nonneg hγ_nn (pow_pos hs0 3).le) hmin_nn)
          have heq_rhs : γ * (1 / (s : ℝ) ^ 3) *
                min (torusBlockFieldMass L halfVec (blkCorner n₀ τ s k) s hs0 ((sincVecEquiv L).symm q)) u_b =
              (1 / (4 * Cw)) * ((2 * Cw * (1 - η) * lam * e ^ 2 / (s : ℝ) ^ 3) *
                min (torusBlockFieldMass L halfVec (blkCorner n₀ τ s k) s hs0 ((sincVecEquiv L).symm q)) u_b) := by
            dsimp only [γ]; field_simp [hCw0.ne']; ring
          exact hm1.trans (heq_rhs ▸ mul_le_mul_of_nonneg_left hgrad.le (by positivity))
        exact le_add_of_nonneg_of_le (hnn_blk k) hgrad_lb
    calc torusBlockJShift (m := m) hs0 L ν lam γ u_b n₀ halfVec τ ((sincVecEquiv L).symm q) ψ
        ≤ ENNReal.ofReal ((1 - 1 / (ν : ℝ) ^ 2) * kineticAbsEnergy lam ψ) +
            ∑ k : Fin 3 → Fin m,
              (ENNReal.ofReal (electronMass (blkCube n₀ τ s k) ψ.val *
                  ((lam / (2 * (ν : ℝ) ^ 2)) *
                    neumannMagEnergy (blkCube n₀ τ s k)
                      (fun y => ((ν : ℝ) * e) • torusPhysFieldVecReal L halfVec ((sincVecEquiv L).symm q).ofLp y))) +
                (blockHardyDensity (hardyGapTorus L (blkCorner n₀ τ s k) s hs0)
                    (torusBlockFieldMass L halfVec (blkCorner n₀ τ s k) s hs0 ((sincVecEquiv L).symm q)) +
                  ENNReal.ofReal ((1 / (4 * Cw)) *
                    torusBlockGradEnergy L halfVec (blkCorner n₀ τ s k) s ((sincVecEquiv L).symm q)))) := by
          unfold torusBlockJShift
          refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
          have h3k : ENNReal.ofReal (γ * (electronMass (blkCube n₀ τ s k) ψ.val / (s : ℝ) ^ 3) *
                min (torusBlockFieldMass L halfVec (blkCorner n₀ τ s k) s hs0 ((sincVecEquiv L).symm q)) u_b) ≤
              ENNReal.ofReal (electronMass (blkCube n₀ τ s k) ψ.val *
                ((lam / (2 * (ν : ℝ) ^ 2)) *
                  neumannMagEnergy (blkCube n₀ τ s k)
                    (fun y => ((ν : ℝ) * e) • torusPhysFieldVecReal L halfVec ((sincVecEquiv L).symm q).ofLp y))) +
              ENNReal.ofReal ((1 / (4 * Cw)) *
                torusBlockGradEnergy L halfVec (blkCorner n₀ τ s k) s ((sincVecEquiv L).symm q)) := by
            have hg_nn : 0 ≤ (1 / (4 * Cw)) *
                torusBlockGradEnergy L halfVec (blkCorner n₀ τ s k) s ((sincVecEquiv L).symm q) :=
              mul_nonneg (by norm_num [Cw]) (torusBlockGradEnergy_nonneg _ _ _ _ _)
            rw [← ENNReal.ofReal_add (hnn_blk k) hg_nn]
            exact ENNReal.ofReal_le_ofReal (hstep3 k)
          calc blockHardyDensity (hardyGapTorus L (blkCorner n₀ τ s k) s hs0)
                  (torusBlockFieldMass L halfVec (blkCorner n₀ τ s k) s hs0 ((sincVecEquiv L).symm q)) +
                ENNReal.ofReal (γ * (electronMass (blkCube n₀ τ s k) ψ.val / (s : ℝ) ^ 3) *
                  min (torusBlockFieldMass L halfVec (blkCorner n₀ τ s k) s hs0 ((sincVecEquiv L).symm q)) u_b)
              ≤ blockHardyDensity (hardyGapTorus L (blkCorner n₀ τ s k) s hs0)
                  (torusBlockFieldMass L halfVec (blkCorner n₀ τ s k) s hs0 ((sincVecEquiv L).symm q)) +
                (ENNReal.ofReal (electronMass (blkCube n₀ τ s k) ψ.val *
                  ((lam / (2 * (ν : ℝ) ^ 2)) *
                    neumannMagEnergy (blkCube n₀ τ s k)
                      (fun y => ((ν : ℝ) * e) • torusPhysFieldVecReal L halfVec ((sincVecEquiv L).symm q).ofLp y))) +
                  ENNReal.ofReal ((1 / (4 * Cw)) *
                    torusBlockGradEnergy L halfVec (blkCorner n₀ τ s k) s ((sincVecEquiv L).symm q))) :=
                add_le_add le_rfl h3k
            _ = _ := by abel
      _ = ENNReal.ofReal ((1 - 1 / (ν : ℝ) ^ 2) * kineticAbsEnergy lam ψ +
            ∑ k : Fin 3 → Fin m, electronMass (blkCube n₀ τ s k) ψ.val *
              ((lam / (2 * (ν : ℝ) ^ 2)) *
                neumannMagEnergy (blkCube n₀ τ s k)
                  (fun y => ((ν : ℝ) * e) • torusPhysFieldVecReal L halfVec ((sincVecEquiv L).symm q).ofLp y))) +
            torusBlockHardyWeight (m := m) hs0 L n₀ halfVec τ ((sincVecEquiv L).symm q) := by
          rw [Finset.sum_add_distrib, ← add_assoc,
            ← ENNReal.ofReal_sum_of_nonneg (fun k _ => hnn_blk k),
            ← ENNReal.ofReal_add hT_nn hsum_nn]
          rfl
      _ ≤ ENNReal.ofReal (electronEnergy U lam e L halfVec ((sincVecEquiv L).symm q) ψ) +
            torusBlockHardyWeight (m := m) hs0 L n₀ halfVec τ ((sincVecEquiv L).symm q) :=
          add_le_add (ENNReal.ofReal_le_ofReal hpb) le_rfl
  calc ∫⁻ τ, torusBlockJShift (m := m) hs0 L ν lam γ u_b n₀ halfVec τ ((sincVecEquiv L).symm q) ψ ∂ν_tr
      ≤ ∫⁻ τ, (ENNReal.ofReal (electronEnergy U lam e L halfVec ((sincVecEquiv L).symm q) ψ) +
          torusBlockHardyWeight (m := m) hs0 L n₀ halfVec τ ((sincVecEquiv L).symm q)) ∂ν_tr :=
        lintegral_mono_ae hae
    _ = ENNReal.ofReal (electronEnergy U lam e L halfVec ((sincVecEquiv L).symm q) ψ) +
          ∫⁻ τ, torusBlockHardyWeight (m := m) hs0 L n₀ halfVec τ ((sincVecEquiv L).symm q) ∂ν_tr := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]

/-- Pointwise lower bound for `W̃_U(q) + H_q(q)` obtained by splitting every `ψ ∈ ElectronState U`
on whether its averaged `torusBlockJShift` lies below `(1 + t_*) F_en` (in which case
`paperII_prop_massloc_torus` forces `Ξ₀ = 0` on `U`) or above it. -/
private lemma torus_perturbed_pointwise_lower {α κ : ℝ} (hα : 0 < α) (D : ConcreteDesign α κ)
    {lam : ℝ} (hlam0 : 0 < lam) (hs0 : 0 < D.s lam) (hne0 : 0 < D.n_e lam) (hn' : 0 < D.n'_e lam)
    (hFen0 : 0 < D.F_en lam)
    {L : ℕ} (hL : Odd L) (hL4 : 4 ≤ L)
    (hnbL : torusMBlk D lam * D.s_nat lam ≤ L) (hLG : gramThresholdL (D.s_nat lam) ≤ L)
    (hgeom : D.n_e lam / D.R_star lam ≤ D.K_e_bar ∧
      D.s lam / D.R_star lam ≤ D.δ_sr ∧
      2 * (D.s lam / D.R_star lam) ≤ D.δ_sr ∧
      4 * (D.s lam / D.R_star lam) < D.L_aux ∧
      D.R_loc lam ≤ ((torusKp D lam * D.s_nat lam : ℕ) : ℝ) ∧
      (8 / 3 : ℝ) * D.g_s lam ≤ (3 / 8 : ℝ) * D.g_w lam ∧
      D.w lam < D.r_W lam ∧
      D.R_c lam / 2 ≤ D.r_W lam - D.w lam ∧
      D.R_c lam + D.R_c lam / 2 ≤ D.r_W lam + D.R_c lam ∧
      D.R_c lam + D.R_c lam ≤ D.ρ lam / 2 ∧
      D.r_W lam + D.R_c lam + Real.sqrt 3 * (D.b_θ lam + D.s lam) ≤ D.R_loc lam ∧
      D.r_W lam + D.ρ lam + Real.sqrt 3 * (D.b lam + D.s lam) ≤ D.R_loc lam ∧
      D.n_e lam + 2 * D.R_loc lam ≤ D.n'_e lam ∧
      D.R_c lam / 2 + Real.sqrt 3 * (D.b lam + D.s lam) ≤ D.R_loc lam)
    (herr : torusEps1 D lam + torusCeilBound α D lam / D.F_en lam ≤ D.t_star / 4)
    (hh_lo : (Real.pi / 6) * (D.s lam) ^ 3 ≤ hardyGapTorus L 0 (D.s_nat lam) hs0)
    (hF : NeumannLowerBoundCond L (D.s_nat lam) (torusNu D lam) (torusEta D lam)
      (Real.sqrt (4 * Real.pi * α)) (torusUb α D lam)
      (2 * Cw * (1 - torusEta D lam) * kinCoeff lam * (Real.sqrt (4 * Real.pi * α)) ^ 2 /
        (D.s_nat lam : ℝ) ^ 3) halfVec)
    (q : EuclideanSpace ℝ (Fin (3 * L ^ 3))) :
    ENNReal.ofReal ((1 - torusEps1 D lam + D.t_star / 2) * D.F_en lam - torusCeilBound α D lam) ≤
      ENNReal.ofReal (torusPerturbedGroundEnergy α D hs0 hn' L ((sincVecEquiv L).symm q)) +
        ∫⁻ τ, torusBlockHardyWeight (m := torusMBlk D lam) hs0 L
          (torusBaseCorner (D.k_e lam) (torusKp D lam) (D.s_nat lam)) halfVec τ
          ((sincVecEquiv L).symm q) ∂uniformCubeMeasure (D.s lam) := by
  have hs1 : 1 ≤ D.s_nat lam := le_trans (by omega : 1 ≤ 2) (two_le_s_nat D lam)
  have hν1 : 1 ≤ torusNu D lam := one_le_torusNu D lam
  have he0 : 0 < Real.sqrt (4 * Real.pi * α) := Real.sqrt_pos.2 (by positivity)
  have hkc0 : 0 < kinCoeff lam := kinCoeff_pos hlam0
  have hη0 : 0 < torusEta D lam := torusEta_pos D lam
  have hη_half : torusEta D lam ≤ 1 / 2 := torusEta_le_half D lam
  have hη1 : torusEta D lam < 1 := torusEta_lt_one D lam
  have hNb0 : 0 < torusNb α D lam := torusNb_pos D hlam0
  have hub0 : 0 < torusUb α D lam := by unfold torusUb; positivity
  have htc_nn : 0 ≤ (D.t_star / 2) * D.F_en lam := mul_nonneg (div_nonneg D.ht_pos.le zero_le_two) hFen0.le
  let U : Set Vec3 := openCube (0 : Vec3) (D.n_e lam)
  let ν_tr : Measure Vec3 := uniformCubeMeasure (D.s lam)
  have : IsProbabilityMeasure ν_tr := uniformCubeMeasure_isProbabilityMeasure hs0
  let Hq : ℝ≥0∞ :=
    ∫⁻ τ, torusBlockHardyWeight (m := torusMBlk D lam) hs0 L
      (torusBaseCorner (D.k_e lam) (torusKp D lam) (D.s_nat lam)) halfVec τ
      ((sincVecEquiv L).symm q) ∂ν_tr
  have hU_open : IsOpen U := isOpen_openCube _ _
  have hU_ne : U.Nonempty :=
    ⟨0, fun i => by simp only [PiLp.zero_apply, zero_sub, zero_add, Set.mem_Ioo]; exact ⟨by linarith only [hne0], by linarith only [hne0]⟩⟩
  have : Nonempty (ElectronState U) := electronState_nonempty hU_open hU_ne
  have hU_ae : ∀ᵐ τ ∂ν_tr, U ⊆ blockBox (torusBaseCorner (D.k_e lam) (torusKp D lam) (D.s_nat lam))
      τ (torusMBlk D lam) (D.s_nat lam) := by
    filter_upwards [uniformCubeMeasure_ae_mem (s := D.s lam)] with τ hτ
    have hsub := concentricBox_subset_blockBox (k_e := D.k_e lam) (k_p := torusKp D lam) (s := D.s_nat lam) τ hτ
    exact hsub.1.trans hsub.2
  have hw_lt : D.w lam < D.r_W lam := hgeom.2.2.2.2.2.2.1
  have hRloc1 : D.r_W lam + D.R_c lam + Real.sqrt 3 * (D.b_θ lam + D.s lam) ≤ D.R_loc lam :=
    hgeom.2.2.2.2.2.2.2.2.2.2.1
  have hRloc2 : D.r_W lam + D.ρ lam + Real.sqrt 3 * (D.b lam + D.s lam) ≤ D.R_loc lam :=
    hgeom.2.2.2.2.2.2.2.2.2.2.2.1
  have hper_ψ : ∀ ψ : ElectronState U,
      ENNReal.ofReal ((1 - torusEps1 D lam + D.t_star / 2) * D.F_en lam - torusCeilBound α D lam) ≤
        ENNReal.ofReal (torusPerturbedElectronEnergy α D hs0 hn' L ((sincVecEquiv L).symm q) ψ) + Hq := fun ψ => by
    have hJ_le : ∫⁻ τ, torusBlockJShift (m := torusMBlk D lam) hs0 L (torusNu D lam) (kinCoeff lam)
          ((1 - torusEta D lam) * kinCoeff lam * (Real.sqrt (4 * Real.pi * α)) ^ 2 / 2)
          (torusUb α D lam) (torusBaseCorner (D.k_e lam) (torusKp D lam) (D.s_nat lam)) halfVec τ
          ((sincVecEquiv L).symm q) ψ ∂ν_tr ≤
        ENNReal.ofReal (electronEnergy U (kinCoeff lam) (Real.sqrt (4 * Real.pi * α)) L halfVec
          ((sincVecEquiv L).symm q) ψ) + Hq :=
      torusBlockJShift_lintegral_le_electronEnergy_add_hardy hU_open hs1
        hν1 (torusBaseCorner (D.k_e lam) (torusKp D lam) (D.s_nat lam)) hU_ae hkc0 he0 hη1 hub0 hF q ψ
    by_cases hlow :
        ∫⁻ τ, torusBlockJShift (m := torusMBlk D lam) hs0 L (torusNu D lam) (kinCoeff lam)
            ((1 - torusEta D lam) * kinCoeff lam * (Real.sqrt (4 * Real.pi * α)) ^ 2 / 2)
            (torusUb α D lam) (torusBaseCorner (D.k_e lam) (torusKp D lam) (D.s_nat lam)) halfVec τ
            ((sincVecEquiv L).symm q) ψ ∂ν_tr ≤
          ENNReal.ofReal ((1 + D.t_star) * D.F_en lam)
    · have hXi_zero : ∀ x ∈ U, torusMassIndicator D hs0 hn' L ((sincVecEquiv L).symm q) x = 0 := fun x hx => by
        have hx_cl : x ∈ closedCenteredCube (D.n_e lam) := fun i => by
          have hi := hx i
          simp only [PiLp.zero_apply, zero_sub, zero_add, Set.mem_Ioo] at hi
          exact abs_le.2 ⟨by linarith only [hi.1], by linarith only [hi.2]⟩
        exact paperII_prop_massloc_torus hα D hlam0 hL hL4 hν1 hnbL hLG hη0 hη1 hη_half hNb0
          hs0 hn' hgeom herr hh_lo ((sincVecEquiv L).symm q) ψ hlow hx_cl
      have hEt_eq : torusPerturbedElectronEnergy α D hs0 hn' L ((sincVecEquiv L).symm q) ψ =
          electronEnergy U (kinCoeff lam) (Real.sqrt (4 * Real.pi * α)) L halfVec
            ((sincVecEquiv L).symm q) ψ + (D.t_star / 2) * D.F_en lam := by
        unfold torusPerturbedElectronEnergy
        congr 1
        have hcongr : ∫ x in U, ((D.t_star / 2) * D.F_en lam *
              (1 - torusMassIndicator D hs0 hn' L ((sincVecEquiv L).symm q) x)) * ‖ψ.val x‖ ^ 2 =
            ∫ x in U, ((D.t_star / 2) * D.F_en lam) * ‖ψ.val x‖ ^ 2 := by
          refine setIntegral_congr_fun (measurableSet_openCube _ _) fun x hx => ?_
          rw [hXi_zero x hx, sub_zero, mul_one]
        rw [hcongr, integral_const_mul, ψ.norm_sq_eq_one, mul_one]
      have hJ_ge := (torusBlockJShift_lower_and_avg_deficits hα D hlam0 hL hL4 hν1 hnbL hLG
        hη0 hη1 hNb0 ((sincVecEquiv L).symm q) ψ).1
      have hbase : ENNReal.ofReal ((1 - torusEps1 D lam) * D.F_en lam - torusCeilBound α D lam) ≤
          ENNReal.ofReal (electronEnergy U (kinCoeff lam) (Real.sqrt (4 * Real.pi * α)) L halfVec
            ((sincVecEquiv L).symm q) ψ) + Hq := hJ_ge.trans hJ_le
      have hadd := add_le_add hbase (le_refl (ENNReal.ofReal ((D.t_star / 2) * D.F_en lam)))
      have hlhs_le : ENNReal.ofReal ((1 - torusEps1 D lam + D.t_star / 2) * D.F_en lam - torusCeilBound α D lam) ≤
          ENNReal.ofReal ((1 - torusEps1 D lam) * D.F_en lam - torusCeilBound α D lam) +
            ENNReal.ofReal ((D.t_star / 2) * D.F_en lam) := by
        have hrew : (1 - torusEps1 D lam + D.t_star / 2) * D.F_en lam - torusCeilBound α D lam =
            ((1 - torusEps1 D lam) * D.F_en lam - torusCeilBound α D lam) +
              (D.t_star / 2) * D.F_en lam := by ring
        rw [hrew]
        exact ENNReal.ofReal_add_le
      have hrhs_eq : (ENNReal.ofReal (electronEnergy U (kinCoeff lam) (Real.sqrt (4 * Real.pi * α)) L halfVec
            ((sincVecEquiv L).symm q) ψ) + Hq) + ENNReal.ofReal ((D.t_star / 2) * D.F_en lam) =
          ENNReal.ofReal (torusPerturbedElectronEnergy α D hs0 hn' L ((sincVecEquiv L).symm q) ψ) + Hq := by
        rw [hEt_eq, ENNReal.ofReal_add (electronEnergy_nonneg hkc0.le _ _ _ _ _) htc_nn]
        abel
      exact hlhs_le.trans (hadd.trans_eq hrhs_eq)
    · push Not at hlow
      have hle_top : (1 - torusEps1 D lam + D.t_star / 2) * D.F_en lam - torusCeilBound α D lam ≤
          (1 + D.t_star) * D.F_en lam := by
        have h1 : 0 ≤ torusEps1 D lam * D.F_en lam := mul_nonneg (torusEps1_nonneg D lam) hFen0.le
        have h2 : 0 ≤ torusCeilBound α D lam := torusCeilBound_nonneg D hlam0
        linarith only [h1, h2, htc_nn]
      have hE_le_Et : electronEnergy U (kinCoeff lam) (Real.sqrt (4 * Real.pi * α)) L halfVec
            ((sincVecEquiv L).symm q) ψ ≤
          torusPerturbedElectronEnergy α D hs0 hn' L ((sincVecEquiv L).symm q) ψ := by
        unfold torusPerturbedElectronEnergy
        refine le_add_of_nonneg_right (setIntegral_nonneg (measurableSet_openCube _ _) fun x _ => ?_)
        have hI := torusMassIndicator_mem_Icc hα D hlam0 hs0 hn' hw_lt hRloc1 hRloc2 L
          ((sincVecEquiv L).symm q) x
        exact mul_nonneg (mul_nonneg htc_nn (by linarith only [hI.2])) (sq_nonneg _)
      exact (ENNReal.ofReal_le_ofReal hle_top).trans
        (hlow.le.trans (hJ_le.trans (add_le_add (ENNReal.ofReal_le_ofReal hE_le_Et) le_rfl)))
  by_cases htop : Hq = ⊤
  · change _ ≤ _ + Hq; simp [htop]
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hεr : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.2 hε
    obtain ⟨ψ, hψ⟩ : ∃ ψ : ElectronState U,
        torusPerturbedElectronEnergy α D hs0 hn' L ((sincVecEquiv L).symm q) ψ <
          torusPerturbedGroundEnergy α D hs0 hn' L ((sincVecEquiv L).symm q) + (ε : ℝ) := by
      by_contra hall; push Not at hall
      have hinf := le_ciInf hall
      change torusPerturbedGroundEnergy α D hs0 hn' L ((sincVecEquiv L).symm q) + (ε : ℝ) ≤
        torusPerturbedGroundEnergy α D hs0 hn' L ((sincVecEquiv L).symm q) at hinf
      linarith only [hinf, hεr]
    have hWt_nn : 0 ≤ torusPerturbedGroundEnergy α D hs0 hn' L ((sincVecEquiv L).symm q) :=
      (electronGroundEnergy_nonneg hkc0.le _ _ _ _).trans
        (electronGroundEnergy_le_torusPerturbedGroundEnergy hα D hlam0 hs0 hn' hw_lt hRloc1 hRloc2
          L ((sincVecEquiv L).symm q)).1
    calc ENNReal.ofReal ((1 - torusEps1 D lam + D.t_star / 2) * D.F_en lam - torusCeilBound α D lam)
        ≤ ENNReal.ofReal (torusPerturbedElectronEnergy α D hs0 hn' L ((sincVecEquiv L).symm q) ψ) + Hq :=
          hper_ψ ψ
      _ ≤ ENNReal.ofReal (torusPerturbedGroundEnergy α D hs0 hn' L ((sincVecEquiv L).symm q) + (ε : ℝ)) + Hq :=
          add_le_add (ENNReal.ofReal_le_ofReal hψ.le) le_rfl
      _ = ENNReal.ofReal (torusPerturbedGroundEnergy α D hs0 hn' L ((sincVecEquiv L).symm q)) + Hq + (ε : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add hWt_nn hεr.le, ENNReal.ofReal_coe_nnreal]; abel

/-- Pure measure-theoretic shift-and-integrate step: from a pointwise `ℝ≥0∞` lower bound
`ofReal E0 ≤ ofReal (Wt q) + H q` and the unperturbed form bound for `W` with `0 ≤ W ≤ Wt ≤ W + C_diff`,
deduce the perturbed real form lower bound `E0 * ∫ ‖Ψ‖² ≤ hfForm + ∫ Wt ‖Ψ‖² + VD * ∫ ‖Ψ‖²`. -/
private lemma lintegral_shift_form_lower {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {W Wt : X → ℝ} {H : X → ℝ≥0∞} {Ψ : X → ℂ} {E0 hfForm VD C_diff : ℝ}
    (hW_m : Measurable W) (hWt_m : Measurable Wt) (hΨ_m : Measurable (fun q => ‖Ψ q‖ ^ 2))
    (hW_nn : ∀ q, 0 ≤ W q) (hW_le_Wt : ∀ q, W q ≤ Wt q) (hWt_le : ∀ q, Wt q ≤ W q + C_diff)
    (hW_int : Integrable (fun q => W q * ‖Ψ q‖ ^ 2) μ)
    (hΨ2_int : Integrable (fun q => ‖Ψ q‖ ^ 2) μ)
    (hpt : ∀ q, ENNReal.ofReal E0 ≤ ENNReal.ofReal (Wt q) + H q)
    (hbase_nn : 0 ≤ hfForm + VD * ∫ q, ‖Ψ q‖ ^ 2 ∂μ)
    (hMF : ∫⁻ q, (ENNReal.ofReal (W q) + H q) * ENNReal.ofReal (‖Ψ q‖ ^ 2) ∂μ ≤
      ENNReal.ofReal (hfForm + ∫ q, W q * ‖Ψ q‖ ^ 2 ∂μ + VD * ∫ q, ‖Ψ q‖ ^ 2 ∂μ)) :
    E0 * ∫ q, ‖Ψ q‖ ^ 2 ∂μ ≤ hfForm + ∫ q, Wt q * ‖Ψ q‖ ^ 2 ∂μ + VD * ∫ q, ‖Ψ q‖ ^ 2 ∂μ := by
  have hdiff_nn : ∀ q, 0 ≤ Wt q - W q := fun q => sub_nonneg.2 (hW_le_Wt q)
  have hdiff_le : ∀ q, Wt q - W q ≤ C_diff := fun q => sub_le_iff_le_add'.2 (hWt_le q)
  have hdiff_int : Integrable (fun q => (Wt q - W q) * ‖Ψ q‖ ^ 2) μ := by
    refine (hΨ2_int.const_mul C_diff).mono'
      ((hWt_m.sub hW_m).mul hΨ_m).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hdiff_nn q) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hdiff_le q) (sq_nonneg _)
  have hsplit_q : ∀ q, (ENNReal.ofReal (Wt q) + H q) * ENNReal.ofReal (‖Ψ q‖ ^ 2) =
      (ENNReal.ofReal (W q) + H q) * ENNReal.ofReal (‖Ψ q‖ ^ 2) +
        ENNReal.ofReal ((Wt q - W q) * ‖Ψ q‖ ^ 2) := fun q => by
    have h1 : ENNReal.ofReal (Wt q) = ENNReal.ofReal (W q) + ENNReal.ofReal (Wt q - W q) := by
      rw [← ENNReal.ofReal_add (hW_nn q) (hdiff_nn q)]; congr 1; ring
    rw [h1, add_right_comm, add_mul, ← ENNReal.ofReal_mul (hdiff_nn q)]
  have hΨ2_nn : 0 ≤ ∫ q, ‖Ψ q‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hΨ2_lint : ∫⁻ q, ENNReal.ofReal (‖Ψ q‖ ^ 2) ∂μ = ENNReal.ofReal (∫ q, ‖Ψ q‖ ^ 2 ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hΨ2_int (Eventually.of_forall fun _ => sq_nonneg _)).symm
  have hdiff_lint : ∫⁻ q, ENNReal.ofReal ((Wt q - W q) * ‖Ψ q‖ ^ 2) ∂μ =
      ENNReal.ofReal (∫ q, (Wt q - W q) * ‖Ψ q‖ ^ 2 ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hdiff_int
      (Eventually.of_forall fun q => mul_nonneg (hdiff_nn q) (sq_nonneg _))).symm
  have hmeas_diff : Measurable (fun q => ENNReal.ofReal ((Wt q - W q) * ‖Ψ q‖ ^ 2)) :=
    ENNReal.continuous_ofReal.measurable.comp ((hWt_m.sub hW_m).mul hΨ_m)
  have hW_int_nn : 0 ≤ ∫ q, W q * ‖Ψ q‖ ^ 2 ∂μ :=
    integral_nonneg fun q => mul_nonneg (hW_nn q) (sq_nonneg _)
  have hHf_rhs_nn : 0 ≤ hfForm + ∫ q, W q * ‖Ψ q‖ ^ 2 ∂μ + VD * ∫ q, ‖Ψ q‖ ^ 2 ∂μ := by
    linarith only [hbase_nn, hW_int_nn]
  have hdiff_int_nn : 0 ≤ ∫ q, (Wt q - W q) * ‖Ψ q‖ ^ 2 ∂μ :=
    integral_nonneg fun q => mul_nonneg (hdiff_nn q) (sq_nonneg _)
  have hWt_int_nn : 0 ≤ ∫ q, Wt q * ‖Ψ q‖ ^ 2 ∂μ :=
    integral_nonneg fun q => mul_nonneg ((hW_nn q).trans (hW_le_Wt q)) (sq_nonneg _)
  have hRHS_nn : 0 ≤ hfForm + ∫ q, Wt q * ‖Ψ q‖ ^ 2 ∂μ + VD * ∫ q, ‖Ψ q‖ ^ 2 ∂μ := by
    linarith only [hbase_nn, hWt_int_nn]
  have hadd_int : ∫ q, W q * ‖Ψ q‖ ^ 2 ∂μ + ∫ q, (Wt q - W q) * ‖Ψ q‖ ^ 2 ∂μ =
      ∫ q, Wt q * ‖Ψ q‖ ^ 2 ∂μ := by
    rw [← integral_add hW_int hdiff_int]
    refine integral_congr_ae (Eventually.of_forall fun q => by ring)
  have hlint : ENNReal.ofReal (E0 * ∫ q, ‖Ψ q‖ ^ 2 ∂μ) ≤
      ENNReal.ofReal (hfForm + ∫ q, Wt q * ‖Ψ q‖ ^ 2 ∂μ + VD * ∫ q, ‖Ψ q‖ ^ 2 ∂μ) :=
    calc ENNReal.ofReal (E0 * ∫ q, ‖Ψ q‖ ^ 2 ∂μ)
        = ENNReal.ofReal E0 * ENNReal.ofReal (∫ q, ‖Ψ q‖ ^ 2 ∂μ) := ENNReal.ofReal_mul' hΨ2_nn
      _ = ∫⁻ q, ENNReal.ofReal E0 * ENNReal.ofReal (‖Ψ q‖ ^ 2) ∂μ := by
            rw [← hΨ2_lint, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ∫⁻ q, (ENNReal.ofReal (Wt q) + H q) * ENNReal.ofReal (‖Ψ q‖ ^ 2) ∂μ :=
            lintegral_mono fun q => mul_le_mul_of_nonneg_right (hpt q) zero_le
      _ = ∫⁻ q, (ENNReal.ofReal (W q) + H q) * ENNReal.ofReal (‖Ψ q‖ ^ 2) ∂μ +
            ∫⁻ q, ENNReal.ofReal ((Wt q - W q) * ‖Ψ q‖ ^ 2) ∂μ := by
            simp_rw [hsplit_q]
            rw [lintegral_add_right _ hmeas_diff]
      _ ≤ ENNReal.ofReal (hfForm + ∫ q, W q * ‖Ψ q‖ ^ 2 ∂μ + VD * ∫ q, ‖Ψ q‖ ^ 2 ∂μ) +
            ENNReal.ofReal (∫ q, (Wt q - W q) * ‖Ψ q‖ ^ 2 ∂μ) :=
            add_le_add hMF (le_of_eq hdiff_lint)
      _ = ENNReal.ofReal (hfForm + ∫ q, Wt q * ‖Ψ q‖ ^ 2 ∂μ + VD * ∫ q, ‖Ψ q‖ ^ 2 ∂μ) := by
            rw [← ENNReal.ofReal_add hHf_rhs_nn hdiff_int_nn]
            congr 1; linarith only [hadd_int]
  exact (ENNReal.ofReal_le_ofReal_iff hRHS_nn).1 hlint

private lemma torusHfForm_nonneg {L : ℕ} (hL : Odd L)
    {μ : Measure (EuclideanSpace ℝ (Fin (3 * L ^ 3)))} [μ.IsAddHaarMeasure]
    {Ψ : EuclideanSpace ℝ (Fin (3 * L ^ 3)) → ℂ}
    (hΨ : ContDiff ℝ 1 Ψ) (hc : HasCompactSupport Ψ) :
    0 ≤ torusHfForm L halfVec μ Ψ := by
  have h1 := paperI_abstractBO_step1 (μ := μ)
    (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin (3 * L ^ 3))))
    (reindexSincMat_posDef (freqSqSinc_posDef hL halfVec)) Matrix.PosSemidef.zero
    zero_lt_one (by rw [zero_smul]; change ((0 : Matrix _ _ ℝ) - 0).PosSemidef; rw [sub_self]; exact Matrix.PosSemidef.zero) hΨ hc
  have hsum_nn : 0 ≤ (1 / 2 : ℝ) *
      ∑ a : Fin (Module.finrank ℝ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin (3 * L ^ 3))))),
        ∫ q, ‖fderiv ℝ Ψ q (stdOrthonormalBasis ℝ (⊥ : Submodule ℝ _) a :
          EuclideanSpace ℝ (Fin (3 * L ^ 3)))‖ ^ 2 ∂μ :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
  have hquad0 : ∫ q, quadForm (0 : Matrix (Fin (3 * L ^ 3)) (Fin (3 * L ^ 3)) ℝ) q * ‖Ψ q‖ ^ 2 ∂μ = 0 := by
    simp [quadForm]
  have hfin : Module.finrank ℝ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin (3 * L ^ 3)))) = 0 :=
    finrank_bot ℝ _
  have hproj0 : subspaceProjMatrix (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin (3 * L ^ 3)))) = 0 := by
    ext i j
    simp only [subspaceProjMatrix, Matrix.mul_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun a _ => absurd (hfin ▸ a.2 : (a : ℕ) < 0) (Nat.not_lt_zero _)
  rw [hquad0, hproj0, Matrix.zero_mul, Matrix.mul_zero, Matrix.trace_zero, sub_zero,
    sub_self, Matrix.trace_zero] at h1
  unfold torusHfForm
  linarith only [h1, hsum_nn]

private lemma hasCompactSupport_norm_sq_t {X : Type*} [TopologicalSpace X]
    {Ψ : X → ℂ} (hc : HasCompactSupport Ψ) :
    HasCompactSupport (fun q => ‖Ψ q‖ ^ 2) :=
  hc.of_isClosed_subset isClosed_closure (closure_mono fun q hq => by
    simp only [Function.mem_support, ne_eq] at hq ⊢
    intro h0; exact hq (by rw [h0, norm_zero, zero_pow two_ne_zero]))

private lemma integrable_electronGroundEnergy_mul_norm_sq {n_e : ℝ} (hne : 0 < n_e)
    {c e : ℝ} (hc0 : 0 ≤ c) (L : ℕ)
    {μ : Measure (EuclideanSpace ℝ (Fin (3 * L ^ 3)))} [μ.IsAddHaarMeasure]
    {Ψ : EuclideanSpace ℝ (Fin (3 * L ^ 3)) → ℂ}
    (hΨ : ContDiff ℝ 1 Ψ) (hc : HasCompactSupport Ψ) :
    Integrable (fun q : EuclideanSpace ℝ (Fin (3 * L ^ 3)) =>
      electronGroundEnergy (openCube (0 : Vec3) n_e) c e L halfVec ((sincVecEquiv L).symm q) *
        ‖Ψ q‖ ^ 2) μ := by
  have hU_open : IsOpen (openCube (0 : Vec3) n_e) := isOpen_openCube _ _
  have hU_ne : (openCube (0 : Vec3) n_e).Nonempty :=
    ⟨0, fun i => by simp only [PiLp.zero_apply, zero_sub, zero_add, Set.mem_Ioo]; exact ⟨by linarith only [hne], by linarith only [hne]⟩⟩
  obtain ⟨ψ₀⟩ := electronState_nonempty hU_open hU_ne
  have hW_m : Measurable (fun q : EuclideanSpace ℝ (Fin (3 * L ^ 3)) =>
      electronGroundEnergy (openCube (0 : Vec3) n_e) c e L halfVec ((sincVecEquiv L).symm q)) :=
    measurable_comp_t (measurable_electronGroundEnergy hU_open hU_ne hc0 e L halfVec)
      (sincVecEquiv L).symm.continuous.measurable
  have hdom_c : Continuous (fun q : EuclideanSpace ℝ (Fin (3 * L ^ 3)) =>
      electronEnergy (openCube (0 : Vec3) n_e) c e L halfVec ((sincVecEquiv L).symm q) ψ₀ *
        ‖Ψ q‖ ^ 2) :=
    (continuous_comp_t (continuous_electronEnergy (measurableSet_openCube _ _) c e L halfVec ψ₀)
      (sincVecEquiv L).symm.continuous).mul (hΨ.continuous.norm.pow 2)
  have hdom_cs : HasCompactSupport (fun q : EuclideanSpace ℝ (Fin (3 * L ^ 3)) =>
      electronEnergy (openCube (0 : Vec3) n_e) c e L halfVec ((sincVecEquiv L).symm q) ψ₀ *
        ‖Ψ q‖ ^ 2) :=
    (hasCompactSupport_norm_sq_t hc).mul_left
  refine (hdom_c.integrable_of_hasCompactSupport hdom_cs).mono'
    (hW_m.mul (hΨ.continuous.norm.pow 2).measurable).aestronglyMeasurable
    (Eventually.of_forall fun q => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (electronGroundEnergy_nonneg hc0 _ _ _ _) (sq_nonneg _))]
  have hbdd : BddBelow (Set.range (electronEnergy (openCube (0 : Vec3) n_e) c e L halfVec
      ((sincVecEquiv L).symm q))) :=
    ⟨0, by rintro _ ⟨φ, rfl⟩; exact electronEnergy_nonneg hc0 _ _ _ _ _⟩
  exact mul_le_mul_of_nonneg_right (ciInf_le hbdd ψ₀) (sq_nonneg _)

/-- **Main Wave 13C-1 Theorem — Unconditional Perturbed Torus Schrödinger Lower Bound**:
for every `α > 0`, `κ < 1`, and `D : ConcreteDesign α κ`, for all sufficiently large `λ`
and ALL odd `L ≥ max 4 (max (gramThresholdL (D.s_nat lam)) (torusMBlk D lam * D.s_nat lam))`,
for every AddHaar measure `μ` on `ℝ^{3 L³}` and every `Ψ ∈ C¹_c(ℝ^{3 L³}, ℂ)`,
`((1 - torusEps1 D lam + D.t_star / 2) * D.F_en lam - torusCBO α D lam) * ∫ ‖Ψ‖² dμ ≤
  torusHfForm L halfVec μ Ψ + ∫ torusPerturbedGroundEnergy ... * ‖Ψ‖² dμ`! -/
theorem paperII_torus_perturbed_ground_energy_lower {α κ : ℝ} (hα : 0 < α) (hκ1 : κ < 1)
    (D : ConcreteDesign α κ) :
    ∀ᶠ lam : ℝ in atTop,
      ∀ (hs0 : 0 < D.s lam) (hn' : 0 < D.n'_e lam)
        {L : ℕ}, Odd L →
        max 4 (max (gramThresholdL (D.s_nat lam)) (torusMBlk D lam * D.s_nat lam)) ≤ L →
        ∀ {μ : Measure (EuclideanSpace ℝ (Fin (3 * L ^ 3)))} [μ.IsAddHaarMeasure]
          {Ψ : EuclideanSpace ℝ (Fin (3 * L ^ 3)) → ℂ},
          ContDiff ℝ 1 Ψ → HasCompactSupport Ψ →
          ((1 - torusEps1 D lam + D.t_star / 2) * D.F_en lam - torusCBO α D lam) *
              ∫ q, ‖Ψ q‖ ^ 2 ∂μ ≤
            torusHfForm L halfVec μ Ψ +
              ∫ q, torusPerturbedGroundEnergy α D hs0 hn' L ((sincVecEquiv L).symm q) *
                ‖Ψ q‖ ^ 2 ∂μ := by
  filter_upwards [ev_torusMassLocHyp hα hκ1 D] with lam hhyp hs0 hn' L hL hL_ge μ _ Ψ hΨ hc
  rcases hhyp with ⟨hlam0, _, hne0, _, hFen0, hgeom, herr, hκ0_half⟩
  have hL4 : 4 ≤ L := le_trans (le_max_left _ _) hL_ge
  have hLG : gramThresholdL (D.s_nat lam) ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_ge
  have hnbL : torusMBlk D lam * D.s_nat lam ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL_ge
  have hke : 0 < D.k_e lam := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hs1 : 1 ≤ D.s_nat lam := le_trans (by omega : 1 ≤ 2) (two_le_s_nat D lam)
  have hν1 : 1 ≤ torusNu D lam := one_le_torusNu D lam
  have hm0 : 0 < torusMBlk D lam := by unfold torusMBlk; omega
  have hsL : D.s_nat lam ≤ L := by
    calc D.s_nat lam = 1 * D.s_nat lam := (one_mul _).symm
      _ ≤ torusMBlk D lam * D.s_nat lam := Nat.mul_le_mul_right _ hm0
      _ ≤ L := hnbL
  have he0 : 0 < Real.sqrt (4 * Real.pi * α) := Real.sqrt_pos.2 (by positivity)
  have hkc0 : 0 < kinCoeff lam := kinCoeff_pos hlam0
  have hη0 : 0 < torusEta D lam := torusEta_pos D lam
  have hη1 : torusEta D lam < 1 := torusEta_lt_one D lam
  have hNb0 : 0 < torusNb α D lam := torusNb_pos D hlam0
  have hub0 : 0 < torusUb α D lam := by unfold torusUb; positivity
  have hF : NeumannLowerBoundCond L (D.s_nat lam) (torusNu D lam) (torusEta D lam)
      (Real.sqrt (4 * Real.pi * α)) (torusUb α D lam)
      (2 * Cw * (1 - torusEta D lam) * kinCoeff lam * (Real.sqrt (4 * Real.pi * α)) ^ 2 /
        (D.s_nat lam : ℝ) ^ 3) halfVec :=
    neumannLowerBoundCond_of_paperI hs1 hsL hν1 hη0 hη1.le he0 (torusUpsilon_nonneg D hlam0) halfVec
  have hh_lo : (Real.pi / 6) * (D.s lam) ^ 3 ≤ hardyGapTorus L 0 (D.s_nat lam) hs0 := by
    have h69ii := (paperI_proposition_6_9_ii (m := torusMBlk D lam) (s := D.s_nat lam)
      hL hL4 hm0 hs1 hnbL hLG (torusBaseCorner (D.k_e lam) (torusKp D lam) (D.s_nat lam)) 0).2.2
      (fun _ => ⟨0, hm0⟩)
    rw [hardyGapTorus_eq_zero_corner] at h69ii
    have h1 : (Real.pi / 6) * (D.s lam) ^ 3 = (1 / 2 : ℝ) * ((Real.pi / 3) * (D.s lam) ^ 3) := by ring
    rw [h1]
    exact (mul_le_mul_of_nonneg_right hκ0_half (by positivity)).trans h69ii.1
  have hMF := paperII_prop_MF_a_b_torus (k_e := D.k_e lam) (k_p := torusKp D lam)
    (s := D.s_nat lam) (ν := torusNu D lam) hL hL4 hke hs1 hnbL hLG hν1 hkc0 he0 hη0 hη1 hub0 hF
  rcases hMF with ⟨⟨hV0_nn, hV0_le⟩, ⟨hDθ_nn, hDθ_le⟩, _, hform_MF, _⟩
  have hU_open : IsOpen (openCube (0 : Vec3) (D.n_e lam)) := isOpen_openCube _ _
  have hU_ne : (openCube (0 : Vec3) (D.n_e lam)).Nonempty :=
    ⟨0, fun i => by simp only [PiLp.zero_apply, zero_sub, zero_add, Set.mem_Ioo]; exact ⟨by linarith only [hne0], by linarith only [hne0]⟩⟩
  have hw_lt : D.w lam < D.r_W lam := hgeom.2.2.2.2.2.2.1
  have hRloc1 : D.r_W lam + D.R_c lam + Real.sqrt 3 * (D.b_θ lam + D.s lam) ≤ D.R_loc lam :=
    hgeom.2.2.2.2.2.2.2.2.2.2.1
  have hRloc2 : D.r_W lam + D.ρ lam + Real.sqrt 3 * (D.b lam + D.s lam) ≤ D.R_loc lam :=
    hgeom.2.2.2.2.2.2.2.2.2.2.2.1
  have hW_m : Measurable (fun q : EuclideanSpace ℝ (Fin (3 * L ^ 3)) =>
      electronGroundEnergy (openCube (0 : Vec3) ((2 * D.k_e lam * D.s_nat lam : ℕ) : ℝ))
        (kinCoeff lam) (Real.sqrt (4 * Real.pi * α)) L halfVec ((sincVecEquiv L).symm q)) :=
    measurable_comp_t (measurable_electronGroundEnergy hU_open hU_ne hkc0.le _ L halfVec)
      (sincVecEquiv L).symm.continuous.measurable
  have hWt_m : Measurable (fun q : EuclideanSpace ℝ (Fin (3 * L ^ 3)) =>
      torusPerturbedGroundEnergy α D hs0 hn' L ((sincVecEquiv L).symm q)) :=
    measurable_comp_t (measurable_torusPerturbedGroundEnergy hα D hlam0 hs0 hn' hw_lt hRloc1 hRloc2 L)
      (sincVecEquiv L).symm.continuous.measurable
  have hW_int : Integrable (fun q : EuclideanSpace ℝ (Fin (3 * L ^ 3)) =>
      electronGroundEnergy (openCube (0 : Vec3) ((2 * D.k_e lam * D.s_nat lam : ℕ) : ℝ))
        (kinCoeff lam) (Real.sqrt (4 * Real.pi * α)) L halfVec ((sincVecEquiv L).symm q) *
        ‖Ψ q‖ ^ 2) μ :=
    integrable_electronGroundEnergy_mul_norm_sq hne0 hkc0.le L hΨ hc
  have hΨ2_int : Integrable (fun q => ‖Ψ q‖ ^ 2) μ :=
    (hΨ.continuous.norm.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_norm_sq_t hc)
  have hMF_use := hform_MF hΨ hc hW_int
  have hLpos : 0 < L := by omega
  have hbase_nn : 0 ≤ torusHfForm L halfVec μ Ψ +
      (torusBlockV0 (m := 2 * D.k_e lam + 2 * torusKp D lam + 1) (s := D.s_nat lam) hLpos
          (fun _ => -(((D.k_e lam + torusKp D lam + 1) * D.s_nat lam : ℕ) : ℤ)) halfVec +
        torusBlockDtheta L (2 * D.k_e lam + 2 * torusKp D lam + 1) (D.s_nat lam)
          (fun _ => -(((D.k_e lam + torusKp D lam + 1) * D.s_nat lam : ℕ) : ℤ)) halfVec 0) *
        ∫ q, ‖Ψ q‖ ^ 2 ∂μ :=
    add_nonneg (torusHfForm_nonneg hL hΨ hc)
      (mul_nonneg (add_nonneg hV0_nn hDθ_nn) (integral_nonneg fun _ => sq_nonneg _))
  have hpt_use : ∀ q : EuclideanSpace ℝ (Fin (3 * L ^ 3)),
      ENNReal.ofReal ((1 - torusEps1 D lam + D.t_star / 2) * D.F_en lam - torusCeilBound α D lam) ≤
        ENNReal.ofReal (torusPerturbedGroundEnergy α D hs0 hn' L ((sincVecEquiv L).symm q)) +
          ∫⁻ τ, torusBlockHardyWeight (m := 2 * D.k_e lam + 2 * torusKp D lam + 1)
            (by exact_mod_cast hs1) L
            (fun _ => -(((D.k_e lam + torusKp D lam + 1) * D.s_nat lam : ℕ) : ℤ)) halfVec τ
            ((sincVecEquiv L).symm q) ∂uniformCubeMeasure (D.s_nat lam : ℝ) := fun q =>
    torus_perturbed_pointwise_lower hα D hlam0 hs0 hne0 hn' hFen0 hL hL4 hnbL hLG
      hgeom herr hh_lo hF q
  have hreal := lintegral_shift_form_lower (C_diff := (D.t_star / 2) * D.F_en lam)
    hW_m hWt_m (hΨ.continuous.norm.pow 2).measurable
    (fun q => electronGroundEnergy_nonneg hkc0.le _ _ _ _)
    (fun q => (electronGroundEnergy_le_torusPerturbedGroundEnergy hα D hlam0 hs0 hn' hw_lt
      hRloc1 hRloc2 L ((sincVecEquiv L).symm q)).1)
    (fun q => (electronGroundEnergy_le_torusPerturbedGroundEnergy hα D hlam0 hs0 hn' hw_lt
      hRloc1 hRloc2 L ((sincVecEquiv L).symm q)).2)
    hW_int hΨ2_int hpt_use hbase_nn hMF_use
  have hVD_le : torusBlockV0 (m := 2 * D.k_e lam + 2 * torusKp D lam + 1) (s := D.s_nat lam) hLpos
        (fun _ => -(((D.k_e lam + torusKp D lam + 1) * D.s_nat lam : ℕ) : ℤ)) halfVec +
      torusBlockDtheta L (2 * D.k_e lam + 2 * torusKp D lam + 1) (D.s_nat lam)
        (fun _ => -(((D.k_e lam + torusKp D lam + 1) * D.s_nat lam : ℕ) : ℤ)) halfVec 0 ≤
      (3 * Real.sqrt 3 * Real.pi / 2 + 30) * (torusNbBlk D lam) ^ 3 := by
    unfold torusNbBlk torusMBlk; linarith only [hV0_le, hDθ_le]
  have hVD_mul := mul_le_mul_of_nonneg_right hVD_le (integral_nonneg (μ := μ) fun q => sq_nonneg ‖Ψ q‖)
  have hdist : ((1 - torusEps1 D lam + D.t_star / 2) * D.F_en lam - torusCBO α D lam) *
        ∫ q, ‖Ψ q‖ ^ 2 ∂μ =
      ((1 - torusEps1 D lam + D.t_star / 2) * D.F_en lam - torusCeilBound α D lam) *
        ∫ q, ‖Ψ q‖ ^ 2 ∂μ -
      ((3 * Real.sqrt 3 * Real.pi / 2 + 30) * (torusNbBlk D lam) ^ 3) *
        ∫ q, ‖Ψ q‖ ^ 2 ∂μ := by
    unfold torusCBO; ring
  linarith only [hdist, hreal, hVD_mul]

end TorusPerturbedFormLower

end PauliFierzUV.PaperII.PartII
