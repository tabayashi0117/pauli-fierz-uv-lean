import PauliFierzUV.PaperI.RelativeError
import PauliFierzUV.PaperII.PartII.TorusMassLocalization

/-!
# Paper II, Part II: Perturbed Box `ElectronCoupling` and Continuum Box Lower Bound (`hBox`)

This module lifts the unconditional perturbed torus Schrödinger lower bound of
`TorusMassLocalization.paperII_torus_perturbed_ground_energy_lower` to the continuum
box-localized Pauli–Fierz lower bound `hBox` required by
`MassEventDesign.paperII_theorem_B_and_C_of_box_and_surgery`:

1. **Generic Perturbed Box Coupling (`perturbedBoxCoupling`)**:
   For `0 < n_e ≤ n'_e`, `c > 0`, `e : ℝ`, `σ > 0`, and any continuous bounded
   `L_pot`-Lipschitz potential `V : FieldContSpace n'_e → Vec3 → ℝ` (`0 ≤ V a x ≤ M_pot`),
   we build an `ElectronCoupling n'_e (Lp ℂ 2 volume)` on `dirichletBoxDom n_e` whose
   quadratic form is
   `h̃[a](u) = (c / 2) ‖(∇ + i e a|_{𝒞_e}) u‖² + ∫ (V a x + σ) |u(x)|² dx`,
   verifying closedness at `a = 0`, sesquilinear continuity in `a`, and the exact `(W±)`
   bounds with `C_W = (c / 2) e² + L_pot² / (4 σ)` (Paper II, Lemma F.1).
2. **Ground-State Potential & Odd-`L` Periodization Lift**:
   We show that the fiberwise ground-state energy `perturbedGroundEnergyCont` is nonnegative,
   locally Lipschitz (hence continuous) on `FieldContSpace n'_e`, satisfies the fiberwise
   lower bound `W̃(a) ‖u‖² ≤ Ẽ.evalForm a u` and quadratic sinc bound, and lifts any
   uniform odd-`L` torus Schrödinger lower bound to `hInfGroundEnergy Ẽ` via
   `RelativeError.hTorusGroundEnergy_ge_of_schrodinger_lower` and
   `Periodization.tendsto_hTorusGroundEnergy`.
3. **Continuum `bandScalarTensorState` Evaluation (`paperII_hBox_concrete`)**:
   Evaluating `Periodization.hInfGroundEnergyExt_eq_ballField` on any finite tensor-product
   state `bandScalarTensorState ψ hψ_cd hψ_supp Fb` and canceling the `σ = 1` shift yields
   the exact unconditional continuum box lower bound `hBox` for every `ConcreteDesign α κ`.
-/

noncomputable section

universe u

open MeasureTheory Filter Topology Set Real
open scoped InnerProductSpace BigOperators ComplexConjugate ENNReal NNReal LinearPMap

namespace PauliFierzUV.PaperII.PartII

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Analysis.Fourier
open PauliFierzUV.Foundations.Analysis.IMS
open PauliFierzUV.Foundations.Operators
open PauliFierzUV.Foundations.Fock
open PauliFierzUV.Foundations.Gaussian
open PauliFierzUV.Foundations.MinimalCoupling
open PauliFierzUV.PaperI
open PauliFierzUV.PaperII

/-! ### Section 1: Restricted Field Map and Generic Perturbed Box `ElectronCoupling` -/

section PerturbedBoxCoupling

private lemma magPotentialMul_coeFn_b {n_e : ℝ} (e : ℝ) (a : FieldContSpace n_e)
    (u : Lp ℂ 2 (volume : Measure Vec3)) :
    (magPotentialMul e a u : Vec3 → Vec3C) =ᵐ[volume]
      fun x => WithLp.toLp 2 fun μ : Fin 3 =>
        Complex.I * ((e * fieldContExt a x μ : ℝ) : ℂ) * (u : Vec3 → ℂ) x := by
  unfold magPotentialMul
  exact MemLp.coeFn_toLp _

private lemma continuous_dirichletCovDeriv_b {n_e : ℝ} (e : ℝ) (u : dirichletBoxDom n_e) :
    Continuous (fun a : FieldContSpace n_e => dirichletCovDeriv e a u) := by
  rw [Metric.continuous_iff]
  intro a ε hε
  set L : ℝ := |e| * ‖u.1‖ + 1
  have hL0 : 0 < L := by dsimp only [L]; positivity
  refine ⟨ε / L, div_pos hε hL0, fun a' ha' => ?_⟩
  rw [dist_eq_norm] at ha' ⊢
  have hdiff : dirichletCovDeriv e a' u - dirichletCovDeriv e a u =
      magPotentialMul e (a' - a) u.1 := by
    have hadd := dirichletCovDeriv_add_field e a (a' - a) u
    rw [add_sub_cancel] at hadd
    rw [hadd, add_sub_cancel_left]
  rw [hdiff]
  calc ‖magPotentialMul e (a' - a) u.1‖
      ≤ |e| * ‖a' - a‖ * ‖u.1‖ := magPotentialMul_norm_le e (a' - a) u.1
    _ = (|e| * ‖u.1‖) * ‖a' - a‖ := by ring
    _ ≤ L * ‖a' - a‖ :=
        mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith) (norm_nonneg _)
    _ < L * (ε / L) := mul_lt_mul_of_pos_left ha' hL0
    _ = ε := mul_div_cancel₀ ε hL0.ne'

private lemma memLp_of_contDiff_support_subset_cube_b {n_e : ℝ} {φ : Vec3 → ℂ}
    (hcd : ContDiff ℝ 1 φ) (hsupp : Function.support φ ⊆ closedCenteredCube n_e) :
    MemLp φ 2 (volume : Measure Vec3) :=
  hcd.continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedCenteredCube n_e) hsupp)

private lemma continuous_uncurry_left_b {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {f : α → β → γ}
    (hf : Continuous (fun p : α × β => f p.1 p.2)) (b : β) :
    Continuous (fun a => f a b) :=
  hf.comp (continuous_id.prodMk continuous_const)

private lemma continuous_uncurry_right_b {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {f : α → β → γ}
    (hf : Continuous (fun p : α × β => f p.1 p.2)) (a : α) :
    Continuous (fun b => f a b) :=
  hf.comp (continuous_const.prodMk continuous_id)

private lemma continuous_comp_cubeTranslate_b {n'_e ρ : ℝ} (hn' : 0 < n'_e)
    {Ξ : RealFieldL2 → ℝ} (hΞ : Continuous Ξ) :
    Continuous (fun p : FieldContSpace n'_e × Vec3 =>
      Ξ (cubeTranslateCLM n'_e hn' ρ p.2 p.1)) :=
  hΞ.comp ((continuous_cubeTranslateCLM_uncurry n'_e hn' ρ).comp
    (continuous_snd.prodMk continuous_fst))

/-- Restriction continuous linear map `FieldContSpace n'_e →L[ℝ] FieldContSpace n_e`
for nested centered cubes `n_e ≤ n'_e`. -/
def restrictFieldCont {n_e n'_e : ℝ} (hle : n_e ≤ n'_e) :
    FieldContSpace n'_e →L[ℝ] FieldContSpace n_e :=
  LinearMap.mkContinuous
    { toFun := fun a =>
        ⟨fun x => a ⟨x.1, closedCenteredCube_mono hle x.2⟩,
          a.continuous.comp (continuous_subtype_val.subtype_mk fun x => closedCenteredCube_mono hle x.2)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    fun a => by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg a)]
      intro x
      exact a.norm_coe_le_norm ⟨x.1, closedCenteredCube_mono hle x.2⟩

lemma restrictFieldCont_apply {n_e n'_e : ℝ} (hle : n_e ≤ n'_e)
    (a : FieldContSpace n'_e) (x : closedCenteredCube n_e) :
    restrictFieldCont hle a x = a ⟨x.1, closedCenteredCube_mono hle x.2⟩ := rfl

lemma norm_restrictFieldCont_le {n_e n'_e : ℝ} (hle : n_e ≤ n'_e) (a : FieldContSpace n'_e) :
    ‖restrictFieldCont hle a‖ ≤ ‖a‖ := by
  simpa only [one_mul] using (restrictFieldCont hle).le_opNorm a |>.trans
    (mul_le_mul_of_nonneg_right
      (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_nonneg a))

lemma restrictFieldCont_torusPhysFieldCont {n_e n'_e : ℝ} (hle : n_e ≤ n'_e)
    (L : ℕ) (τ : Vec3) (q : SincIdx L → ℝ) :
    restrictFieldCont hle (torusPhysFieldCont L n'_e τ q) =
      torusPhysFieldCont L n_e τ q := by
  ext x i; rfl

lemma torusPhysFieldCont_eq_torusFieldCont (L : ℕ) (τ : Vec3) (n'_e : ℝ)
    (q : EuclideanSpace ℝ (SincIdx L)) :
    torusPhysFieldCont L n'_e τ q.ofLp = torusFieldCont L τ n'_e q := by
  ext x i; rfl

lemma openCenteredCube_eq_openCube_zero (n_e : ℝ) :
    openCenteredCube n_e = openCube (0 : Vec3) n_e := by
  ext x
  simp only [openCenteredCube, openCube, openCubeD, openBox, Set.mem_ofPred_eq, Set.mem_Ioo,
    PiLp.zero_apply, zero_sub, zero_add]

/-! #### 1.1 Bounded Real Multiplication Operator on `L²(ℝ³; ℂ)` -/

private lemma memLp_realPotMul {f : Vec3 → ℝ} {B : ℝ}
    (hf_c : Continuous f) (hf_b : ∀ x, |f x| ≤ B)
    (u : Lp ℂ 2 (volume : Measure Vec3)) :
    MemLp (fun x : Vec3 => ((f x : ℝ) : ℂ) * (u : Vec3 → ℂ) x) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun x : Vec3 => ((f x : ℝ) : ℂ) * (u : Vec3 → ℂ) x) volume :=
    (Complex.continuous_ofReal.comp hf_c).aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)
  refine ((Lp.memLp u).norm.const_mul B).mono' hmeas (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hf_b x) (norm_nonneg _)

private def realPotMulLp {f : Vec3 → ℝ} {B : ℝ}
    (hf_c : Continuous f) (hf_b : ∀ x, |f x| ≤ B)
    (u : Lp ℂ 2 (volume : Measure Vec3)) : Lp ℂ 2 (volume : Measure Vec3) :=
  (memLp_realPotMul hf_c hf_b u).toLp _

private lemma realPotMulLp_add {f : Vec3 → ℝ} {B : ℝ}
    (hf_c : Continuous f) (hf_b : ∀ x, |f x| ≤ B)
    (u v : Lp ℂ 2 (volume : Measure Vec3)) :
    realPotMulLp hf_c hf_b (u + v) = realPotMulLp hf_c hf_b u + realPotMulLp hf_c hf_b v := by
  apply Lp.ext
  filter_upwards [(memLp_realPotMul hf_c hf_b (u + v)).coeFn_toLp,
    Lp.coeFn_add (realPotMulLp hf_c hf_b u) (realPotMulLp hf_c hf_b v),
    (memLp_realPotMul hf_c hf_b u).coeFn_toLp, (memLp_realPotMul hf_c hf_b v).coeFn_toLp,
    Lp.coeFn_add u v] with x h1 h2 h3 h4 h5
  rw [h2, Pi.add_apply]
  unfold realPotMulLp
  rw [h1, h3, h4, h5, Pi.add_apply]; ring

private lemma realPotMulLp_smul {f : Vec3 → ℝ} {B : ℝ}
    (hf_c : Continuous f) (hf_b : ∀ x, |f x| ≤ B)
    (c : ℂ) (u : Lp ℂ 2 (volume : Measure Vec3)) :
    realPotMulLp hf_c hf_b (c • u) = c • realPotMulLp hf_c hf_b u := by
  apply Lp.ext
  filter_upwards [(memLp_realPotMul hf_c hf_b (c • u)).coeFn_toLp,
    Lp.coeFn_smul c (realPotMulLp hf_c hf_b u),
    (memLp_realPotMul hf_c hf_b u).coeFn_toLp, Lp.coeFn_smul c u] with x h1 h2 h3 h4
  rw [h2, Pi.smul_apply]
  unfold realPotMulLp
  rw [h1, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring

private lemma inner_realPotMulLp {f : Vec3 → ℝ} {B : ℝ}
    (hf_c : Continuous f) (hf_b : ∀ x, |f x| ≤ B)
    (u v : Lp ℂ 2 (volume : Measure Vec3)) :
    ⟪u, realPotMulLp hf_c hf_b v⟫_ℂ =
      ∫ x : Vec3, starRingEnd ℂ ((u : Vec3 → ℂ) x) * (((f x : ℝ) : ℂ) * (v : Vec3 → ℂ) x) ∂volume := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_realPotMul hf_c hf_b v).coeFn_toLp] with x hx
  unfold realPotMulLp
  rw [hx, RCLike.inner_apply, mul_comm]

private lemma inner_realPotMulLp_herm {f : Vec3 → ℝ} {B : ℝ}
    (hf_c : Continuous f) (hf_b : ∀ x, |f x| ≤ B)
    (u v : Lp ℂ 2 (volume : Measure Vec3)) :
    starRingEnd ℂ ⟪u, realPotMulLp hf_c hf_b v⟫_ℂ = ⟪v, realPotMulLp hf_c hf_b u⟫_ℂ := by
  rw [inner_realPotMulLp, inner_realPotMulLp, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]; ring

private lemma inner_realPotMulLp_self_re {f : Vec3 → ℝ} {B : ℝ}
    (hf_c : Continuous f) (hf_b : ∀ x, |f x| ≤ B)
    (u : Lp ℂ 2 (volume : Measure Vec3)) :
    (⟪u, realPotMulLp hf_c hf_b u⟫_ℂ).re =
      ∫ x : Vec3, f x * ‖(u : Vec3 → ℂ) x‖ ^ 2 ∂volume := by
  rw [inner_realPotMulLp]
  have hint : Integrable (fun x : Vec3 =>
      starRingEnd ℂ ((u : Vec3 → ℂ) x) * (((f x : ℝ) : ℂ) * (u : Vec3 → ℂ) x)) volume := by
    have h0 := L2.integrable_inner (𝕜 := ℂ) u (realPotMulLp hf_c hf_b u)
    refine h0.congr ?_
    filter_upwards [(memLp_realPotMul hf_c hf_b u).coeFn_toLp] with x hx
    unfold realPotMulLp
    rw [hx, RCLike.inner_apply, mul_comm]
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change (starRingEnd ℂ ((u : Vec3 → ℂ) x) * (((f x : ℝ) : ℂ) * (u : Vec3 → ℂ) x)).re = _
  have h1 : starRingEnd ℂ ((u : Vec3 → ℂ) x) * (((f x : ℝ) : ℂ) * (u : Vec3 → ℂ) x) =
      ((f x : ℝ) : ℂ) * (starRingEnd ℂ ((u : Vec3 → ℂ) x) * (u : Vec3 → ℂ) x) := by ring
  rw [h1, Complex.conj_mul', Complex.re_ofReal_mul, ← Complex.ofReal_pow, Complex.ofReal_re]

/-! #### 1.2 Perturbed Box Quadratic Form and `ElectronCoupling` -/

private lemma perturbedPot_abs_le {n'_e M_pot σ : ℝ} {V : FieldContSpace n'_e → Vec3 → ℝ}
    (hV_Icc : ∀ a x, 0 ≤ V a x ∧ V a x ≤ M_pot) (hσ : 0 ≤ σ) (a : FieldContSpace n'_e) (x : Vec3) :
    |V a x + σ| ≤ M_pot + σ := by
  rw [abs_of_nonneg (add_nonneg (hV_Icc a x).1 hσ)]
  exact add_le_add (hV_Icc a x).2 le_rfl

private lemma perturbedPot_cont {n'_e σ : ℝ} {V : FieldContSpace n'_e → Vec3 → ℝ}
    (hV_c : Continuous (fun p : FieldContSpace n'_e × Vec3 => V p.1 p.2))
    (a : FieldContSpace n'_e) :
    Continuous (fun x : Vec3 => V a x + σ) :=
  (continuous_uncurry_right_b hV_c a).add continuous_const

private def realPotSesq {f : Vec3 → ℝ} {M : ℝ}
    (hf_c : Continuous f) (hf_b : ∀ x : Vec3, |f x| ≤ M) :
    Lp ℂ 2 (volume : Measure Vec3) →ₗ⋆[ℂ] Lp ℂ 2 (volume : Measure Vec3) →ₗ[ℂ] ℂ where
  toFun u :=
    { toFun := fun v => ⟪u, realPotMulLp hf_c hf_b v⟫_ℂ
      map_add' := fun v₁ v₂ => by
        rw [realPotMulLp_add, inner_add_right]
      map_smul' := fun r v => by
        rw [realPotMulLp_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul] }
  map_add' u₁ u₂ := by
    ext v
    exact inner_add_left u₁ u₂ (realPotMulLp hf_c hf_b v)
  map_smul' r u := by
    ext v
    exact inner_smul_left u (realPotMulLp hf_c hf_b v) r

private def realPotBoxSesq (n_e : ℝ) {f : Vec3 → ℝ} {M : ℝ}
    (hf_c : Continuous f) (hf_b : ∀ x : Vec3, |f x| ≤ M) :
    dirichletBoxDom n_e →ₗ⋆[ℂ] dirichletBoxDom n_e →ₗ[ℂ] ℂ :=
  let S := realPotSesq hf_c hf_b
  { toFun := fun u => (S u.1).comp (dirichletBoxDom n_e).subtype
    map_add' := fun u₁ u₂ => by
      ext v
      exact inner_add_left u₁.1 u₂.1 (realPotMulLp hf_c hf_b v.1)
    map_smul' := fun r u => by
      ext v
      exact inner_smul_left u.1 (realPotMulLp hf_c hf_b v.1) r }

private def sesqAdd {H : Type*} [AddCommGroup H] [Module ℂ H]
    (S₁ S₂ : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ where
  toFun u := S₁ u + S₂ u
  map_add' u₁ u₂ := by
    ext v
    simp only [map_add, LinearMap.add_apply]
    ring
  map_smul' r u := by
    ext v
    change S₁ (r • u) v + S₂ (r • u) v = starRingEnd ℂ r * (S₁ u v + S₂ u v)
    rw [map_smulₛₗ, map_smulₛₗ, LinearMap.smul_apply, LinearMap.smul_apply,
      smul_eq_mul, smul_eq_mul]
    ring

/-- Perturbed box Dirichlet quadratic form
`u ↦ (c / 2) ‖(∇ + i e a|_{𝒞_e}) u‖² + ∫ (V a x + σ) |u(x)|² dx` on `dirichletBoxDom n_e`. -/
def perturbedBoxForm {n_e n'_e : ℝ} (hle : n_e ≤ n'_e) (c : ℝ) (hc : 0 ≤ c) (e : ℝ)
    {M_pot σ : ℝ} (V : FieldContSpace n'_e → Vec3 → ℝ)
    (hV_c : Continuous (fun p : FieldContSpace n'_e × Vec3 => V p.1 p.2))
    (hV_Icc : ∀ a x, 0 ≤ V a x ∧ V a x ≤ M_pot) (hσ : 0 ≤ σ)
    (a : FieldContSpace n'_e) :
    SemiboundedForm (Lp ℂ 2 (volume : Measure Vec3)) where
  domain := dirichletBoxDom n_e
  toSesq :=
    sesqAdd (H := dirichletBoxDom n_e)
      (dirichletBoxForm n_e c hc e (restrictFieldCont hle a)).toSesq
      (realPotBoxSesq n_e (perturbedPot_cont hV_c a) (perturbedPot_abs_le hV_Icc hσ a))
  isHermitian := fun u v => by
    change starRingEnd ℂ ((dirichletBoxForm n_e c hc e (restrictFieldCont hle a)).toSesq u v +
        ⟪u.1, realPotMulLp (perturbedPot_cont hV_c a) (perturbedPot_abs_le hV_Icc hσ a) v.1⟫_ℂ) =
      (dirichletBoxForm n_e c hc e (restrictFieldCont hle a)).toSesq v u +
        ⟪v.1, realPotMulLp (perturbedPot_cont hV_c a) (perturbedPot_abs_le hV_Icc hσ a) u.1⟫_ℂ
    rw [map_add, (dirichletBoxForm n_e c hc e (restrictFieldCont hle a)).isHermitian u v,
      inner_realPotMulLp_herm]
  bddBelow := ⟨0, fun u => by
    change (0 : ℝ) * ‖u.1‖ ^ 2 ≤
      ((dirichletBoxForm n_e c hc e (restrictFieldCont hle a)).toSesq u u +
        ⟪u.1, realPotMulLp (perturbedPot_cont hV_c a) (perturbedPot_abs_le hV_Icc hσ a) u.1⟫_ℂ).re
    have h1 : 0 ≤ ((dirichletBoxForm n_e c hc e (restrictFieldCont hle a)).toSesq u u).re := by
      have h := dirichletBoxForm_eval n_e c hc e (restrictFieldCont hle a) u
      change ((dirichletBoxForm n_e c hc e (restrictFieldCont hle a)).toSesq u u).re = _ at h
      rw [h]
      exact mul_nonneg (div_nonneg hc zero_le_two) (sq_nonneg _)
    have h2 : 0 ≤ (⟪u.1, realPotMulLp (perturbedPot_cont hV_c a) (perturbedPot_abs_le hV_Icc hσ a) u.1⟫_ℂ).re := by
      rw [inner_realPotMulLp_self_re]
      exact integral_nonneg fun x => mul_nonneg (add_nonneg (hV_Icc a x).1 hσ) (sq_nonneg _)
    calc (0 : ℝ) * ‖u.1‖ ^ 2 = 0 := zero_mul _
      _ ≤ ((dirichletBoxForm n_e c hc e (restrictFieldCont hle a)).toSesq u u).re +
          (⟪u.1, realPotMulLp (perturbedPot_cont hV_c a) (perturbedPot_abs_le hV_Icc hσ a) u.1⟫_ℂ).re :=
        add_nonneg h1 h2
      _ = _ := (Complex.add_re _ _).symm⟩

lemma perturbedBoxForm_eval {n_e n'_e : ℝ} (hle : n_e ≤ n'_e) (c : ℝ) (hc : 0 ≤ c) (e : ℝ)
    {M_pot σ : ℝ} (V : FieldContSpace n'_e → Vec3 → ℝ)
    (hV_c : Continuous (fun p : FieldContSpace n'_e × Vec3 => V p.1 p.2))
    (hV_Icc : ∀ a x, 0 ≤ V a x ∧ V a x ≤ M_pot) (hσ : 0 ≤ σ)
    (a : FieldContSpace n'_e) (u : dirichletBoxDom n_e) :
    (perturbedBoxForm hle c hc e V hV_c hV_Icc hσ a).eval u =
      (c / 2) * ‖dirichletCovDeriv e (restrictFieldCont hle a) u‖ ^ 2 +
        ∫ x : Vec3, (V a x + σ) * ‖(u.1 : Vec3 → ℂ) x‖ ^ 2 ∂volume := by
  change (((c / 2 : ℝ) : ℂ) *
      ⟪dirichletCovDeriv e (restrictFieldCont hle a) u,
        dirichletCovDeriv e (restrictFieldCont hle a) u⟫_ℂ +
    ⟪u.1, realPotMulLp _ _ u.1⟫_ℂ).re = _
  rw [Complex.add_re, Complex.re_ofReal_mul, inner_realPotMulLp_self_re]
  have hsq : (⟪dirichletCovDeriv e (restrictFieldCont hle a) u,
      dirichletCovDeriv e (restrictFieldCont hle a) u⟫_ℂ).re =
      ‖dirichletCovDeriv e (restrictFieldCont hle a) u‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [hsq]

private lemma perturbedBoxForm_zero_isClosed {n_e n'_e : ℝ} (hle : n_e ≤ n'_e)
    {c : ℝ} (hc : 0 < c) (e : ℝ)
    {M_pot σ : ℝ} (V : FieldContSpace n'_e → Vec3 → ℝ)
    (hV_c : Continuous (fun p : FieldContSpace n'_e × Vec3 => V p.1 p.2))
    (hV_Icc : ∀ a x, 0 ≤ V a x ∧ V a x ≤ M_pot) (hσ : 0 ≤ σ) :
    (perturbedBoxForm hle c hc.le e V hV_c hV_Icc hσ 0).IsClosed := by
  have hM0 : 0 ≤ M_pot := (hV_Icc 0 0).1.trans (hV_Icc 0 0).2
  let q := perturbedBoxForm hle c hc.le e V hV_c hV_Icc hσ 0
  let q₀ := dirichletBoxForm n_e c hc.le e 0
  have hq_eval : ∀ u : dirichletBoxDom n_e,
      q.eval u = q₀.eval u + ∫ x : Vec3, (V 0 x + σ) * ‖(u.1 : Vec3 → ℂ) x‖ ^ 2 ∂volume := fun u => by
    dsimp only [q, q₀]
    rw [perturbedBoxForm_eval, map_zero, dirichletBoxForm_eval n_e c hc.le e 0 u]
  have hP_bounds : ∀ u : dirichletBoxDom n_e,
      0 ≤ ∫ x : Vec3, (V 0 x + σ) * ‖(u.1 : Vec3 → ℂ) x‖ ^ 2 ∂volume ∧
      ∫ x : Vec3, (V 0 x + σ) * ‖(u.1 : Vec3 → ℂ) x‖ ^ 2 ∂volume ≤ (M_pot + σ) * ‖u.1‖ ^ 2 := fun u => by
    constructor
    · exact integral_nonneg fun x => mul_nonneg (add_nonneg (hV_Icc 0 x).1 hσ) (sq_nonneg _)
    · rw [DirectIntegral.norm_sq_eq_integral, ← integral_const_mul]
      have hdom : Integrable (fun x : Vec3 => (M_pot + σ) * ‖(u.1 : Vec3 → ℂ) x‖ ^ 2) volume :=
        (DirectIntegral.integrable_norm_sq u.1).const_mul _
      have hint : Integrable (fun x : Vec3 => (V 0 x + σ) * ‖(u.1 : Vec3 → ℂ) x‖ ^ 2) volume := by
        refine hdom.mono' (((continuous_uncurry_right_b hV_c 0).add continuous_const).aestronglyMeasurable.mul
          ((Lp.aestronglyMeasurable u.1).norm.pow 2)) (Eventually.of_forall fun x => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (add_nonneg (hV_Icc 0 x).1 hσ) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right (add_le_add (hV_Icc 0 x).2 le_rfl) (sq_nonneg _)
      exact integral_mono hint hdom fun x =>
        mul_le_mul_of_nonneg_right (add_le_add (hV_Icc 0 x).2 le_rfl) (sq_nonneg _)
  have hq0_nn : ∀ u : dirichletBoxDom n_e, 0 ≤ q₀.eval u := fun u => by
    dsimp only [q₀]; rw [dirichletBoxForm_eval n_e c hc.le e 0 u]; positivity
  have hcoerc : q.IsCoerciveShift 1 := fun u => by
    change ‖u.1‖ ^ 2 ≤ q.eval u + 1 * ‖u.1‖ ^ 2
    rw [hq_eval u, one_mul]
    linarith only [hq0_nn u, (hP_bounds u).1]
  obtain ⟨C₀, hcoerc₀, hcomp₀⟩ := dirichletBoxForm_zero_isClosed n_e c hc e
  let _ : CompleteSpace (SemiboundedForm.FormSpace q₀ C₀ hcoerc₀) := hcomp₀
  have hC_pos : 0 < 1 + |C₀| := by linarith only [abs_nonneg C₀]
  have hK_pos : 0 < 2 + |C₀| + M_pot + σ := by linarith only [abs_nonneg C₀, hM0, hσ]
  have hle_fwd : ∀ u : dirichletBoxDom n_e,
      ‖(⟨u⟩ : SemiboundedForm.FormSpace q₀ C₀ hcoerc₀)‖ ≤
        Real.sqrt (1 + |C₀|) * ‖(⟨u⟩ : SemiboundedForm.FormSpace q 1 hcoerc)‖ := fun u => by
    have hsq : ‖(⟨u⟩ : SemiboundedForm.FormSpace q₀ C₀ hcoerc₀)‖ ^ 2 ≤
        (Real.sqrt (1 + |C₀|) * ‖(⟨u⟩ : SemiboundedForm.FormSpace q 1 hcoerc)‖) ^ 2 := by
      rw [SemiboundedForm.FormSpace.norm_sq_eq, mul_pow, Real.sq_sqrt hC_pos.le,
        SemiboundedForm.FormSpace.norm_sq_eq, hq_eval u, one_mul]
      have h1 : C₀ * ‖u.1‖ ^ 2 ≤ |C₀| * ‖u.1‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self C₀) (sq_nonneg _)
      have h2 : 0 ≤ |C₀| * q₀.eval u := mul_nonneg (abs_nonneg C₀) (hq0_nn u)
      have h3 : 0 ≤ (1 + |C₀|) * ∫ x : Vec3, (V 0 x + σ) * ‖(u.1 : Vec3 → ℂ) x‖ ^ 2 ∂volume :=
        mul_nonneg hC_pos.le (hP_bounds u).1
      linarith only [h1, h2, h3, sq_nonneg ‖u.1‖]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1 hsq
  have hle_bwd : ∀ u : dirichletBoxDom n_e,
      ‖(⟨u⟩ : SemiboundedForm.FormSpace q 1 hcoerc)‖ ≤
        Real.sqrt (2 + |C₀| + M_pot + σ) * ‖(⟨u⟩ : SemiboundedForm.FormSpace q₀ C₀ hcoerc₀)‖ := fun u => by
    have hsq : ‖(⟨u⟩ : SemiboundedForm.FormSpace q 1 hcoerc)‖ ^ 2 ≤
        (Real.sqrt (2 + |C₀| + M_pot + σ) * ‖(⟨u⟩ : SemiboundedForm.FormSpace q₀ C₀ hcoerc₀)‖) ^ 2 := by
      rw [SemiboundedForm.FormSpace.norm_sq_eq, mul_pow, Real.sq_sqrt hK_pos.le,
        SemiboundedForm.FormSpace.norm_sq_eq, hq_eval u, one_mul]
      have hN : ‖u.1‖ ^ 2 ≤ q₀.eval u + C₀ * ‖u.1‖ ^ 2 := hcoerc₀ u
      have hQ : q₀.eval u ≤ (1 + |C₀|) * (q₀.eval u + C₀ * ‖u.1‖ ^ 2) := by
        have h1 : -C₀ * ‖u.1‖ ^ 2 ≤ |C₀| * ‖u.1‖ ^ 2 := by
          have := mul_le_mul_of_nonneg_right (neg_le_abs C₀) (sq_nonneg ‖u.1‖)
          linarith only [this]
        have h2 : |C₀| * ‖u.1‖ ^ 2 ≤ |C₀| * (q₀.eval u + C₀ * ‖u.1‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hN (abs_nonneg C₀)
        linarith only [h1, h2]
      have hN_mul : (M_pot + σ + 1) * ‖u.1‖ ^ 2 ≤ (M_pot + σ + 1) * (q₀.eval u + C₀ * ‖u.1‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hN (by linarith only [hM0, hσ])
      linarith only [(hP_bounds u).2, hQ, hN_mul]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1 hsq
  refine ⟨1, hcoerc, Metric.complete_of_cauchySeq_tendsto fun s hs => ?_⟩
  let s₀ : ℕ → SemiboundedForm.FormSpace q₀ C₀ hcoerc₀ := fun n => ⟨(s n).val⟩
  have hs₀ : CauchySeq s₀ := by
    rw [Metric.cauchySeq_iff] at hs ⊢
    intro ε hε
    have hsr : 0 < Real.sqrt (1 + |C₀|) := Real.sqrt_pos.2 hC_pos
    obtain ⟨N, hN⟩ := hs (ε / Real.sqrt (1 + |C₀|)) (div_pos hε hsr)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hmn := hN m hm n hn
    rw [dist_eq_norm] at hmn ⊢
    have h1 : ‖s₀ m - s₀ n‖ ≤ Real.sqrt (1 + |C₀|) * ‖s m - s n‖ := hle_fwd ((s m).val - (s n).val)
    exact lt_of_le_of_lt h1 ((lt_div_iff₀' hsr).1 hmn)
  obtain ⟨u₀, hu₀⟩ := cauchySeq_tendsto_of_complete hs₀
  refine ⟨⟨u₀.val⟩, ?_⟩
  rw [Metric.tendsto_atTop] at hu₀ ⊢
  intro ε hε
  have hsk : 0 < Real.sqrt (2 + |C₀| + M_pot + σ) := Real.sqrt_pos.2 hK_pos
  obtain ⟨N, hN⟩ := hu₀ (ε / Real.sqrt (2 + |C₀| + M_pot + σ)) (div_pos hε hsk)
  refine ⟨N, fun n hn => ?_⟩
  have hn' := hN n hn
  rw [dist_eq_norm] at hn' ⊢
  let sn_dom : dirichletBoxDom n_e := (s n).val
  let u0_dom : dirichletBoxDom n_e := u₀.val
  have h1 : ‖s n - ⟨u₀.val⟩‖ ≤ Real.sqrt (2 + |C₀| + M_pot + σ) * ‖s₀ n - u₀‖ :=
    hle_bwd (sn_dom - u0_dom)
  exact lt_of_le_of_lt h1 ((lt_div_iff₀' hsk).1 hn')

private lemma perturbedBoxForm_sesq_cont {n_e n'_e : ℝ} (hle : n_e ≤ n'_e)
    {c : ℝ} (hc : 0 < c) (e : ℝ)
    {M_pot σ : ℝ} (V : FieldContSpace n'_e → Vec3 → ℝ)
    (hV_c : Continuous (fun p : FieldContSpace n'_e × Vec3 => V p.1 p.2))
    (hV_Icc : ∀ a x, 0 ≤ V a x ∧ V a x ≤ M_pot) (hσ : 0 ≤ σ)
    (u v : dirichletBoxDom n_e) :
    Continuous fun a : FieldContSpace n'_e =>
      (perturbedBoxForm hle c hc.le e V hV_c hV_Icc hσ a).toSesq u v := by
  have hM0 : 0 ≤ M_pot := (hV_Icc 0 0).1.trans (hV_Icc 0 0).2
  have h1 : Continuous fun a : FieldContSpace n'_e =>
      ((c / 2 : ℝ) : ℂ) *
        ⟪dirichletCovDeriv e (restrictFieldCont hle a) u,
          dirichletCovDeriv e (restrictFieldCont hle a) v⟫_ℂ :=
    continuous_const.mul
      (((continuous_dirichletCovDeriv_b e u).comp (restrictFieldCont hle).continuous).inner
        ((continuous_dirichletCovDeriv_b e v).comp (restrictFieldCont hle).continuous))
  have hdom : Integrable (fun x : Vec3 => (M_pot + σ) * (‖(u.1 : Vec3 → ℂ) x‖ * ‖(v.1 : Vec3 → ℂ) x‖))
      volume := by
    have huv := L2.integrable_inner (𝕜 := ℂ) u.1 v.1
    refine (huv.norm.const_mul (M_pot + σ)).congr (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [RCLike.inner_apply, norm_mul, RCLike.norm_conj, mul_comm ‖(v.1 : Vec3 → ℂ) x‖]
  have h2 : Continuous fun a : FieldContSpace n'_e =>
      ∫ x : Vec3, starRingEnd ℂ ((u.1 : Vec3 → ℂ) x) *
        ((((V a x + σ : ℝ) : ℂ) * (v.1 : Vec3 → ℂ) x)) ∂volume := by
    refine continuous_of_dominated
      (bound := fun x => (M_pot + σ) * (‖(u.1 : Vec3 → ℂ) x‖ * ‖(v.1 : Vec3 → ℂ) x‖))
      ?_ ?_ hdom ?_
    · intro a
      exact (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u.1)).mul
        (((Complex.continuous_ofReal.comp ((continuous_uncurry_right_b hV_c a).add continuous_const)).aestronglyMeasurable).mul
          (Lp.aestronglyMeasurable v.1))
    · intro a
      refine Eventually.of_forall fun x => ?_
      rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (add_nonneg (hV_Icc a x).1 hσ)]
      calc ‖(u.1 : Vec3 → ℂ) x‖ * ((V a x + σ) * ‖(v.1 : Vec3 → ℂ) x‖)
          = (V a x + σ) * (‖(u.1 : Vec3 → ℂ) x‖ * ‖(v.1 : Vec3 → ℂ) x‖) := by ring
        _ ≤ (M_pot + σ) * (‖(u.1 : Vec3 → ℂ) x‖ * ‖(v.1 : Vec3 → ℂ) x‖) :=
            mul_le_mul_of_nonneg_right (add_le_add (hV_Icc a x).2 le_rfl) (by positivity)
    · refine Eventually.of_forall fun x => ?_
      exact continuous_const.mul
        ((Complex.continuous_ofReal.comp ((continuous_uncurry_left_b hV_c x).add continuous_const)).mul
          continuous_const)
  have heq : (fun a : FieldContSpace n'_e =>
      (perturbedBoxForm hle c hc.le e V hV_c hV_Icc hσ a).toSesq u v) =
      fun a => ((c / 2 : ℝ) : ℂ) *
          ⟪dirichletCovDeriv e (restrictFieldCont hle a) u,
            dirichletCovDeriv e (restrictFieldCont hle a) v⟫_ℂ +
        ∫ x : Vec3, starRingEnd ℂ ((u.1 : Vec3 → ℂ) x) *
          ((((V a x + σ : ℝ) : ℂ) * (v.1 : Vec3 → ℂ) x)) ∂volume := by
    funext a
    change ((c / 2 : ℝ) : ℂ) *
        ⟪dirichletCovDeriv e (restrictFieldCont hle a) u,
          dirichletCovDeriv e (restrictFieldCont hle a) v⟫_ℂ +
      ⟪u.1, realPotMulLp _ _ v.1⟫_ℂ = _
    rw [inner_realPotMulLp]
  rw [heq]
  exact h1.add h2

private lemma dirichletCovDeriv_Wpm_b {n_e n'_e : ℝ} (hle : n_e ≤ n'_e)
    {c : ℝ} (hc : 0 < c) (e : ℝ) (a b : FieldContSpace n'_e)
    {δ : ℝ} (hδ : 0 < δ) (u : dirichletBoxDom n_e) :
    (1 - δ) * ((c / 2) * ‖dirichletCovDeriv e (restrictFieldCont hle a) u‖ ^ 2) -
        (((c / 2) * e ^ 2) / δ) * ‖b‖ ^ 2 * ‖u.1‖ ^ 2 ≤
      (c / 2) * ‖dirichletCovDeriv e (restrictFieldCont hle (a + b)) u‖ ^ 2 ∧
    (c / 2) * ‖dirichletCovDeriv e (restrictFieldCont hle (a + b)) u‖ ^ 2 ≤
      (1 + δ) * ((c / 2) * ‖dirichletCovDeriv e (restrictFieldCont hle a) u‖ ^ 2) +
        ((c / 2) * e ^ 2) * (1 + δ⁻¹) * ‖b‖ ^ 2 * ‖u.1‖ ^ 2 := by
  set x : ℝ := ‖dirichletCovDeriv e (restrictFieldCont hle a) u‖
  set y : ℝ := ‖magPotentialMul e (restrictFieldCont hle b) u.1‖
  set z : ℝ := ‖dirichletCovDeriv e (restrictFieldCont hle (a + b)) u‖
  have hx0 : 0 ≤ x := norm_nonneg _
  have hy0 : 0 ≤ y := norm_nonneg _
  have hz0 : 0 ≤ z := norm_nonneg _
  have hadd : dirichletCovDeriv e (restrictFieldCont hle (a + b)) u =
      dirichletCovDeriv e (restrictFieldCont hle a) u +
        magPotentialMul e (restrictFieldCont hle b) u.1 := by
    rw [map_add, dirichletCovDeriv_add_field]
  have htri_hi : z ≤ x + y := by dsimp only [x, y, z]; rw [hadd]; exact norm_add_le _ _
  have htri_lo : x ≤ z + y := by
    dsimp only [x, y, z]
    have h1 : dirichletCovDeriv e (restrictFieldCont hle a) u =
        dirichletCovDeriv e (restrictFieldCont hle (a + b)) u -
          magPotentialMul e (restrictFieldCont hle b) u.1 := by rw [hadd]; abel
    rw [h1]; exact norm_sub_le _ _
  have hy_bound : y ^ 2 ≤ e ^ 2 * ‖b‖ ^ 2 * ‖u.1‖ ^ 2 := by
    have h1 : y ≤ |e| * ‖b‖ * ‖u.1‖ := by
      refine (magPotentialMul_norm_le e (restrictFieldCont hle b) u.1).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (norm_restrictFieldCont_le hle b) (abs_nonneg e)) (norm_nonneg _)
    have h2 := pow_le_pow_left₀ hy0 h1 2
    refine h2.trans_eq ?_
    rw [mul_pow, mul_pow, sq_abs]
  have hyoung : 2 * x * y ≤ δ * x ^ 2 + δ⁻¹ * y ^ 2 := by
    have hsq : 0 ≤ (δ * x - y) ^ 2 := sq_nonneg _
    have hmul : δ * (2 * x * y) ≤ δ * (δ * x ^ 2 + δ⁻¹ * y ^ 2) := by
      have hrw : δ * (δ * x ^ 2 + δ⁻¹ * y ^ 2) = δ ^ 2 * x ^ 2 + y ^ 2 := by
        calc δ * (δ * x ^ 2 + δ⁻¹ * y ^ 2) = δ ^ 2 * x ^ 2 + (δ * δ⁻¹) * y ^ 2 := by ring
          _ = δ ^ 2 * x ^ 2 + y ^ 2 := by rw [mul_inv_cancel₀ hδ.ne']; ring
      rw [hrw]; nlinarith only [hsq]
    exact le_of_mul_le_mul_left hmul hδ
  have hlo_base : (1 - δ) * x ^ 2 - δ⁻¹ * y ^ 2 ≤ z ^ 2 := by
    have hsub : (x - y) ^ 2 ≤ z ^ 2 := by
      by_cases hxy : y ≤ x
      · have h1 : x - y ≤ z := by linarith only [htri_lo]
        exact pow_le_pow_left₀ (by linarith only [hxy]) h1 2
      · have h1 : y - x ≤ z := by
          have hneg : magPotentialMul e (restrictFieldCont hle b) u.1 =
              dirichletCovDeriv e (restrictFieldCont hle (a + b)) u -
                dirichletCovDeriv e (restrictFieldCont hle a) u := by rw [hadd]; abel
          have hyz : y ≤ z + x := by dsimp only [x, y, z]; rw [hneg]; exact norm_sub_le _ _
          linarith only [hyz]
        have h2 := pow_le_pow_left₀ (by linarith only [hxy]) h1 2
        linarith only [h2]
    nlinarith only [hsub, hyoung, sq_nonneg y]
  have hhi_base : z ^ 2 ≤ (1 + δ) * x ^ 2 + (1 + δ⁻¹) * y ^ 2 := by
    have hsq_z : z ^ 2 ≤ (x + y) ^ 2 := pow_le_pow_left₀ hz0 htri_hi 2
    nlinarith only [hsq_z, hyoung]
  have hc2 : 0 ≤ c / 2 := div_nonneg hc.le zero_le_two
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hlo_base hc2
    have h2 : (c / 2) * (δ⁻¹ * y ^ 2) ≤ (((c / 2) * e ^ 2) / δ) * ‖b‖ ^ 2 * ‖u.1‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hy_bound (mul_nonneg hc2 (inv_nonneg.2 hδ.le))
      calc (c / 2) * (δ⁻¹ * y ^ 2) = (c / 2 * δ⁻¹) * y ^ 2 := by ring
        _ ≤ (c / 2 * δ⁻¹) * (e ^ 2 * ‖b‖ ^ 2 * ‖u.1‖ ^ 2) := hmul
        _ = (((c / 2) * e ^ 2) / δ) * ‖b‖ ^ 2 * ‖u.1‖ ^ 2 := by
            rw [div_eq_mul_inv ((c / 2) * e ^ 2) δ]; ring
    linarith only [h1, h2]
  · have h1 := mul_le_mul_of_nonneg_left hhi_base hc2
    have h2 : (c / 2) * ((1 + δ⁻¹) * y ^ 2) ≤ ((c / 2) * e ^ 2) * (1 + δ⁻¹) * ‖b‖ ^ 2 * ‖u.1‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hy_bound (mul_nonneg hc2 (by positivity : 0 ≤ 1 + δ⁻¹))
      calc (c / 2) * ((1 + δ⁻¹) * y ^ 2) = (c / 2 * (1 + δ⁻¹)) * y ^ 2 := by ring
        _ ≤ (c / 2 * (1 + δ⁻¹)) * (e ^ 2 * ‖b‖ ^ 2 * ‖u.1‖ ^ 2) := hmul
        _ = ((c / 2) * e ^ 2) * (1 + δ⁻¹) * ‖b‖ ^ 2 * ‖u.1‖ ^ 2 := by ring
    linarith only [h1, h2]

private lemma perturbedPot_Wpm_b {n'_e M_pot L_pot σ : ℝ} (V : FieldContSpace n'_e → Vec3 → ℝ)
    (hV_c : Continuous (fun p : FieldContSpace n'_e × Vec3 => V p.1 p.2))
    (hV_Icc : ∀ a x, 0 ≤ V a x ∧ V a x ≤ M_pot)
    (_hL_nn : 0 ≤ L_pot)
    (hV_lip : ∀ a b x, |V (a + b) x - V a x| ≤ L_pot * ‖b‖)
    (hσ : 0 < σ) (a b : FieldContSpace n'_e) {δ : ℝ} (hδ : 0 < δ)
    (u : Lp ℂ 2 (volume : Measure Vec3)) :
    let P_a : ℝ := ∫ x : Vec3, (V a x + σ) * ‖(u : Vec3 → ℂ) x‖ ^ 2 ∂volume
    let P_ab : ℝ := ∫ x : Vec3, (V (a + b) x + σ) * ‖(u : Vec3 → ℂ) x‖ ^ 2 ∂volume
    (1 - δ) * P_a - (L_pot ^ 2 / (4 * σ) / δ) * ‖b‖ ^ 2 * ‖u‖ ^ 2 ≤ P_ab ∧
    P_ab ≤ (1 + δ) * P_a + (L_pot ^ 2 / (4 * σ)) * (1 + δ⁻¹) * ‖b‖ ^ 2 * ‖u‖ ^ 2 := by
  intro P_a P_ab
  have hint_pot : ∀ a' : FieldContSpace n'_e,
      Integrable (fun x : Vec3 => (V a' x + σ) * ‖(u : Vec3 → ℂ) x‖ ^ 2) volume := fun a' => by
    refine ((DirectIntegral.integrable_norm_sq u).const_mul (M_pot + σ)).mono'
      (((continuous_uncurry_right_b hV_c a').add continuous_const).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable u).norm.pow 2)) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (add_nonneg (hV_Icc a' x).1 hσ.le) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (add_le_add (hV_Icc a' x).2 le_rfl) (sq_nonneg _)
  have hP_lip : |P_ab - P_a| ≤ L_pot * ‖b‖ * ‖u‖ ^ 2 := by
    have hdiff : P_ab - P_a = ∫ x : Vec3, (V (a + b) x - V a x) * ‖(u : Vec3 → ℂ) x‖ ^ 2 ∂volume := by
      dsimp only [P_ab, P_a]
      rw [← integral_sub (hint_pot (a + b)) (hint_pot a)]
      refine integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [hdiff, DirectIntegral.norm_sq_eq_integral, ← integral_const_mul]
    have hint_d : Integrable (fun x : Vec3 => (V (a + b) x - V a x) * ‖(u : Vec3 → ℂ) x‖ ^ 2) volume :=
      ((hint_pot (a + b)).sub (hint_pot a)).congr (Eventually.of_forall fun x => by
        dsimp only [Pi.sub_apply]; ring)
    refine abs_integral_le_integral_abs.trans ?_
    refine integral_mono hint_d.abs ((DirectIntegral.integrable_norm_sq u).const_mul (L_pot * ‖b‖)) fun x => ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖(u : Vec3 → ℂ) x‖)]
    exact mul_le_mul_of_nonneg_right (hV_lip a b x) (sq_nonneg _)
  have hyoung : L_pot * ‖b‖ ≤ δ * σ + (L_pot ^ 2 / (4 * σ) / δ) * ‖b‖ ^ 2 := by
    have h4 : 0 < 4 * σ * δ := by positivity
    have hsq := sq_nonneg (2 * δ * σ - L_pot * ‖b‖)
    have hmul : 4 * σ * δ * (L_pot * ‖b‖) ≤
        4 * σ * δ * (δ * σ + (L_pot ^ 2 / (4 * σ) / δ) * ‖b‖ ^ 2) := by
      have hrw : 4 * σ * δ * (δ * σ + (L_pot ^ 2 / (4 * σ) / δ) * ‖b‖ ^ 2) =
          4 * δ ^ 2 * σ ^ 2 + L_pot ^ 2 * ‖b‖ ^ 2 := by
        calc 4 * σ * δ * (δ * σ + (L_pot ^ 2 / (4 * σ) / δ) * ‖b‖ ^ 2)
            = 4 * δ ^ 2 * σ ^ 2 + ((4 * σ) / (4 * σ)) * (δ / δ) * L_pot ^ 2 * ‖b‖ ^ 2 := by ring
          _ = 4 * δ ^ 2 * σ ^ 2 + L_pot ^ 2 * ‖b‖ ^ 2 := by
              rw [div_self (by positivity : (4 * σ) ≠ 0), div_self hδ.ne']; ring
      rw [hrw]; nlinarith only [hsq]
    exact le_of_mul_le_mul_left hmul h4
  have hP_ge_σ : σ * ‖u‖ ^ 2 ≤ P_a := by
    rw [DirectIntegral.norm_sq_eq_integral, ← integral_const_mul]
    exact integral_mono ((DirectIntegral.integrable_norm_sq u).const_mul σ) (hint_pot a) fun x =>
      mul_le_mul_of_nonneg_right (by linarith only [(hV_Icc a x).1]) (sq_nonneg _)
  have hδP : δ * (σ * ‖u‖ ^ 2) ≤ δ * P_a := mul_le_mul_of_nonneg_left hP_ge_σ hδ.le
  have h2 := mul_le_mul_of_nonneg_right hyoung (sq_nonneg ‖u‖)
  constructor
  · have h1 := (abs_le.1 hP_lip).1
    linarith only [h1, h2, hδP]
  · have h1 := (abs_le.1 hP_lip).2
    have h3 : (L_pot ^ 2 / (4 * σ) / δ) * ‖b‖ ^ 2 * ‖u‖ ^ 2 ≤
        (L_pot ^ 2 / (4 * σ)) * (1 + δ⁻¹) * ‖b‖ ^ 2 * ‖u‖ ^ 2 := by
      have hrew : (L_pot ^ 2 / (4 * σ)) * (1 + δ⁻¹) * ‖b‖ ^ 2 * ‖u‖ ^ 2 -
          (L_pot ^ 2 / (4 * σ) / δ) * ‖b‖ ^ 2 * ‖u‖ ^ 2 =
          (L_pot ^ 2 / (4 * σ)) * ‖b‖ ^ 2 * ‖u‖ ^ 2 := by
        rw [div_eq_mul_inv (L_pot ^ 2 / (4 * σ)) δ]; ring
      have hnn : 0 ≤ (L_pot ^ 2 / (4 * σ)) * ‖b‖ ^ 2 * ‖u‖ ^ 2 := by positivity
      linarith only [hrew, hnn]
    linarith only [h1, h2, h3, hδP]

private lemma perturbedBoxForm_Wpm {n_e n'_e : ℝ} (hle : n_e ≤ n'_e)
    {c : ℝ} (hc : 0 < c) (e : ℝ)
    {M_pot L_pot σ : ℝ} (V : FieldContSpace n'_e → Vec3 → ℝ)
    (hV_c : Continuous (fun p : FieldContSpace n'_e × Vec3 => V p.1 p.2))
    (hV_Icc : ∀ a x, 0 ≤ V a x ∧ V a x ≤ M_pot)
    (hL_nn : 0 ≤ L_pot)
    (hV_lip : ∀ a b x, |V (a + b) x - V a x| ≤ L_pot * ‖b‖)
    (hσ : 0 < σ)
    (a b : FieldContSpace n'_e) {δ : ℝ} (hδ : 0 < δ) (_hδ1 : δ ≤ 1)
    (u : dirichletBoxDom n_e) :
    let C_W : ℝ := (c / 2) * e ^ 2 + L_pot ^ 2 / (4 * σ)
    (1 - δ) * (perturbedBoxForm hle c hc.le e V hV_c hV_Icc hσ.le a).eval u -
        (C_W / δ) * ‖b‖ ^ 2 * ‖u.1‖ ^ 2 ≤
      (perturbedBoxForm hle c hc.le e V hV_c hV_Icc hσ.le (a + b)).eval u ∧
    (perturbedBoxForm hle c hc.le e V hV_c hV_Icc hσ.le (a + b)).eval u ≤
      (1 + δ) * (perturbedBoxForm hle c hc.le e V hV_c hV_Icc hσ.le a).eval u +
        C_W * (1 + δ⁻¹) * ‖b‖ ^ 2 * ‖u.1‖ ^ 2 := by
  intro C_W
  obtain ⟨hT_lo, hT_hi⟩ := dirichletCovDeriv_Wpm_b hle hc e a b hδ u
  obtain ⟨hP_lo, hP_hi⟩ := perturbedPot_Wpm_b V hV_c hV_Icc hL_nn hV_lip hσ a b hδ u.1
  rw [perturbedBoxForm_eval hle c hc.le e V hV_c hV_Icc hσ.le a u,
    perturbedBoxForm_eval hle c hc.le e V hV_c hV_Icc hσ.le (a + b) u]
  constructor
  · have hrew : C_W / δ * ‖b‖ ^ 2 * ‖u.1‖ ^ 2 =
        ((c / 2) * e ^ 2) / δ * ‖b‖ ^ 2 * ‖u.1‖ ^ 2 +
          (L_pot ^ 2 / (4 * σ) / δ) * ‖b‖ ^ 2 * ‖u.1‖ ^ 2 := by
      dsimp only [C_W]; ring
    linarith only [hT_lo, hP_lo, hrew]
  · have hrew : C_W * (1 + δ⁻¹) * ‖b‖ ^ 2 * ‖u.1‖ ^ 2 =
        ((c / 2) * e ^ 2) * (1 + δ⁻¹) * ‖b‖ ^ 2 * ‖u.1‖ ^ 2 +
          (L_pot ^ 2 / (4 * σ)) * (1 + δ⁻¹) * ‖b‖ ^ 2 * ‖u.1‖ ^ 2 := by
      dsimp only [C_W]; ring
    linarith only [hT_hi, hP_hi, hrew]

/-- **Generic Perturbed Box Electron Coupling (`ElectronCoupling n'_e (Lp ℂ 2 volume)`)**
with magnetic Dirichlet kinetic energy on `openCenteredCube n_e` plus potential `V a x + σ`. -/
def perturbedBoxCoupling {n_e n'_e : ℝ} (hle : n_e ≤ n'_e)
    {c : ℝ} (hc : 0 < c) (e : ℝ)
    {M_pot L_pot σ : ℝ} (V : FieldContSpace n'_e → Vec3 → ℝ)
    (hV_c : Continuous (fun p : FieldContSpace n'_e × Vec3 => V p.1 p.2))
    (hV_Icc : ∀ a x, 0 ≤ V a x ∧ V a x ≤ M_pot)
    (hL_nn : 0 ≤ L_pot)
    (hV_lip : ∀ a b x, |V (a + b) x - V a x| ≤ L_pot * ‖b‖)
    (hσ : 0 < σ) :
    ElectronCoupling n'_e (Lp ℂ 2 (volume : Measure Vec3)) where
  dom := dirichletBoxDom n_e
  form := perturbedBoxForm hle c hc.le e V hV_c hV_Icc hσ.le
  form_dom := fun _ => rfl
  form_nonneg := fun a u => by
    rw [perturbedBoxForm_eval hle c hc.le e V hV_c hV_Icc hσ.le a u]
    exact add_nonneg (by positivity)
      (integral_nonneg fun x => mul_nonneg (add_nonneg (hV_Icc a x).1 hσ.le) (sq_nonneg _))
  form0_isClosed := perturbedBoxForm_zero_isClosed hle hc e V hV_c hV_Icc hσ.le
  sesq_cont := perturbedBoxForm_sesq_cont hle hc e V hV_c hV_Icc hσ.le
  C_W := (c / 2) * e ^ 2 + L_pot ^ 2 / (4 * σ)
  C_W_nonneg := by positivity
  lower_W := fun a b {_} hδ hδ1 u =>
    (perturbedBoxForm_Wpm hle hc e V hV_c hV_Icc hL_nn hV_lip hσ a b hδ hδ1 u).1
  upper_W := fun a b {_} hδ hδ1 u =>
    (perturbedBoxForm_Wpm hle hc e V hV_c hV_Icc hL_nn hV_lip hσ a b hδ hδ1 u).2

end PerturbedBoxCoupling

/-! ### Section 2: Ground-State Potential `W̃(a)` and Periodization Lower Bound -/

section PerturbedGroundEnergy

/-- Fiberwise perturbed electronic energy for an `ElectronState (openCenteredCube n_e)`. -/
def perturbedStateEnergy {n_e n'_e : ℝ} (hle : n_e ≤ n'_e) (c e : ℝ)
    (V : FieldContSpace n'_e → Vec3 → ℝ) (σ : ℝ)
    (a : FieldContSpace n'_e) (ψ : ElectronState (openCenteredCube n_e)) : ℝ :=
  ((c / 2) * ∫ x in openCenteredCube n_e,
      magGradSq (fun y => e • fieldContExt (restrictFieldCont hle a) y) ψ.val ψ.grad x) +
    ∫ x in openCenteredCube n_e, (V a x + σ) * ‖ψ.val x‖ ^ 2

/-- Fiberwise ground-state energy `W̃(a) = inf_{ψ ∈ H¹_0(𝒞_e), ‖ψ‖ = 1} Ẽ_a(ψ)` on
`FieldContSpace n'_e`. -/
def perturbedGroundEnergyCont {n_e n'_e : ℝ} (hle : n_e ≤ n'_e) (c e : ℝ)
    (V : FieldContSpace n'_e → Vec3 → ℝ) (σ : ℝ)
    (a : FieldContSpace n'_e) : ℝ :=
  ⨅ ψ : ElectronState (openCenteredCube n_e), perturbedStateEnergy hle c e V σ a ψ

private lemma perturbedStateEnergy_nonneg {n_e n'_e : ℝ} (hle : n_e ≤ n'_e)
    {c : ℝ} (hc : 0 ≤ c) (e : ℝ) {M_pot σ : ℝ} {V : FieldContSpace n'_e → Vec3 → ℝ}
    (hV_Icc : ∀ a x, 0 ≤ V a x ∧ V a x ≤ M_pot) (hσ : 0 ≤ σ)
    (a : FieldContSpace n'_e) (ψ : ElectronState (openCenteredCube n_e)) :
    0 ≤ perturbedStateEnergy hle c e V σ a ψ := by
  unfold perturbedStateEnergy
  exact add_nonneg
    (mul_nonneg (by linarith only [hc])
      (setIntegral_nonneg (measurableSet_openCenteredCube n_e) fun x _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (setIntegral_nonneg (measurableSet_openCenteredCube n_e) fun x _ =>
      mul_nonneg (add_nonneg (hV_Icc a x).1 hσ) (sq_nonneg _))

lemma perturbedGroundEnergyCont_nonneg {n_e n'_e : ℝ} (hle : n_e ≤ n'_e)
    {c : ℝ} (hc : 0 ≤ c) (e : ℝ) {M_pot σ : ℝ} {V : FieldContSpace n'_e → Vec3 → ℝ}
    (hV_Icc : ∀ a x, 0 ≤ V a x ∧ V a x ≤ M_pot) (hσ : 0 ≤ σ)
    (a : FieldContSpace n'_e) :
    0 ≤ perturbedGroundEnergyCont hle c e V σ a :=
  Real.iInf_nonneg fun ψ => perturbedStateEnergy_nonneg hle hc e hV_Icc hσ a ψ

private lemma electronState_to_dirichletBoxDom {n_e : ℝ}
    (ψ : ElectronState (openCenteredCube n_e)) :
    let hval : MemLp ψ.val 2 volume := by simpa only [Measure.restrict_univ] using ψ.hasWeakGrad.1
    hval.toLp ψ.val ∈ dirichletBoxDom n_e ∧
    ‖hval.toLp ψ.val‖ = 1 := by
  intro hval
  have hgrad : MemLp ψ.grad 2 volume := by simpa only [Measure.restrict_univ] using ψ.hasWeakGrad.2.1
  refine ⟨⟨?_, hgrad.toLp ψ.grad, ?_⟩, ?_⟩
  · filter_upwards [hval.coeFn_toLp] with x hx hxc
    rw [hx]; exact ψ.vanish_outside x hxc
  · exact ψ.hasWeakGrad.congr_ae (Measure.restrict_univ ▸ hval.coeFn_toLp.symm)
      (Measure.restrict_univ ▸ hgrad.coeFn_toLp.symm)
  · have hsq : ‖hval.toLp ψ.val‖ ^ 2 = 1 := by
      rw [DirectIntegral.norm_sq_eq_integral]
      have h1 : ∫ x, ‖(hval.toLp ψ.val : Vec3 → ℂ) x‖ ^ 2 ∂volume = ∫ x, ‖ψ.val x‖ ^ 2 ∂volume :=
        integral_congr_ae (hval.coeFn_toLp.mono fun _ hx => by dsimp only; rw [hx])
      rw [h1, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := openCenteredCube n_e)
        fun x hx => by rw [ψ.vanish_outside x hx, norm_zero, zero_pow two_ne_zero],
        ψ.norm_sq_eq_one]
    nlinarith only [hsq, norm_nonneg (hval.toLp ψ.val)]

private lemma perturbedStateEnergy_eq_evalForm {n_e n'_e : ℝ} (hn : 0 < n_e) (hle : n_e ≤ n'_e)
    {c : ℝ} (hc : 0 < c) (e : ℝ)
    {M_pot σ : ℝ} {V : FieldContSpace n'_e → Vec3 → ℝ}
    (hV_c : Continuous (fun p : FieldContSpace n'_e × Vec3 => V p.1 p.2))
    (hV_Icc : ∀ a x, 0 ≤ V a x ∧ V a x ≤ M_pot)
    (hσ : 0 < σ) (a : FieldContSpace n'_e)
    (ψ : ElectronState (openCenteredCube n_e)) :
    let hval : MemLp ψ.val 2 volume := by simpa only [Measure.restrict_univ] using ψ.hasWeakGrad.1
    let uDom : dirichletBoxDom n_e := ⟨hval.toLp ψ.val, (electronState_to_dirichletBoxDom ψ).1⟩
    perturbedStateEnergy hle c e V σ a ψ =
      (perturbedBoxForm hle c hc.le e V hV_c hV_Icc hσ.le a).eval uDom := by
  intro hval uDom
  have hgrad : MemLp ψ.grad 2 volume := by simpa only [Measure.restrict_univ] using ψ.hasWeakGrad.2.1
  have hwg_eq : dirichletWeakGrad uDom = hgrad.toLp ψ.grad :=
    dirichletWeakGrad_eq_of_hasWeakGrad uDom (hgrad.toLp ψ.grad)
      (ψ.hasWeakGrad.congr_ae (Measure.restrict_univ ▸ hval.coeFn_toLp.symm)
        (Measure.restrict_univ ▸ hgrad.coeFn_toLp.symm))
  rw [perturbedBoxForm_eval, DirectIntegral.norm_sq_eq_integral]
  unfold perturbedStateEnergy
  have hkin : ∫ x in openCenteredCube n_e,
        magGradSq (fun y => e • fieldContExt (restrictFieldCont hle a) y) ψ.val ψ.grad x =
      ∫ x, ‖(dirichletCovDeriv e (restrictFieldCont hle a) uDom : Vec3 → Vec3C) x‖ ^ 2 ∂volume := by
    have hae_grad0 : ∀ᵐ x ∂volume, x ∉ openCenteredCube n_e → ψ.grad x = 0 := by
      have hvan_open : ∀ᵐ x ∂volume, x ∉ closedCenteredCube n_e → ψ.grad x = 0 := by
        have hopen_c : IsOpen (closedCenteredCube n_e)ᶜ := (isCompact_closedCenteredCube n_e).isClosed.isOpen_compl
        have hwg_c : HasWeakGradOn (closedCenteredCube n_e)ᶜ (fun _ : Vec3 => (0 : ℂ)) ψ.grad := by
          have hsub : HasWeakGradOn (closedCenteredCube n_e)ᶜ ψ.val ψ.grad := by
            refine ⟨ψ.hasWeakGrad.1.mono_measure (Measure.restrict_mono (Set.subset_univ _) le_rfl),
              ψ.hasWeakGrad.2.1.mono_measure (Measure.restrict_mono (Set.subset_univ _) le_rfl),
              fun φ hcd hcs hts i => ?_⟩
            have h1 := ψ.hasWeakGrad.2.2 φ hcd hcs (Set.subset_univ _) i
            have hL : ∫ x in (closedCenteredCube n_e)ᶜ, (fderiv ℝ φ x (stdBasis i) : ℂ) * ψ.val x =
                ∫ x in Set.univ, (fderiv ℝ φ x (stdBasis i) : ℂ) * ψ.val x := by
              rw [Measure.restrict_univ]
              refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
              have hφ0 : φ =ᶠ[𝓝 x] 0 := by
                have hnot : x ∉ tsupport φ := fun h => hx (hts h)
                rw [notMem_tsupport_iff_eventuallyEq] at hnot
                exact hnot
              rw [hφ0.fderiv_eq]; simp
            have hR : ∫ x in (closedCenteredCube n_e)ᶜ, (φ x : ℂ) * ψ.grad x i =
                ∫ x in Set.univ, (φ x : ℂ) * ψ.grad x i := by
              rw [Measure.restrict_univ]
              refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
              have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hts h)
              simp [hφ0]
            rw [hL, hR]; exact h1
          refine hsub.congr_ae ?_ EventuallyEq.rfl
          rw [Filter.EventuallyEq, ae_restrict_iff' hopen_c.measurableSet]
          exact Eventually.of_forall fun x hx => ψ.vanish_outside x fun hmem =>
            hx (openCenteredCube_subset_closedCenteredCube n_e hmem)
        have heq_c := hwg_c.unique_ae hopen_c (HasWeakGradOn.zero (closedCenteredCube n_e)ᶜ)
        rw [Filter.EventuallyEq, ae_restrict_iff' hopen_c.measurableSet] at heq_c
        exact heq_c
      have hbdry : ∀ᵐ x ∂volume, x ∉ closedCenteredCube n_e \ openCenteredCube n_e := by
        rw [ae_iff]; simp only [not_not]
        exact volume_closedCenteredCube_sdiff_openCenteredCube hn
      filter_upwards [hvan_open, hbdry] with x hx hnb hnotop
      exact hx fun hcl => hnb ⟨hcl, hnotop⟩
    have hpt : (fun x : Vec3 => ‖(dirichletCovDeriv e (restrictFieldCont hle a) uDom : Vec3 → Vec3C) x‖ ^ 2) =ᵐ[volume]
        fun x => magGradSq (fun y => e • fieldContExt (restrictFieldCont hle a) y) ψ.val ψ.grad x := by
      have hcov_ae : (dirichletCovDeriv e (restrictFieldCont hle a) uDom : Vec3 → Vec3C) =ᵐ[volume]
          fun x => WithLp.toLp 2 fun μ : Fin 3 =>
            ψ.grad x μ + Complex.I * ((e * fieldContExt (restrictFieldCont hle a) x μ : ℝ) : ℂ) * ψ.val x := by
        unfold dirichletCovDeriv
        rw [hwg_eq]
        filter_upwards [Lp.coeFn_add (hgrad.toLp ψ.grad) (magPotentialMul e (restrictFieldCont hle a) uDom.1),
          hgrad.coeFn_toLp, hval.coeFn_toLp,
          magPotentialMul_coeFn_b e (restrictFieldCont hle a) uDom.1] with x hadd hg hv hm
        rw [hadd, Pi.add_apply, hg, hm]
        ext μ
        rw [PiLp.add_apply]
        change ψ.grad x μ + Complex.I * ((e * fieldContExt (restrictFieldCont hle a) x μ : ℝ) : ℂ) *
            (hval.toLp ψ.val : Vec3 → ℂ) x = _
        rw [hv]
      filter_upwards [hcov_ae] with x hx
      rw [hx, EuclideanSpace.norm_sq_eq]
      unfold magGradSq
      refine Finset.sum_congr rfl fun μ _ => rfl
    rw [integral_congr_ae hpt]
    refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
    filter_upwards [hae_grad0] with x hxg hxnot
    unfold magGradSq
    exact Finset.sum_eq_zero fun μ _ => by
      rw [hxg hxnot, ψ.vanish_outside x hxnot]; simp
  have hpot : ∫ x in openCenteredCube n_e, (V a x + σ) * ‖ψ.val x‖ ^ 2 =
      ∫ x : Vec3, (V a x + σ) * ‖(uDom.1 : Vec3 → ℂ) x‖ ^ 2 ∂volume := by
    have h1 : ∫ x : Vec3, (V a x + σ) * ‖(uDom.1 : Vec3 → ℂ) x‖ ^ 2 ∂volume =
        ∫ x : Vec3, (V a x + σ) * ‖ψ.val x‖ ^ 2 ∂volume :=
      integral_congr_ae (hval.coeFn_toLp.mono fun _ hx => by dsimp only; rw [hx])
    rw [h1]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [ψ.vanish_outside x hx, norm_zero, zero_pow two_ne_zero, mul_zero]
  rw [hkin, hpot]

/-- Continuity of `perturbedGroundEnergyCont` on `FieldContSpace n'_e`, deduced directly from
the `(W±)` bounds on `perturbedBoxForm` (local Lipschitz property). -/
lemma continuous_perturbedGroundEnergyCont {n_e n'_e : ℝ} (hn : 0 < n_e) (hle : n_e ≤ n'_e)
    {c : ℝ} (hc : 0 < c) (e : ℝ)
    {M_pot L_pot σ : ℝ} (V : FieldContSpace n'_e → Vec3 → ℝ)
    (hV_c : Continuous (fun p : FieldContSpace n'_e × Vec3 => V p.1 p.2))
    (hV_Icc : ∀ a x, 0 ≤ V a x ∧ V a x ≤ M_pot)
    (hL_nn : 0 ≤ L_pot)
    (hV_lip : ∀ a b x, |V (a + b) x - V a x| ≤ L_pot * ‖b‖)
    (hσ : 0 < σ) :
    Continuous (perturbedGroundEnergyCont hle c e V σ) := by
  have : Nonempty (ElectronState (openCenteredCube n_e)) :=
    electronState_nonempty (isOpen_openCenteredCube n_e) (openCenteredCube_nonempty hn)
  set C_W : ℝ := (c / 2) * e ^ 2 + L_pot ^ 2 / (4 * σ)
  have hCW0 : 0 ≤ C_W := by dsimp only [C_W]; positivity
  have hW_Wpm : ∀ (a b : FieldContSpace n'_e) {δ : ℝ}, 0 < δ → δ ≤ 1 →
      (1 - δ) * perturbedGroundEnergyCont hle c e V σ a - (C_W / δ) * ‖b‖ ^ 2 ≤
        perturbedGroundEnergyCont hle c e V σ (a + b) ∧
      perturbedGroundEnergyCont hle c e V σ (a + b) ≤
        (1 + δ) * perturbedGroundEnergyCont hle c e V σ a + C_W * (1 + δ⁻¹) * ‖b‖ ^ 2 := by
    intro a b δ hδ hδ1
    have hbdd_a : BddBelow (Set.range (perturbedStateEnergy hle c e V σ a)) :=
      ⟨0, by rintro _ ⟨ψ, rfl⟩; exact perturbedStateEnergy_nonneg hle hc.le e hV_Icc hσ.le a ψ⟩
    have hbdd_ab : BddBelow (Set.range (perturbedStateEnergy hle c e V σ (a + b))) :=
      ⟨0, by rintro _ ⟨ψ, rfl⟩; exact perturbedStateEnergy_nonneg hle hc.le e hV_Icc hσ.le (a + b) ψ⟩
    have hstate : ∀ ψ : ElectronState (openCenteredCube n_e),
        (1 - δ) * perturbedStateEnergy hle c e V σ a ψ - (C_W / δ) * ‖b‖ ^ 2 ≤
          perturbedStateEnergy hle c e V σ (a + b) ψ ∧
        perturbedStateEnergy hle c e V σ (a + b) ψ ≤
          (1 + δ) * perturbedStateEnergy hle c e V σ a ψ + C_W * (1 + δ⁻¹) * ‖b‖ ^ 2 := fun ψ => by
      have hval : MemLp ψ.val 2 volume := by simpa only [Measure.restrict_univ] using ψ.hasWeakGrad.1
      let uDom : dirichletBoxDom n_e := ⟨hval.toLp ψ.val, (electronState_to_dirichletBoxDom ψ).1⟩
      have hu1 : ‖uDom.1‖ = 1 := (electronState_to_dirichletBoxDom ψ).2
      have hw := perturbedBoxForm_Wpm hle hc e V hV_c hV_Icc hL_nn hV_lip hσ a b hδ hδ1 uDom
      dsimp only at hw
      rw [hu1, one_pow, mul_one, mul_one] at hw
      rw [perturbedStateEnergy_eq_evalForm hn hle hc e hV_c hV_Icc hσ a ψ,
        perturbedStateEnergy_eq_evalForm hn hle hc e hV_c hV_Icc hσ (a + b) ψ]
      exact hw
    constructor
    · refine le_ciInf fun ψ => ?_
      have h1 := ciInf_le hbdd_a ψ
      change perturbedGroundEnergyCont hle c e V σ a ≤ perturbedStateEnergy hle c e V σ a ψ at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith only [hδ1] : 0 ≤ 1 - δ)
      linarith only [h2, (hstate ψ).1]
    · suffices hsub : (perturbedGroundEnergyCont hle c e V σ (a + b) - C_W * (1 + δ⁻¹) * ‖b‖ ^ 2) / (1 + δ) ≤
          perturbedGroundEnergyCont hle c e V σ a by
        have h1d : 0 < 1 + δ := by linarith only [hδ]
        have hm := (div_le_iff₀ h1d).1 hsub
        linarith only [hm]
      refine le_ciInf fun ψ => ?_
      have h1d : 0 < 1 + δ := by linarith only [hδ]
      rw [div_le_iff₀ h1d]
      have h1 := ciInf_le hbdd_ab ψ
      change perturbedGroundEnergyCont hle c e V σ (a + b) ≤
        perturbedStateEnergy hle c e V σ (a + b) ψ at h1
      linarith only [h1, (hstate ψ).2]
  rw [Metric.continuous_iff]
  intro a ε hε
  set L_a : ℝ := perturbedGroundEnergyCont hle c e V σ a + 2 * C_W + 1
  have hLa0 : 0 < L_a := by
    have hnn := perturbedGroundEnergyCont_nonneg hle hc.le e hV_Icc hσ.le a
    dsimp only [L_a]; linarith only [hnn, hCW0]
  refine ⟨min 1 (ε / L_a), lt_min zero_lt_one (div_pos hε hLa0), fun a' ha' => ?_⟩
  rw [dist_eq_norm] at ha'
  set b : FieldContSpace n'_e := a' - a
  have ha'_eq : a' = a + b := by dsimp only [b]; abel
  rw [Real.dist_eq, ha'_eq]
  by_cases hb0 : ‖b‖ = 0
  · rw [norm_eq_zero.1 hb0, add_zero, sub_self, abs_zero]; exact hε
  · have hb_pos : 0 < ‖b‖ := lt_of_le_of_ne (norm_nonneg b) (Ne.symm hb0)
    have hb_le1 : ‖b‖ ≤ 1 := (lt_of_lt_of_le ha' (min_le_left _ _)).le
    have hb_lt : ‖b‖ < ε / L_a := lt_of_lt_of_le ha' (min_le_right _ _)
    obtain ⟨hlo, hhi⟩ := hW_Wpm a b hb_pos hb_le1
    have hdiv1 : (C_W / ‖b‖) * ‖b‖ ^ 2 = C_W * ‖b‖ := by field_simp [hb_pos.ne']
    have hdiv2 : C_W * (1 + ‖b‖⁻¹) * ‖b‖ ^ 2 = C_W * (‖b‖ + 1) * ‖b‖ := by
      calc C_W * (1 + ‖b‖⁻¹) * ‖b‖ ^ 2
          = C_W * ‖b‖ ^ 2 + C_W * (‖b‖⁻¹ * ‖b‖) * ‖b‖ := by ring
        _ = C_W * (‖b‖ + 1) * ‖b‖ := by rw [inv_mul_cancel₀ hb_pos.ne']; ring
    rw [hdiv1] at hlo
    rw [hdiv2] at hhi
    have hCb : C_W * (‖b‖ + 1) * ‖b‖ ≤ 2 * C_W * ‖b‖ := by
      have h1 : C_W * (‖b‖ + 1) ≤ 2 * C_W := by nlinarith only [hCW0, hb_le1]
      exact mul_le_mul_of_nonneg_right h1 hb_pos.le
    have habs : |perturbedGroundEnergyCont hle c e V σ (a + b) -
        perturbedGroundEnergyCont hle c e V σ a| ≤ L_a * ‖b‖ := by
      refine abs_le.2 ⟨?_, ?_⟩
      · have hCWb : 0 ≤ C_W * ‖b‖ := mul_nonneg hCW0 hb_pos.le
        dsimp only [L_a]; nlinarith only [hlo, hCWb, hb_pos]
      · dsimp only [L_a]; nlinarith only [hhi, hCb, hb_pos]
    exact lt_of_le_of_lt habs ((lt_div_iff₀' hLa0).1 hb_lt)

/-- Fiberwise lower bound `perturbedGroundEnergyCont a * ‖u‖² ≤ Ẽ.evalForm a u` for every
`a : FieldContSpace n'_e` and `u : FormH (perturbedBoxCoupling ...)`. -/
theorem perturbedGroundEnergyCont_mul_norm_sq_le_coupling {n_e n'_e : ℝ} (hn : 0 < n_e) (hle : n_e ≤ n'_e)
    {c : ℝ} (hc : 0 < c) (e : ℝ)
    {M_pot L_pot σ : ℝ} (V : FieldContSpace n'_e → Vec3 → ℝ)
    (hV_c : Continuous (fun p : FieldContSpace n'_e × Vec3 => V p.1 p.2))
    (hV_Icc : ∀ a x, 0 ≤ V a x ∧ V a x ≤ M_pot)
    (hL_nn : 0 ≤ L_pot)
    (hV_lip : ∀ a b x, |V (a + b) x - V a x| ≤ L_pot * ‖b‖)
    (hσ : 0 < σ)
    (a : FieldContSpace n'_e)
    (u : FormH (perturbedBoxCoupling hle hc e V hV_c hV_Icc hL_nn hV_lip hσ)) :
    perturbedGroundEnergyCont hle c e V σ a *
        ‖formToHilbert (perturbedBoxCoupling hle hc e V hV_c hV_Icc hL_nn hV_lip hσ) u‖ ^ 2 ≤
      (perturbedBoxCoupling hle hc e V hV_c hV_Icc hL_nn hV_lip hσ).evalForm a u := by
  classical
  let E := perturbedBoxCoupling hle hc e V hV_c hV_Icc hL_nn hV_lip hσ
  let U := openCenteredCube n_e
  let r : ℝ := ‖formToHilbert E u‖
  change perturbedGroundEnergyCont hle c e V σ a * r ^ 2 ≤ E.evalForm a u
  by_cases hr : r = 0
  · rw [hr, zero_pow two_ne_zero, mul_zero]
    exact E.evalForm_nonneg a u
  · have hr_pos : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr)
    let sc : ℂ := ((r⁻¹ : ℝ) : ℂ)
    let v : FormH E := sc • u
    let vDom : dirichletBoxDom n_e := v.val
    have hv_norm : ‖formToHilbert E v‖ = 1 := by
      change ‖sc • formToHilbert E u‖ = 1
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le)]
      exact inv_mul_cancel₀ hr_pos.ne'
    let val : Vec3 → ℂ := fun x => if x ∈ U then (vDom.1 : Vec3 → ℂ) x else 0
    let grad : Vec3 → Vec3C := (dirichletWeakGrad vDom : Vec3 → Vec3C)
    have hval_ae : (vDom.1 : Vec3 → ℂ) =ᵐ[volume] val := by
      filter_upwards [vDom.2.1] with x hx
      dsimp only [val]
      split_ifs with hxu
      · rfl
      · exact hx hxu
    have hwg_val : HasWeakGradOn Set.univ val grad :=
      (dirichletWeakGrad_spec vDom).congr_ae (Measure.restrict_univ ▸ hval_ae) EventuallyEq.rfl
    have hnorm_U : ∫ x in U, ‖val x‖ ^ 2 ∂volume = 1 := by
      have h1 : ∫ x in U, ‖val x‖ ^ 2 ∂volume = ∫ x, ‖val x‖ ^ 2 ∂volume :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by dsimp only [val]; simp [hx]
      have h2 : ∫ x, ‖val x‖ ^ 2 ∂volume = ∫ x, ‖(vDom.1 : Vec3 → ℂ) x‖ ^ 2 ∂volume :=
        integral_congr_ae (hval_ae.symm.mono fun _ hx => congrArg (‖·‖ ^ 2) hx)
      rw [h1, h2, ← DirectIntegral.norm_sq_eq_integral]
      change ‖formToHilbert E v‖ ^ 2 = 1
      rw [hv_norm, one_pow]
    let ψ : ElectronState U :=
      { val := val
        grad := grad
        hasWeakGrad := hwg_val
        vanish_outside := fun x hx => by simp [val, hx]
        norm_sq_eq_one := hnorm_U }
    have hbdd : BddBelow (Set.range (perturbedStateEnergy hle c e V σ a)) :=
      ⟨0, by rintro _ ⟨φ, rfl⟩; exact perturbedStateEnergy_nonneg hle hc.le e hV_Icc hσ.le a φ⟩
    have hW_le_v : perturbedGroundEnergyCont hle c e V σ a ≤ E.evalForm a v := by
      have hinf_le : perturbedGroundEnergyCont hle c e V σ a ≤
          perturbedStateEnergy hle c e V σ a ψ := ciInf_le hbdd ψ
      have hval_mem : MemLp ψ.val 2 volume := by simpa only [Measure.restrict_univ] using ψ.hasWeakGrad.1
      have htoLp_eq : hval_mem.toLp ψ.val = vDom.1 := by
        apply Lp.ext
        exact hval_mem.coeFn_toLp.trans hval_ae.symm
      have huDom_eq : (⟨hval_mem.toLp ψ.val, (electronState_to_dirichletBoxDom ψ).1⟩ : dirichletBoxDom n_e) =
          vDom := Subtype.ext htoLp_eq
      have heq_v := perturbedStateEnergy_eq_evalForm hn hle hc e hV_c hV_Icc hσ a ψ
      dsimp only at heq_v
      rw [huDom_eq] at heq_v
      exact hinf_le.trans_eq heq_v
    have hv_scale : E.evalForm a v = r⁻¹ ^ 2 * E.evalForm a u := by
      dsimp only [v]
      rw [E.evalForm_smul]
      congr 1
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le)]
    rw [hv_scale] at hW_le_v
    have hmul := mul_le_mul_of_nonneg_right hW_le_v (sq_nonneg r)
    have hcancel : r⁻¹ ^ 2 * E.evalForm a u * r ^ 2 = E.evalForm a u := by
      field_simp [hr_pos.ne']
    rw [hcancel] at hmul
    exact hmul

/-- Quadratic sinc upper bound on `perturbedGroundEnergyCont` along `torusPhysFieldCont`. -/
lemma perturbedGroundEnergyCont_quad_bound {n_e n'_e : ℝ} (hn : 0 < n_e) (hle : n_e ≤ n'_e)
    {c : ℝ} (hc : 0 ≤ c) (e : ℝ)
    {M_pot σ : ℝ} (V : FieldContSpace n'_e → Vec3 → ℝ)
    (hV_c : Continuous (fun p : FieldContSpace n'_e × Vec3 => V p.1 p.2))
    (hV_Icc : ∀ a x, 0 ≤ V a x ∧ V a x ≤ M_pot) (hσ : 0 ≤ σ)
    (L : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ q : EuclideanSpace ℝ (SincIdx L),
      perturbedGroundEnergyCont hle c e V σ (torusPhysFieldCont L n'_e halfVec q.ofLp) ≤
        A + B * ‖q‖ ^ 2 := by
  have hM0 : 0 ≤ M_pot := (hV_Icc 0 0).1.trans (hV_Icc 0 0).2
  have hU_open : IsOpen (openCenteredCube n_e) := isOpen_openCenteredCube n_e
  have hU_ne : (openCenteredCube n_e).Nonempty := openCenteredCube_nonempty hn
  obtain ⟨A₀, B, hA₀, hB0, hAB⟩ := electronGroundEnergy_quad_bound hU_open hU_ne hc e L halfVec
  refine ⟨A₀ + (M_pot + σ), B, by linarith only [hA₀, hM0, hσ], hB0, fun q => ?_⟩
  have : Nonempty (ElectronState (openCenteredCube n_e)) := electronState_nonempty hU_open hU_ne
  have hbdd_p : BddBelow (Set.range (perturbedStateEnergy hle c e V σ
      (torusPhysFieldCont L n'_e halfVec q.ofLp))) :=
    ⟨0, by rintro _ ⟨ψ, rfl⟩; exact perturbedStateEnergy_nonneg hle hc e hV_Icc hσ _ ψ⟩
  suffices hle_e : perturbedGroundEnergyCont hle c e V σ (torusPhysFieldCont L n'_e halfVec q.ofLp) ≤
      electronGroundEnergy (openCenteredCube n_e) c e L halfVec q + (M_pot + σ) by
    linarith only [hle_e, hAB q]
  suffices hsub : perturbedGroundEnergyCont hle c e V σ (torusPhysFieldCont L n'_e halfVec q.ofLp) -
        (M_pot + σ) ≤ electronGroundEnergy (openCenteredCube n_e) c e L halfVec q by
    linarith only [hsub]
  refine le_ciInf fun ψ => ?_
  have h1 := ciInf_le hbdd_p ψ
  change perturbedGroundEnergyCont hle c e V σ (torusPhysFieldCont L n'_e halfVec q.ofLp) ≤
    perturbedStateEnergy hle c e V σ (torusPhysFieldCont L n'_e halfVec q.ofLp) ψ at h1
  have hkin_eq : (c / 2) * ∫ x in openCenteredCube n_e,
        magGradSq (fun y => e • fieldContExt (restrictFieldCont hle (torusPhysFieldCont L n'_e halfVec q.ofLp)) y)
          ψ.val ψ.grad x =
      electronEnergy (openCenteredCube n_e) c e L halfVec q ψ := by
    unfold electronEnergy
    congr 1
    refine setIntegral_congr_fun (measurableSet_openCenteredCube n_e) fun x hx => ?_
    have hcl : x ∈ closedCenteredCube n_e := openCenteredCube_subset_closedCenteredCube n_e hx
    unfold magGradSq
    dsimp only
    rw [restrictFieldCont_torusPhysFieldCont, fieldContExt_of_mem _ hcl]
    rfl
  have hwg1 : MemLp ψ.val 2 volume := by simpa only [Measure.restrict_univ] using ψ.hasWeakGrad.1
  have hdom : IntegrableOn (fun x : Vec3 => (M_pot + σ) * ‖ψ.val x‖ ^ 2) (openCenteredCube n_e) volume :=
    (hwg1.norm.integrable_sq.const_mul _).mono_measure Measure.restrict_le_self
  have hpot_int : IntegrableOn (fun x : Vec3 =>
      (V (torusPhysFieldCont L n'_e halfVec q.ofLp) x + σ) * ‖ψ.val x‖ ^ 2)
      (openCenteredCube n_e) volume := by
    refine hdom.mono' (((continuous_uncurry_right_b hV_c _).add continuous_const).aestronglyMeasurable.mul
      ((hwg1.aestronglyMeasurable.mono_measure Measure.restrict_le_self).norm.pow 2))
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (add_nonneg (hV_Icc _ x).1 hσ) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (add_le_add (hV_Icc _ x).2 le_rfl) (sq_nonneg _)
  have hpot_le : ∫ x in openCenteredCube n_e,
        (V (torusPhysFieldCont L n'_e halfVec q.ofLp) x + σ) * ‖ψ.val x‖ ^ 2 ≤ M_pot + σ := by
    calc ∫ x in openCenteredCube n_e,
          (V (torusPhysFieldCont L n'_e halfVec q.ofLp) x + σ) * ‖ψ.val x‖ ^ 2
        ≤ ∫ x in openCenteredCube n_e, (M_pot + σ) * ‖ψ.val x‖ ^ 2 :=
          setIntegral_mono_on hpot_int hdom (measurableSet_openCenteredCube n_e) fun x _ =>
            mul_le_mul_of_nonneg_right (add_le_add (hV_Icc _ x).2 le_rfl) (sq_nonneg _)
      _ = (M_pot + σ) * ∫ x in openCenteredCube n_e, ‖ψ.val x‖ ^ 2 := integral_const_mul _ _
      _ = M_pot + σ := by rw [ψ.norm_sq_eq_one, mul_one]
  unfold perturbedStateEnergy at h1
  rw [hkin_eq] at h1
  linarith only [h1, hpot_le]

end PerturbedGroundEnergy

/-! ### Section 3: Continuum `bandScalarTensorState` Evaluation of `perturbedBoxCoupling` -/

section ContinuumBandScalarEval

private abbrev canonIdxB (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] : Type u :=
  ↥(exists_hilbertBasis ℂ K).choose

private abbrev canonBasisB (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] : HilbertBasis (canonIdxB K) ℂ K :=
  (exists_hilbertBasis ℂ K).choose_spec.choose

private lemma inner_prodState_b {X K : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (φ₁ φ₂ : Lp ℂ 2 μ) (v₁ v₂ : K) :
    ⟪prodState φ₁ v₁, prodState φ₂ v₂⟫_ℂ = ⟪φ₁, φ₂⟫_ℂ * ⟪v₁, v₂⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, ← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [prodState_coeFn φ₁ v₁, prodState_coeFn φ₂ v₂] with q h1 h2
  rw [h1, h2, inner_smul_left, inner_smul_right, RCLike.inner_apply]; ring

private lemma lp_coeFn_finsetSum_b {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] {α : Type*} (s : Finset α) (f : α → Lp E 2 μ) :
    ((∑ k ∈ s, f k : Lp E 2 μ) : X → E) =ᵐ[μ] fun x => ∑ k ∈ s, (f k : X → E) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero E 2 μ
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ k ∈ s, f k), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2]

private lemma inner_finsetSum_finsetSum_b {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {α : Type*} (s : Finset α) (f g : α → H) :
    ⟪∑ j ∈ s, f j, ∑ k ∈ s, g k⟫_ℂ = ∑ j ∈ s, ∑ k ∈ s, ⟪f j, g k⟫_ℂ := by
  rw [sum_inner]; exact Finset.sum_congr rfl fun j _ => inner_sum _ _ _

private lemma dGammaQExt_wisEquiv_of_mem_opDomain_b {ι ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (T : SelfAdjointOperator ℌ) (hT0 : T.toPMap.IsSemiboundedBelow 0)
    (w : (dGamma T).toPMap.domain) :
    dGammaQExt J b hb T hT0 (wisEquiv J b hb w.1) =
      ENNReal.ofReal (⟪w.1, (dGamma T).toPMap w⟫_ℂ).re := by
  unfold dGammaQExt
  have hbdd := dGamma_bddBelow_of_nonneg T hT0
  have hdom : w.1 ∈ ((dGamma T).form hbdd).domain :=
    ((dGamma T).form_hasFormCore_domain hbdd).le_domain w.2
  have hmem : (wisEquiv J b hb).symm (wisEquiv J b hb w.1) ∈ ((dGamma T).form hbdd).domain := by
    rw [LinearIsometryEquiv.symm_apply_apply]; exact hdom
  split_ifs with h
  · congr 1
    have hsub : (⟨(wisEquiv J b hb).symm (wisEquiv J b hb w.1), h⟩ :
        ((dGamma T).form hbdd).domain) = ⟨w.1, hdom⟩ :=
      Subtype.ext (LinearIsometryEquiv.symm_apply_apply _ _)
    rw [hsub]
    exact (dGamma T).form_eval_domain hbdd w
  · exact absurd hmem h

private lemma linearPMap_map_finsetSum_b {H : Type*} [AddCommGroup H] [Module ℂ H]
    (T : H →ₗ.[ℂ] H) {α : Type*} (s : Finset α) (f : α → T.domain) :
    T (∑ k ∈ s, f k) = ∑ k ∈ s, T (f k) :=
  map_sum T.toFun f s

private lemma liftConstOp_lpSmulVec_finsetSum_inner_re_b {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : SelfAdjointOperator H) {N' : ℕ}
    (u : Fin N' → Lp ℂ 2 (volume : Measure Vec3))
    (v : Fin N' → T.toPMap.domain)
    (hdom : (∑ k : Fin N', lpSmulVec (u k) (v k).1) ∈ (liftConstOp 3 T).toPMap.domain) :
    (∑ j : Fin N', ∑ k : Fin N', (⟪u j, u k⟫_ℂ * ⟪(v j).1, T.toPMap (v k)⟫_ℂ).re) =
      (⟪∑ k : Fin N', lpSmulVec (u k) (v k).1,
        (liftConstOp 3 T).toPMap ⟨∑ k : Fin N', lpSmulVec (u k) (v k).1, hdom⟩⟫_ℂ).re := by
  have hlift_sum : (liftConstOp 3 T).toPMap ⟨∑ k : Fin N', lpSmulVec (u k) (v k).1, hdom⟩ =
      ∑ k : Fin N', lpSmulVec (u k) (T.toPMap (v k)) := by
    have hsub : (⟨∑ k : Fin N', lpSmulVec (u k) (v k).1, hdom⟩ : (liftConstOp 3 T).toPMap.domain) =
        ∑ k : Fin N', ⟨lpSmulVec (u k) (v k).1, (liftConstOp_apply_lpSmulVec T (u k) (v k)).1⟩ := by
      apply Subtype.ext
      exact (AddSubmonoidClass.coe_finsetSum (fun k : Fin N' =>
        (⟨lpSmulVec (u k) (v k).1,
          (liftConstOp_apply_lpSmulVec T (u k) (v k)).1⟩ : (liftConstOp 3 T).toPMap.domain))
        Finset.univ).symm
    rw [hsub, linearPMap_map_finsetSum_b]
    exact Finset.sum_congr rfl fun k _ => (liftConstOp_apply_lpSmulVec T (u k) (v k)).2
  rw [hlift_sum, inner_finsetSum_finsetSum_b, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [inner_lpSmulVec]

private lemma dGammaTensorForm_sum_prodState_eq_b {ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (J : Conjugation ℌ) {ι : Type*} (b : HilbertBasis ι ℂ ℌ)
    (hb : ∀ m, J.toEquiv (b m) = b m)
    (T : SelfAdjointOperator ℌ) (hT0 : T.toPMap.IsSemiboundedBelow 0)
    {N' : ℕ} (uLp : Fin N' → Lp ℂ 2 (volume : Measure Vec3))
    (Fb : Fin N' → (dGamma T).toPMap.domain)
    (hdom : (∑ k : Fin N', lpSmulVec (uLp k) (Fb k).1) ∈ (liftConstOp 3 (dGamma T)).toPMap.domain) :
    let fQ : Fin N' → Lp ℂ 2 (qMeasure ι) := fun k => wisEquiv J b hb (Fb k).1
    dGammaTensorForm J b hb T hT0 (∑ k : Fin N', prodState (fQ k) (uLp k)) =
      ENNReal.ofReal (⟪∑ k : Fin N', lpSmulVec (uLp k) (Fb k).1,
        (liftConstOp 3 (dGamma T)).toPMap
          ⟨∑ k : Fin N', lpSmulVec (uLp k) (Fb k).1, hdom⟩⟫_ℂ).re := by
  intro fQ
  change ∑' α : canonIdxB (Lp ℂ 2 (volume : Measure Vec3)),
      dGammaQExt J b hb T hT0
        ((innerSL ℂ (canonBasisB (Lp ℂ 2 (volume : Measure Vec3)) α)).compLp
          (∑ k : Fin N', prodState (fQ k) (uLp k))) = _
  let eK := canonBasisB (Lp ℂ 2 (volume : Measure Vec3))
  let w : canonIdxB (Lp ℂ 2 (volume : Measure Vec3)) → (dGamma T).toPMap.domain :=
    fun α => ∑ k : Fin N', ⟪eK α, uLp k⟫_ℂ • Fb k
  have hcoord : ∀ α, (innerSL ℂ (eK α)).compLp (∑ k : Fin N', prodState (fQ k) (uLp k)) =
      wisEquiv J b hb (w α).1 := fun α => by
    have h1 : (innerSL ℂ (eK α)).compLpL 2 (qMeasure ι) (∑ k : Fin N', prodState (fQ k) (uLp k)) =
        ∑ k : Fin N', (innerSL ℂ (eK α)).compLpL 2 (qMeasure ι) (prodState (fQ k) (uLp k)) :=
      map_sum _ _ _
    change (innerSL ℂ (eK α)).compLpL 2 (qMeasure ι) (∑ k : Fin N', prodState (fQ k) (uLp k)) = _
    rw [h1]
    have h2 : ∀ k : Fin N',
        (innerSL ℂ (eK α)).compLpL 2 (qMeasure ι) (prodState (fQ k) (uLp k)) =
          ⟪eK α, uLp k⟫_ℂ • fQ k := fun k => by
      apply Lp.ext
      change (((innerSL ℂ (eK α)).compLp (prodState (fQ k) (uLp k)) : (ι → ℝ) → ℂ)) =ᵐ[qMeasure ι] _
      filter_upwards [(innerSL ℂ (eK α)).coeFn_compLp (prodState (fQ k) (uLp k)),
        prodState_coeFn (fQ k) (uLp k), Lp.coeFn_smul ⟪eK α, uLp k⟫_ℂ (fQ k)] with q ha hb' hc
      rw [ha, hb', hc, innerSL_apply_apply, inner_smul_right, Pi.smul_apply, smul_eq_mul, mul_comm]
    simp_rw [h2]
    have hw_coe : (w α).1 = ∑ k : Fin N', ⟪eK α, uLp k⟫_ℂ • (Fb k).1 := by
      dsimp only [w]; rw [AddSubmonoidClass.coe_finsetSum]; rfl
    rw [hw_coe, map_sum]
    exact Finset.sum_congr rfl fun k _ => (map_smul (wisEquiv J b hb) _ _).symm
  have hterm_eq : ∀ α, dGammaQExt J b hb T hT0
        ((innerSL ℂ (eK α)).compLp (∑ k : Fin N', prodState (fQ k) (uLp k))) =
      ENNReal.ofReal (⟪(w α).1, (dGamma T).toPMap (w α)⟫_ℂ).re := fun α => by
    rw [hcoord α]
    exact dGammaQExt_wisEquiv_of_mem_opDomain_b J b hb T hT0 (w α)
  rw [tsum_congr hterm_eq]
  have hparseval : ∀ j k : Fin N',
      HasSum (fun α : canonIdxB (Lp ℂ 2 (volume : Measure Vec3)) =>
        starRingEnd ℂ ⟪eK α, uLp j⟫_ℂ * ⟪eK α, uLp k⟫_ℂ) ⟪uLp j, uLp k⟫_ℂ := fun j k =>
    (eK.hasSum_inner_mul_inner (uLp j) (uLp k)).congr_fun fun α => by rw [inner_conj_symm]
  have hlin_dG : ∀ α, (dGamma T).toPMap (w α) =
      ∑ k : Fin N', ⟪eK α, uLp k⟫_ℂ • (dGamma T).toPMap (Fb k) := fun α => by
    dsimp only [w]
    rw [linearPMap_map_finsetSum_b]
    exact Finset.sum_congr rfl fun k _ => (dGamma T).toPMap.map_smul _ _
  have hre_expand : ∀ α, (⟪(w α).1, (dGamma T).toPMap (w α)⟫_ℂ).re =
      ∑ j : Fin N', ∑ k : Fin N',
        (starRingEnd ℂ ⟪eK α, uLp j⟫_ℂ * ⟪eK α, uLp k⟫_ℂ *
          ⟪(Fb j).1, (dGamma T).toPMap (Fb k)⟫_ℂ).re := fun α => by
    have hw_coe : (w α).1 = ∑ j : Fin N', ⟪eK α, uLp j⟫_ℂ • (Fb j).1 := by
      dsimp only [w]; rw [AddSubmonoidClass.coe_finsetSum]; rfl
    rw [hw_coe, hlin_dG α, inner_finsetSum_finsetSum_b, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => by
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [inner_smul_left, inner_smul_right]; congr 1; ring
  have hhasSum_re : HasSum (fun α => (⟪(w α).1, (dGamma T).toPMap (w α)⟫_ℂ).re)
      (∑ j : Fin N', ∑ k : Fin N', (⟪uLp j, uLp k⟫_ℂ * ⟪(Fb j).1, (dGamma T).toPMap (Fb k)⟫_ℂ).re) := by
    simp_rw [hre_expand]
    exact hasSum_sum fun j _ => hasSum_sum fun k _ =>
      Complex.reCLM.hasSum ((hparseval j k).mul_right _)
  have hnn_w : ∀ α, 0 ≤ (⟪(w α).1, (dGamma T).toPMap (w α)⟫_ℂ).re := fun α => by
    have h0 := (dGamma_isSemiboundedBelow_zero T hT0).2 (w α)
    simpa using h0
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn_w hhasSum_re.summable, hhasSum_re.tsum_eq]
  exact congrArg ENNReal.ofReal (liftConstOp_lpSmulVec_finsetSum_inner_re_b (dGamma T) uLp Fb hdom)

private lemma formToHilbert_compLp_sum_prodState_b {n_e : ℝ} {K : Type u} {ι : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (E : ElectronCoupling n_e K) {N' : ℕ} (fQ : Fin N' → Lp ℂ 2 (qMeasure ι))
    (vH : Fin N' → FormH E) :
    (formToHilbert E).compLp (∑ k : Fin N', prodState (fQ k) (vH k)) =
      ∑ k : Fin N', prodState (fQ k) (formToHilbert E (vH k)) := by
  have hlin : (formToHilbert E).compLpL 2 (qMeasure ι) (∑ k : Fin N', prodState (fQ k) (vH k)) =
      ∑ k : Fin N', (formToHilbert E).compLpL 2 (qMeasure ι) (prodState (fQ k) (vH k)) :=
    map_sum _ _ _
  change (formToHilbert E).compLpL 2 (qMeasure ι) (∑ k : Fin N', prodState (fQ k) (vH k)) = _
  rw [hlin]
  refine Finset.sum_congr rfl fun k _ => ?_
  apply Lp.ext
  change (((formToHilbert E).compLp (prodState (fQ k) (vH k)) : (ι → ℝ) → K)) =ᵐ[qMeasure ι] _
  filter_upwards [(formToHilbert E).coeFn_compLp (prodState (fQ k) (vH k)),
    prodState_coeFn (fQ k) (vH k), prodState_coeFn (fQ k) (formToHilbert E (vH k))] with q h1 h2 h3
  rw [h1, h2, h3, map_smul]

private lemma norm_sq_sum_prodState_eq_lpSmulVec_b {ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (J : Conjugation ℌ) {ι : Type*} (b : HilbertBasis ι ℂ ℌ)
    (hb : ∀ m, J.toEquiv (b m) = b m) {N' : ℕ}
    (uLp : Fin N' → Lp ℂ 2 (volume : Measure Vec3))
    (Fb : Fin N' → FockSpace ℌ) :
    ‖∑ k : Fin N', prodState (wisEquiv J b hb (Fb k)) (uLp k)‖ ^ 2 =
      ‖∑ k : Fin N', lpSmulVec (uLp k) (Fb k)‖ ^ 2 := by
  have h1 : ⟪∑ k : Fin N', prodState (wisEquiv J b hb (Fb k)) (uLp k),
        ∑ k : Fin N', prodState (wisEquiv J b hb (Fb k)) (uLp k)⟫_ℂ =
      ∑ j : Fin N', ∑ k : Fin N', ⟪uLp j, uLp k⟫_ℂ * ⟪Fb j, Fb k⟫_ℂ := by
    rw [inner_finsetSum_finsetSum_b]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
      rw [inner_prodState_b, (wisEquiv J b hb).inner_map_map, mul_comm]
  have h2 : ⟪∑ k : Fin N', lpSmulVec (uLp k) (Fb k),
        ∑ k : Fin N', lpSmulVec (uLp k) (Fb k)⟫_ℂ =
      ∑ j : Fin N', ∑ k : Fin N', ⟪uLp j, uLp k⟫_ℂ * ⟪Fb j, Fb k⟫_ℂ := by
    rw [inner_finsetSum_finsetSum_b]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => inner_lpSmulVec _ _ _ _
  have hs1 : (⟪∑ k : Fin N', prodState (wisEquiv J b hb (Fb k)) (uLp k),
        ∑ k : Fin N', prodState (wisEquiv J b hb (Fb k)) (uLp k)⟫_ℂ).re =
      ‖∑ k : Fin N', prodState (wisEquiv J b hb (Fb k)) (uLp k)‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hs2 : (⟪∑ k : Fin N', lpSmulVec (uLp k) (Fb k),
        ∑ k : Fin N', lpSmulVec (uLp k) (Fb k)⟫_ℂ).re =
      ‖∑ k : Fin N', lpSmulVec (uLp k) (Fb k)‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  exact hs1.symm.trans ((congrArg Complex.re (h1.trans h2.symm)).trans hs2)

private lemma hInfGroundEnergy_mul_norm_sq_le_ballField_b {n'_e : ℝ} (hn' : 0 < n'_e)
    {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (E : ElectronCoupling n'_e K) (hE_ne : ∃ u : E.dom, u.1 ≠ 0)
    {ι : Type*} (b : HilbertBasis ι ℂ BallFieldSpace)
    (hb : ∀ m : ι, ballFieldConj.toEquiv (b m) = b m)
    (Φ : Lp (FormH E) 2 (qMeasure ι)) :
    ENNReal.ofReal (hInfGroundEnergy (hn := hn') E) *
        ENNReal.ofReal (‖(formToHilbert E).compLp Φ‖ ^ 2) ≤
      dGammaTensorForm ballFieldConj b hb bandFreqOp bandFreqOp_isSemiboundedBelow_zero
          ((formToHilbert E).compLp Φ) +
        ∫⁻ q : QSpace ι, ENNReal.ofReal (E.evalForm
          ((bandContField b n'_e hn' : QSpace ι → FieldContSpace n'_e) q)
          ((Φ : QSpace ι → FormH E) q)) ∂qMeasure ι := by
  rw [ofReal_hInfGroundEnergy E hE_ne, hInfGroundEnergyExt_eq_ballField E b hb]
  set r : ℝ := ‖(formToHilbert E).compLp Φ‖
  by_cases hr : r = 0
  · simp [hr, r]
  · have hr_pos : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr)
    let sc : ℂ := ((r⁻¹ : ℝ) : ℂ)
    have hsc_norm : ‖sc‖ = r⁻¹ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le)]
    have hsmul : (formToHilbert E).compLp (sc • Φ) = sc • (formToHilbert E).compLp Φ :=
      map_smul ((formToHilbert E).compLpL 2 (qMeasure ι)) sc Φ
    have hnorm1 : ‖(formToHilbert E).compLp (sc • Φ)‖ = 1 := by
      rw [hsmul, norm_smul, hsc_norm]; exact inv_mul_cancel₀ hr_pos.ne'
    have hle : (⨅ (Ψ : Lp (FormH E) 2 (qMeasure ι)) (_ : ‖(formToHilbert E).compLp Ψ‖ = 1),
          (dGammaTensorForm ballFieldConj b hb bandFreqOp bandFreqOp_isSemiboundedBelow_zero
              ((formToHilbert E).compLp Ψ) +
            ∫⁻ q, ENNReal.ofReal (E.evalForm ((bandContField b n'_e hn' : QSpace ι → FieldContSpace n'_e) q)
              ((Ψ : QSpace ι → FormH E) q)) ∂qMeasure ι)) ≤
        dGammaTensorForm ballFieldConj b hb bandFreqOp bandFreqOp_isSemiboundedBelow_zero
            ((formToHilbert E).compLp (sc • Φ)) +
          ∫⁻ q, ENNReal.ofReal (E.evalForm ((bandContField b n'_e hn' : QSpace ι → FieldContSpace n'_e) q)
            ((sc • Φ : Lp (FormH E) 2 (qMeasure ι)) q)) ∂qMeasure ι :=
      iInf₂_le (sc • Φ) hnorm1
    have hsc : dGammaTensorForm ballFieldConj b hb bandFreqOp bandFreqOp_isSemiboundedBelow_zero
          ((formToHilbert E).compLp (sc • Φ)) +
        ∫⁻ q, ENNReal.ofReal (E.evalForm ((bandContField b n'_e hn' : QSpace ι → FieldContSpace n'_e) q)
          ((sc • Φ : Lp (FormH E) 2 (qMeasure ι)) q)) ∂qMeasure ι =
        ENNReal.ofReal (r⁻¹ ^ 2) *
          (dGammaTensorForm ballFieldConj b hb bandFreqOp bandFreqOp_isSemiboundedBelow_zero
            ((formToHilbert E).compLp Φ) +
          ∫⁻ q, ENNReal.ofReal (E.evalForm ((bandContField b n'_e hn' : QSpace ι → FieldContSpace n'_e) q)
            ((Φ : QSpace ι → FormH E) q)) ∂qMeasure ι) := by
      rw [hsmul, dGammaTensorForm_smul, hsc_norm, mul_add]
      congr 1
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul sc Φ] with q hq
      rw [hq, Pi.smul_apply, E.evalForm_smul, hsc_norm, ENNReal.ofReal_mul (sq_nonneg _)]
    rw [hsc] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (zero_le (a := ENNReal.ofReal (r ^ 2)))
    refine hmul.trans_eq ?_
    rw [mul_comm (ENNReal.ofReal (r⁻¹ ^ 2)), mul_assoc,
      ← ENNReal.ofReal_mul (sq_nonneg _), inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hr_pos.ne'),
      ENNReal.ofReal_one, mul_one]

private lemma integrable_bandScalarKinFiber_sq_b {n_e : ℝ} (hn : 0 < n_e) (e : ℝ) {ι : Type}
    (b : HilbertBasis ι ℂ BallFieldSpace) (hb : ∀ m, ballFieldConj.toEquiv (b m) = b m)
    (μ : Fin 3) {N' : ℕ} (ψ : Fin N' → Vec3 → ℂ)
    (hψ_cd : ∀ k, ContDiff ℝ 1 (ψ k))
    (hψ_supp : ∀ k, Function.support (ψ k) ⊆ closedCenteredCube n_e)
    (Fb : Fin N' → (dGamma bandFreqOp).toPMap.domain) :
    Integrable (fun q : QSpace ι =>
      ∫ x : Vec3, ‖bandScalarKinFiber b hb n_e hn (-e) μ ψ Fb q x‖ ^ 2 ∂volume) (qMeasure ι) := by
  let fQ : Fin N' → Lp ℂ 2 (qMeasure ι) := fun k => wisEquiv ballFieldConj b hb (Fb k).1
  have hmeas_q : AEStronglyMeasurable
      (fun q : QSpace ι => ∫ x : Vec3, ‖bandScalarKinFiber b hb n_e hn (-e) μ ψ Fb q x‖ ^ 2 ∂volume)
      (qMeasure ι) := by
    have hmeas_p : AEStronglyMeasurable
        (fun p : QSpace ι × Vec3 => ‖bandScalarKinFiber b hb n_e hn (-e) μ ψ Fb p.1 p.2‖ ^ 2)
        ((qMeasure ι).prod (volume : Measure Vec3)) := by
      unfold bandScalarKinFiber
      refine (Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin N')) fun k _ => ?_).norm.pow 2
      have hd : AEStronglyMeasurable
          (fun p : QSpace ι × Vec3 => (-Complex.I) * fderiv ℝ (ψ k) p.2 (stdBasis μ))
          ((qMeasure ι).prod (volume : Measure Vec3)) :=
        (continuous_const.mul (((hψ_cd k).continuous_fderiv (by simp)).clm_apply
          continuous_const)).aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd
      have hA : AEStronglyMeasurable
          (fun p : QSpace ι × Vec3 => ((bandExtField b n_e hn p.1 p.2 μ : ℝ) : ℂ))
          ((qMeasure ι).prod (volume : Measure Vec3)) := by
        have hswap : AEStronglyMeasurable
            (fun p : Vec3 × QSpace ι => ((bandExtField b n_e hn p.2 p.1 μ : ℝ) : ℂ))
            ((volume : Measure Vec3).prod (qMeasure ι)) :=
          (Complex.continuous_ofReal.comp
            (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) μ)).comp_aestronglyMeasurable
            (aestronglyMeasurable_bandExtField b n_e hn)
        exact hswap.comp_quasiMeasurePreserving Measure.measurePreserving_swap.quasiMeasurePreserving
      have hφm : AEStronglyMeasurable (fun p : QSpace ι × Vec3 => ψ k p.2)
          ((qMeasure ι).prod (volume : Measure Vec3)) :=
        (hψ_cd k).continuous.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd
      have hu : AEStronglyMeasurable
          (fun p : QSpace ι × Vec3 => (fQ k : QSpace ι → ℂ) p.1)
          ((qMeasure ι).prod (volume : Measure Vec3)) :=
        (Lp.aestronglyMeasurable (fQ k)).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst
      exact (hd.sub ((aestronglyMeasurable_const.mul hA).mul hφm)).mul hu
    exact hmeas_p.integral_prod_right'
  have hfin_int : ∫⁻ q : QSpace ι,
      ENNReal.ofReal (∫ x : Vec3, ‖bandScalarKinFiber b hb n_e hn (-e) μ ψ Fb q x‖ ^ 2 ∂volume)
        ∂qMeasure ι < ⊤ := by
    have hpt_bound : ∀ q : QSpace ι, ∀ x : Vec3,
        ‖bandScalarKinFiber b hb n_e hn (-e) μ ψ Fb q x‖ ^ 2 ≤
          (2 * (N' : ℝ)) * ∑ k : Fin N',
            (‖fderiv ℝ (ψ k) x (stdBasis μ)‖ ^ 2 * ‖(fQ k : QSpace ι → ℂ) q‖ ^ 2 +
              e ^ 2 * (bandExtField b n_e hn q x μ) ^ 2 * ‖ψ k x‖ ^ 2 *
                ‖(fQ k : QSpace ι → ℂ) q‖ ^ 2) := fun q x => by
      unfold bandScalarKinFiber
      have hcs : ‖∑ k : Fin N', ((-Complex.I) * fderiv ℝ (ψ k) x (stdBasis μ) -
            ((-e : ℝ) : ℂ) * ((bandExtField b n_e hn q x μ : ℝ) : ℂ) * ψ k x) *
            (fQ k : QSpace ι → ℂ) q‖ ^ 2 ≤
          (N' : ℝ) * ∑ k : Fin N',
            ‖((-Complex.I) * fderiv ℝ (ψ k) x (stdBasis μ) -
              ((-e : ℝ) : ℂ) * ((bandExtField b n_e hn q x μ : ℝ) : ℂ) * ψ k x) *
              (fQ k : QSpace ι → ℂ) q‖ ^ 2 := by
        have h1 := norm_sum_le (Finset.univ : Finset (Fin N')) fun k =>
          ((-Complex.I) * fderiv ℝ (ψ k) x (stdBasis μ) -
            ((-e : ℝ) : ℂ) * ((bandExtField b n_e hn q x μ : ℝ) : ℂ) * ψ k x) *
            (fQ k : QSpace ι → ℂ) q
        have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N')))
          (f := fun k => ‖((-Complex.I) * fderiv ℝ (ψ k) x (stdBasis μ) -
            ((-e : ℝ) : ℂ) * ((bandExtField b n_e hn q x μ : ℝ) : ℂ) * ψ k x) *
            (fQ k : QSpace ι → ℂ) q‖)
        simp only [Finset.card_univ, Fintype.card_fin] at h2
        exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
      refine hcs.trans ?_
      rw [mul_comm (2 : ℝ) (N' : ℝ), mul_assoc (N' : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N')
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [norm_mul, mul_pow]
      set a1 := (-Complex.I) * fderiv ℝ (ψ k) x (stdBasis μ)
      set a2 := ((-e : ℝ) : ℂ) * ((bandExtField b n_e hn q x μ : ℝ) : ℂ) * ψ k x
      have htri : ‖a1 - a2‖ ^ 2 ≤ 2 * ‖a1‖ ^ 2 + 2 * ‖a2‖ ^ 2 := by
        have h := norm_sub_le a1 a2
        nlinarith only [h, norm_nonneg a1, norm_nonneg a2, norm_nonneg (a1 - a2), sq_nonneg (‖a1‖ - ‖a2‖)]
      have ha1 : ‖a1‖ ^ 2 = ‖fderiv ℝ (ψ k) x (stdBasis μ)‖ ^ 2 := by
        dsimp only [a1]; rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
      have ha2 : ‖a2‖ ^ 2 = e ^ 2 * (bandExtField b n_e hn q x μ) ^ 2 * ‖ψ k x‖ ^ 2 := by
        dsimp only [a2]
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs]
      rw [ha1, ha2] at htri
      have hmul := mul_le_mul_of_nonneg_right htri (sq_nonneg ‖(fQ k : QSpace ι → ℂ) q‖)
      linarith only [hmul]
    have hstep : ∫⁻ q : QSpace ι,
          ENNReal.ofReal (∫ x : Vec3, ‖bandScalarKinFiber b hb n_e hn (-e) μ ψ Fb q x‖ ^ 2 ∂volume)
            ∂qMeasure ι ≤
        ENNReal.ofReal (2 * (N' : ℝ)) * ∑ k : Fin N',
          (∫⁻ q : QSpace ι, ENNReal.ofReal ((∫ x, ‖fderiv ℝ (ψ k) x (stdBasis μ)‖ ^ 2 ∂volume) *
              ‖(fQ k : QSpace ι → ℂ) q‖ ^ 2) ∂qMeasure ι +
            ∫⁻ x : Vec3, ENNReal.ofReal (e ^ 2 * ‖ψ k x‖ ^ 2) *
              (∫⁻ q : QSpace ι, ENNReal.ofReal ((bandExtField b n_e hn q x μ) ^ 2 *
                ‖(fQ k : QSpace ι → ℂ) q‖ ^ 2) ∂qMeasure ι) ∂volume) := by
      have hinner_le : ∀ q : QSpace ι,
          ENNReal.ofReal (∫ x : Vec3, ‖bandScalarKinFiber b hb n_e hn (-e) μ ψ Fb q x‖ ^ 2 ∂volume) ≤
            ENNReal.ofReal (2 * (N' : ℝ)) * ∑ k : Fin N',
              (ENNReal.ofReal ((∫ x, ‖fderiv ℝ (ψ k) x (stdBasis μ)‖ ^ 2 ∂volume) *
                  ‖(fQ k : QSpace ι → ℂ) q‖ ^ 2) +
                ∫⁻ x : Vec3, ENNReal.ofReal (e ^ 2 * ‖ψ k x‖ ^ 2) *
                  ENNReal.ofReal ((bandExtField b n_e hn q x μ) ^ 2 *
                    ‖(fQ k : QSpace ι → ℂ) q‖ ^ 2) ∂volume) := fun q => by
        have h1 : ENNReal.ofReal (∫ x : Vec3, ‖bandScalarKinFiber b hb n_e hn (-e) μ ψ Fb q x‖ ^ 2 ∂volume) ≤
            ∫⁻ x : Vec3, ENNReal.ofReal (‖bandScalarKinFiber b hb n_e hn (-e) μ ψ Fb q x‖ ^ 2) ∂volume := by
          by_cases hi : Integrable (fun x : Vec3 => ‖bandScalarKinFiber b hb n_e hn (-e) μ ψ Fb q x‖ ^ 2) volume
          · rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)]
          · rw [integral_undef hi, ENNReal.ofReal_zero]; exact bot_le
        refine h1.trans ((lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hpt_bound q x)).trans ?_)
        have hrew : ∀ x : Vec3,
            ENNReal.ofReal ((2 * (N' : ℝ)) * ∑ k : Fin N',
              (‖fderiv ℝ (ψ k) x (stdBasis μ)‖ ^ 2 * ‖(fQ k : QSpace ι → ℂ) q‖ ^ 2 +
                e ^ 2 * (bandExtField b n_e hn q x μ) ^ 2 * ‖ψ k x‖ ^ 2 *
                  ‖(fQ k : QSpace ι → ℂ) q‖ ^ 2)) =
            ENNReal.ofReal (2 * (N' : ℝ)) * ∑ k : Fin N',
              (ENNReal.ofReal (‖fderiv ℝ (ψ k) x (stdBasis μ)‖ ^ 2 * ‖(fQ k : QSpace ι → ℂ) q‖ ^ 2) +
                ENNReal.ofReal (e ^ 2 * ‖ψ k x‖ ^ 2) *
                  ENNReal.ofReal ((bandExtField b n_e hn q x μ) ^ 2 *
                    ‖(fQ k : QSpace ι → ℂ) q‖ ^ 2)) := fun x => by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
          congr 1; refine Finset.sum_congr rfl fun k _ => ?_
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
        simp_rw [hrew]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine mul_le_mul_of_nonneg_left ?_ bot_le
        have h1m : ∀ k : Fin N', AEMeasurable (fun x : Vec3 =>
            ENNReal.ofReal (‖fderiv ℝ (ψ k) x (stdBasis μ)‖ ^ 2 * ‖(fQ k : QSpace ι → ℂ) q‖ ^ 2)) volume := fun k =>
          ((((((hψ_cd k).continuous_fderiv (by simp)).clm_apply continuous_const).norm.pow 2).mul
            continuous_const).aemeasurable).ennreal_ofReal
        have hA_q : AEStronglyMeasurable (fun x : Vec3 => bandExtField b n_e hn q x μ) volume := by
          unfold bandExtField
          have hcont : Continuous (fun y : Vec3 =>
              ((bandContField b n_e hn : QSpace ι → C(closedCenteredCube n_e, Vec3)) q
                (clampCube n_e hn y)) μ) :=
            (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) μ).comp
              (((bandContField b n_e hn : QSpace ι → C(closedCenteredCube n_e, Vec3)) q).continuous.comp
                (continuous_clampCube n_e hn))
          have hind : (fun x : Vec3 =>
              Set.indicator (closedCenteredCube n_e)
                (fun y => (bandContField b n_e hn : QSpace ι → C(closedCenteredCube n_e, Vec3)) q
                  (clampCube n_e hn y)) x μ) =
              Set.indicator (closedCenteredCube n_e)
                (fun y => ((bandContField b n_e hn : QSpace ι → C(closedCenteredCube n_e, Vec3)) q
                  (clampCube n_e hn y)) μ) := by
            ext x; unfold Set.indicator; split_ifs <;> simp
          rw [hind]
          exact hcont.aestronglyMeasurable.indicator (measurableSet_closedCenteredCube n_e)
        have hsum_x : ∀ k : Fin N', AEMeasurable (fun x : Vec3 =>
            ENNReal.ofReal (‖fderiv ℝ (ψ k) x (stdBasis μ)‖ ^ 2 * ‖(fQ k : QSpace ι → ℂ) q‖ ^ 2) +
              ENNReal.ofReal (e ^ 2 * ‖ψ k x‖ ^ 2) *
                ENNReal.ofReal ((bandExtField b n_e hn q x μ) ^ 2 *
                  ‖(fQ k : QSpace ι → ℂ) q‖ ^ 2)) volume := fun k =>
          (h1m k).add
            ((((continuous_const.mul ((hψ_cd k).continuous.norm.pow 2)).aemeasurable).ennreal_ofReal).mul
              (((hA_q.pow 2).mul_const _).aemeasurable.ennreal_ofReal))
        rw [lintegral_finsetSum' _ fun k _ => hsum_x k]
        refine Finset.sum_le_sum fun k _ => ?_
        rw [lintegral_add_left' (h1m k)]
        refine add_le_add ?_ le_rfl
        have hd_int : Integrable (fun x : Vec3 => ‖fderiv ℝ (ψ k) x (stdBasis μ)‖ ^ 2) volume := by
          have hcs := HasCompactSupport.of_support_subset_isCompact (isCompact_closedCenteredCube n_e) (hψ_supp k)
          have hcd : Continuous (fun x : Vec3 => ‖fderiv ℝ (ψ k) x (stdBasis μ)‖ ^ 2) :=
            (((hψ_cd k).continuous_fderiv (by simp)).clm_apply continuous_const).norm.pow 2
          have hcs2 : HasCompactSupport (fun x : Vec3 => ‖fderiv ℝ (ψ k) x (stdBasis μ)‖ ^ 2) :=
            ((hcs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec3 →L[ℝ] ℂ => ‖L (stdBasis μ)‖ ^ 2) (by simp))
          exact hcd.integrable_of_hasCompactSupport hcs2
        rw [← ofReal_integral_eq_lintegral_ofReal (hd_int.mul_const _)
          (Eventually.of_forall fun _ => by positivity), integral_mul_const]
      refine (lintegral_mono hinner_le).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine mul_le_mul_of_nonneg_left ?_ bot_le
      have hm_prod : ∀ k : Fin N', AEMeasurable (fun p : Vec3 × QSpace ι =>
          ENNReal.ofReal (e ^ 2 * ‖ψ k p.1‖ ^ 2) *
            ENNReal.ofReal ((bandExtField b n_e hn p.2 p.1 μ) ^ 2 *
              ‖(fQ k : QSpace ι → ℂ) p.2‖ ^ 2)) ((volume : Measure Vec3).prod (qMeasure ι)) := fun k => by
        have hA : AEStronglyMeasurable (fun p : Vec3 × QSpace ι => bandExtField b n_e hn p.2 p.1 μ)
            ((volume : Measure Vec3).prod (qMeasure ι)) :=
          (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) μ).comp_aestronglyMeasurable
            (aestronglyMeasurable_bandExtField b n_e hn)
        have hψm : AEStronglyMeasurable (fun p : Vec3 × QSpace ι => e ^ 2 * ‖ψ k p.1‖ ^ 2)
            ((volume : Measure Vec3).prod (qMeasure ι)) :=
          (continuous_const.mul ((hψ_cd k).continuous.norm.pow 2)).aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst
        have hfm : AEStronglyMeasurable (fun p : Vec3 × QSpace ι => ‖(fQ k : QSpace ι → ℂ) p.2‖ ^ 2)
            ((volume : Measure Vec3).prod (qMeasure ι)) :=
          ((Lp.aestronglyMeasurable (fQ k)).norm.pow 2).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd
        exact (hψm.aemeasurable.ennreal_ofReal).mul (((hA.pow 2).mul hfm).aemeasurable.ennreal_ofReal)
      have hm1 : ∀ k : Fin N', AEMeasurable (fun q : QSpace ι =>
          ENNReal.ofReal ((∫ x, ‖fderiv ℝ (ψ k) x (stdBasis μ)‖ ^ 2 ∂volume) *
            ‖(fQ k : QSpace ι → ℂ) q‖ ^ 2)) (qMeasure ι) := fun k =>
        (((Lp.aestronglyMeasurable (fQ k)).norm.pow 2).const_mul _).aemeasurable.ennreal_ofReal
      have hsum_q : ∀ k : Fin N', AEMeasurable (fun q : QSpace ι =>
          ENNReal.ofReal ((∫ x, ‖fderiv ℝ (ψ k) x (stdBasis μ)‖ ^ 2 ∂volume) *
            ‖(fQ k : QSpace ι → ℂ) q‖ ^ 2) +
          ∫⁻ x : Vec3, ENNReal.ofReal (e ^ 2 * ‖ψ k x‖ ^ 2) *
            ENNReal.ofReal ((bandExtField b n_e hn q x μ) ^ 2 *
              ‖(fQ k : QSpace ι → ℂ) q‖ ^ 2) ∂volume) (qMeasure ι) := fun k =>
        (hm1 k).add (hm_prod k).lintegral_prod_left'
      rw [lintegral_finsetSum' _ fun k _ => hsum_q k]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [lintegral_add_left' (hm1 k)]
      refine add_le_add le_rfl ?_
      rw [← lintegral_prod_symm _ (hm_prod k), lintegral_prod _ (hm_prod k)]
      exact lintegral_mono fun x => by dsimp only; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lt_of_le_of_lt hstep (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    rw [ENNReal.sum_lt_top]
    intro k _
    refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
    · have hint1 := (DirectIntegral.integrable_norm_sq (fQ k)).const_mul
        (∫ x, ‖fderiv ℝ (ψ k) x (stdBasis μ)‖ ^ 2 ∂volume)
      rw [← ofReal_integral_eq_lintegral_ofReal hint1
        (Eventually.of_forall fun _ => mul_nonneg (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _))]
      exact ENNReal.ofReal_lt_top
    · have hcont_fop : Continuous (fun x : Vec3 =>
          ‖fieldOp (ballFormVec x μ) ⟨(Fb k).1, bandFreqOp_dGamma_domain_le_createDomain x μ (Fb k).2⟩‖ ^ 2) :=
        (continuous_fieldOp_ballFormVec μ (Fb k)).norm.pow 2
      obtain ⟨C_k, hCk⟩ := (isCompact_closedCenteredCube n_e).exists_bound_of_continuousOn hcont_fop.continuousOn
      have hinner_C : ∀ x : Vec3,
          ∫⁻ q : QSpace ι, ENNReal.ofReal ((bandExtField b n_e hn q x μ) ^ 2 *
            ‖(fQ k : QSpace ι → ℂ) q‖ ^ 2) ∂qMeasure ι ≤ ENNReal.ofReal (max C_k 0) := fun x => by
        by_cases hx : x ∈ closedCenteredCube n_e
        · let v_fop : (fieldOp (ballFormVec x μ)).domain :=
            ⟨(Fb k).1, bandFreqOp_dGamma_domain_le_createDomain x μ (Fb k).2⟩
          have hae : (fun q : QSpace ι => ENNReal.ofReal ((bandExtField b n_e hn q x μ) ^ 2 *
              ‖(fQ k : QSpace ι → ℂ) q‖ ^ 2)) =ᵐ[qMeasure ι]
            fun q => ENNReal.ofReal (‖(wisEquiv ballFieldConj b hb
              (fieldOp (ballFormVec x μ) v_fop) : QSpace ι → ℂ) q‖ ^ 2) := by
            filter_upwards [bandContField_eval_ae b hb n_e hn ⟨x, hx⟩ μ,
              wisEquiv_fieldOp_real_coeFn ballFieldConj b hb (ballFormVec_isReal x μ) v_fop] with q hq hwf
            rw [bandExtField_of_mem b hn q hx, hwf, norm_mul, mul_pow, ← hq,
              Complex.norm_real, Real.norm_eq_abs, sq_abs]
          rw [lintegral_congr_ae hae,
            ← ofReal_integral_eq_lintegral_ofReal (DirectIntegral.integrable_norm_sq _)
              (Eventually.of_forall fun _ => sq_nonneg _),
            ← DirectIntegral.norm_sq_eq_integral, (wisEquiv ballFieldConj b hb).norm_map]
          have hle := hCk x hx
          rw [Real.norm_of_nonneg (sq_nonneg _)] at hle
          exact ENNReal.ofReal_le_ofReal (hle.trans (le_max_left _ _))
        · have hzero : ∀ q, bandExtField b n_e hn q x μ = 0 := fun q => by
            unfold bandExtField; simp [Set.indicator_of_notMem hx]
          simp_rw [hzero]; simp
      have hbound_x : ∫⁻ x : Vec3, ENNReal.ofReal (e ^ 2 * ‖ψ k x‖ ^ 2) *
            (∫⁻ q : QSpace ι, ENNReal.ofReal ((bandExtField b n_e hn q x μ) ^ 2 *
              ‖(fQ k : QSpace ι → ℂ) q‖ ^ 2) ∂qMeasure ι) ∂volume ≤
          (∫⁻ x : Vec3, ENNReal.ofReal (e ^ 2 * ‖ψ k x‖ ^ 2) ∂volume) * ENNReal.ofReal (max C_k 0) := by
        rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_mono fun x => mul_le_mul_of_nonneg_left (hinner_C x) bot_le
      refine lt_of_le_of_lt hbound_x (ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top)
      have hcs := HasCompactSupport.of_support_subset_isCompact (isCompact_closedCenteredCube n_e) (hψ_supp k)
      have hintψ : Integrable (fun x : Vec3 => e ^ 2 * ‖ψ k x‖ ^ 2) volume :=
        (((hψ_cd k).continuous.memLp_of_hasCompactSupport hcs).norm.integrable_sq).const_mul (e ^ 2)
      rw [← ofReal_integral_eq_lintegral_ofReal hintψ (Eventually.of_forall fun _ => by positivity)]
      exact ENNReal.ofReal_lt_top
  refine ⟨hmeas_q, ?_⟩
  change ∫⁻ q : QSpace ι, ‖∫ x : Vec3, ‖bandScalarKinFiber b hb n_e hn (-e) μ ψ Fb q x‖ ^ 2 ∂volume‖ₑ ∂qMeasure ι < ⊤
  simp_rw [← ofReal_norm, Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  exact hfin_int

private lemma perturbedBoxCoupling_nonempty {n_e n'_e : ℝ} (hn : 0 < n_e) (hle : n_e ≤ n'_e)
    {c : ℝ} (hc : 0 < c) (e : ℝ)
    {M_pot L_pot σ : ℝ} (V : FieldContSpace n'_e → Vec3 → ℝ)
    (hV_c : Continuous (fun p : FieldContSpace n'_e × Vec3 => V p.1 p.2))
    (hV_Icc : ∀ a x, 0 ≤ V a x ∧ V a x ≤ M_pot)
    (hL_nn : 0 ≤ L_pot)
    (hV_lip : ∀ a b x, |V (a + b) x - V a x| ≤ L_pot * ‖b‖)
    (hσ : 0 < σ) :
    ∃ u : (perturbedBoxCoupling hle hc e V hV_c hV_Icc hL_nn hV_lip hσ).dom, u.1 ≠ 0 :=
  dirichletCoupling_nonempty hn hc e

private lemma perturbedBoxCoupling_evalForm_eq {n_e n'_e : ℝ} (hle : n_e ≤ n'_e)
    {c : ℝ} (hc : 0 < c) (e : ℝ)
    {M_pot L_pot σ : ℝ} (V : FieldContSpace n'_e → Vec3 → ℝ)
    (hV_c : Continuous (fun p : FieldContSpace n'_e × Vec3 => V p.1 p.2))
    (hV_Icc : ∀ a x, 0 ≤ V a x ∧ V a x ≤ M_pot)
    (hL_nn : 0 ≤ L_pot)
    (hV_lip : ∀ a b x, |V (a + b) x - V a x| ≤ L_pot * ‖b‖)
    (hσ : 0 < σ)
    (a : FieldContSpace n'_e) (u : dirichletBoxDom n_e) :
    (perturbedBoxCoupling hle hc e V hV_c hV_Icc hL_nn hV_lip hσ).evalForm a ⟨u⟩ =
      (perturbedBoxForm hle c hc.le e V hV_c hV_Icc hσ.le a).eval u := rfl

private lemma formH_finsetSum_val_b {n'_e : ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : ElectronCoupling n'_e H) {N' : ℕ}
    (coeff : Fin N' → ℂ) (v : Fin N' → (E.form 0).domain) :
    (∑ k : Fin N', coeff k • (⟨v k⟩ : FormH E)).val = ∑ k : Fin N', coeff k • v k := by
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finsetSum (fun k : Fin N' => coeff k • v k) Finset.univ]
  have h2 : ∀ (s : Finset (Fin N')),
      (∑ k ∈ s, coeff k • (⟨v k⟩ : FormH E)).val.1 = ∑ k ∈ s, coeff k • (v k).1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change coeff a • (v a).1 + (∑ k ∈ s, coeff k • (⟨v k⟩ : FormH E)).val.1 = _
      rw [ih]
  exact h2 Finset.univ

private lemma formH_prodState_sum_eval_ae_b {n'_e : ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : ElectronCoupling n'_e H)
    {ι : Type} {N' : ℕ}
    (a' : QSpace ι → FieldContSpace n'_e)
    (fQ : Fin N' → Lp ℂ 2 (qMeasure ι))
    (vDom : Fin N' → (E.form 0).domain)
    (F : QSpace ι → ℝ)
    (hpt : ∀ᵐ q : QSpace ι ∂qMeasure ι,
      E.evalForm (a' q) ⟨∑ k : Fin N', ((fQ k : QSpace ι → ℂ) q) • vDom k⟩ = F q) :
    ∀ᵐ q : QSpace ι ∂qMeasure ι,
      E.evalForm (a' q)
        ((((∑ k : Fin N', prodState (fQ k) (⟨vDom k⟩ : FormH E)) :
          Lp (FormH E) 2 (qMeasure ι)) : QSpace ι → FormH E) q) = F q := by
  have hΦ_ae : ∀ᵐ q ∂qMeasure ι,
      ((((∑ k : Fin N', prodState (fQ k) (⟨vDom k⟩ : FormH E)) :
        Lp (FormH E) 2 (qMeasure ι)) : QSpace ι → FormH E) q) =
      ∑ k : Fin N', ((fQ k : QSpace ι → ℂ) q) • (⟨vDom k⟩ : FormH E) := by
    filter_upwards [lp_coeFn_finsetSum_b Finset.univ
        (fun k : Fin N' => prodState (fQ k) (⟨vDom k⟩ : FormH E)),
      ae_all_iff.2 fun k => prodState_coeFn (fQ k) (⟨vDom k⟩ : FormH E)] with q hsum hprod
    rw [hsum]
    exact Finset.sum_congr rfl fun k _ => hprod k
  filter_upwards [hΦ_ae, hpt] with q hq hF
  rw [hq]
  have hval : (∑ k : Fin N', ((fQ k : QSpace ι → ℂ) q) • (⟨vDom k⟩ : FormH E)) =
      (⟨∑ k : Fin N', ((fQ k : QSpace ι → ℂ) q) • vDom k⟩ : FormH E) := by
    cases h : (∑ k : Fin N', ((fQ k : QSpace ι → ℂ) q) • (⟨vDom k⟩ : FormH E)) with
    | mk u =>
      have hu : u = ∑ k : Fin N', ((fQ k : QSpace ι → ℂ) q) • vDom k := by
        simpa [h] using formH_finsetSum_val_b E (fun k => (fQ k : QSpace ι → ℂ) q) vDom
      rw [hu]
  rw [hval]
  exact hF

private lemma perturbedBoxForm_eval_bandScalar_eq {n_e n'_e : ℝ} (hn : 0 < n_e)
    (hle : n_e ≤ n'_e) {c : ℝ} (hc : 0 < c) (e : ℝ)
    {M_pot σ : ℝ} (V : FieldContSpace n'_e → Vec3 → ℝ)
    (hV_c : Continuous (fun p : FieldContSpace n'_e × Vec3 => V p.1 p.2))
    (hV_Icc : ∀ a x, 0 ≤ V a x ∧ V a x ≤ M_pot)
    (hσ : 0 < σ)
    {ι : Type} (b_fb : HilbertBasis ι ℂ BallFieldSpace)
    (hb_fb : ∀ m : ι, ballFieldConj.IsReal (b_fb m))
    {N' : ℕ} (ψ : Fin N' → (Vec3 → ℂ))
    (hψ_cd : ∀ k : Fin N', ContDiff ℝ 1 (ψ k))
    (hψ_supp : ∀ k : Fin N', Function.support (ψ k) ⊆ closedCenteredCube n_e)
    (Fb : Fin N' → (dGamma bandFreqOp).toPMap.domain)
    (uLp : Fin N' → Lp ℂ 2 (volume : Measure Vec3))
    (hu_eq : ∀ k, uLp k = (memLp_of_contDiff_support_subset_cube_b (hψ_cd k) (hψ_supp k)).toLp (ψ k))
    (hu_dom : ∀ k, uLp k ∈ dirichletBoxDom n_e)
    (q : QSpace ι)
    (hrest_eq : restrictFieldCont hle
        ((bandContField b_fb n'_e (lt_of_lt_of_le hn hle) : QSpace ι → FieldContSpace n'_e) q) =
      (bandContField b_fb n_e hn : QSpace ι → FieldContSpace n_e) q) :
    (perturbedBoxForm hle c hc.le e V hV_c hV_Icc hσ.le
        ((bandContField b_fb n'_e (lt_of_lt_of_le hn hle) : QSpace ι → FieldContSpace n'_e) q)).eval
      (∑ k : Fin N', ((wisEquiv ballFieldConj b_fb hb_fb (Fb k).1 : QSpace ι → ℂ) q) •
        (⟨uLp k, hu_dom k⟩ : dirichletBoxDom n_e)) =
      (c / 2) * ∑ μ : Fin 3,
          ∫ x : Vec3, ‖bandScalarKinFiber b_fb hb_fb n_e hn (-e) μ ψ Fb q x‖ ^ 2 ∂volume +
        ∫ x : Vec3, V ((bandContField b_fb n'_e (lt_of_lt_of_le hn hle) : QSpace ι → FieldContSpace n'_e) q) x *
          ‖bandScalarFiber b_fb hb_fb ψ Fb q x‖ ^ 2 ∂volume +
        σ * ∫ x : Vec3, ‖bandScalarFiber b_fb hb_fb ψ Fb q x‖ ^ 2 ∂volume := by
  classical
  have hn' : 0 < n'_e := lt_of_lt_of_le hn hle
  let fQ : Fin N' → Lp ℂ 2 (qMeasure ι) := fun k => wisEquiv ballFieldConj b_fb hb_fb (Fb k).1
  let vDom : Fin N' → dirichletBoxDom n_e := fun k => ⟨uLp k, hu_dom k⟩
  let sumDom : dirichletBoxDom n_e := ∑ k : Fin N', ((fQ k : QSpace ι → ℂ) q) • vDom k
  let a'_q : FieldContSpace n'_e := (bandContField b_fb n'_e hn' : QSpace ι → FieldContSpace n'_e) q
  let a_q : FieldContSpace n_e := (bandContField b_fb n_e hn : QSpace ι → FieldContSpace n_e) q
  let gFun : Fin N' → Vec3 → Vec3C := fun k x =>
    (WithLp.equiv 2 (Fin 3 → ℂ)).symm (fun μ : Fin 3 => fderiv ℝ (ψ k) x (stdBasis μ))
  have hgFun_mem : ∀ k : Fin N', MemLp (gFun k) 2 volume := fun k => by
    have hcs := HasCompactSupport.of_support_subset_isCompact (isCompact_closedCenteredCube n_e) (hψ_supp k)
    have hwg := HasWeakGradOn.of_contDiff_hasCompactSupport (Ω := Set.univ) (hψ_cd k) hcs
    simpa only [Measure.restrict_univ] using hwg.2.1
  let gLp : Fin N' → Lp Vec3C 2 (volume : Measure Vec3) := fun k => (hgFun_mem k).toLp (gFun k)
  have huLp_ae_all : ∀ k : Fin N', (uLp k : Vec3 → ℂ) =ᵐ[volume] ψ k := fun k => by
    rw [hu_eq k]
    exact (memLp_of_contDiff_support_subset_cube_b (hψ_cd k) (hψ_supp k)).coeFn_toLp
  have hsum_u_ae :
      ((∑ k : Fin N', ((fQ k : QSpace ι → ℂ) q) • uLp k : Lp ℂ 2 (volume : Measure Vec3)) : Vec3 → ℂ) =ᵐ[volume]
        fun x => bandScalarFiber b_fb hb_fb ψ Fb q x := by
    filter_upwards [lp_coeFn_finsetSum_b Finset.univ (fun k : Fin N' => ((fQ k : QSpace ι → ℂ) q) • uLp k),
      ae_all_iff.2 fun k => Lp.coeFn_smul ((fQ k : QSpace ι → ℂ) q) (uLp k),
      ae_all_iff.2 huLp_ae_all]
      with x hsum hsmul hu
    rw [hsum]
    unfold bandScalarFiber
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hsmul k, Pi.smul_apply, smul_eq_mul, hu k, mul_comm]
  have hsum_val : sumDom.1 = ∑ k : Fin N', ((fQ k : QSpace ι → ℂ) q) • uLp k := by
    rw [AddSubmonoidClass.coe_finsetSum]; rfl
  have hev : (perturbedBoxForm hle c hc.le e V hV_c hV_Icc hσ.le a'_q).eval sumDom =
      (c / 2) * ‖dirichletCovDeriv e a_q sumDom‖ ^ 2 +
        ∫ x : Vec3, (V a'_q x + σ) * ‖(sumDom.1 : Vec3 → ℂ) x‖ ^ 2 ∂volume := by
    rw [perturbedBoxForm_eval, hrest_eq]
  have hcov_eq : dirichletCovDeriv e a_q sumDom =
      ∑ k : Fin N', ((fQ k : QSpace ι → ℂ) q) • dirichletCovDeriv e a_q (vDom k) := by
    have hlin_cov : ∀ (s : Finset (Fin N')) (f : Fin N' → dirichletBoxDom n_e),
        dirichletCovDeriv e a_q (∑ k ∈ s, f k) = ∑ k ∈ s, dirichletCovDeriv e a_q (f k) := by
      intro s f
      induction s using Finset.induction_on with
      | empty =>
        have h0 : dirichletCovDeriv e a_q 0 = 0 := by simpa using dirichletCovDeriv_smul e a_q 0 0
        simp [h0]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dirichletCovDeriv_add, ih]
    change dirichletCovDeriv e a_q (∑ k : Fin N', ((fQ k : QSpace ι → ℂ) q) • vDom k) = _
    rw [hlin_cov]
    exact Finset.sum_congr rfl fun k _ => dirichletCovDeriv_smul e a_q _ _
  have hcov_ae : (dirichletCovDeriv e a_q sumDom : Vec3 → Vec3C) =ᵐ[volume]
      fun x => WithLp.toLp 2 fun μ : Fin 3 =>
        Complex.I * bandScalarKinFiber b_fb hb_fb n_e hn (-e) μ ψ Fb q x := by
    have hterm_ae : ∀ k : Fin N', (dirichletCovDeriv e a_q (vDom k) : Vec3 → Vec3C) =ᵐ[volume]
        fun x => WithLp.toLp 2 fun μ : Fin 3 =>
          fderiv ℝ (ψ k) x (stdBasis μ) +
            Complex.I * ((e * fieldContExt a_q x μ : ℝ) : ℂ) * ψ k x := fun k => by
      have huLp_ae : (uLp k : Vec3 → ℂ) =ᵐ[volume] ψ k := huLp_ae_all k
      have hgk : dirichletWeakGrad (vDom k) = gLp k :=
        dirichletWeakGrad_eq_of_hasWeakGrad (vDom k) (gLp k) (by
          have hcs := HasCompactSupport.of_support_subset_isCompact (isCompact_closedCenteredCube n_e) (hψ_supp k)
          have hwg := HasWeakGradOn.of_contDiff_hasCompactSupport (Ω := Set.univ) (hψ_cd k) hcs
          exact hwg.congr_ae (Measure.restrict_univ ▸ huLp_ae.symm)
            (Measure.restrict_univ ▸ (hgFun_mem k).coeFn_toLp.symm))
      unfold dirichletCovDeriv
      have hvdom : (vDom k).1 = uLp k := rfl
      rw [hgk, hvdom]
      filter_upwards [Lp.coeFn_add (gLp k) (magPotentialMul e a_q (uLp k)),
        (hgFun_mem k).coeFn_toLp,
        magPotentialMul_coeFn_b e a_q (uLp k),
        huLp_ae] with x h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, h3]
      ext μ
      rw [PiLp.add_apply]
      change fderiv ℝ (ψ k) x (stdBasis μ) +
          Complex.I * ((e * fieldContExt a_q x μ : ℝ) : ℂ) * (uLp k : Vec3 → ℂ) x = _
      rw [h4]
    rw [hcov_eq]
    filter_upwards [lp_coeFn_finsetSum_b Finset.univ (fun k : Fin N' =>
          ((fQ k : QSpace ι → ℂ) q) • dirichletCovDeriv e a_q (vDom k)),
      ae_all_iff.2 fun k => Lp.coeFn_smul ((fQ k : QSpace ι → ℂ) q) (dirichletCovDeriv e a_q (vDom k)),
      ae_all_iff.2 hterm_ae] with x hsum hsmul hterms
    rw [hsum]
    ext μ
    simp only [WithLp.ofLp_sum, Finset.sum_apply, hsmul, Pi.smul_apply, PiLp.smul_apply,
      smul_eq_mul, hterms, bandScalarKinFiber, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hx : x ∈ closedCenteredCube n_e
    · rw [fieldContExt_of_mem a_q hx, bandExtField_of_mem b_fb hn q hx]
      change ((fQ k : QSpace ι → ℂ) q) * (fderiv ℝ (ψ k) x (stdBasis μ) +
          Complex.I * ((e * a_q ⟨x, hx⟩ μ : ℝ) : ℂ) * ψ k x) =
        Complex.I * ((-Complex.I * fderiv ℝ (ψ k) x (stdBasis μ) -
          ((-e : ℝ) : ℂ) * ((a_q ⟨x, hx⟩ μ : ℝ) : ℂ) * ψ k x) * ((fQ k : QSpace ι → ℂ) q))
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    · have hψ0 : ψ k x = 0 := by by_contra hne; exact hx (hψ_supp k hne)
      have hf0 : fderiv ℝ (ψ k) x = 0 := by
        have hev : ψ k =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isCompact_closedCenteredCube n_e).isClosed.isOpen_compl.mem_nhds hx] with y hy
          by_contra hne; exact hy (hψ_supp k hne)
        exact hev.fderiv_eq.trans (by simp)
      rw [hψ0, hf0]; simp
  have hnorm_kin : ‖dirichletCovDeriv e a_q sumDom‖ ^ 2 =
      ∑ μ : Fin 3, ∫ x : Vec3, ‖bandScalarKinFiber b_fb hb_fb n_e hn (-e) μ ψ Fb q x‖ ^ 2 ∂volume := by
    rw [DirectIntegral.norm_sq_eq_integral]
    have hpt : (fun x : Vec3 => ‖(dirichletCovDeriv e a_q sumDom : Vec3 → Vec3C) x‖ ^ 2) =ᵐ[volume]
        fun x => ∑ μ : Fin 3, ‖bandScalarKinFiber b_fb hb_fb n_e hn (-e) μ ψ Fb q x‖ ^ 2 := by
      filter_upwards [hcov_ae] with x hx
      rw [hx, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun μ _ => ?_
      change ‖Complex.I * bandScalarKinFiber b_fb hb_fb n_e hn (-e) μ ψ Fb q x‖ ^ 2 = _
      rw [norm_mul, Complex.norm_I, one_mul]
    have hint_all : Integrable (fun x : Vec3 =>
        ∑ μ : Fin 3, ‖bandScalarKinFiber b_fb hb_fb n_e hn (-e) μ ψ Fb q x‖ ^ 2) volume :=
      (DirectIntegral.integrable_norm_sq _).congr hpt
    have hint_μ : ∀ μ : Fin 3,
        Integrable (fun x : Vec3 => ‖bandScalarKinFiber b_fb hb_fb n_e hn (-e) μ ψ Fb q x‖ ^ 2) volume := fun μ => by
      have hmeas_μ : AEStronglyMeasurable
          (fun x : Vec3 => ‖bandScalarKinFiber b_fb hb_fb n_e hn (-e) μ ψ Fb q x‖ ^ 2) volume := by
        have h1 : AEStronglyMeasurable
            (fun x : Vec3 => ((WithLp.toLp 2 fun ν : Fin 3 =>
              Complex.I * bandScalarKinFiber b_fb hb_fb n_e hn (-e) ν ψ Fb q x : Vec3C) μ)) volume :=
          (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℂ) μ).comp_aestronglyMeasurable
            ((Lp.aestronglyMeasurable _).congr hcov_ae)
        refine (h1.norm.pow 2).congr (Eventually.of_forall fun x => ?_)
        change ‖Complex.I * bandScalarKinFiber b_fb hb_fb n_e hn (-e) μ ψ Fb q x‖ ^ 2 = _
        rw [norm_mul, Complex.norm_I, one_mul]
      refine hint_all.mono' hmeas_μ (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact Finset.single_le_sum
        (f := fun ν : Fin 3 => ‖bandScalarKinFiber b_fb hb_fb n_e hn (-e) ν ψ Fb q x‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ μ)
    rw [integral_congr_ae hpt, integral_finsetSum Finset.univ fun μ _ => hint_μ μ]
  have hfib_int_x : Integrable (fun x : Vec3 => ‖bandScalarFiber b_fb hb_fb ψ Fb q x‖ ^ 2) volume := by
    have h0 := DirectIntegral.integrable_norm_sq (∑ k : Fin N', ((fQ k : QSpace ι → ℂ) q) • uLp k)
    exact h0.congr (hsum_u_ae.mono fun _ hx => congrArg (‖·‖ ^ 2) hx)
  have hV_int_x : Integrable (fun x : Vec3 => V a'_q x * ‖bandScalarFiber b_fb hb_fb ψ Fb q x‖ ^ 2) volume := by
    refine (hfib_int_x.const_mul M_pot).mono'
      ((continuous_uncurry_right_b hV_c a'_q).aestronglyMeasurable.mul hfib_int_x.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hV_Icc a'_q x).1 (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hV_Icc a'_q x).2 (sq_nonneg _)
  have hpot_eq : ∫ x : Vec3, (V a'_q x + σ) * ‖(sumDom.1 : Vec3 → ℂ) x‖ ^ 2 ∂volume =
      ∫ x : Vec3, V a'_q x * ‖bandScalarFiber b_fb hb_fb ψ Fb q x‖ ^ 2 ∂volume +
        σ * ∫ x : Vec3, ‖bandScalarFiber b_fb hb_fb ψ Fb q x‖ ^ 2 ∂volume := by
    have hcongr : ∫ x : Vec3, (V a'_q x + σ) * ‖(sumDom.1 : Vec3 → ℂ) x‖ ^ 2 ∂volume =
        ∫ x : Vec3, (V a'_q x * ‖bandScalarFiber b_fb hb_fb ψ Fb q x‖ ^ 2 +
          σ * ‖bandScalarFiber b_fb hb_fb ψ Fb q x‖ ^ 2) ∂volume := by
      rw [hsum_val]
      refine integral_congr_ae (hsum_u_ae.mono fun x hx => ?_)
      dsimp only
      rw [hx]; ring
    rw [hcongr, integral_add hV_int_x (hfib_int_x.const_mul σ), integral_const_mul]
  exact hev.trans (by rw [hnorm_kin, hpot_eq, add_assoc])

private lemma bandScalar_mem_dirichletBoxDom_b {n_e : ℝ} (hn : 0 < n_e)
    {φ : Vec3 → ℂ} (hφ_cd : ContDiff ℝ 1 φ)
    (hφ_supp : Function.support φ ⊆ closedCenteredCube n_e) :
    (memLp_of_contDiff_support_subset_cube_b hφ_cd hφ_supp).toLp φ ∈ dirichletBoxDom n_e := by
  have hcs := HasCompactSupport.of_support_subset_isCompact (isCompact_closedCenteredCube n_e) hφ_supp
  have hwg := HasWeakGradOn.of_contDiff_hasCompactSupport (Ω := Set.univ) hφ_cd hcs
  have hg_mem : MemLp (fun x : Vec3 =>
      (WithLp.equiv 2 (Fin 3 → ℂ)).symm (fun μ : Fin 3 => fderiv ℝ φ x (stdBasis μ))) 2 volume := by
    simpa only [Measure.restrict_univ] using hwg.2.1
  refine ⟨?_, hg_mem.toLp _, ?_⟩
  · have hbdry : ∀ᵐ x ∂volume, x ∉ closedCenteredCube n_e \ openCenteredCube n_e := by
      rw [ae_iff]; simp only [not_not]
      exact volume_closedCenteredCube_sdiff_openCenteredCube hn
    filter_upwards [(memLp_of_contDiff_support_subset_cube_b hφ_cd hφ_supp).coeFn_toLp,
      hbdry] with x hx hnb hnotop
    rw [hx]; by_contra hne; exact hnb ⟨hφ_supp hne, hnotop⟩
  · exact hwg.congr_ae
      (Measure.restrict_univ ▸ (memLp_of_contDiff_support_subset_cube_b hφ_cd hφ_supp).coeFn_toLp.symm)
      (Measure.restrict_univ ▸ hg_mem.coeFn_toLp.symm)

private lemma bandScalar_fiber_norm_sq_props_b {n_e : ℝ}
    {ι : Type} (b_fb : HilbertBasis ι ℂ BallFieldSpace)
    (hb_fb : ∀ m : ι, ballFieldConj.IsReal (b_fb m))
    {N' : ℕ} (ψ : Fin N' → (Vec3 → ℂ))
    (hψ_cd : ∀ k : Fin N', ContDiff ℝ 1 (ψ k))
    (hψ_supp : ∀ k : Fin N', Function.support (ψ k) ⊆ closedCenteredCube n_e)
    (Fb : Fin N' → (dGamma bandFreqOp).toPMap.domain) :
    let uLp : Fin N' → Lp ℂ 2 (volume : Measure Vec3) := fun k =>
      (memLp_of_contDiff_support_subset_cube_b (hψ_cd k) (hψ_supp k)).toLp (ψ k)
    let fQ : Fin N' → Lp ℂ 2 (qMeasure ι) := fun k => wisEquiv ballFieldConj b_fb hb_fb (Fb k).1
    (∀ q : QSpace ι,
      ((∑ k : Fin N', ((fQ k : QSpace ι → ℂ) q) • uLp k : Lp ℂ 2 (volume : Measure Vec3)) : Vec3 → ℂ) =ᵐ[volume]
        fun x => bandScalarFiber b_fb hb_fb ψ Fb q x) ∧
    Integrable (fun q : QSpace ι =>
      ∫ x : Vec3, ‖bandScalarFiber b_fb hb_fb ψ Fb q x‖ ^ 2 ∂volume) (qMeasure ι) ∧
    (∫ q : QSpace ι, (∫ x : Vec3, ‖bandScalarFiber b_fb hb_fb ψ Fb q x‖ ^ 2 ∂volume) ∂qMeasure ι =
      ‖bandScalarTensorState ψ hψ_cd hψ_supp Fb‖ ^ 2) := by
  intro uLp fQ
  have hsum_u_ae : ∀ q : QSpace ι,
      ((∑ k : Fin N', ((fQ k : QSpace ι → ℂ) q) • uLp k : Lp ℂ 2 (volume : Measure Vec3)) : Vec3 → ℂ) =ᵐ[volume]
        fun x => bandScalarFiber b_fb hb_fb ψ Fb q x := fun q => by
    filter_upwards [lp_coeFn_finsetSum_b Finset.univ (fun k : Fin N' => ((fQ k : QSpace ι → ℂ) q) • uLp k),
      ae_all_iff.2 fun k => Lp.coeFn_smul ((fQ k : QSpace ι → ℂ) q) (uLp k),
      ae_all_iff.2 fun k => (memLp_of_contDiff_support_subset_cube_b (hψ_cd k) (hψ_supp k)).coeFn_toLp]
      with x hsum hsmul hu
    rw [hsum]
    unfold bandScalarFiber
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hsmul k, Pi.smul_apply, smul_eq_mul, hu k, mul_comm]
  have hnorm_ae : ∀ᵐ q : QSpace ι ∂qMeasure ι,
      ‖((∑ k : Fin N', prodState (fQ k) (uLp k) : Lp (Lp ℂ 2 (volume : Measure Vec3)) 2 (qMeasure ι)) :
        QSpace ι → Lp ℂ 2 (volume : Measure Vec3)) q‖ ^ 2 =
        ∫ x : Vec3, ‖bandScalarFiber b_fb hb_fb ψ Fb q x‖ ^ 2 ∂volume := by
    have hcomp_ae : ((∑ k : Fin N', prodState (fQ k) (uLp k) :
        Lp (Lp ℂ 2 (volume : Measure Vec3)) 2 (qMeasure ι)) : QSpace ι → Lp ℂ 2 (volume : Measure Vec3)) =ᵐ[qMeasure ι]
        fun q => ∑ k : Fin N', ((fQ k : QSpace ι → ℂ) q) • uLp k := by
      filter_upwards [lp_coeFn_finsetSum_b Finset.univ (fun k : Fin N' => prodState (fQ k) (uLp k)),
        ae_all_iff.2 fun k => prodState_coeFn (fQ k) (uLp k)] with q hsum hprod
      rw [hsum]
      exact Finset.sum_congr rfl fun k _ => hprod k
    filter_upwards [hcomp_ae] with q hq
    rw [hq, DirectIntegral.norm_sq_eq_integral]
    exact integral_congr_ae ((hsum_u_ae q).mono fun _ hx => congrArg (‖·‖ ^ 2) hx)
  refine ⟨hsum_u_ae, (DirectIntegral.integrable_norm_sq _).congr hnorm_ae, ?_⟩
  rw [← integral_congr_ae hnorm_ae, ← DirectIntegral.norm_sq_eq_integral]
  exact norm_sq_sum_prodState_eq_lpSmulVec_b ballFieldConj b_fb hb_fb uLp fun k => (Fb k).1

private lemma integrable_bandScalarFiber_norm_sq_b {n_e : ℝ}
    {ι : Type} (b_fb : HilbertBasis ι ℂ BallFieldSpace)
    (hb_fb : ∀ m : ι, ballFieldConj.IsReal (b_fb m))
    {N' : ℕ} (ψ : Fin N' → (Vec3 → ℂ))
    (hψ_cd : ∀ k : Fin N', ContDiff ℝ 1 (ψ k))
    (hψ_supp : ∀ k : Fin N', Function.support (ψ k) ⊆ closedCenteredCube n_e)
    (Fb : Fin N' → (dGamma bandFreqOp).toPMap.domain) :
    Integrable (fun q : QSpace ι =>
      ∫ x : Vec3, ‖bandScalarFiber b_fb hb_fb ψ Fb q x‖ ^ 2 ∂volume) (qMeasure ι) :=
  (bandScalar_fiber_norm_sq_props_b b_fb hb_fb ψ hψ_cd hψ_supp Fb).2.1

private lemma integral_bandScalarFiber_norm_sq_eq_b {n_e : ℝ}
    {ι : Type} (b_fb : HilbertBasis ι ℂ BallFieldSpace)
    (hb_fb : ∀ m : ι, ballFieldConj.IsReal (b_fb m))
    {N' : ℕ} (ψ : Fin N' → (Vec3 → ℂ))
    (hψ_cd : ∀ k : Fin N', ContDiff ℝ 1 (ψ k))
    (hψ_supp : ∀ k : Fin N', Function.support (ψ k) ⊆ closedCenteredCube n_e)
    (Fb : Fin N' → (dGamma bandFreqOp).toPMap.domain) :
    ∫ q : QSpace ι, (∫ x : Vec3, ‖bandScalarFiber b_fb hb_fb ψ Fb q x‖ ^ 2 ∂volume) ∂qMeasure ι =
      ‖bandScalarTensorState ψ hψ_cd hψ_supp Fb‖ ^ 2 :=
  (bandScalar_fiber_norm_sq_props_b b_fb hb_fb ψ hψ_cd hψ_supp Fb).2.2

private lemma integrable_bandScalarPot_b {n_e n'_e M_pot : ℝ} (hn' : 0 < n'_e)
    (V : FieldContSpace n'_e → Vec3 → ℝ)
    (hV_c : Continuous (fun p : FieldContSpace n'_e × Vec3 => V p.1 p.2))
    (hV_Icc : ∀ a x, 0 ≤ V a x ∧ V a x ≤ M_pot)
    {ι : Type} (b_fb : HilbertBasis ι ℂ BallFieldSpace)
    (hb_fb : ∀ m : ι, ballFieldConj.IsReal (b_fb m))
    {N' : ℕ} (ψ : Fin N' → (Vec3 → ℂ))
    (hψ_cd : ∀ k : Fin N', ContDiff ℝ 1 (ψ k))
    (hψ_supp : ∀ k : Fin N', Function.support (ψ k) ⊆ closedCenteredCube n_e)
    (Fb : Fin N' → (dGamma bandFreqOp).toPMap.domain) :
    Integrable (fun q : QSpace ι =>
      ∫ x : Vec3, V ((bandContField b_fb n'_e hn' : QSpace ι → FieldContSpace n'_e) q) x *
        ‖bandScalarFiber b_fb hb_fb ψ Fb q x‖ ^ 2 ∂volume) (qMeasure ι) := by
  let uLp : Fin N' → Lp ℂ 2 (volume : Measure Vec3) := fun k =>
    (memLp_of_contDiff_support_subset_cube_b (hψ_cd k) (hψ_supp k)).toLp (ψ k)
  let fQ : Fin N' → Lp ℂ 2 (qMeasure ι) := fun k => wisEquiv ballFieldConj b_fb hb_fb (Fb k).1
  obtain ⟨hsum_u_ae, hfiber_sq_int, _⟩ :=
    bandScalar_fiber_norm_sq_props_b b_fb hb_fb ψ hψ_cd hψ_supp Fb
  have hmeas_prod : AEStronglyMeasurable (fun p : QSpace ι × Vec3 =>
      V ((bandContField b_fb n'_e hn' : QSpace ι → FieldContSpace n'_e) p.1) p.2 *
        ‖bandScalarFiber b_fb hb_fb ψ Fb p.1 p.2‖ ^ 2)
      ((qMeasure ι).prod (volume : Measure Vec3)) := by
    have hm_pair : AEStronglyMeasurable (fun p : QSpace ι × Vec3 =>
        ((bandContField b_fb n'_e hn' : QSpace ι → FieldContSpace n'_e) p.1, p.2))
        ((qMeasure ι).prod (volume : Measure Vec3)) :=
      ((Lp.aestronglyMeasurable (bandContField b_fb n'_e hn')).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).prodMk
        (aestronglyMeasurable_id.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    have hm_V : AEStronglyMeasurable (fun p : QSpace ι × Vec3 =>
        V ((bandContField b_fb n'_e hn' : QSpace ι → FieldContSpace n'_e) p.1) p.2)
        ((qMeasure ι).prod (volume : Measure Vec3)) :=
      hV_c.comp_aestronglyMeasurable hm_pair
    have hm_fib : AEStronglyMeasurable (fun p : QSpace ι × Vec3 =>
        ‖bandScalarFiber b_fb hb_fb ψ Fb p.1 p.2‖ ^ 2)
        ((qMeasure ι).prod (volume : Measure Vec3)) := by
      unfold bandScalarFiber
      refine (Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin N')) fun k _ => ?_).norm.pow 2
      exact ((hψ_cd k).continuous.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd).mul
        ((Lp.aestronglyMeasurable (fQ k)).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst)
    exact hm_V.mul hm_fib
  refine (hfiber_sq_int.const_mul M_pot).mono' hmeas_prod.integral_prod_right'
    (Eventually.of_forall fun q => ?_)
  have hfib_int_x : Integrable (fun x : Vec3 => ‖bandScalarFiber b_fb hb_fb ψ Fb q x‖ ^ 2) volume := by
    have h0 := DirectIntegral.integrable_norm_sq (∑ k : Fin N', ((fQ k : QSpace ι → ℂ) q) • uLp k)
    exact h0.congr ((hsum_u_ae q).mono fun _ hx => congrArg (‖·‖ ^ 2) hx)
  have hV_int_x : Integrable (fun x : Vec3 =>
      V ((bandContField b_fb n'_e hn' : QSpace ι → FieldContSpace n'_e) q) x *
        ‖bandScalarFiber b_fb hb_fb ψ Fb q x‖ ^ 2) volume := by
    refine (hfib_int_x.const_mul M_pot).mono'
      ((continuous_uncurry_right_b hV_c _).aestronglyMeasurable.mul hfib_int_x.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hV_Icc _ x).1 (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hV_Icc _ x).2 (sq_nonneg _)
  rw [Real.norm_of_nonneg (integral_nonneg fun x => mul_nonneg (hV_Icc _ x).1 (sq_nonneg _)),
    ← integral_const_mul]
  exact integral_mono hV_int_x (hfib_int_x.const_mul M_pot) fun x =>
    mul_le_mul_of_nonneg_right (hV_Icc _ x).2 (sq_nonneg _)

private lemma inner_self_pmap_re_congr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →ₗ.[ℂ] H) {x y : H} (hxy : x = y) (hx : x ∈ T.domain) (hy : y ∈ T.domain) :
    (⟪x, T ⟨x, hx⟩⟫_ℂ).re = (⟪y, T ⟨y, hy⟩⟫_ℂ).re := by
  subst hxy; rfl

private lemma bandScalarTensorState_eq_sum_b {n_e : ℝ} {N' : ℕ}
    (ψ : Fin N' → (Vec3 → ℂ))
    (hψ_cd : ∀ k : Fin N', ContDiff ℝ 1 (ψ k))
    (hψ_supp : ∀ k : Fin N', Function.support (ψ k) ⊆ closedCenteredCube n_e)
    (Fb : Fin N' → (dGamma bandFreqOp).toPMap.domain) :
    bandScalarTensorState ψ hψ_cd hψ_supp Fb =
      ∑ k : Fin N',
        lpSmulVec ((memLp_of_contDiff_support_subset_cube_b (hψ_cd k) (hψ_supp k)).toLp (ψ k)) (Fb k).1 := by
  unfold bandScalarTensorState
  refine Finset.sum_congr rfl fun k _ => congrArg (fun u => lpSmulVec u (Fb k).1) ?_
  apply Lp.ext
  exact (MemLp.coeFn_toLp _).trans
    (memLp_of_contDiff_support_subset_cube_b (hψ_cd k) (hψ_supp k)).coeFn_toLp.symm

private lemma real_cancel_sigma_b {E0 E_inf σ N2 I D : ℝ}
    (hE0 : E0 + σ ≤ E_inf) (hN2 : 0 ≤ N2) (hσ : 0 ≤ σ) (hI : 0 ≤ I) (hD : 0 ≤ D)
    (hE_inf : 0 ≤ E_inf)
    (hbound : ENNReal.ofReal E_inf * ENNReal.ofReal N2 ≤
      ENNReal.ofReal D + ENNReal.ofReal (I + σ * N2)) :
    E0 * N2 ≤ I + D := by
  have hRHS : 0 ≤ D + (I + σ * N2) := add_nonneg hD (add_nonneg hI (mul_nonneg hσ hN2))
  rw [← ENNReal.ofReal_mul hE_inf, ← ENNReal.ofReal_add hD (add_nonneg hI (mul_nonneg hσ hN2))] at hbound
  have hreal := (ENNReal.ofReal_le_ofReal_iff hRHS).1 hbound
  have hmul := mul_le_mul_of_nonneg_right hE0 hN2
  linarith only [hreal, hmul]

private lemma mem_liftConstOp_dGamma_finsetSum_b {ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (T : SelfAdjointOperator ℌ) {N' : ℕ}
    (uLp : Fin N' → Lp ℂ 2 (volume : Measure Vec3))
    (Fb : Fin N' → (dGamma T).toPMap.domain) :
    (∑ k : Fin N', lpSmulVec (uLp k) (Fb k).1) ∈ (liftConstOp 3 (dGamma T)).toPMap.domain :=
  Submodule.sum_mem _ fun k _ => (liftConstOp_apply_lpSmulVec (dGamma T) (uLp k) (Fb k)).1

private lemma abstractCoupling_norm_sq_b {n'_e : ℝ}
    (E : ElectronCoupling n'_e (Lp ℂ 2 (volume : Measure Vec3)))
    {ι : Type} (b_fb : HilbertBasis ι ℂ BallFieldSpace)
    (hb_fb : ∀ m : ι, ballFieldConj.toEquiv (b_fb m) = b_fb m)
    {N' : ℕ} (uLp : Fin N' → Lp ℂ 2 (volume : Measure Vec3))
    (Fvec : Fin N' → FockSpace BallFieldSpace)
    (Φ : Lp (FormH E) 2 (qMeasure ι))
    (hcomp_Φ : (formToHilbert E).compLp Φ =
      ∑ k : Fin N', prodState (wisEquiv ballFieldConj b_fb hb_fb (Fvec k)) (uLp k))
    (S : Lp (FockSpace BallFieldSpace) 2 (volume : Measure Vec3))
    (hS_eq : S = ∑ k : Fin N', lpSmulVec (uLp k) (Fvec k)) :
    ‖(formToHilbert E).compLp Φ‖ ^ 2 = ‖S‖ ^ 2 :=
  (congrArg (fun x => ‖x‖ ^ 2) hcomp_Φ).trans
    ((norm_sq_sum_prodState_eq_lpSmulVec_b ballFieldConj b_fb hb_fb uLp Fvec).trans
      (congrArg (fun x => ‖x‖ ^ 2) hS_eq.symm))

private lemma abstractCoupling_hdG_b {n'_e : ℝ}
    (E : ElectronCoupling n'_e (Lp ℂ 2 (volume : Measure Vec3)))
    (T : SelfAdjointOperator BallFieldSpace) (hT0 : T.toPMap.IsSemiboundedBelow 0)
    {ι : Type} (b_fb : HilbertBasis ι ℂ BallFieldSpace)
    (hb_fb : ∀ m : ι, ballFieldConj.toEquiv (b_fb m) = b_fb m)
    {N' : ℕ} (uLp : Fin N' → Lp ℂ 2 (volume : Measure Vec3))
    (Fb : Fin N' → (dGamma T).toPMap.domain)
    (Φ : Lp (FormH E) 2 (qMeasure ι))
    (hcomp_Φ : (formToHilbert E).compLp Φ =
      ∑ k : Fin N', prodState (wisEquiv ballFieldConj b_fb hb_fb (Fb k).1) (uLp k))
    (S : Lp (FockSpace BallFieldSpace) 2 (volume : Measure Vec3))
    (hS_eq : S = ∑ k : Fin N', lpSmulVec (uLp k) (Fb k).1)
    (hdom : S ∈ (liftConstOp 3 (dGamma T)).toPMap.domain) :
    dGammaTensorForm ballFieldConj b_fb hb_fb T hT0 ((formToHilbert E).compLp Φ) =
      ENNReal.ofReal (⟪S, (liftConstOp 3 (dGamma T)).toPMap ⟨S, hdom⟩⟫_ℂ).re := by
  have hdom_S := mem_liftConstOp_dGamma_finsetSum_b T uLp Fb
  exact (congrArg (dGammaTensorForm ballFieldConj b_fb hb_fb T hT0) hcomp_Φ).trans
    ((dGammaTensorForm_sum_prodState_eq_b ballFieldConj b_fb hb_fb T hT0 uLp Fb hdom_S).trans
      (congrArg ENNReal.ofReal
        (inner_self_pmap_re_congr (liftConstOp 3 (dGamma T)).toPMap hS_eq.symm hdom_S hdom)))

private lemma abstractCoupling_hlint_b {n'_e : ℝ} (hn' : 0 < n'_e)
    (E : ElectronCoupling n'_e (Lp ℂ 2 (volume : Measure Vec3)))
    {σ N2 : ℝ} (hσ : 0 < σ)
    {ι : Type} (b_fb : HilbertBasis ι ℂ BallFieldSpace)
    (Φ : Lp (FormH E) 2 (qMeasure ι))
    (F_kv F_fib : QSpace ι → ℝ)
    (hF_int : Integrable F_kv (qMeasure ι))
    (hF_nn : ∀ q, 0 ≤ F_kv q)
    (hfib_int : Integrable F_fib (qMeasure ι))
    (hfib_nn : ∀ q, 0 ≤ F_fib q)
    (hfib_eq : ∫ q : QSpace ι, F_fib q ∂qMeasure ι = N2)
    (heval_ae : ∀ᵐ q : QSpace ι ∂qMeasure ι,
      E.evalForm ((bandContField b_fb n'_e hn' : QSpace ι → FieldContSpace n'_e) q)
        ((Φ : QSpace ι → FormH E) q) = F_kv q + σ * F_fib q) :
    ∫⁻ q : QSpace ι, ENNReal.ofReal (E.evalForm
        ((bandContField b_fb n'_e hn' : QSpace ι → FieldContSpace n'_e) q)
        ((Φ : QSpace ι → FormH E) q)) ∂qMeasure ι =
      ENNReal.ofReal ((∫ q : QSpace ι, F_kv q ∂qMeasure ι) + σ * N2) := by
  have hsum_int : Integrable (fun q : QSpace ι => F_kv q + σ * F_fib q) (qMeasure ι) :=
    hF_int.add (hfib_int.const_mul σ)
  have hsum_nn : ∀ q : QSpace ι, 0 ≤ F_kv q + σ * F_fib q := fun q =>
    add_nonneg (hF_nn q) (mul_nonneg hσ.le (hfib_nn q))
  rw [lintegral_congr_ae (heval_ae.mono fun _ h => congrArg ENNReal.ofReal h),
    ← ofReal_integral_eq_lintegral_ofReal hsum_int (Eventually.of_forall hsum_nn),
    integral_add hF_int (hfib_int.const_mul σ),
    integral_const_mul, hfib_eq]

private lemma ennreal_cancel_sigma_b {E0 E_inf σ N2 NΦ I D : ℝ}
    {dG_form lint_form : ENNReal}
    (hE0 : E0 + σ ≤ E_inf) (hN2 : 0 ≤ N2) (hσ : 0 ≤ σ) (hI : 0 ≤ I) (hD : 0 ≤ D)
    (hE_inf : 0 ≤ E_inf)
    (hnorm_sq : NΦ = N2)
    (hdG_eq : dG_form = ENNReal.ofReal D)
    (hlint_eq : lint_form = ENNReal.ofReal (I + σ * N2))
    (hbound_ext : ENNReal.ofReal E_inf * ENNReal.ofReal NΦ ≤ dG_form + lint_form) :
    E0 * N2 ≤ I + D := by
  have hbound' : ENNReal.ofReal E_inf * ENNReal.ofReal N2 ≤
      ENNReal.ofReal D + ENNReal.ofReal (I + σ * N2) := by
    rw [← hlint_eq, ← hdG_eq, ← hnorm_sq]
    exact hbound_ext
  exact real_cancel_sigma_b hE0 hN2 hσ hI hD hE_inf hbound'

private lemma bandFreqOp_dGamma_re_nonneg_b {n_e : ℝ} {N' : ℕ}
    (ψ : Fin N' → (Vec3 → ℂ))
    (hψ_cd : ∀ k : Fin N', ContDiff ℝ 1 (ψ k))
    (hψ_supp : ∀ k : Fin N', Function.support (ψ k) ⊆ closedCenteredCube n_e)
    (Fb : Fin N' → (dGamma bandFreqOp).toPMap.domain) :
    0 ≤ (⟪bandScalarTensorState ψ hψ_cd hψ_supp Fb,
      (liftConstOp 3 (dGamma bandFreqOp)).toPMap
        ⟨bandScalarTensorState ψ hψ_cd hψ_supp Fb,
          (bandScalarTensorState_mem_bandBoxDomain ψ hψ_cd hψ_supp Fb).2.1⟩⟫_ℂ).re := by
  have h0 := (liftConstOp_isSemiboundedBelow (d := 3)
    (dGamma_isSemiboundedBelow_zero bandFreqOp bandFreqOp_isSemiboundedBelow_zero)).2
    ⟨bandScalarTensorState ψ hψ_cd hψ_supp Fb,
      (bandScalarTensorState_mem_bandBoxDomain ψ hψ_cd hψ_supp Fb).2.1⟩
  simpa using h0

private lemma abstractCoupling_bandScalar_lower_b {n'_e : ℝ} (hn' : 0 < n'_e)
    (E : ElectronCoupling n'_e (Lp ℂ 2 (volume : Measure Vec3)))
    (hE_ne : ∃ u : E.dom, u.1 ≠ 0)
    {σ E0 : ℝ} (hσ : 0 < σ)
    (hE0_le : E0 + σ ≤ hInfGroundEnergy (hn := hn') E)
    {ι : Type} (b_fb : HilbertBasis ι ℂ BallFieldSpace)
    (hb_fb : ∀ m : ι, ballFieldConj.toEquiv (b_fb m) = b_fb m)
    {N' : ℕ} (uLp : Fin N' → Lp ℂ 2 (volume : Measure Vec3))
    (vDom : Fin N' → (E.form 0).domain) (hvDom : ∀ k : Fin N', (vDom k).1 = uLp k)
    (Fb : Fin N' → (dGamma bandFreqOp).toPMap.domain)
    (S : Lp (FockSpace BallFieldSpace) 2 (volume : Measure Vec3))
    (hS_eq : S = ∑ k : Fin N', lpSmulVec (uLp k) (Fb k).1)
    (hdom : S ∈ (liftConstOp 3 (dGamma bandFreqOp)).toPMap.domain)
    (hdG_nn : 0 ≤ (⟪S, (liftConstOp 3 (dGamma bandFreqOp)).toPMap ⟨S, hdom⟩⟫_ℂ).re)
    (F_kv F_fib : QSpace ι → ℝ)
    (hF_int : Integrable F_kv (qMeasure ι))
    (hF_nn : ∀ q, 0 ≤ F_kv q)
    (hfib_int : Integrable F_fib (qMeasure ι))
    (hfib_nn : ∀ q, 0 ≤ F_fib q)
    (hfib_eq : ∫ q : QSpace ι, F_fib q ∂qMeasure ι = ‖S‖ ^ 2)
    (hpt : ∀ᵐ q : QSpace ι ∂qMeasure ι,
      E.evalForm ((bandContField b_fb n'_e hn' : QSpace ι → FieldContSpace n'_e) q)
        ⟨∑ k : Fin N', ((wisEquiv ballFieldConj b_fb hb_fb (Fb k).1 : QSpace ι → ℂ) q) • vDom k⟩ =
      F_kv q + σ * F_fib q) :
    E0 * ‖S‖ ^ 2 ≤
      (∫ q : QSpace ι, F_kv q ∂qMeasure ι) +
      (⟪S, (liftConstOp 3 (dGamma bandFreqOp)).toPMap ⟨S, hdom⟩⟫_ℂ).re := by
  let fQ : Fin N' → Lp ℂ 2 (qMeasure ι) := fun k => wisEquiv ballFieldConj b_fb hb_fb (Fb k).1
  let Φ : Lp (FormH E) 2 (qMeasure ι) := ∑ k : Fin N', prodState (fQ k) (⟨vDom k⟩ : FormH E)
  have hcomp_Φ : (formToHilbert E).compLp Φ = ∑ k : Fin N', prodState (fQ k) (uLp k) := by
    rw [formToHilbert_compLp_sum_prodState_b E fQ (fun k => (⟨vDom k⟩ : FormH E))]
    exact Finset.sum_congr rfl fun k _ => by rw [formToHilbert_apply E ⟨vDom k⟩, hvDom k]
  have heval_ae := formH_prodState_sum_eval_ae_b E
    (bandContField b_fb n'_e hn' : QSpace ι → FieldContSpace n'_e) fQ vDom
    (fun q => F_kv q + σ * F_fib q) hpt
  exact ennreal_cancel_sigma_b hE0_le (sq_nonneg _) hσ.le (integral_nonneg hF_nn) hdG_nn
    (hInfGroundEnergy_nonneg (hn := hn') E)
    (abstractCoupling_norm_sq_b E b_fb hb_fb uLp (fun k => (Fb k).1) Φ hcomp_Φ S hS_eq)
    (abstractCoupling_hdG_b E bandFreqOp bandFreqOp_isSemiboundedBelow_zero b_fb hb_fb
      uLp Fb Φ hcomp_Φ S hS_eq hdom)
    (abstractCoupling_hlint_b hn' E hσ b_fb Φ F_kv F_fib hF_int hF_nn hfib_int hfib_nn hfib_eq heval_ae)
    (hInfGroundEnergy_mul_norm_sq_le_ballField_b hn' E hE_ne b_fb hb_fb Φ)

/-- **Continuum `bandScalarTensorState` Lower Bound from `hInfGroundEnergy (perturbedBoxCoupling ...)`**:
for any `0 < n_e ≤ n'_e`, `c > 0`, `e : ℝ`, `σ > 0`, bounded `L_pot`-Lipschitz `V`, and any
`E0 : ℝ` with `E0 + σ ≤ hInfGroundEnergy (perturbedBoxCoupling ...)`, every finite tensor-product
box state `bandScalarTensorState ψ hψ_cd hψ_supp Fb` satisfies the exact continuum box form
lower bound with `E0` (canceling `+ σ`). -/
theorem perturbedBoxCoupling_bandScalar_lower {n_e n'_e : ℝ} (hn : 0 < n_e) (hle : n_e ≤ n'_e)
    {c : ℝ} (hc : 0 < c) (e : ℝ)
    {M_pot L_pot σ : ℝ} (V : FieldContSpace n'_e → Vec3 → ℝ)
    (hV_c : Continuous (fun p : FieldContSpace n'_e × Vec3 => V p.1 p.2))
    (hV_Icc : ∀ a x, 0 ≤ V a x ∧ V a x ≤ M_pot)
    (hL_nn : 0 ≤ L_pot)
    (hV_lip : ∀ a b x, |V (a + b) x - V a x| ≤ L_pot * ‖b‖)
    (hσ : 0 < σ)
    {E0 : ℝ}
    (hE0_le : E0 + σ ≤
      hInfGroundEnergy (hn := lt_of_lt_of_le hn hle)
        (perturbedBoxCoupling hle hc e V hV_c hV_Icc hL_nn hV_lip hσ))
    {ι : Type} (b_fb : HilbertBasis ι ℂ BallFieldSpace)
    (hb_fb : ∀ m : ι, ballFieldConj.IsReal (b_fb m))
    {N' : ℕ} (ψ : Fin N' → (Vec3 → ℂ))
    (hψ_cd : ∀ k : Fin N', ContDiff ℝ 1 (ψ k))
    (hψ_supp : ∀ k : Fin N', Function.support (ψ k) ⊆ closedCenteredCube n_e)
    (Fb : Fin N' → (dGamma bandFreqOp).toPMap.domain) :
    let hn' : 0 < n'_e := lt_of_lt_of_le hn hle
    E0 * ‖bandScalarTensorState ψ hψ_cd hψ_supp Fb‖ ^ 2 ≤
      ∫ q : QSpace ι,
        ((c / 2) * ∑ μ : Fin 3,
            ∫ x : Vec3, ‖bandScalarKinFiber b_fb hb_fb n_e hn (-e) μ ψ Fb q x‖ ^ 2 ∂volume +
          ∫ x : Vec3, V ((bandContField b_fb n'_e hn' : QSpace ι → FieldContSpace n'_e) q) x *
            ‖bandScalarFiber b_fb hb_fb ψ Fb q x‖ ^ 2 ∂volume) ∂qMeasure ι +
      (⟪bandScalarTensorState ψ hψ_cd hψ_supp Fb,
        (liftConstOp 3 (dGamma bandFreqOp)).toPMap
          ⟨bandScalarTensorState ψ hψ_cd hψ_supp Fb,
            (bandScalarTensorState_mem_bandBoxDomain ψ hψ_cd hψ_supp Fb).2.1⟩⟫_ℂ).re := by
  intro hn'
  let uLp : Fin N' → Lp ℂ 2 (volume : Measure Vec3) := fun k =>
    (memLp_of_contDiff_support_subset_cube_b (hψ_cd k) (hψ_supp k)).toLp (ψ k)
  have hu_dom : ∀ k : Fin N', uLp k ∈ dirichletBoxDom n_e := fun k =>
    bandScalar_mem_dirichletBoxDom_b hn (hψ_cd k) (hψ_supp k)
  have hkin_int : Integrable (fun q : QSpace ι =>
      (c / 2) * ∑ μ : Fin 3,
        ∫ x : Vec3, ‖bandScalarKinFiber b_fb hb_fb n_e hn (-e) μ ψ Fb q x‖ ^ 2 ∂volume) (qMeasure ι) :=
    (integrable_finsetSum Finset.univ fun μ _ =>
      integrable_bandScalarKinFiber_sq_b hn e b_fb hb_fb μ ψ hψ_cd hψ_supp Fb).const_mul (c / 2)
  have hV_int_q : Integrable (fun q : QSpace ι =>
      ∫ x : Vec3, V ((bandContField b_fb n'_e hn' : QSpace ι → FieldContSpace n'_e) q) x *
        ‖bandScalarFiber b_fb hb_fb ψ Fb q x‖ ^ 2 ∂volume) (qMeasure ι) :=
    integrable_bandScalarPot_b hn' V hV_c hV_Icc b_fb hb_fb ψ hψ_cd hψ_supp Fb
  refine abstractCoupling_bandScalar_lower_b hn'
    (perturbedBoxCoupling hle hc e V hV_c hV_Icc hL_nn hV_lip hσ)
    (perturbedBoxCoupling_nonempty hn hle hc e V hV_c hV_Icc hL_nn hV_lip hσ)
    hσ hE0_le b_fb hb_fb uLp (fun k => ⟨uLp k, hu_dom k⟩) (fun _ => rfl) Fb
    (bandScalarTensorState ψ hψ_cd hψ_supp Fb)
    (bandScalarTensorState_eq_sum_b ψ hψ_cd hψ_supp Fb)
    (bandScalarTensorState_mem_bandBoxDomain ψ hψ_cd hψ_supp Fb).2.1
    (bandFreqOp_dGamma_re_nonneg_b ψ hψ_cd hψ_supp Fb)
    (fun q => (c / 2) * ∑ μ : Fin 3,
        ∫ x : Vec3, ‖bandScalarKinFiber b_fb hb_fb n_e hn (-e) μ ψ Fb q x‖ ^ 2 ∂volume +
      ∫ x : Vec3, V ((bandContField b_fb n'_e hn' : QSpace ι → FieldContSpace n'_e) q) x *
        ‖bandScalarFiber b_fb hb_fb ψ Fb q x‖ ^ 2 ∂volume)
    (fun q => ∫ x : Vec3, ‖bandScalarFiber b_fb hb_fb ψ Fb q x‖ ^ 2 ∂volume)
    (hkin_int.add hV_int_q)
    (fun q => add_nonneg
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _))
      (integral_nonneg fun x => mul_nonneg (hV_Icc _ x).1 (sq_nonneg _)))
    (integrable_bandScalarFiber_norm_sq_b b_fb hb_fb ψ hψ_cd hψ_supp Fb)
    (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (integral_bandScalarFiber_norm_sq_eq_b b_fb hb_fb ψ hψ_cd hψ_supp Fb) ?_
  filter_upwards [bandContField_restrict_ae b_fb hb_fb hn hle] with q hrest
  have hrest_eq : restrictFieldCont hle
      ((bandContField b_fb n'_e hn' : QSpace ι → FieldContSpace n'_e) q) =
      (bandContField b_fb n_e hn : QSpace ι → FieldContSpace n_e) q := by
    ext x i; exact congrArg (fun v : Vec3 => v i) (hrest x)
  exact (perturbedBoxCoupling_evalForm_eq hle hc e V hV_c hV_Icc hL_nn hV_lip hσ _ _).trans
    (perturbedBoxForm_eval_bandScalar_eq hn hle hc e V hV_c hV_Icc hσ b_fb hb_fb
      ψ hψ_cd hψ_supp Fb uLp (fun _ => rfl) hu_dom q hrest_eq)

end ContinuumBandScalarEval

/-! ### Section 4: Unconditional Concrete `hBox` for Every `ConcreteDesign α κ` -/

section ConcreteBoxLowerBound

private lemma perturbedGroundEnergyCont_torus_eq {α κ : ℝ} (D : ConcreteDesign α κ)
    {lam : ℝ} (hs0 : 0 < D.s lam) (hn : 0 < D.n_e lam) (hn' : 0 < D.n'_e lam)
    (hle : D.n_e lam ≤ D.n'_e lam) (hlam0 : 0 < lam)
    {M_pot : ℝ}
    (hV_c : Continuous (fun p : FieldContSpace (D.n'_e lam) × Vec3 =>
      (D.t_star / 2) * D.F_en lam * (1 - concreteMassIndicatorXi0 (PartII.blockDivFreeProj (D.s lam) hs0)
        (D.τ lam) (D.b_θ lam) (D.g_s lam) (D.R_c lam) D.M₀ (D.r_W lam) (D.w lam) (D.W_star lam)
        (D.τ_w lam) (D.b lam) (D.g_w lam) (D.ρ lam) (D.W_star lam) (D.Mw_star lam)
        (cubeTranslateCLM (D.n'_e lam) hn' (D.R_loc lam) p.2 p.1))))
    (hV_Icc : ∀ a x,
      0 ≤ (D.t_star / 2) * D.F_en lam * (1 - concreteMassIndicatorXi0 (PartII.blockDivFreeProj (D.s lam) hs0)
        (D.τ lam) (D.b_θ lam) (D.g_s lam) (D.R_c lam) D.M₀ (D.r_W lam) (D.w lam) (D.W_star lam)
        (D.τ_w lam) (D.b lam) (D.g_w lam) (D.ρ lam) (D.W_star lam) (D.Mw_star lam)
        (cubeTranslateCLM (D.n'_e lam) hn' (D.R_loc lam) x a)) ∧
      (D.t_star / 2) * D.F_en lam * (1 - concreteMassIndicatorXi0 (PartII.blockDivFreeProj (D.s lam) hs0)
        (D.τ lam) (D.b_θ lam) (D.g_s lam) (D.R_c lam) D.M₀ (D.r_W lam) (D.w lam) (D.W_star lam)
        (D.τ_w lam) (D.b lam) (D.g_w lam) (D.ρ lam) (D.W_star lam) (D.Mw_star lam)
        (cubeTranslateCLM (D.n'_e lam) hn' (D.R_loc lam) x a)) ≤ M_pot)
    (L : ℕ) (q : EuclideanSpace ℝ (SincIdx L)) :
    let Ξ₀ := concreteMassIndicatorXi0 (PartII.blockDivFreeProj (D.s lam) hs0)
      (D.τ lam) (D.b_θ lam) (D.g_s lam) (D.R_c lam) D.M₀ (D.r_W lam) (D.w lam) (D.W_star lam)
      (D.τ_w lam) (D.b lam) (D.g_w lam) (D.ρ lam) (D.W_star lam) (D.Mw_star lam)
    let V : FieldContSpace (D.n'_e lam) → Vec3 → ℝ := fun a x =>
      (D.t_star / 2) * D.F_en lam * (1 - Ξ₀ (cubeTranslateCLM (D.n'_e lam) hn' (D.R_loc lam) x a))
    perturbedGroundEnergyCont hle (kinCoeff lam) (Real.sqrt (4 * Real.pi * α)) V 1
        (torusPhysFieldCont L (D.n'_e lam) halfVec q.ofLp) =
      torusPerturbedGroundEnergy α D hs0 hn' L q + 1 := by
  intro Ξ₀ V
  have hU_eq : openCenteredCube (D.n_e lam) = openCube (0 : Vec3) (D.n_e lam) :=
    openCenteredCube_eq_openCube_zero (D.n_e lam)
  let eState : ElectronState (openCenteredCube (D.n_e lam)) ≃
      ElectronState (openCube (0 : Vec3) (D.n_e lam)) :=
    { toFun := fun ψ =>
        { val := ψ.val
          grad := ψ.grad
          hasWeakGrad := ψ.hasWeakGrad
          vanish_outside := fun x hx => ψ.vanish_outside x (hU_eq.symm ▸ hx)
          norm_sq_eq_one := by rw [← hU_eq]; exact ψ.norm_sq_eq_one }
      invFun := fun ψ =>
        { val := ψ.val
          grad := ψ.grad
          hasWeakGrad := ψ.hasWeakGrad
          vanish_outside := fun x hx => ψ.vanish_outside x (hU_eq ▸ hx)
          norm_sq_eq_one := by rw [hU_eq]; exact ψ.norm_sq_eq_one }
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hstate_eq : ∀ ψ : ElectronState (openCenteredCube (D.n_e lam)),
      perturbedStateEnergy hle (kinCoeff lam) (Real.sqrt (4 * Real.pi * α)) V 1
          (torusPhysFieldCont L (D.n'_e lam) halfVec q.ofLp) ψ =
        torusPerturbedElectronEnergy α D hs0 hn' L q (eState ψ) + 1 := fun ψ => by
    unfold perturbedStateEnergy torusPerturbedElectronEnergy electronEnergy
    have hkin : ∫ x in openCenteredCube (D.n_e lam),
          magGradSq (fun y => Real.sqrt (4 * Real.pi * α) •
            fieldContExt (restrictFieldCont hle (torusPhysFieldCont L (D.n'_e lam) halfVec q.ofLp)) y)
            ψ.val ψ.grad x =
        ∫ x in openCube (0 : Vec3) (D.n_e lam),
          magGradSq (fun y => Real.sqrt (4 * Real.pi * α) •
            torusPhysFieldVecReal L halfVec q.ofLp y) ψ.val ψ.grad x := by
      rw [← hU_eq]
      refine setIntegral_congr_fun (measurableSet_openCenteredCube _) fun x hx => ?_
      unfold magGradSq
      dsimp only
      rw [restrictFieldCont_torusPhysFieldCont,
        fieldContExt_of_mem _ (openCenteredCube_subset_closedCenteredCube _ hx)]
      rfl
    have hV_eq : ∀ x : Vec3, V (torusPhysFieldCont L (D.n'_e lam) halfVec q.ofLp) x =
        (D.t_star / 2) * D.F_en lam * (1 - torusMassIndicator D hs0 hn' L q x) := fun x => by
      dsimp only [V, Ξ₀]
      rw [torusPhysFieldCont_eq_torusFieldCont]
      rfl
    have hwg1 : MemLp ψ.val 2 volume := by simpa only [Measure.restrict_univ] using ψ.hasWeakGrad.1
    have hnorm_int : IntegrableOn (fun x : Vec3 => ‖ψ.val x‖ ^ 2) (openCenteredCube (D.n_e lam)) volume :=
      hwg1.norm.integrable_sq.mono_measure Measure.restrict_le_self
    have hV_c' : Continuous (fun p : FieldContSpace (D.n'_e lam) × Vec3 => V p.1 p.2) := hV_c
    have hpot_int : IntegrableOn (fun x : Vec3 =>
        V (torusPhysFieldCont L (D.n'_e lam) halfVec q.ofLp) x * ‖ψ.val x‖ ^ 2)
        (openCenteredCube (D.n_e lam)) volume := by
      refine (hnorm_int.const_mul M_pot).mono'
        ((continuous_uncurry_right_b hV_c' (torusPhysFieldCont L (D.n'_e lam) halfVec q.ofLp)).aestronglyMeasurable.mul
          hnorm_int.aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hV_Icc _ x).1 (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hV_Icc _ x).2 (sq_nonneg _)
    have hpot_eq : ∫ x in openCenteredCube (D.n_e lam),
          (V (torusPhysFieldCont L (D.n'_e lam) halfVec q.ofLp) x + 1) * ‖ψ.val x‖ ^ 2 =
        (∫ x in openCube (0 : Vec3) (D.n_e lam),
          ((D.t_star / 2) * D.F_en lam * (1 - torusMassIndicator D hs0 hn' L q x)) * ‖ψ.val x‖ ^ 2) + 1 := by
      have hsplit : ∫ x in openCenteredCube (D.n_e lam),
            (V (torusPhysFieldCont L (D.n'_e lam) halfVec q.ofLp) x + 1) * ‖ψ.val x‖ ^ 2 =
          ∫ x in openCenteredCube (D.n_e lam),
            (V (torusPhysFieldCont L (D.n'_e lam) halfVec q.ofLp) x * ‖ψ.val x‖ ^ 2 + ‖ψ.val x‖ ^ 2) :=
        setIntegral_congr_fun (measurableSet_openCenteredCube _) fun x _ => by ring
      rw [hsplit, integral_add hpot_int hnorm_int, ψ.norm_sq_eq_one, ← hU_eq]
      exact congrArg (· + 1) (setIntegral_congr_fun (measurableSet_openCenteredCube _) fun x _ => by
        rw [hV_eq x])
    have hev_val : (eState ψ).val = ψ.val := rfl
    have hev_grad : (eState ψ).grad = ψ.grad := rfl
    rw [hkin, hpot_eq, hev_val, hev_grad]; ring
  have : Nonempty (ElectronState (openCenteredCube (D.n_e lam))) :=
    electronState_nonempty (isOpen_openCenteredCube _) (openCenteredCube_nonempty hn)
  have : Nonempty (ElectronState (openCube (0 : Vec3) (D.n_e lam))) := ⟨eState (Classical.arbitrary _)⟩
  have hbdd1 : BddBelow (Set.range (perturbedStateEnergy hle (kinCoeff lam) (Real.sqrt (4 * Real.pi * α)) V 1
      (torusPhysFieldCont L (D.n'_e lam) halfVec q.ofLp))) :=
    ⟨0, by rintro _ ⟨ψ, rfl⟩; exact perturbedStateEnergy_nonneg hle (kinCoeff_pos hlam0).le _ hV_Icc zero_le_one _ ψ⟩
  have hbdd2 : BddBelow (Set.range (torusPerturbedElectronEnergy α D hs0 hn' L q)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨ψ, rfl⟩
    have h1 := perturbedStateEnergy_nonneg hle (kinCoeff_pos hlam0).le (Real.sqrt (4 * Real.pi * α))
      hV_Icc zero_le_one (torusPhysFieldCont L (D.n'_e lam) halfVec q.ofLp) (eState.symm ψ)
    unfold torusPerturbedElectronEnergy
    refine add_nonneg (electronEnergy_nonneg (kinCoeff_pos hlam0).le _ _ _ _ _)
      (setIntegral_nonneg (measurableSet_openCube _ _) fun x _ => ?_)
    have hv := (hV_Icc (torusPhysFieldCont L (D.n'_e lam) halfVec q.ofLp) x).1
    rw [torusPhysFieldCont_eq_torusFieldCont] at hv
    exact mul_nonneg hv (sq_nonneg _)
  apply le_antisymm
  · suffices hsub : perturbedGroundEnergyCont hle (kinCoeff lam) (Real.sqrt (4 * Real.pi * α)) V 1
        (torusPhysFieldCont L (D.n'_e lam) halfVec q.ofLp) - 1 ≤
        torusPerturbedGroundEnergy α D hs0 hn' L q by
      linarith only [hsub]
    refine le_ciInf fun φ => ?_
    have hle1 := ciInf_le hbdd1 (eState.symm φ)
    rw [hstate_eq (eState.symm φ), eState.apply_symm_apply] at hle1
    change perturbedGroundEnergyCont hle (kinCoeff lam) (Real.sqrt (4 * Real.pi * α)) V 1
        (torusPhysFieldCont L (D.n'_e lam) halfVec q.ofLp) ≤
      torusPerturbedElectronEnergy α D hs0 hn' L q φ + 1 at hle1
    linarith only [hle1]
  · suffices hsub : torusPerturbedGroundEnergy α D hs0 hn' L q + 1 ≤
        perturbedGroundEnergyCont hle (kinCoeff lam) (Real.sqrt (4 * Real.pi * α)) V 1
          (torusPhysFieldCont L (D.n'_e lam) halfVec q.ofLp) by
      exact hsub
    refine le_ciInf fun ψ => ?_
    rw [hstate_eq ψ]
    have hle2 := ciInf_le hbdd2 (eState ψ)
    change torusPerturbedGroundEnergy α D hs0 hn' L q ≤
      torusPerturbedElectronEnergy α D hs0 hn' L q (eState ψ) at hle2
    linarith only [hle2]

/-- Generic periodization lift: any uniform odd-`L` (`L ≥ L_min`) torus Schrödinger lower bound
for `W_torus L q` with `perturbedGroundEnergyCont (torusPhysFieldCont L ...) = W_torus L q + 1`
lifts to `E0 + 1 ≤ hInfGroundEnergy (perturbedBoxCoupling ... σ=1)`. -/
private lemma hInfGroundEnergy_ge_of_odd_torus_lower {n_e n'_e : ℝ} (hn : 0 < n_e)
    (hle : n_e ≤ n'_e) {c : ℝ} (hc : 0 < c) (e : ℝ)
    {M_pot L_pot : ℝ} (V : FieldContSpace n'_e → Vec3 → ℝ)
    (hV_c : Continuous (fun p : FieldContSpace n'_e × Vec3 => V p.1 p.2))
    (hV_Icc : ∀ a x, 0 ≤ V a x ∧ V a x ≤ M_pot)
    (hL_nn : 0 ≤ L_pot)
    (hV_lip : ∀ a b x, |V (a + b) x - V a x| ≤ L_pot * ‖b‖)
    (W_torus : (L : ℕ) → EuclideanSpace ℝ (SincIdx L) → ℝ)
    (hW_eq : ∀ (L : ℕ) (q : EuclideanSpace ℝ (SincIdx L)),
      perturbedGroundEnergyCont hle c e V 1 (torusPhysFieldCont L n'_e halfVec q.ofLp) =
        W_torus L q + 1)
    {E0 : ℝ} {L_min : ℕ}
    (htorus : ∀ {L : ℕ}, Odd L → L_min ≤ L →
      ∀ {Ψ : EuclideanSpace ℝ (Fin (3 * L ^ 3)) → ℂ},
        ContDiff ℝ 1 Ψ → HasCompactSupport Ψ →
        E0 * ∫ p, ‖Ψ p‖ ^ 2 ∂volume ≤
          torusHfForm L halfVec volume Ψ +
            ∫ p, W_torus L ((sincVecEquiv L).symm p) * ‖Ψ p‖ ^ 2 ∂volume) :
    E0 + 1 ≤
      hInfGroundEnergy (hn := lt_of_lt_of_le hn hle)
        (perturbedBoxCoupling hle hc e V hV_c hV_Icc hL_nn hV_lip zero_lt_one) := by
  let E := perturbedBoxCoupling hle hc e V hV_c hV_Icc hL_nn hV_lip zero_lt_one
  have hE_ne : ∃ u : E.dom, u.1 ≠ 0 := dirichletCoupling_nonempty hn hc e
  have htend := tendsto_hTorusGroundEnergy (hn := lt_of_lt_of_le hn hle) E hE_ne
  have hodd_tend : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun N => ⟨N, fun n hn => by omega⟩
  refine ge_of_tendsto (htend.comp hodd_tend) ?_
  filter_upwards [eventually_ge_atTop L_min] with n hn_ge
  have hL_odd : Odd (2 * n + 1) := ⟨n, rfl⟩
  have hL_ge : L_min ≤ 2 * n + 1 := by omega
  obtain ⟨A, B, hA0, hB0, hAB⟩ := perturbedGroundEnergyCont_quad_bound hn hle hc.le
    e V hV_c hV_Icc zero_le_one (2 * n + 1)
  refine hTorusGroundEnergy_ge_of_schrodinger_lower hL_odd (hn := lt_of_lt_of_le hn hle) E hE_ne
    (fun a => perturbedGroundEnergyCont_nonneg hle hc.le _ hV_Icc zero_le_one a)
    (continuous_perturbedGroundEnergyCont hn hle hc _ V hV_c hV_Icc hL_nn hV_lip zero_lt_one)
    (fun a u => perturbedGroundEnergyCont_mul_norm_sq_le_coupling hn hle hc _ V hV_c hV_Icc
      hL_nn hV_lip zero_lt_one a u)
    hA0 hB0 hAB ?_
  intro Ψ hcd hcs hint
  have htor := htorus hL_odd hL_ge hcd hcs
  have hΨ2_int : Integrable (fun p : EuclideanSpace ℝ (Fin (3 * (2 * n + 1) ^ 3)) => ‖Ψ p‖ ^ 2) volume :=
    (hcd.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (hcs.of_isClosed_subset isClosed_closure (closure_mono fun q hq => by
        simp only [Function.mem_support, ne_eq] at hq ⊢
        intro h0; exact hq (by simp only [Pi.pow_apply, h0, norm_zero, zero_pow two_ne_zero])))
  have hint_sub : Integrable (fun p : EuclideanSpace ℝ (Fin (3 * (2 * n + 1) ^ 3)) =>
      W_torus (2 * n + 1) ((sincVecEquiv (2 * n + 1)).symm p) * ‖Ψ p‖ ^ 2) volume := by
    have hsub_eq : (fun p : EuclideanSpace ℝ (Fin (3 * (2 * n + 1) ^ 3)) =>
        W_torus (2 * n + 1) ((sincVecEquiv (2 * n + 1)).symm p) * ‖Ψ p‖ ^ 2) =
        fun p => perturbedGroundEnergyCont hle c e V 1
            (torusPhysFieldCont (2 * n + 1) n'_e halfVec ((sincVecEquiv (2 * n + 1)).symm p).ofLp) *
            ‖Ψ p‖ ^ 2 - ‖Ψ p‖ ^ 2 := by
      funext p; rw [hW_eq (2 * n + 1) ((sincVecEquiv (2 * n + 1)).symm p)]; ring
    rw [hsub_eq]; exact hint.sub hΨ2_int
  have hint_split : ∫ p, perturbedGroundEnergyCont hle c e V 1
        (torusPhysFieldCont (2 * n + 1) n'_e halfVec ((sincVecEquiv (2 * n + 1)).symm p).ofLp) *
        ‖Ψ p‖ ^ 2 ∂volume =
      (∫ p, W_torus (2 * n + 1) ((sincVecEquiv (2 * n + 1)).symm p) * ‖Ψ p‖ ^ 2 ∂volume) +
        ∫ p, ‖Ψ p‖ ^ 2 ∂volume := by
    have heq : (fun p : EuclideanSpace ℝ (Fin (3 * (2 * n + 1) ^ 3)) =>
        perturbedGroundEnergyCont hle c e V 1
          (torusPhysFieldCont (2 * n + 1) n'_e halfVec ((sincVecEquiv (2 * n + 1)).symm p).ofLp) *
          ‖Ψ p‖ ^ 2) =
        fun p => W_torus (2 * n + 1) ((sincVecEquiv (2 * n + 1)).symm p) * ‖Ψ p‖ ^ 2 + ‖Ψ p‖ ^ 2 := by
      funext p; rw [hW_eq (2 * n + 1) ((sincVecEquiv (2 * n + 1)).symm p)]; ring
    rw [heq, integral_add hint_sub hΨ2_int]
  rw [hint_split]
  linarith only [htor]

/-- **Main Wave 13C-2 Theorem — Unconditional Continuum Box Lower Bound (`hBox`)**:
for every `α > 0`, `κ < 1`, and `D : ConcreteDesign α κ`, discharges the exact box lower bound
hypothesis `hBox` of `MassEventDesign.paperII_theorem_B_and_C_of_box_and_surgery` with
`ε₁ = torusEps1 D` and `c_BO = torusCBO α D`! -/
theorem paperII_hBox_concrete {α κ : ℝ} (hα : 0 < α) (hκ1 : κ < 1) (D : ConcreteDesign α κ) :
    ∀ᶠ lam : ℝ in atTop,
      ∀ (hs : 0 < D.s lam) (hn : 0 < D.n_e lam) (hn' : 0 < D.n'_e lam),
        ∀ {ι : Type} (b_fb : HilbertBasis ι ℂ BallFieldSpace)
          (hb_fb : ∀ m : ι, ballFieldConj.IsReal (b_fb m))
          {N' : ℕ} (ψ : Fin N' → (Vec3 → ℂ))
          (hψ_cd : ∀ k : Fin N', ContDiff ℝ 1 (ψ k))
          (hψ_supp : ∀ k : Fin N', Function.support (ψ k) ⊆ closedCenteredCube (D.n_e lam))
          (Fb : Fin N' → (dGamma bandFreqOp).toPMap.domain),
          ((1 - torusEps1 D lam + D.t_star / 2) * D.F_en lam - torusCBO α D lam) *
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
                  (bandScalarTensorState_mem_bandBoxDomain ψ hψ_cd hψ_supp Fb).2.1⟩⟫_ℂ).re := by
  filter_upwards [D.ev_geom hα, ev_torusMassLocHyp hα hκ1 D,
    paperII_torus_perturbed_ground_energy_lower hα hκ1 D] with lam hgeom hhyp htorus
  intro hs hn hn' ι b_fb hb_fb N' ψ hψ_cd hψ_supp Fb
  rcases hgeom with ⟨_, _, _, _, _, hτ, hbθ, hgs, hRc, hM₀, hw, hw_lt, hWs, _, _,
    hτw, hb, hgw, hρ, hMws, hRloc_nn, hRloc1, hRloc2, hne_n', _, _, hFen0, _⟩
  rcases hhyp with ⟨hlam0, _, _, _, _, _, _, _⟩
  have hle : D.n_e lam ≤ D.n'_e lam := by linarith only [hne_n', hRloc_nn]
  have hkc0 : 0 < kinCoeff lam := kinCoeff_pos hlam0
  have htc_nn : 0 ≤ (D.t_star / 2) * D.F_en lam :=
    mul_nonneg (div_nonneg D.ht_pos.le zero_le_two) hFen0.le
  let Ξ₀ : RealFieldL2 → ℝ := concreteMassIndicatorXi0 (PartII.blockDivFreeProj (D.s lam) hs)
    (D.τ lam) (D.b_θ lam) (D.g_s lam) (D.R_c lam) D.M₀ (D.r_W lam) (D.w lam) (D.W_star lam)
    (D.τ_w lam) (D.b lam) (D.g_w lam) (D.ρ lam) (D.W_star lam) (D.Mw_star lam)
  have hXi_props := paperII_massIndicatorXi0_props (PartII.blockDivFreeProj (D.s lam) hs)
    hτ hbθ hgs hRc hM₀ hw hw_lt hWs hτw hb hgw hρ hWs hMws hRloc1 hRloc2
  let L_Ξ : ℝ := concreteMassXi0LipConst (D.τ lam) (D.b_θ lam) (D.g_s lam) D.M₀
    (D.r_W lam) (D.W_star lam) (D.τ_w lam) (D.b lam) (D.g_w lam) (D.ρ lam) (D.W_star lam) (D.Mw_star lam)
  have hXi_Icc : ∀ A : RealFieldL2, 0 ≤ Ξ₀ A ∧ Ξ₀ A ≤ 1 := hXi_props.1
  have hXi_c : Continuous Ξ₀ := hXi_props.2.1.continuous
  have hLΞ_nn : 0 ≤ L_Ξ := hXi_props.2.2.2.1
  have hXi_lip : ∀ A B : RealFieldL2, |Ξ₀ A - Ξ₀ B| ≤ L_Ξ * ‖A - B‖ := hXi_props.2.2.2.2
  let V : FieldContSpace (D.n'_e lam) → Vec3 → ℝ := fun a x =>
    (D.t_star / 2) * D.F_en lam * (1 - Ξ₀ (cubeTranslateCLM (D.n'_e lam) hn' (D.R_loc lam) x a))
  have hV_c : Continuous (fun p : FieldContSpace (D.n'_e lam) × Vec3 => V p.1 p.2) :=
    continuous_const.mul (continuous_const.sub (continuous_comp_cubeTranslate_b hn' hXi_c))
  have hV_Icc : ∀ a x, 0 ≤ V a x ∧ V a x ≤ (D.t_star / 2) * D.F_en lam := fun a x => by
    have hI := hXi_Icc (cubeTranslateCLM (D.n'_e lam) hn' (D.R_loc lam) x a)
    dsimp only [V]
    refine ⟨mul_nonneg htc_nn (sub_nonneg.2 hI.2), ?_⟩
    exact (mul_le_mul_of_nonneg_left (sub_le_self 1 hI.1) htc_nn).trans_eq (mul_one _)
  let L_pot : ℝ := (D.t_star / 2) * D.F_en lam * L_Ξ *
    Real.sqrt (volume.real (Metric.closedBall (0 : Vec3) (D.R_loc lam)))
  have hL_nn : 0 ≤ L_pot := by dsimp only [L_pot]; positivity
  have hV_lip : ∀ a b x, |V (a + b) x - V a x| ≤ L_pot * ‖b‖ := fun a b x => by
    dsimp only [V, L_pot]
    have hrew : (D.t_star / 2) * D.F_en lam * (1 - Ξ₀ (cubeTranslateCLM (D.n'_e lam) hn' (D.R_loc lam) x (a + b))) -
        (D.t_star / 2) * D.F_en lam * (1 - Ξ₀ (cubeTranslateCLM (D.n'_e lam) hn' (D.R_loc lam) x a)) =
        -((D.t_star / 2) * D.F_en lam) *
          (Ξ₀ (cubeTranslateCLM (D.n'_e lam) hn' (D.R_loc lam) x (a + b)) -
            Ξ₀ (cubeTranslateCLM (D.n'_e lam) hn' (D.R_loc lam) x a)) := by ring
    rw [hrew, abs_mul, abs_neg, abs_of_nonneg htc_nn]
    have hsub_eq : cubeTranslateCLM (D.n'_e lam) hn' (D.R_loc lam) x (a + b) -
        cubeTranslateCLM (D.n'_e lam) hn' (D.R_loc lam) x a =
        cubeTranslateCLM (D.n'_e lam) hn' (D.R_loc lam) x b := by
      rw [map_add, add_sub_cancel_left]
    have h1 : |Ξ₀ (cubeTranslateCLM (D.n'_e lam) hn' (D.R_loc lam) x (a + b)) -
        Ξ₀ (cubeTranslateCLM (D.n'_e lam) hn' (D.R_loc lam) x a)| ≤
        L_Ξ * ‖cubeTranslateCLM (D.n'_e lam) hn' (D.R_loc lam) x b‖ := by
      rw [← hsub_eq]
      exact hXi_lip _ _
    have h2 : L_Ξ * ‖cubeTranslateCLM (D.n'_e lam) hn' (D.R_loc lam) x b‖ ≤
        L_Ξ * (Real.sqrt (volume.real (Metric.closedBall (0 : Vec3) (D.R_loc lam))) * ‖b‖) :=
      mul_le_mul_of_nonneg_left (norm_cubeTranslateCLM_le (D.n'_e lam) hn' (D.R_loc lam) x b) hLΞ_nn
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) htc_nn
    refine h3.trans_eq ?_; ring
  have hE0_inf := hInfGroundEnergy_ge_of_odd_torus_lower hn hle hkc0 (Real.sqrt (4 * Real.pi * α))
    V hV_c hV_Icc hL_nn hV_lip
    (fun L q => torusPerturbedGroundEnergy α D hs hn' L q)
    (fun L q => perturbedGroundEnergyCont_torus_eq D hs hn hn' hle hlam0 hV_c hV_Icc L q)
    (fun {_} hodd hge {_} hcd hcs => htorus hs hn' hodd hge hcd hcs)
  exact perturbedBoxCoupling_bandScalar_lower hn hle hkc0 (Real.sqrt (4 * Real.pi * α))
    V hV_c hV_Icc hL_nn hV_lip zero_lt_one hE0_inf b_fb hb_fb ψ hψ_cd hψ_supp Fb

end ConcreteBoxLowerBound

end PauliFierzUV.PaperII.PartII
