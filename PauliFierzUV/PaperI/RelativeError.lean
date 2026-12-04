import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PauliFierzUV.Foundations.Analysis.Sobolev.WeakGrad
import PauliFierzUV.PaperI.ConfigBO
import PauliFierzUV.PaperI.FinalAssembly
import PauliFierzUV.PaperI.IMSBridge
import PauliFierzUV.PaperI.NeumannLower.CurrentAndFloor
import PauliFierzUV.PaperI.Periodization
import PauliFierzUV.PaperI.TorusSchrodingerBridge
import PauliFierzUV.PaperI.UpperBound

/-!
# Paper I, Section 8.1–8.2 (`prop:relerr`): Relative Error Assembly

Paper I is arXiv:2610.34122. This module connects the continuum IMS localization
(`IMSBridge`), periodization (`Periodization`), Block Born–Oppenheimer lower bound
(`ConfigBO` + `TorusSchrodingerBridge`), and magnetic Neumann lower bound
(`NeumannLower.CurrentAndFloor`) to prove Proposition 8.3 (`prop:relerr`) and
discharge `FinalAssembly.RelErr` unconditionally:

1. **Dirichlet box electron coupling `dirichletCoupling`**:
   realizes Paper I Section 5.1 Example (i) (`h_el[a] = (λ/2) ‖(∇ + i e a) u‖²` on
   `H¹_0((-n_e/2, n_e/2)³)`) as a nontrivial `ElectronCoupling n_e (Lp ℂ 2 volume)` with
   constant `C_W = (λ/2) e²`, bounded fiberwise below by `magDirichletGroundEnergyCont`.
2. **Continuum IMS bridge (`hInfGroundEnergy_dirichletCoupling_sub_le_E0_working`)**:
   identifies `bandScalarTensorState` with a finite-rank element of `Lp (FormH E) 2 (qMeasure ι)`
   and invokes `IMSBridge.paperI_lemma_8_2_ims_working_of_box_bound` to obtain
   `hInfGroundEnergy (dirichletCoupling ...) - 3 π² λ / n_e² ≤ E0_working λ e`.
3. **Neumann Condition `(F)` discharge and generic torus vector lift**:
   - `neumannLowerBoundCond_of_theorem_7_1` discharges `ConfigBO.NeumannLowerBoundCond`
     from `NeumannLower.paperI_theorem_7_1_neumann_torusPhysField`.
   - `hTorusGroundEnergy_ge_of_schrodinger_lower` lifts any scalar `C¹_c` Schrödinger lower bound
     for `torusHfForm + W` to `E0 ≤ hTorusGroundEnergy L E` for any nontrivial
     `ElectronCoupling n_e K` whose fiber form is bounded below by `W a * ‖u‖²`.
4. **Periodization limit and Proposition 8.3 (`paperI_proposition_8_3_working`, `paperI_relErr`)**:
   passes along odd `L → ∞` via `Periodization.tendsto_hTorusGroundEnergy`, combines with
   the IMS bridge, and executes the relative-size arithmetic of Paper I Section 8.2 Step 3
   to prove `FinalAssembly.RelErr paperIWorkingRel paperI_s0 paperI_C`.
-/

noncomputable section

universe u

open MeasureTheory ProbabilityTheory Filter Topology Real Set ContinuousMap
open scoped BigOperators ENNReal NNReal InnerProductSpace ComplexConjugate LinearPMap

namespace PauliFierzUV.PaperI

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Analysis.IMS
open PauliFierzUV.Foundations.Analysis.Neumann
open PauliFierzUV.Foundations.Fock
open PauliFierzUV.Foundations.Gaussian
open PauliFierzUV.Foundations.MinimalCoupling
open PauliFierzUV.Foundations.Operators
open PauliFierzUV.PaperI.NeumannLower
open PauliFierzUV.Statements

/-! ### Section 1: Open Centered Cube and Dirichlet Box Electron Coupling -/

section DirichletCoupling

/-- Open centered cube `(-n_e / 2, n_e / 2)³ ⊆ ℝ³`. -/
def openCenteredCube (n_e : ℝ) : Set Vec3 :=
  openBox (fun _ : Fin 3 => -(n_e / 2)) (fun _ : Fin 3 => n_e / 2)

lemma mem_openCenteredCube_iff {n_e : ℝ} {x : Vec3} :
    x ∈ openCenteredCube n_e ↔ ∀ r : Fin 3, |x r| < n_e / 2 := by
  simp only [openCenteredCube, openBox, Set.mem_ofPred_eq, Set.mem_Ioo, abs_lt]

lemma isOpen_openCenteredCube (n_e : ℝ) : IsOpen (openCenteredCube n_e) :=
  isOpen_openBox _ _

lemma measurableSet_openCenteredCube (n_e : ℝ) : MeasurableSet (openCenteredCube n_e) :=
  (isOpen_openCenteredCube n_e).measurableSet

lemma openCenteredCube_nonempty {n_e : ℝ} (hn : 0 < n_e) : (openCenteredCube n_e).Nonempty :=
  ⟨0, mem_openCenteredCube_iff.2 fun _ => by simp; linarith⟩

lemma openCenteredCube_subset_closedCenteredCube (n_e : ℝ) :
    openCenteredCube n_e ⊆ closedCenteredCube n_e := fun _ hx =>
  mem_closedCenteredCube_iff.2 fun r => by
    have hr := (mem_openCenteredCube_iff.1 hx r)
    rw [abs_lt] at hr
    exact ⟨by linarith, by linarith⟩

lemma volume_closedCenteredCube_sdiff_openCenteredCube {n_e : ℝ} (hn : 0 < n_e) :
    (volume : Measure Vec3) (closedCenteredCube n_e \ openCenteredCube n_e) = 0 := by
  have hcl_eq : closedCenteredCube n_e =
      closedBox (fun _ : Fin 3 => -(n_e / 2)) (fun _ : Fin 3 => n_e / 2) := by
    ext x
    simp only [mem_closedCenteredCube_iff, closedBox, Set.mem_ofPred_eq, Set.mem_Icc]
    exact forall_congr' fun r => by rw [neg_div]
  have hvol_cl : (volume : Measure Vec3) (closedCenteredCube n_e) =
      ∏ _ : Fin 3, ENNReal.ofReal (n_e / 2 - -(n_e / 2)) := by
    rw [hcl_eq, volume_closedBox]
  have hvol_op : (volume : Measure Vec3) (openCenteredCube n_e) =
      ∏ _ : Fin 3, ENNReal.ofReal (n_e / 2 - -(n_e / 2)) := by
    rw [openCenteredCube, volume_openBox]
  have hfin : (volume : Measure Vec3) (openCenteredCube n_e) ≠ ⊤ :=
    (volume_openBox_lt_top _ _).ne
  let _ := hn
  rw [measure_sdiff (openCenteredCube_subset_closedCenteredCube n_e)
    (measurableSet_openCenteredCube n_e).nullMeasurableSet hfin, hvol_cl, hvol_op, tsub_self]

lemma blockBox_centered_eq_openCenteredCube (k_box s : ℕ) :
    blockBox (fun _ : Fin 3 => -((k_box * s : ℕ) : ℤ)) 0 (2 * k_box) s =
      openCenteredCube (((2 * k_box * s : ℕ) : ℝ)) := by
  ext x
  simp only [blockBox, openCenteredCube, openBox, Set.mem_ofPred_eq, Set.mem_Ioo,
    PiLp.zero_apply, add_zero]
  refine forall_congr' fun i => ?_
  push_cast
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Zero-extended vector potential on `ℝ³` associated to `a : FieldContSpace n_e`. -/
def fieldContExt {n_e : ℝ} (a : FieldContSpace n_e) (x : Vec3) : Vec3 :=
  open Classical in
  if hx : x ∈ closedCenteredCube n_e then a ⟨x, hx⟩ else 0

lemma fieldContExt_of_mem {n_e : ℝ} (a : FieldContSpace n_e) {x : Vec3}
    (hx : x ∈ closedCenteredCube n_e) :
    fieldContExt a x = a ⟨x, hx⟩ := by
  classical
  simp only [fieldContExt, hx, ↓reduceDIte]

lemma fieldContExt_norm_le {n_e : ℝ} (a : FieldContSpace n_e) (x : Vec3) :
    ‖fieldContExt a x‖ ≤ ‖a‖ := by
  classical
  unfold fieldContExt
  split_ifs with hx
  · exact ContinuousMap.norm_coe_le_norm a ⟨x, hx⟩
  · simp [norm_nonneg]

lemma fieldContExt_add {n_e : ℝ} (a b : FieldContSpace n_e) (x : Vec3) :
    fieldContExt (a + b) x = fieldContExt a x + fieldContExt b x := by
  classical
  unfold fieldContExt
  split_ifs with hx
  · rfl
  · simp

lemma fieldContExt_zero {n_e : ℝ} (x : Vec3) :
    fieldContExt (0 : FieldContSpace n_e) x = 0 := by
  classical
  unfold fieldContExt
  split_ifs <;> rfl

lemma aestronglyMeasurable_fieldContExt {n_e : ℝ} (a : FieldContSpace n_e) :
    AEStronglyMeasurable (fieldContExt a) (volume : Measure Vec3) := by
  classical
  have hcl : MeasurableSet (closedCenteredCube n_e) := measurableSet_closedCenteredCube n_e
  have hcont : ContinuousOn (fieldContExt a) (closedCenteredCube n_e) := by
    intro y hy
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hca := Metric.continuousAt_iff.1 (a.continuous.continuousAt (x := ⟨y, hy⟩)) ε hε
    obtain ⟨r, hr, hsub⟩ := hca
    refine ⟨r, hr, fun z hz hzr => ?_⟩
    rw [fieldContExt_of_mem a hz, fieldContExt_of_mem a hy]
    exact hsub hzr
  have hind : fieldContExt a = Set.indicator (closedCenteredCube n_e) (fieldContExt a) := by
    funext x
    unfold fieldContExt Set.indicator
    split_ifs with hx <;> simp [hx]
  rw [hind]
  exact (aestronglyMeasurable_indicator_iff hcl).2 (hcont.aestronglyMeasurable hcl)

private lemma hasWeakGradOn_congr_ae {u₁ u₂ : Vec3 → ℂ} {g₁ g₂ : Vec3 → Vec3C}
    (h : HasWeakGradOn Set.univ u₁ g₁) (hu : u₁ =ᵐ[volume] u₂) (hg : g₁ =ᵐ[volume] g₂) :
    HasWeakGradOn Set.univ u₂ g₂ := by
  have hu' : u₁ =ᵐ[volume.restrict Set.univ] u₂ := by simpa only [Measure.restrict_univ] using hu
  have hg' : g₁ =ᵐ[volume.restrict Set.univ] g₂ := by simpa only [Measure.restrict_univ] using hg
  refine ⟨h.1.ae_eq hu', h.2.1.ae_eq hg', fun φ hφ hc hsupp i => ?_⟩
  have h1 : ∫ x in (Set.univ : Set Vec3), (fderiv ℝ φ x (stdBasis i) : ℂ) * u₂ x =
      ∫ x in (Set.univ : Set Vec3), (fderiv ℝ φ x (stdBasis i) : ℂ) * u₁ x := by
    refine integral_congr_ae ?_
    filter_upwards [hu'] with x hx; rw [hx]
  have h2 : ∫ x in (Set.univ : Set Vec3), (φ x : ℂ) * g₂ x i =
      ∫ x in (Set.univ : Set Vec3), (φ x : ℂ) * g₁ x i := by
    refine integral_congr_ae ?_
    filter_upwards [hg'] with x hx; rw [hx]
  rw [h1, h2]
  exact h.2.2 φ hφ hc hsupp i

/-- Submodule `H¹_0((-n_e/2, n_e/2)³) ⊆ L²(ℝ³; ℂ)` of functions vanishing a.e. outside
`openCenteredCube n_e` and possessing a weak gradient in `L²(ℝ³; ℂ³)`. -/
def dirichletBoxDom (n_e : ℝ) : Submodule ℂ (Lp ℂ 2 (volume : Measure Vec3)) where
  carrier := {u | (∀ᵐ x ∂volume, x ∉ openCenteredCube n_e → (u : Vec3 → ℂ) x = 0) ∧
    ∃ g : Lp Vec3C 2 (volume : Measure Vec3), HasWeakGradOn Set.univ (u : Vec3 → ℂ) (g : Vec3 → Vec3C)}
  add_mem' := by
    rintro u v ⟨hu0, gu, hgu⟩ ⟨hv0, gv, hgv⟩
    refine ⟨?_, gu + gv, ?_⟩
    · filter_upwards [hu0, hv0, Lp.coeFn_add u v] with x hux hvx hadd hx
      rw [hadd, Pi.add_apply, hux hx, hvx hx, add_zero]
    · exact hasWeakGradOn_congr_ae (hgu.add hgv) (Lp.coeFn_add u v).symm (Lp.coeFn_add gu gv).symm
  zero_mem' := by
    refine ⟨?_, 0, ?_⟩
    · filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Vec3)] with x hx _
      exact hx
    · exact hasWeakGradOn_congr_ae
        (HasWeakGradOn.of_contDiff_hasCompactSupport (contDiff_const (c := (0 : ℂ)))
          (HasCompactSupport.zero))
        (by
          filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Vec3)] with x hx
          exact hx.symm)
        (by
          filter_upwards [Lp.coeFn_zero Vec3C 2 (volume : Measure Vec3)] with x hx
          ext i; simp)
  smul_mem' := by
    rintro c u ⟨hu0, gu, hgu⟩
    refine ⟨?_, c • gu, ?_⟩
    · filter_upwards [hu0, Lp.coeFn_smul c u] with x hux hsm hx
      rw [hsm, Pi.smul_apply, hux hx, smul_zero]
    · exact hasWeakGradOn_congr_ae (hgu.smul c) (Lp.coeFn_smul c u).symm (Lp.coeFn_smul c gu).symm

/-- Unique weak gradient `∇u ∈ L²(ℝ³; ℂ³)` for `u ∈ dirichletBoxDom n_e`. -/
def dirichletWeakGrad {n_e : ℝ} (u : dirichletBoxDom n_e) : Lp Vec3C 2 (volume : Measure Vec3) :=
  u.2.2.choose

lemma dirichletWeakGrad_spec {n_e : ℝ} (u : dirichletBoxDom n_e) :
    HasWeakGradOn Set.univ (u.1 : Vec3 → ℂ) (dirichletWeakGrad u : Vec3 → Vec3C) :=
  u.2.2.choose_spec

lemma dirichletWeakGrad_eq_of_hasWeakGrad {n_e : ℝ} (u : dirichletBoxDom n_e)
    (g : Lp Vec3C 2 (volume : Measure Vec3))
    (hg : HasWeakGradOn Set.univ (u.1 : Vec3 → ℂ) (g : Vec3 → Vec3C)) :
    dirichletWeakGrad u = g := by
  apply Lp.ext
  have hae := (dirichletWeakGrad_spec u).unique_ae isOpen_univ hg
  simpa only [Measure.restrict_univ] using hae

lemma dirichletWeakGrad_add {n_e : ℝ} (u v : dirichletBoxDom n_e) :
    dirichletWeakGrad (u + v) = dirichletWeakGrad u + dirichletWeakGrad v := by
  refine dirichletWeakGrad_eq_of_hasWeakGrad (u + v) (dirichletWeakGrad u + dirichletWeakGrad v) ?_
  exact hasWeakGradOn_congr_ae ((dirichletWeakGrad_spec u).add (dirichletWeakGrad_spec v))
    (Lp.coeFn_add u.1 v.1).symm (Lp.coeFn_add (dirichletWeakGrad u) (dirichletWeakGrad v)).symm

lemma dirichletWeakGrad_smul {n_e : ℝ} (c : ℂ) (u : dirichletBoxDom n_e) :
    dirichletWeakGrad (c • u) = c • dirichletWeakGrad u := by
  refine dirichletWeakGrad_eq_of_hasWeakGrad (c • u) (c • dirichletWeakGrad u) ?_
  exact hasWeakGradOn_congr_ae ((dirichletWeakGrad_spec u).smul c)
    (Lp.coeFn_smul c u.1).symm (Lp.coeFn_smul c (dirichletWeakGrad u)).symm

/-- Multiplication term `x ↦ (i e A_ext(a)(x)) u(x)` as a vector in `L²(ℝ³; ℂ³)`. -/
private lemma memLp_magPotentialMul {n_e : ℝ} (e : ℝ) (a : FieldContSpace n_e)
    (u : Lp ℂ 2 (volume : Measure Vec3)) :
    MemLp (fun x : Vec3 => WithLp.toLp 2 fun μ : Fin 3 =>
      Complex.I * ((e * fieldContExt a x μ : ℝ) : ℂ) * (u : Vec3 → ℂ) x) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun x : Vec3 => WithLp.toLp 2 fun μ : Fin 3 =>
      Complex.I * ((e * fieldContExt a x μ : ℝ) : ℂ) * (u : Vec3 → ℂ) x) volume := by
    have hsum_eq : (fun x : Vec3 => WithLp.toLp 2 fun μ : Fin 3 =>
          Complex.I * ((e * fieldContExt a x μ : ℝ) : ℂ) * (u : Vec3 → ℂ) x) =
        fun x => ∑ μ : Fin 3,
          (Complex.I * ((e * fieldContExt a x μ : ℝ) : ℂ) * (u : Vec3 → ℂ) x) •
            (WithLp.toLp 2 (Pi.single μ (1 : ℂ)) : Vec3C) := by
      funext x; ext ν
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single ν]
      · simp
      · intro μ _ hμ; simp [hμ]
      · intro hν; exact absurd (Finset.mem_univ ν) hν
    rw [hsum_eq]
    refine Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin 3)) fun μ _ => ?_
    have hAμ : AEStronglyMeasurable (fun x : Vec3 => fieldContExt a x μ) volume :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) μ).comp_aestronglyMeasurable
        (aestronglyMeasurable_fieldContExt a)
    have hsc : AEStronglyMeasurable (fun x : Vec3 =>
        Complex.I * ((e * fieldContExt a x μ : ℝ) : ℂ) * (u : Vec3 → ℂ) x) volume :=
      (aestronglyMeasurable_const.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable (hAμ.const_mul e))).mul
        (Lp.aestronglyMeasurable u)
    exact hsc.smul_const (WithLp.toLp 2 (Pi.single μ (1 : ℂ)) : Vec3C)
  have hdom : MemLp (fun x : Vec3 => (|e| * ‖a‖) * ‖(u : Vec3 → ℂ) x‖) 2 volume :=
    (Lp.memLp u).norm.const_mul (|e| * ‖a‖)
  refine hdom.mono' hmeas (Eventually.of_forall fun x => ?_)
  have hsq : ‖(WithLp.toLp 2 fun μ : Fin 3 =>
      Complex.I * ((e * fieldContExt a x μ : ℝ) : ℂ) * (u : Vec3 → ℂ) x : Vec3C)‖ ^ 2 ≤
      (|e| * ‖a‖ * ‖(u : Vec3 → ℂ) x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ μ : Fin 3,
        ‖Complex.I * ((e * fieldContExt a x μ : ℝ) : ℂ) * (u : Vec3 → ℂ) x‖ ^ 2 =
          e ^ 2 * (fieldContExt a x μ) ^ 2 * ‖(u : Vec3 → ℂ) x‖ ^ 2 := fun μ => by
      simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs]
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, ← norm_sq_vec]
    have ha_le : ‖fieldContExt a x‖ ^ 2 ≤ ‖a‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (fieldContExt_norm_le a x) 2
    have hfac : 0 ≤ e ^ 2 * ‖(u : Vec3 → ℂ) x‖ ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left ha_le hfac
    have hrhs : (|e| * ‖a‖ * ‖(u : Vec3 → ℂ) x‖) ^ 2 = e ^ 2 * ‖a‖ ^ 2 * ‖(u : Vec3 → ℂ) x‖ ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]
    rw [hrhs]; linarith
  nlinarith [norm_nonneg (WithLp.toLp 2 fun μ : Fin 3 =>
      Complex.I * ((e * fieldContExt a x μ : ℝ) : ℂ) * (u : Vec3 → ℂ) x : Vec3C),
    mul_nonneg (mul_nonneg (abs_nonneg e) (norm_nonneg a)) (norm_nonneg ((u : Vec3 → ℂ) x))]

/-- Multiplication term `i e a u ∈ L²(ℝ³; ℂ³)`. -/
def magPotentialMul {n_e : ℝ} (e : ℝ) (a : FieldContSpace n_e)
    (u : Lp ℂ 2 (volume : Measure Vec3)) : Lp Vec3C 2 (volume : Measure Vec3) :=
  (memLp_magPotentialMul e a u).toLp _

lemma magPotentialMul_norm_le {n_e : ℝ} (e : ℝ) (a : FieldContSpace n_e)
    (u : Lp ℂ 2 (volume : Measure Vec3)) :
    ‖magPotentialMul e a u‖ ≤ |e| * ‖a‖ * ‖u‖ := by
  have hsq : ‖magPotentialMul e a u‖ ^ 2 ≤ (|e| * ‖a‖ * ‖u‖) ^ 2 := by
    rw [DirectIntegral.norm_sq_eq_integral]
    have hle : ∫ x, ‖(magPotentialMul e a u : Vec3 → Vec3C) x‖ ^ 2 ∂volume ≤
        (|e| * ‖a‖) ^ 2 * ∫ x, ‖(u : Vec3 → ℂ) x‖ ^ 2 ∂volume := by
      rw [← integral_const_mul]
      refine integral_mono_ae (DirectIntegral.integrable_norm_sq _)
        ((DirectIntegral.integrable_norm_sq u).const_mul _) ?_
      filter_upwards [(memLp_magPotentialMul e a u).coeFn_toLp] with x hx
      unfold magPotentialMul
      rw [hx, EuclideanSpace.norm_sq_eq]
      have hterm : ∀ μ : Fin 3,
          ‖Complex.I * ((e * fieldContExt a x μ : ℝ) : ℂ) * (u : Vec3 → ℂ) x‖ ^ 2 =
            e ^ 2 * (fieldContExt a x μ) ^ 2 * ‖(u : Vec3 → ℂ) x‖ ^ 2 := fun μ => by
        simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          mul_pow, sq_abs]
      simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, ← norm_sq_vec]
      have ha_le : ‖fieldContExt a x‖ ^ 2 ≤ ‖a‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (fieldContExt_norm_le a x) 2
      have hfac : 0 ≤ e ^ 2 * ‖(u : Vec3 → ℂ) x‖ ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left ha_le hfac
      rw [mul_pow, sq_abs]; linarith
    calc ∫ x, ‖(magPotentialMul e a u : Vec3 → Vec3C) x‖ ^ 2 ∂volume
        ≤ (|e| * ‖a‖) ^ 2 * ∫ x, ‖(u : Vec3 → ℂ) x‖ ^ 2 ∂volume := hle
      _ = (|e| * ‖a‖) ^ 2 * ‖u‖ ^ 2 := by rw [DirectIntegral.norm_sq_eq_integral]
      _ = (|e| * ‖a‖ * ‖u‖) ^ 2 := by ring
  nlinarith [norm_nonneg (magPotentialMul e a u),
    mul_nonneg (mul_nonneg (abs_nonneg e) (norm_nonneg a)) (norm_nonneg u)]

lemma magPotentialMul_add_right {n_e : ℝ} (e : ℝ) (a : FieldContSpace n_e)
    (u v : Lp ℂ 2 (volume : Measure Vec3)) :
    magPotentialMul e a (u + v) = magPotentialMul e a u + magPotentialMul e a v := by
  apply Lp.ext
  filter_upwards [(memLp_magPotentialMul e a (u + v)).coeFn_toLp,
    Lp.coeFn_add (magPotentialMul e a u) (magPotentialMul e a v),
    (memLp_magPotentialMul e a u).coeFn_toLp, (memLp_magPotentialMul e a v).coeFn_toLp,
    Lp.coeFn_add u v] with x h1 h2 h3 h4 h5
  rw [h2, Pi.add_apply]
  unfold magPotentialMul
  rw [h1, h3, h4, h5, Pi.add_apply]
  ext μ
  change Complex.I * ((e * fieldContExt a x μ : ℝ) : ℂ) * ((u : Vec3 → ℂ) x + (v : Vec3 → ℂ) x) =
    Complex.I * ((e * fieldContExt a x μ : ℝ) : ℂ) * (u : Vec3 → ℂ) x +
    Complex.I * ((e * fieldContExt a x μ : ℝ) : ℂ) * (v : Vec3 → ℂ) x
  ring

lemma magPotentialMul_smul_right {n_e : ℝ} (e : ℝ) (a : FieldContSpace n_e) (c : ℂ)
    (u : Lp ℂ 2 (volume : Measure Vec3)) :
    magPotentialMul e a (c • u) = c • magPotentialMul e a u := by
  apply Lp.ext
  filter_upwards [(memLp_magPotentialMul e a (c • u)).coeFn_toLp,
    Lp.coeFn_smul c (magPotentialMul e a u),
    (memLp_magPotentialMul e a u).coeFn_toLp, Lp.coeFn_smul c u] with x h1 h2 h3 h4
  rw [h2, Pi.smul_apply]
  unfold magPotentialMul
  rw [h1, h3, h4, Pi.smul_apply, smul_eq_mul]
  ext μ
  change Complex.I * ((e * fieldContExt a x μ : ℝ) : ℂ) * (c * (u : Vec3 → ℂ) x) =
    c * (Complex.I * ((e * fieldContExt a x μ : ℝ) : ℂ) * (u : Vec3 → ℂ) x)
  ring

lemma magPotentialMul_add_left {n_e : ℝ} (e : ℝ) (a b : FieldContSpace n_e)
    (u : Lp ℂ 2 (volume : Measure Vec3)) :
    magPotentialMul e (a + b) u = magPotentialMul e a u + magPotentialMul e b u := by
  apply Lp.ext
  filter_upwards [(memLp_magPotentialMul e (a + b) u).coeFn_toLp,
    Lp.coeFn_add (magPotentialMul e a u) (magPotentialMul e b u),
    (memLp_magPotentialMul e a u).coeFn_toLp, (memLp_magPotentialMul e b u).coeFn_toLp] with x h1 h2 h3 h4
  rw [h2, Pi.add_apply]
  unfold magPotentialMul
  rw [h1, h3, h4]
  ext μ
  change Complex.I * ((e * fieldContExt (a + b) x μ : ℝ) : ℂ) * (u : Vec3 → ℂ) x =
    Complex.I * ((e * fieldContExt a x μ : ℝ) : ℂ) * (u : Vec3 → ℂ) x +
    Complex.I * ((e * fieldContExt b x μ : ℝ) : ℂ) * (u : Vec3 → ℂ) x
  rw [fieldContExt_add, PiLp.add_apply]
  push_cast; ring

lemma magPotentialMul_zero_left {n_e : ℝ} (e : ℝ) (u : Lp ℂ 2 (volume : Measure Vec3)) :
    magPotentialMul e (0 : FieldContSpace n_e) u = 0 := by
  apply Lp.ext
  filter_upwards [(memLp_magPotentialMul e (0 : FieldContSpace n_e) u).coeFn_toLp,
    Lp.coeFn_zero Vec3C 2 (volume : Measure Vec3)] with x h1 h2
  rw [h2]
  unfold magPotentialMul
  rw [h1]
  ext μ
  simp [fieldContExt_zero]

/-- Magnetic covariant derivative `D_a u := ∇u + i e A_ext(a) u ∈ L²(ℝ³; ℂ³)` on `dirichletBoxDom n_e`. -/
def dirichletCovDeriv {n_e : ℝ} (e : ℝ) (a : FieldContSpace n_e) (u : dirichletBoxDom n_e) :
    Lp Vec3C 2 (volume : Measure Vec3) :=
  dirichletWeakGrad u + magPotentialMul e a u.1

lemma dirichletCovDeriv_add {n_e : ℝ} (e : ℝ) (a : FieldContSpace n_e)
    (u v : dirichletBoxDom n_e) :
    dirichletCovDeriv e a (u + v) = dirichletCovDeriv e a u + dirichletCovDeriv e a v := by
  unfold dirichletCovDeriv
  rw [dirichletWeakGrad_add, Submodule.coe_add, magPotentialMul_add_right]
  abel

lemma dirichletCovDeriv_smul {n_e : ℝ} (e : ℝ) (a : FieldContSpace n_e) (c : ℂ)
    (u : dirichletBoxDom n_e) :
    dirichletCovDeriv e a (c • u) = c • dirichletCovDeriv e a u := by
  unfold dirichletCovDeriv
  rw [dirichletWeakGrad_smul, Submodule.coe_smul_of_tower, magPotentialMul_smul_right, smul_add]

lemma dirichletCovDeriv_add_field {n_e : ℝ} (e : ℝ) (a b : FieldContSpace n_e)
    (u : dirichletBoxDom n_e) :
    dirichletCovDeriv e (a + b) u = dirichletCovDeriv e a u + magPotentialMul e b u.1 := by
  unfold dirichletCovDeriv
  rw [magPotentialMul_add_left, add_assoc]

lemma dirichletCovDeriv_zero_field {n_e : ℝ} (e : ℝ) (u : dirichletBoxDom n_e) :
    dirichletCovDeriv e (0 : FieldContSpace n_e) u = dirichletWeakGrad u := by
  unfold dirichletCovDeriv
  rw [magPotentialMul_zero_left, add_zero]

/-- Magnetic Dirichlet quadratic form `u ↦ (λ / 2) ‖(∇ + i e A_ext(a)) u‖²` on `L²(ℝ³; ℂ)`. -/
def dirichletBoxForm (n_e lam : ℝ) (hlam : 0 ≤ lam) (e : ℝ) (a : FieldContSpace n_e) :
    SemiboundedForm (Lp ℂ 2 (volume : Measure Vec3)) where
  domain := dirichletBoxDom n_e
  toSesq :=
    { toFun := fun u =>
        { toFun := fun v => ((lam / 2 : ℝ) : ℂ) * ⟪dirichletCovDeriv e a u, dirichletCovDeriv e a v⟫_ℂ
          map_add' := fun v₁ v₂ => by
            rw [dirichletCovDeriv_add, inner_add_right, mul_add]
          map_smul' := fun c v => by
            rw [dirichletCovDeriv_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul]; ring }
      map_add' := fun u₁ u₂ => by
        ext v
        change ((lam / 2 : ℝ) : ℂ) * ⟪dirichletCovDeriv e a (u₁ + u₂), dirichletCovDeriv e a v⟫_ℂ =
          ((lam / 2 : ℝ) : ℂ) * ⟪dirichletCovDeriv e a u₁, dirichletCovDeriv e a v⟫_ℂ +
          ((lam / 2 : ℝ) : ℂ) * ⟪dirichletCovDeriv e a u₂, dirichletCovDeriv e a v⟫_ℂ
        rw [dirichletCovDeriv_add, inner_add_left, mul_add]
      map_smul' := fun c u => by
        ext v
        change ((lam / 2 : ℝ) : ℂ) * ⟪dirichletCovDeriv e a (c • u), dirichletCovDeriv e a v⟫_ℂ =
          starRingEnd ℂ c * (((lam / 2 : ℝ) : ℂ) * ⟪dirichletCovDeriv e a u, dirichletCovDeriv e a v⟫_ℂ)
        rw [dirichletCovDeriv_smul, inner_smul_left]; ring }
  isHermitian := fun u v => by
    change starRingEnd ℂ (((lam / 2 : ℝ) : ℂ) * ⟪dirichletCovDeriv e a u, dirichletCovDeriv e a v⟫_ℂ) =
      ((lam / 2 : ℝ) : ℂ) * ⟪dirichletCovDeriv e a v, dirichletCovDeriv e a u⟫_ℂ
    rw [map_mul, Complex.conj_ofReal, inner_conj_symm]
  bddBelow := ⟨0, fun u => by
    change 0 * ‖u.1‖ ^ 2 ≤
      (((lam / 2 : ℝ) : ℂ) * ⟪dirichletCovDeriv e a u, dirichletCovDeriv e a u⟫_ℂ).re
    rw [zero_mul, Complex.re_ofReal_mul]
    have hsq : (⟪dirichletCovDeriv e a u, dirichletCovDeriv e a u⟫_ℂ).re =
        ‖dirichletCovDeriv e a u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [hsq]
    positivity⟩

lemma dirichletBoxForm_eval (n_e lam : ℝ) (hlam : 0 ≤ lam) (e : ℝ) (a : FieldContSpace n_e)
    (u : (dirichletBoxForm n_e lam hlam e a).domain) :
    (dirichletBoxForm n_e lam hlam e a).eval u =
      (lam / 2) * ‖dirichletCovDeriv e a u‖ ^ 2 := by
  change (((lam / 2 : ℝ) : ℂ) * ⟪dirichletCovDeriv e a u, dirichletCovDeriv e a u⟫_ℂ).re = _
  rw [Complex.re_ofReal_mul]
  have hsq : (⟪dirichletCovDeriv e a u, dirichletCovDeriv e a u⟫_ℂ).re =
      ‖dirichletCovDeriv e a u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [hsq]

private lemma hasWeakGradOn_univ_of_tendsto {u : ℕ → Lp ℂ 2 (volume : Measure Vec3)}
    {g : ℕ → Lp Vec3C 2 (volume : Measure Vec3)}
    {u₀ : Lp ℂ 2 (volume : Measure Vec3)} {g₀ : Lp Vec3C 2 (volume : Measure Vec3)}
    (hwg : ∀ n, HasWeakGradOn Set.univ (u n : Vec3 → ℂ) (g n : Vec3 → Vec3C))
    (hu : Tendsto u atTop (𝓝 u₀)) (hg : Tendsto g atTop (𝓝 g₀)) :
    HasWeakGradOn Set.univ (u₀ : Vec3 → ℂ) (g₀ : Vec3 → Vec3C) := by
  refine ⟨by simpa only [Measure.restrict_univ] using Lp.memLp u₀,
    by simpa only [Measure.restrict_univ] using Lp.memLp g₀, fun φ hφ_cd hφ_cs _ i => ?_⟩
  let dφ : Vec3 → ℂ := fun x => (fderiv ℝ φ x (stdBasis i) : ℂ)
  have hdφ_mem : MemLp dφ 2 volume := by
    have hcont : Continuous dφ :=
      Complex.continuous_ofReal.comp
        ((hφ_cd.continuous_fderiv (by simp)).clm_apply continuous_const)
    have hcs : HasCompactSupport dφ :=
      (hφ_cs.fderiv ℝ).comp_left (g := fun L : Vec3 →L[ℝ] ℝ => (L (stdBasis i) : ℂ)) (by simp)
    exact hcont.memLp_of_hasCompactSupport hcs
  let dφLp : Lp ℂ 2 (volume : Measure Vec3) := hdφ_mem.toLp dφ
  let φv : Vec3 → Vec3C := fun x => (φ x : ℂ) • (WithLp.toLp 2 (Pi.single i (1 : ℂ)) : Vec3C)
  have hφv_mem : MemLp φv 2 volume := by
    have hcont : Continuous φv :=
      (Complex.continuous_ofReal.comp hφ_cd.continuous).smul continuous_const
    have hcs : HasCompactSupport φv :=
      hφ_cs.comp_left (g := fun r : ℝ => (r : ℂ) • (WithLp.toLp 2 (Pi.single i (1 : ℂ)) : Vec3C))
        (by simp)
    exact hcont.memLp_of_hasCompactSupport hcs
  let φvLp : Lp Vec3C 2 (volume : Measure Vec3) := hφv_mem.toLp φv
  have hL : ∀ w : Lp ℂ 2 (volume : Measure Vec3),
      ∫ x in Set.univ, (fderiv ℝ φ x (stdBasis i) : ℂ) * (w : Vec3 → ℂ) x ∂volume =
        ⟪dφLp, w⟫_ℂ := fun w => by
    rw [Measure.restrict_univ, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hdφ_mem.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
  have hR : ∀ w : Lp Vec3C 2 (volume : Measure Vec3),
      ∫ x in Set.univ, (φ x : ℂ) * (w : Vec3 → Vec3C) x i ∂volume =
        ⟪φvLp, w⟫_ℂ := fun w => by
    rw [Measure.restrict_univ, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hφv_mem.coeFn_toLp] with x hx
    rw [hx, PiLp.inner_apply, Finset.sum_eq_single i]
    · simp only [φv, PiLp.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
        RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
    · intro j _ hj
      simp only [φv, PiLp.smul_apply, Pi.single_eq_of_ne hj, smul_eq_mul, mul_zero]
      exact inner_zero_left _
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hlimL : Tendsto (fun n => ⟪dφLp, u n⟫_ℂ) atTop (𝓝 ⟪dφLp, u₀⟫_ℂ) :=
    tendsto_const_nhds.inner hu
  have hlimR : Tendsto (fun n => -⟪φvLp, g n⟫_ℂ) atTop (𝓝 (-⟪φvLp, g₀⟫_ℂ)) :=
    (tendsto_const_nhds.inner hg).neg
  have heq_n : ∀ n, ⟪dφLp, u n⟫_ℂ = -⟪φvLp, g n⟫_ℂ := fun n => by
    rw [← hL (u n), ← hR (g n)]
    exact (hwg n).2.2 φ hφ_cd hφ_cs (Set.subset_univ _) i
  rw [hL u₀, hR g₀]
  exact tendsto_nhds_unique hlimL (hlimR.congr fun n => (heq_n n).symm)

lemma dirichletBoxForm_zero_isClosed (n_e lam : ℝ) (hlam : 0 < lam) (e : ℝ) :
    (dirichletBoxForm n_e lam hlam.le e 0).IsClosed := by
  have hcoerc : (dirichletBoxForm n_e lam hlam.le e 0).IsCoerciveShift 1 := fun u => by
    rw [dirichletBoxForm_eval]
    linarith [mul_nonneg (by positivity : 0 ≤ lam / 2) (sq_nonneg ‖dirichletCovDeriv e 0 u‖)]
  refine ⟨1, hcoerc, Metric.complete_of_cauchySeq_tendsto fun s hs => ?_⟩
  let uDom : SemiboundedForm.FormSpace (dirichletBoxForm n_e lam hlam.le e 0) 1 hcoerc →
      dirichletBoxDom n_e := fun x => x.val
  have huDom_sub : ∀ x y, uDom (x - y) = uDom x - uDom y := fun _ _ => rfl
  -- Under `a = 0`, `‖u‖_{FormSpace}² = (lam/2) ‖∇u‖² + ‖u‖²`, so `(u_n, ∇u_n)` is Cauchy in `L² × L²`.
  have hnorm_sq : ∀ x : SemiboundedForm.FormSpace (dirichletBoxForm n_e lam hlam.le e 0) 1 hcoerc,
      ‖x‖ ^ 2 = (lam / 2) * ‖dirichletWeakGrad (uDom x)‖ ^ 2 + ‖(uDom x).1‖ ^ 2 := fun x => by
    rw [SemiboundedForm.FormSpace.norm_sq_eq, dirichletBoxForm_eval, one_mul]
    change (lam / 2) * ‖dirichletCovDeriv e 0 (uDom x)‖ ^ 2 + ‖(uDom x).1‖ ^ 2 = _
    rw [dirichletCovDeriv_zero_field]
  have hs_u : CauchySeq fun n => (uDom (s n)).1 := by
    rw [Metric.cauchySeq_iff] at hs ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hs ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have hmn := hN m hm n hn
    rw [dist_eq_norm] at hmn ⊢
    have hle : ‖(uDom (s m)).1 - (uDom (s n)).1‖ ≤ ‖s m - s n‖ := by
      have hsq : ‖(uDom (s m)).1 - (uDom (s n)).1‖ ^ 2 ≤ ‖s m - s n‖ ^ 2 := by
        rw [hnorm_sq (s m - s n), huDom_sub]
        change ‖(uDom (s m)).1 - (uDom (s n)).1‖ ^ 2 ≤
          (lam / 2) * ‖dirichletWeakGrad (uDom (s m) - uDom (s n))‖ ^ 2 +
            ‖(uDom (s m)).1 - (uDom (s n)).1‖ ^ 2
        nlinarith [sq_nonneg ‖dirichletWeakGrad (uDom (s m) - uDom (s n))‖]
      nlinarith [norm_nonneg ((uDom (s m)).1 - (uDom (s n)).1), norm_nonneg (s m - s n)]
    exact lt_of_le_of_lt hle hmn
  have hs_g : CauchySeq fun n => dirichletWeakGrad (uDom (s n)) := by
    rw [Metric.cauchySeq_iff] at hs ⊢
    intro ε hε
    have hc : 0 < Real.sqrt (lam / 2) := Real.sqrt_pos.2 (by positivity)
    obtain ⟨N, hN⟩ := hs (Real.sqrt (lam / 2) * ε) (mul_pos hc hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hmn := hN m hm n hn
    rw [dist_eq_norm] at hmn ⊢
    have hdiff_g : dirichletWeakGrad (uDom (s m) - uDom (s n)) =
        dirichletWeakGrad (uDom (s m)) - dirichletWeakGrad (uDom (s n)) := by
      have hsub := dirichletWeakGrad_add (uDom (s m) - uDom (s n)) (uDom (s n))
      rw [sub_add_cancel] at hsub
      exact eq_sub_of_add_eq hsub.symm
    have hsq : (Real.sqrt (lam / 2) * ‖dirichletWeakGrad (uDom (s m)) - dirichletWeakGrad (uDom (s n))‖) ^ 2 ≤
        ‖s m - s n‖ ^ 2 := by
      rw [hnorm_sq (s m - s n), huDom_sub, hdiff_g, mul_pow, Real.sq_sqrt (by positivity)]
      linarith [sq_nonneg ‖(uDom (s m) - uDom (s n)).1‖]
    have hle : Real.sqrt (lam / 2) * ‖dirichletWeakGrad (uDom (s m)) - dirichletWeakGrad (uDom (s n))‖ ≤
        ‖s m - s n‖ := by
      nlinarith [mul_nonneg hc.le (norm_nonneg (dirichletWeakGrad (uDom (s m)) - dirichletWeakGrad (uDom (s n)))),
        norm_nonneg (s m - s n)]
    exact lt_of_mul_lt_mul_left (lt_of_le_of_lt hle hmn) hc.le
  obtain ⟨u₀, hu₀⟩ := cauchySeq_tendsto_of_complete hs_u
  obtain ⟨g₀, hg₀⟩ := cauchySeq_tendsto_of_complete hs_g
  -- `u₀` vanishes a.e. outside `openCenteredCube n_e`.
  have hu₀_van : ∀ᵐ x ∂volume, x ∉ openCenteredCube n_e → (u₀ : Vec3 → ℂ) x = 0 := by
    have hcompl_int : ∫ x in (openCenteredCube n_e)ᶜ, ‖(u₀ : Vec3 → ℂ) x‖ ^ 2 ∂volume = 0 := by
      have hle : ∀ n : ℕ, ∫ x in (openCenteredCube n_e)ᶜ, ‖(u₀ : Vec3 → ℂ) x‖ ^ 2 ∂volume ≤
          ‖u₀ - (uDom (s n)).1‖ ^ 2 := fun n => by
        have hdiff_eq : ∫ x in (openCenteredCube n_e)ᶜ, ‖(u₀ : Vec3 → ℂ) x‖ ^ 2 ∂volume =
            ∫ x in (openCenteredCube n_e)ᶜ, ‖((u₀ - (uDom (s n)).1 : Lp ℂ 2 volume) : Vec3 → ℂ) x‖ ^ 2 ∂volume := by
          refine setIntegral_congr_ae (measurableSet_openCenteredCube n_e).compl ?_
          filter_upwards [(uDom (s n)).2.1, Lp.coeFn_sub u₀ (uDom (s n)).1] with x hx hsub hxc
          rw [hsub, Pi.sub_apply, hx hxc, sub_zero]
        rw [hdiff_eq, DirectIntegral.norm_sq_eq_integral]
        exact setIntegral_le_integral (DirectIntegral.integrable_norm_sq _)
          (Eventually.of_forall fun _ => sq_nonneg _)
      have hlim0 : Tendsto (fun n => ‖u₀ - (uDom (s n)).1‖ ^ 2) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n => ‖(uDom (s n)).1 - u₀‖) atTop (𝓝 0) := by
          simpa [dist_eq_norm] using hu₀.dist (tendsto_const_nhds (x := u₀))
        have h2 : Tendsto (fun n => ‖u₀ - (uDom (s n)).1‖) atTop (𝓝 0) := by
          simpa [norm_sub_rev] using h1
        simpa using h2.pow 2
      have hnn : 0 ≤ ∫ x in (openCenteredCube n_e)ᶜ, ‖(u₀ : Vec3 → ℂ) x‖ ^ 2 ∂volume :=
        integral_nonneg fun _ => sq_nonneg _
      have hle0 : ∫ x in (openCenteredCube n_e)ᶜ, ‖(u₀ : Vec3 → ℂ) x‖ ^ 2 ∂volume ≤ 0 :=
        ge_of_tendsto' hlim0 hle
      linarith
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      ((DirectIntegral.integrable_norm_sq u₀).mono_measure Measure.restrict_le_self)).1 hcompl_int
    rw [Filter.EventuallyEq, ae_restrict_iff' (measurableSet_openCenteredCube n_e).compl] at hae0
    filter_upwards [hae0] with x hx hxc
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 (hx hxc))
  have hwg0 : HasWeakGradOn Set.univ (u₀ : Vec3 → ℂ) (g₀ : Vec3 → Vec3C) :=
    hasWeakGradOn_univ_of_tendsto (fun n => dirichletWeakGrad_spec (uDom (s n))) hu₀ hg₀
  let u_dom : dirichletBoxDom n_e := ⟨u₀, hu₀_van, g₀, hwg0⟩
  have hg_eq : dirichletWeakGrad u_dom = g₀ := dirichletWeakGrad_eq_of_hasWeakGrad u_dom g₀ hwg0
  refine ⟨⟨u_dom⟩, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsq_lim : Tendsto (fun n => ‖s n - ⟨u_dom⟩‖ ^ 2) atTop (𝓝 0) := by
    have hrewrite : (fun n => ‖s n - ⟨u_dom⟩‖ ^ 2) =
        fun n => (lam / 2) * ‖dirichletWeakGrad (uDom (s n)) - g₀‖ ^ 2 + ‖(uDom (s n)).1 - u₀‖ ^ 2 := by
      funext n
      rw [hnorm_sq (s n - ⟨u_dom⟩), huDom_sub]
      have hdg : dirichletWeakGrad (uDom (s n) - u_dom) = dirichletWeakGrad (uDom (s n)) - g₀ := by
        have hsub := dirichletWeakGrad_add (uDom (s n) - u_dom) u_dom
        rw [sub_add_cancel, hg_eq] at hsub
        exact eq_sub_of_add_eq hsub.symm
      change (lam / 2) * ‖dirichletWeakGrad (uDom (s n) - u_dom)‖ ^ 2 + ‖(uDom (s n) - u_dom).1‖ ^ 2 = _
      rw [hdg]; rfl
    rw [hrewrite]
    have h1 : Tendsto (fun n => ‖dirichletWeakGrad (uDom (s n)) - g₀‖ ^ 2) atTop (𝓝 0) := by
      have h := hg₀.dist (tendsto_const_nhds (x := g₀))
      simpa [dist_eq_norm] using h.pow 2
    have h2 : Tendsto (fun n => ‖(uDom (s n)).1 - u₀‖ ^ 2) atTop (𝓝 0) := by
      have h := hu₀.dist (tendsto_const_nhds (x := u₀))
      simpa [dist_eq_norm] using h.pow 2
    simpa using (h1.const_mul (lam / 2)).add h2
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hsq_lim) (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have hlt := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hlt
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (s n - ⟨u_dom⟩)]

private lemma continuous_dirichletCovDeriv (n_e : ℝ) (e : ℝ) (u : dirichletBoxDom n_e) :
    Continuous fun a : FieldContSpace n_e => dirichletCovDeriv e a u := by
  rw [Metric.continuous_iff]
  intro a₀ ε hε
  set C : ℝ := |e| * ‖u.1‖ + 1
  have hC : 0 < C := by positivity
  refine ⟨ε / C, by positivity, fun a ha => ?_⟩
  rw [dist_eq_norm] at ha ⊢
  have hsub : dirichletCovDeriv e a u - dirichletCovDeriv e a₀ u = magPotentialMul e (a - a₀) u.1 := by
    have h1 : a = a₀ + (a - a₀) := by simp
    conv_lhs => rw [h1, dirichletCovDeriv_add_field]
    simp
  rw [hsub]
  have h1 : ‖magPotentialMul e (a - a₀) u.1‖ ≤ |e| * ‖a - a₀‖ * ‖u.1‖ :=
    magPotentialMul_norm_le e (a - a₀) u.1
  have h2 : |e| * ‖a - a₀‖ * ‖u.1‖ ≤ C * ‖a - a₀‖ := by
    dsimp only [C]; nlinarith [norm_nonneg (a - a₀)]
  have h3 : C * ‖a - a₀‖ < ε := (lt_div_iff₀' hC).1 ha
  linarith

private lemma dirichletBoxForm_sesq_cont (n_e lam : ℝ) (hlam : 0 < lam) (e : ℝ)
    (u v : dirichletBoxDom n_e) :
    Continuous fun a : FieldContSpace n_e =>
      (dirichletBoxForm n_e lam hlam.le e a).toSesq u v :=
  continuous_const.mul ((continuous_dirichletCovDeriv n_e e u).inner
    (continuous_dirichletCovDeriv n_e e v))

private lemma dirichletBoxForm_lower_W (n_e lam : ℝ) (hlam : 0 < lam) (e : ℝ)
    (a b : FieldContSpace n_e) {δ : ℝ} (hδ : 0 < δ) (_hδ1 : δ ≤ 1) (u : dirichletBoxDom n_e) :
    (1 - δ) * (dirichletBoxForm n_e lam hlam.le e a).eval u -
        ((lam / 2) * e ^ 2 / δ) * ‖b‖ ^ 2 * ‖u.1‖ ^ 2 ≤
      (dirichletBoxForm n_e lam hlam.le e (a + b)).eval u := by
  have hev_a := dirichletBoxForm_eval n_e lam hlam.le e a u
  have hev_ab := dirichletBoxForm_eval n_e lam hlam.le e (a + b) u
  rw [hev_a, hev_ab, dirichletCovDeriv_add_field]
  set X : ℝ := ‖dirichletCovDeriv e a u‖
  set Y : ℝ := ‖magPotentialMul e b u.1‖
  have hY_le : Y ≤ |e| * ‖b‖ * ‖u.1‖ := magPotentialMul_norm_le e b u.1
  have hY_sq : Y ^ 2 ≤ e ^ 2 * ‖b‖ ^ 2 * ‖u.1‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hY_le 2
    have hr : (|e| * ‖b‖ * ‖u.1‖) ^ 2 = e ^ 2 * ‖b‖ ^ 2 * ‖u.1‖ ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]
    rwa [hr] at h
  have hcs : 2 * X * Y ≤ δ * X ^ 2 + δ⁻¹ * Y ^ 2 := by
    have hsq := sq_nonneg (Real.sqrt δ * X - (Real.sqrt δ)⁻¹ * Y)
    have hne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.2 hδ).ne'
    have h1 : (Real.sqrt δ * X - (Real.sqrt δ)⁻¹ * Y) ^ 2 =
        δ * X ^ 2 - 2 * X * Y + δ⁻¹ * Y ^ 2 := by
      calc (Real.sqrt δ * X - (Real.sqrt δ)⁻¹ * Y) ^ 2
          = Real.sqrt δ ^ 2 * X ^ 2 - 2 * (Real.sqrt δ * (Real.sqrt δ)⁻¹) * (X * Y) +
              ((Real.sqrt δ)⁻¹) ^ 2 * Y ^ 2 := by ring
        _ = δ * X ^ 2 - 2 * X * Y + δ⁻¹ * Y ^ 2 := by
            rw [inv_pow, Real.sq_sqrt hδ.le, mul_inv_cancel₀ hne]; ring
    linarith
  have htri_sq : (X - Y) ^ 2 ≤ ‖dirichletCovDeriv e a u + magPotentialMul e b u.1‖ ^ 2 := by
    by_cases hXY : 0 ≤ X - Y
    · have hrev : X - Y ≤ ‖dirichletCovDeriv e a u + magPotentialMul e b u.1‖ := by
        have h := norm_add_le (dirichletCovDeriv e a u + magPotentialMul e b u.1)
          (-magPotentialMul e b u.1)
        rw [add_neg_cancel_right, norm_neg] at h
        linarith
      exact pow_le_pow_left₀ hXY hrev 2
    · have hrev2 : Y - X ≤ ‖dirichletCovDeriv e a u + magPotentialMul e b u.1‖ := by
        have h := norm_add_le (dirichletCovDeriv e a u + magPotentialMul e b u.1)
          (-dirichletCovDeriv e a u)
        rw [add_comm (dirichletCovDeriv e a u), add_neg_cancel_right, norm_neg,
          add_comm (magPotentialMul e b u.1)] at h
        linarith
      have h2 := pow_le_pow_left₀ (by linarith : 0 ≤ Y - X) hrev2 2
      linarith
  have hnorm_ge : (1 - δ) * X ^ 2 - δ⁻¹ * Y ^ 2 ≤
      ‖dirichletCovDeriv e a u + magPotentialMul e b u.1‖ ^ 2 := by
    nlinarith [sq_nonneg Y]
  have hmul1 := mul_le_mul_of_nonneg_left hnorm_ge (by positivity : 0 ≤ lam / 2)
  have hmul2 := mul_le_mul_of_nonneg_left hY_sq (by positivity : 0 ≤ (lam / 2) * δ⁻¹)
  have hdiv : lam / 2 * e ^ 2 / δ * ‖b‖ ^ 2 * ‖u.1‖ ^ 2 =
      (lam / 2) * δ⁻¹ * (e ^ 2 * ‖b‖ ^ 2 * ‖u.1‖ ^ 2) := by
    rw [div_eq_mul_inv]; ring
  rw [hdiv]; linarith

private lemma dirichletBoxForm_upper_W (n_e lam : ℝ) (hlam : 0 < lam) (e : ℝ)
    (a b : FieldContSpace n_e) {δ : ℝ} (hδ : 0 < δ) (_hδ1 : δ ≤ 1) (u : dirichletBoxDom n_e) :
    (dirichletBoxForm n_e lam hlam.le e (a + b)).eval u ≤
      (1 + δ) * (dirichletBoxForm n_e lam hlam.le e a).eval u +
        (lam / 2) * e ^ 2 * (1 + δ⁻¹) * ‖b‖ ^ 2 * ‖u.1‖ ^ 2 := by
  have hev_a := dirichletBoxForm_eval n_e lam hlam.le e a u
  have hev_ab := dirichletBoxForm_eval n_e lam hlam.le e (a + b) u
  rw [hev_a, hev_ab, dirichletCovDeriv_add_field]
  set X : ℝ := ‖dirichletCovDeriv e a u‖
  set Y : ℝ := ‖magPotentialMul e b u.1‖
  have hY_le : Y ≤ |e| * ‖b‖ * ‖u.1‖ := magPotentialMul_norm_le e b u.1
  have hY_sq : Y ^ 2 ≤ e ^ 2 * ‖b‖ ^ 2 * ‖u.1‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hY_le 2
    have hr : (|e| * ‖b‖ * ‖u.1‖) ^ 2 = e ^ 2 * ‖b‖ ^ 2 * ‖u.1‖ ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]
    rwa [hr] at h
  have htri := norm_add_le (dirichletCovDeriv e a u) (magPotentialMul e b u.1)
  have hcs : 2 * X * Y ≤ δ * X ^ 2 + δ⁻¹ * Y ^ 2 := by
    have hsq := sq_nonneg (Real.sqrt δ * X - (Real.sqrt δ)⁻¹ * Y)
    have hne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.2 hδ).ne'
    have h1 : (Real.sqrt δ * X - (Real.sqrt δ)⁻¹ * Y) ^ 2 =
        δ * X ^ 2 - 2 * X * Y + δ⁻¹ * Y ^ 2 := by
      calc (Real.sqrt δ * X - (Real.sqrt δ)⁻¹ * Y) ^ 2
          = Real.sqrt δ ^ 2 * X ^ 2 - 2 * (Real.sqrt δ * (Real.sqrt δ)⁻¹) * (X * Y) +
              ((Real.sqrt δ)⁻¹) ^ 2 * Y ^ 2 := by ring
        _ = δ * X ^ 2 - 2 * X * Y + δ⁻¹ * Y ^ 2 := by
            rw [inv_pow, Real.sq_sqrt hδ.le, mul_inv_cancel₀ hne]; ring
    linarith
  have hnorm_le : ‖dirichletCovDeriv e a u + magPotentialMul e b u.1‖ ^ 2 ≤
      (1 + δ) * X ^ 2 + (1 + δ⁻¹) * Y ^ 2 := by
    nlinarith [norm_nonneg (dirichletCovDeriv e a u + magPotentialMul e b u.1),
      norm_nonneg (dirichletCovDeriv e a u), norm_nonneg (magPotentialMul e b u.1)]
  have hmul1 := mul_le_mul_of_nonneg_left hnorm_le (by positivity : 0 ≤ lam / 2)
  have hmul2 := mul_le_mul_of_nonneg_left hY_sq (by positivity : 0 ≤ (lam / 2) * (1 + δ⁻¹))
  linarith

/-- **Dirichlet box electron coupling** `h_el[a] = (λ/2) ‖(∇ + i e a) u‖²` on `H¹_0((-n_e/2, n_e/2)³)`,
realizing Paper I Section 5.1 Example (i) with `C_W = (λ/2) e²`. -/
def dirichletCoupling (n_e lam : ℝ) (hlam : 0 < lam) (e : ℝ) :
    ElectronCoupling n_e (Lp ℂ 2 (volume : Measure Vec3)) where
  dom := dirichletBoxDom n_e
  form := dirichletBoxForm n_e lam hlam.le e
  form_dom := fun _ => rfl
  form_nonneg := fun a u => by
    rw [dirichletBoxForm_eval]; positivity
  form0_isClosed := dirichletBoxForm_zero_isClosed n_e lam hlam e
  sesq_cont := dirichletBoxForm_sesq_cont n_e lam hlam e
  C_W := (lam / 2) * e ^ 2
  C_W_nonneg := by positivity
  lower_W := fun a b => dirichletBoxForm_lower_W n_e lam hlam e a b
  upper_W := fun a b => dirichletBoxForm_upper_W n_e lam hlam e a b

lemma dirichletCoupling_nonempty {n_e lam : ℝ} (hn : 0 < n_e) (hlam : 0 < lam) (e : ℝ) :
    ∃ u : (dirichletCoupling n_e lam hlam e).dom, u.1 ≠ 0 := by
  obtain ⟨ψ⟩ := electronState_nonempty (isOpen_openCenteredCube n_e) (openCenteredCube_nonempty hn)
  have hval_mem : MemLp ψ.val 2 volume := by simpa only [Measure.restrict_univ] using ψ.hasWeakGrad.1
  have hgrad_mem : MemLp ψ.grad 2 volume := by simpa only [Measure.restrict_univ] using ψ.hasWeakGrad.2.1
  let uLp : Lp ℂ 2 (volume : Measure Vec3) := hval_mem.toLp ψ.val
  let gLp : Lp Vec3C 2 (volume : Measure Vec3) := hgrad_mem.toLp ψ.grad
  have hu_mem : uLp ∈ dirichletBoxDom n_e := by
    refine ⟨?_, gLp, ?_⟩
    · filter_upwards [hval_mem.coeFn_toLp] with x hx hxc
      rw [hx]; exact ψ.vanish_outside x hxc
    · exact hasWeakGradOn_congr_ae ψ.hasWeakGrad hval_mem.coeFn_toLp.symm hgrad_mem.coeFn_toLp.symm
  refine ⟨⟨uLp, hu_mem⟩, ?_⟩
  intro hu0
  change uLp = 0 at hu0
  have hnorm_sq : ‖uLp‖ ^ 2 = 1 := by
    rw [DirectIntegral.norm_sq_eq_integral]
    have h1 : ∫ x, ‖(uLp : Vec3 → ℂ) x‖ ^ 2 ∂volume = ∫ x, ‖ψ.val x‖ ^ 2 ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [hval_mem.coeFn_toLp] with x hx; rw [hx]
    rw [h1, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := openCenteredCube n_e)
      fun x hx => by rw [ψ.vanish_outside x hx, norm_zero, zero_pow two_ne_zero],
      ψ.norm_sq_eq_one]
  rw [hu0, norm_zero, zero_pow two_ne_zero] at hnorm_sq
  norm_num at hnorm_sq

/-- Fiberwise lower bound: for every `a : FieldContSpace n_e` and every `u : FormH (dirichletCoupling ...)`,
`magDirichletGroundEnergyCont (openCenteredCube n_e) n_e lam e a * ‖u‖² ≤ E.evalForm a u`. -/
theorem magDirichletGroundEnergyCont_mul_norm_sq_le_dirichletCoupling
    {n_e lam : ℝ} (_hn : 0 < n_e) (hlam : 0 < lam) (e : ℝ)
    (a : FieldContSpace n_e)
    (u : FormH (dirichletCoupling n_e lam hlam e)) :
    magDirichletGroundEnergyCont (openCenteredCube n_e) n_e lam e a *
        ‖formToHilbert (dirichletCoupling n_e lam hlam e) u‖ ^ 2 ≤
      (dirichletCoupling n_e lam hlam e).evalForm a u := by
  classical
  let E := dirichletCoupling n_e lam hlam e
  let U := openCenteredCube n_e
  let r : ℝ := ‖formToHilbert E u‖
  change magDirichletGroundEnergyCont U n_e lam e a * r ^ 2 ≤ E.evalForm a u
  by_cases hr : r = 0
  · rw [hr, zero_pow two_ne_zero, mul_zero]
    exact E.evalForm_nonneg a u
  · have hr_pos : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr)
    let c : ℂ := ((r⁻¹ : ℝ) : ℂ)
    let v : FormH E := c • u
    let vDom : dirichletBoxDom n_e := v.val
    have hv_norm : ‖formToHilbert E v‖ = 1 := by
      change ‖c • (formToHilbert E u)‖ = 1
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le)]
      exact inv_mul_cancel₀ hr_pos.ne'
    have hv_val_ae : ∀ᵐ x ∂volume, x ∉ U → (vDom.1 : Vec3 → ℂ) x = 0 := vDom.2.1
    -- Construct a pointwise-vanishing `ElectronState U` representing `v`.
    let val : Vec3 → ℂ := fun x => if x ∈ U then (vDom.1 : Vec3 → ℂ) x else 0
    let grad : Vec3 → Vec3C := (dirichletWeakGrad vDom : Vec3 → Vec3C)
    have hval_ae : (vDom.1 : Vec3 → ℂ) =ᵐ[volume] val := by
      filter_upwards [hv_val_ae] with x hx
      dsimp only [val]
      split_ifs with hxu
      · rfl
      · exact hx hxu
    have hwg_val : HasWeakGradOn Set.univ val grad :=
      hasWeakGradOn_congr_ae (dirichletWeakGrad_spec vDom) hval_ae EventuallyEq.rfl
    have hnorm_U : ∫ x in U, ‖val x‖ ^ 2 ∂volume = 1 := by
      have h1 : ∫ x in U, ‖val x‖ ^ 2 ∂volume = ∫ x, ‖val x‖ ^ 2 ∂volume :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          dsimp only [val]; simp [hx]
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
    have hbdd : BddBelow (Set.range fun φ : ElectronState U =>
        (lam / 2) * ∫ x in U, magGradSq (fun y => e • fieldContExt a y) φ.val φ.grad x) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨φ, rfl⟩
      exact mul_nonneg (by positivity)
        (integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hW_le_v : magDirichletGroundEnergyCont U n_e lam e a ≤ E.evalForm a v := by
      have hinf_le : magDirichletGroundEnergyCont U n_e lam e a ≤
          (lam / 2) * ∫ x in U, magGradSq (fun y => e • fieldContExt a y) ψ.val ψ.grad x := by
        have hcongr : magDirichletGroundEnergyCont U n_e lam e a =
            magDirichletGroundEnergy U lam e (fieldContExt a) :=
          magDirichletGroundEnergy_congr_on (measurableSet_openCenteredCube n_e) lam e fun x _ => rfl
        rw [hcongr]
        exact ciInf_le hbdd ψ
      have hint_le : ∫ x in U, magGradSq (fun y => e • fieldContExt a y) ψ.val ψ.grad x ≤
          ‖dirichletCovDeriv e a vDom‖ ^ 2 := by
        rw [DirectIntegral.norm_sq_eq_integral]
        have hae_eq : ∀ᵐ x ∂volume,
            magGradSq (fun y => e • fieldContExt a y) ψ.val ψ.grad x =
              ‖(dirichletCovDeriv e a vDom : Vec3 → Vec3C) x‖ ^ 2 := by
          filter_upwards [hval_ae, Lp.coeFn_add (dirichletWeakGrad vDom) (magPotentialMul e a vDom.1),
            (memLp_magPotentialMul e a vDom.1).coeFn_toLp] with x hxv hadd hmul
          unfold dirichletCovDeriv
          rw [hadd, Pi.add_apply]
          unfold magPotentialMul
          rw [hmul, EuclideanSpace.norm_sq_eq]
          unfold magGradSq
          refine Finset.sum_congr rfl fun i _ => ?_
          change ‖grad x i + Complex.I * (((e • fieldContExt a x) i : ℝ) : ℂ) * val x‖ ^ 2 =
            ‖(dirichletWeakGrad vDom : Vec3 → Vec3C) x i +
              Complex.I * ((e * fieldContExt a x i : ℝ) : ℂ) * (vDom.1 : Vec3 → ℂ) x‖ ^ 2
          rw [← hxv]; rfl
        have hset_eq : ∫ x in U, magGradSq (fun y => e • fieldContExt a y) ψ.val ψ.grad x =
            ∫ x in U, ‖(dirichletCovDeriv e a vDom : Vec3 → Vec3C) x‖ ^ 2 ∂volume :=
          integral_congr_ae (ae_restrict_of_ae hae_eq)
        rw [hset_eq]
        exact setIntegral_le_integral (DirectIntegral.integrable_norm_sq _)
          (Eventually.of_forall fun _ => sq_nonneg _)
      have hev : E.evalForm a v = (lam / 2) * ‖dirichletCovDeriv e a vDom‖ ^ 2 :=
        dirichletBoxForm_eval n_e lam hlam.le e a vDom
      rw [hev]
      exact hinf_le.trans (mul_le_mul_of_nonneg_left hint_le (by positivity))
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

end DirichletCoupling

/-! ### Section 2: Continuum IMS Bridge (`hInfGroundEnergy` → `E0_working`) -/

section ContinuumIMSBridge

private abbrev canonIdx (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] : Type u :=
  ↥(exists_hilbertBasis ℂ K).choose

private abbrev canonBasis (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] : HilbertBasis (canonIdx K) ℂ K :=
  (exists_hilbertBasis ℂ K).choose_spec.choose

private lemma dGammaTensorForm_eq_tsum_canon {ι ℌ : Type*} {K : Type u}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (T : SelfAdjointOperator ℌ) (hT0 : T.toPMap.IsSemiboundedBelow 0)
    (Ψ : Lp K 2 (qMeasure ι)) :
    dGammaTensorForm J b hb T hT0 Ψ =
      ∑' α : canonIdx K, dGammaQExt J b hb T hT0 ((innerSL ℂ (canonBasis K α)).compLp Ψ) := rfl

private lemma inner_prodState {X K : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (φ₁ φ₂ : Lp ℂ 2 μ) (v₁ v₂ : K) :
    ⟪prodState φ₁ v₁, prodState φ₂ v₂⟫_ℂ = ⟪φ₁, φ₂⟫_ℂ * ⟪v₁, v₂⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, ← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [prodState_coeFn φ₁ v₁, prodState_coeFn φ₂ v₂] with q h1 h2
  rw [h1, h2, inner_smul_left, inner_smul_right, RCLike.inner_apply]; ring

private lemma lp_coeFn_finsetSum' {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] {α : Type*} (s : Finset α) (f : α → Lp E 2 μ) :
    ((∑ k ∈ s, f k : Lp E 2 μ) : X → E) =ᵐ[μ] fun x => ∑ k ∈ s, (f k : X → E) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero E 2 μ
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ k ∈ s, f k), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2]

private lemma dGammaQExt_wisEquiv_of_mem_opDomain {ι ℌ : Type*}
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
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact hdom
  split_ifs with h
  · congr 1
    have hsub : (⟨(wisEquiv J b hb).symm (wisEquiv J b hb w.1), h⟩ :
        ((dGamma T).form hbdd).domain) = ⟨w.1, hdom⟩ :=
      Subtype.ext (LinearIsometryEquiv.symm_apply_apply _ _)
    rw [hsub]
    exact (dGamma T).form_eval_domain hbdd w
  · exact absurd hmem h

private lemma hasCompactSupport_of_support_subset_cube' {n_e : ℝ} {φ : Vec3 → ℂ}
    (hsupp : Function.support φ ⊆ closedCenteredCube n_e) :
    HasCompactSupport φ :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedCenteredCube n_e) hsupp

private lemma memLp_of_contDiff_support_subset_cube' {n_e : ℝ} {φ : Vec3 → ℂ}
    (hcd : ContDiff ℝ 1 φ) (hsupp : Function.support φ ⊆ closedCenteredCube n_e) :
    MemLp φ 2 (volume : Measure Vec3) :=
  hcd.continuous.memLp_of_hasCompactSupport (hasCompactSupport_of_support_subset_cube' hsupp)

private lemma formToHilbert_compLp_sum_prodState {n_e : ℝ} {K : Type u} {ι : Type*}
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

private lemma inner_finsetSum_finsetSum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {α : Type*} (s : Finset α) (f g : α → H) :
    ⟪∑ j ∈ s, f j, ∑ k ∈ s, g k⟫_ℂ = ∑ j ∈ s, ∑ k ∈ s, ⟪f j, g k⟫_ℂ := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun j _ => inner_sum _ _ _

private lemma inner_finsetSum_finsetSum_re {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {α : Type*} (s : Finset α) (f g : α → H) :
    (⟪∑ j ∈ s, f j, ∑ k ∈ s, g k⟫_ℂ).re = ∑ j ∈ s, ∑ k ∈ s, (⟪f j, g k⟫_ℂ).re := by
  rw [inner_finsetSum_finsetSum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => Complex.re_sum _ _

private lemma linearPMap_map_finsetSum {H : Type*} [AddCommGroup H] [Module ℂ H]
    (T : H →ₗ.[ℂ] H) {α : Type*} (s : Finset α) (f : α → T.domain) :
    T (∑ k ∈ s, f k) = ∑ k ∈ s, T (f k) :=
  map_sum T.toFun f s

private lemma liftConstOp_lpSmulVec_finsetSum_inner_re {H : Type*}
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
    rw [hsub, linearPMap_map_finsetSum]
    exact Finset.sum_congr rfl fun k _ => (liftConstOp_apply_lpSmulVec T (u k) (v k)).2
  rw [hlift_sum, inner_finsetSum_finsetSum_re]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [inner_lpSmulVec]

private lemma dGammaTensorForm_sum_prodState_eq {ℌ : Type*}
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
  refine (dGammaTensorForm_eq_tsum_canon J b hb T hT0
    (∑ k : Fin N', prodState (fQ k) (uLp k))).trans ?_
  let eK := canonBasis (Lp ℂ 2 (volume : Measure Vec3))
  let w : canonIdx (Lp ℂ 2 (volume : Measure Vec3)) → (dGamma T).toPMap.domain :=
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
      dsimp only [w]
      rw [AddSubmonoidClass.coe_finsetSum]
      rfl
    rw [hw_coe, map_sum]
    refine Finset.sum_congr rfl fun k _ => (map_smul (wisEquiv J b hb) _ _).symm
  have hterm_eq : ∀ α, dGammaQExt J b hb T hT0
        ((innerSL ℂ (eK α)).compLp (∑ k : Fin N', prodState (fQ k) (uLp k))) =
      ENNReal.ofReal (⟪(w α).1, (dGamma T).toPMap (w α)⟫_ℂ).re := fun α => by
    rw [hcoord α]
    exact dGammaQExt_wisEquiv_of_mem_opDomain J b hb T hT0 (w α)
  rw [tsum_congr hterm_eq]
  have hparseval : ∀ j k : Fin N',
      HasSum (fun α : canonIdx (Lp ℂ 2 (volume : Measure Vec3)) =>
        starRingEnd ℂ ⟪eK α, uLp j⟫_ℂ * ⟪eK α, uLp k⟫_ℂ) ⟪uLp j, uLp k⟫_ℂ := fun j k => by
    have h := eK.hasSum_inner_mul_inner (uLp j) (uLp k)
    refine h.congr_fun fun α => ?_
    rw [inner_conj_symm]
  have hlin_dG : ∀ α, (dGamma T).toPMap (w α) =
      ∑ k : Fin N', ⟪eK α, uLp k⟫_ℂ • (dGamma T).toPMap (Fb k) := fun α => by
    dsimp only [w]
    rw [linearPMap_map_finsetSum]
    refine Finset.sum_congr rfl fun k _ => (dGamma T).toPMap.map_smul _ _
  have hre_expand : ∀ α, (⟪(w α).1, (dGamma T).toPMap (w α)⟫_ℂ).re =
      ∑ j : Fin N', ∑ k : Fin N',
        (starRingEnd ℂ ⟪eK α, uLp j⟫_ℂ * ⟪eK α, uLp k⟫_ℂ *
          ⟪(Fb j).1, (dGamma T).toPMap (Fb k)⟫_ℂ).re := fun α => by
    have hw_coe : (w α).1 = ∑ j : Fin N', ⟪eK α, uLp j⟫_ℂ • (Fb j).1 := by
      dsimp only [w]; rw [AddSubmonoidClass.coe_finsetSum]; rfl
    rw [hw_coe, hlin_dG α, inner_finsetSum_finsetSum_re]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [inner_smul_left, inner_smul_right]; congr 1; ring
  have hhasSum_re : HasSum (fun α => (⟪(w α).1, (dGamma T).toPMap (w α)⟫_ℂ).re)
      (∑ j : Fin N', ∑ k : Fin N', (⟪uLp j, uLp k⟫_ℂ * ⟪(Fb j).1, (dGamma T).toPMap (Fb k)⟫_ℂ).re) := by
    simp_rw [hre_expand]
    refine hasSum_sum fun j _ => hasSum_sum fun k _ => ?_
    exact Complex.reCLM.hasSum ((hparseval j k).mul_right _)
  have hnn_w : ∀ α, 0 ≤ (⟪(w α).1, (dGamma T).toPMap (w α)⟫_ℂ).re := fun α => by
    have h0 := (dGamma_isSemiboundedBelow_zero T hT0).2 (w α)
    simpa using h0
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn_w hhasSum_re.summable, hhasSum_re.tsum_eq]
  exact congrArg ENNReal.ofReal (liftConstOp_lpSmulVec_finsetSum_inner_re (dGamma T) uLp Fb hdom)

private lemma integrable_bandScalarKinFiber_sq {n_e : ℝ} (hn : 0 < n_e) (e : ℝ) {ι : Type}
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
        nlinarith [norm_nonneg a1, norm_nonneg a2, norm_nonneg (a1 - a2), sq_nonneg (‖a1‖ - ‖a2‖)]
      have ha1 : ‖a1‖ ^ 2 = ‖fderiv ℝ (ψ k) x (stdBasis μ)‖ ^ 2 := by
        dsimp only [a1]; rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
      have ha2 : ‖a2‖ ^ 2 = e ^ 2 * (bandExtField b n_e hn q x μ) ^ 2 * ‖ψ k x‖ ^ 2 := by
        dsimp only [a2]
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs]
      rw [ha1, ha2] at htri
      have hmul := mul_le_mul_of_nonneg_right htri (sq_nonneg ‖(fQ k : QSpace ι → ℂ) q‖)
      linarith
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
        refine h1.trans ?_
        have h2 : ∫⁻ x : Vec3, ENNReal.ofReal (‖bandScalarKinFiber b hb n_e hn (-e) μ ψ Fb q x‖ ^ 2) ∂volume ≤
            ∫⁻ x : Vec3, ENNReal.ofReal ((2 * (N' : ℝ)) * ∑ k : Fin N',
              (‖fderiv ℝ (ψ k) x (stdBasis μ)‖ ^ 2 * ‖(fQ k : QSpace ι → ℂ) q‖ ^ 2 +
                e ^ 2 * (bandExtField b n_e hn q x μ) ^ 2 * ‖ψ k x‖ ^ 2 *
                  ‖(fQ k : QSpace ι → ℂ) q‖ ^ 2)) ∂volume :=
          lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hpt_bound q x)
        refine h2.trans ?_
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
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
        simp_rw [hrew]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine mul_le_mul_of_nonneg_left ?_ bot_le
        rw [lintegral_finsetSum' _ fun k _ => by
          have h1m : AEMeasurable (fun x : Vec3 =>
              ENNReal.ofReal (‖fderiv ℝ (ψ k) x (stdBasis μ)‖ ^ 2 * ‖(fQ k : QSpace ι → ℂ) q‖ ^ 2)) volume :=
            ((((((hψ_cd k).continuous_fderiv (by simp)).clm_apply continuous_const).norm.pow 2).mul
              continuous_const).aemeasurable).ennreal_ofReal
          have hA_q : AEStronglyMeasurable (fun x : Vec3 => bandExtField b n_e hn q x μ) volume := by
            unfold bandExtField
            have hcl := measurableSet_closedCenteredCube n_e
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
            exact hcont.aestronglyMeasurable.indicator hcl
          have h2m : AEMeasurable (fun x : Vec3 =>
              ENNReal.ofReal (e ^ 2 * ‖ψ k x‖ ^ 2) *
                ENNReal.ofReal ((bandExtField b n_e hn q x μ) ^ 2 *
                  ‖(fQ k : QSpace ι → ℂ) q‖ ^ 2)) volume :=
            (((continuous_const.mul ((hψ_cd k).continuous.norm.pow 2)).aemeasurable).ennreal_ofReal).mul
              (((hA_q.pow 2).mul_const _).aemeasurable.ennreal_ofReal)
          exact h1m.add h2m]
        refine Finset.sum_le_sum fun k _ => ?_
        have h1m : AEMeasurable (fun x : Vec3 =>
            ENNReal.ofReal (‖fderiv ℝ (ψ k) x (stdBasis μ)‖ ^ 2 * ‖(fQ k : QSpace ι → ℂ) q‖ ^ 2)) volume :=
          ((((((hψ_cd k).continuous_fderiv (by simp)).clm_apply continuous_const).norm.pow 2).mul
            continuous_const).aemeasurable).ennreal_ofReal
        rw [lintegral_add_left' h1m]
        refine add_le_add ?_ le_rfl
        have hd_int : Integrable (fun x : Vec3 => ‖fderiv ℝ (ψ k) x (stdBasis μ)‖ ^ 2) volume := by
          have hcs := hasCompactSupport_of_support_subset_cube' (hψ_supp k)
          have hcd : Continuous (fun x : Vec3 => ‖fderiv ℝ (ψ k) x (stdBasis μ)‖ ^ 2) :=
            (((hψ_cd k).continuous_fderiv (by simp)).clm_apply continuous_const).norm.pow 2
          have hcs2 : HasCompactSupport (fun x : Vec3 => ‖fderiv ℝ (ψ k) x (stdBasis μ)‖ ^ 2) :=
            ((hcs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec3 →L[ℝ] ℂ => ‖L (stdBasis μ)‖ ^ 2)
              (by simp))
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
        have hA : AEStronglyMeasurable
            (fun p : Vec3 × QSpace ι => bandExtField b n_e hn p.2 p.1 μ)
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
      have hsum_m : ∀ k : Fin N', AEMeasurable (fun q : QSpace ι =>
          ENNReal.ofReal ((∫ x, ‖fderiv ℝ (ψ k) x (stdBasis μ)‖ ^ 2 ∂volume) *
            ‖(fQ k : QSpace ι → ℂ) q‖ ^ 2) +
          ∫⁻ x : Vec3, ENNReal.ofReal (e ^ 2 * ‖ψ k x‖ ^ 2) *
            ENNReal.ofReal ((bandExtField b n_e hn q x μ) ^ 2 *
              ‖(fQ k : QSpace ι → ℂ) q‖ ^ 2) ∂volume) (qMeasure ι) := fun k =>
        (hm1 k).add (hm_prod k).lintegral_prod_left'
      rw [lintegral_finsetSum' _ fun k _ => hsum_m k]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [lintegral_add_left' (hm1 k)]
      refine add_le_add le_rfl ?_
      rw [← lintegral_prod_symm _ (hm_prod k), lintegral_prod _ (hm_prod k)]
      refine lintegral_mono fun x => ?_
      dsimp only
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lt_of_le_of_lt hstep ?_
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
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
      have hintψ : Integrable (fun x : Vec3 => e ^ 2 * ‖ψ k x‖ ^ 2) volume :=
        ((memLp_of_contDiff_support_subset_cube' (hψ_cd k) (hψ_supp k)).norm.integrable_sq).const_mul (e ^ 2)
      rw [← ofReal_integral_eq_lintegral_ofReal hintψ (Eventually.of_forall fun _ => by positivity)]
      exact ENNReal.ofReal_lt_top
  refine ⟨hmeas_q, ?_⟩
  change ∫⁻ q : QSpace ι, ‖∫ x : Vec3, ‖bandScalarKinFiber b hb n_e hn (-e) μ ψ Fb q x‖ ^ 2 ∂volume‖ₑ ∂qMeasure ι < ⊤
  simp_rw [← ofReal_norm, Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  exact hfin_int

private lemma dirichletCoupling_evalForm_bandScalar_eq {n_e lam : ℝ} (hn : 0 < n_e) (hlam : 0 < lam)
    (e : ℝ) {ι : Type} (b : HilbertBasis ι ℂ BallFieldSpace)
    (hb : ∀ m, ballFieldConj.toEquiv (b m) = b m)
    {N' : ℕ} (ψ : Fin N' → Vec3 → ℂ)
    (hψ_cd : ∀ k, ContDiff ℝ 1 (ψ k))
    (hψ_supp : ∀ k, Function.support (ψ k) ⊆ closedCenteredCube n_e)
    (Fb : Fin N' → (dGamma bandFreqOp).toPMap.domain)
    (uLp : Fin N' → Lp ℂ 2 (volume : Measure Vec3))
    (huLp : ∀ k, uLp k = (memLp_of_contDiff_support_subset_cube' (hψ_cd k) (hψ_supp k)).toLp (ψ k))
    (hu_dom : ∀ k, uLp k ∈ dirichletBoxDom n_e)
    (q : QSpace ι) :
    let E := dirichletCoupling n_e lam hlam e
    let vH : Fin N' → FormH E := fun k => ⟨⟨uLp k, hu_dom k⟩⟩
    let fQ : Fin N' → Lp ℂ 2 (qMeasure ι) := fun k => wisEquiv ballFieldConj b hb (Fb k).1
    E.evalForm ((bandContField b n_e hn : QSpace ι → FieldContSpace n_e) q)
        (∑ k : Fin N', ((fQ k : QSpace ι → ℂ) q) • vH k) =
      (lam / 2) * ∑ μ : Fin 3,
        ∫ x : Vec3, ‖bandScalarKinFiber b hb n_e hn (-e) μ ψ Fb q x‖ ^ 2 ∂volume := by
  intro E vH fQ
  let a_q : FieldContSpace n_e := (bandContField b n_e hn : QSpace ι → FieldContSpace n_e) q
  let gFun : Fin N' → Vec3 → Vec3C := fun k x =>
    (WithLp.equiv 2 (Fin 3 → ℂ)).symm (fun μ : Fin 3 => fderiv ℝ (ψ k) x (stdBasis μ))
  have hgFun_mem : ∀ k : Fin N', MemLp (gFun k) 2 volume := fun k => by
    have hcs := hasCompactSupport_of_support_subset_cube' (hψ_supp k)
    have hwg := HasWeakGradOn.of_contDiff_hasCompactSupport (Ω := Set.univ) (hψ_cd k) hcs
    simpa only [Measure.restrict_univ] using hwg.2.1
  let gLp : Fin N' → Lp Vec3C 2 (volume : Measure Vec3) := fun k => (hgFun_mem k).toLp (gFun k)
  let sumDom : dirichletBoxDom n_e := (∑ k : Fin N', ((fQ k : QSpace ι → ℂ) q) • vH k).val
  let vDom : Fin N' → dirichletBoxDom n_e := fun k => (vH k).val
  have hdom_sum : sumDom = ∑ k : Fin N', ((fQ k : QSpace ι → ℂ) q) • vDom k := by
    apply Subtype.ext
    change (∑ k : Fin N', ((fQ k : QSpace ι → ℂ) q) • vH k).val.1 = _
    rw [AddSubmonoidClass.coe_finsetSum (fun k : Fin N' => ((fQ k : QSpace ι → ℂ) q) • vDom k) Finset.univ]
    have h2 : ∀ (s : Finset (Fin N')), (∑ k ∈ s, ((fQ k : QSpace ι → ℂ) q) • vH k).val.1 =
        ∑ k ∈ s, ((fQ k : QSpace ι → ℂ) q) • (vDom k).1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        change ((fQ a : QSpace ι → ℂ) q) • (vDom a).1 +
          (∑ k ∈ s, ((fQ k : QSpace ι → ℂ) q) • vH k).val.1 = _
        rw [ih]
    exact h2 Finset.univ
  have hcov_eq : dirichletCovDeriv e a_q sumDom =
      ∑ k : Fin N', ((fQ k : QSpace ι → ℂ) q) • dirichletCovDeriv e a_q (vDom k) := by
    rw [hdom_sum]
    have hlin_cov : ∀ (s : Finset (Fin N')) (f : Fin N' → dirichletBoxDom n_e),
        dirichletCovDeriv e a_q (∑ k ∈ s, f k) = ∑ k ∈ s, dirichletCovDeriv e a_q (f k) := by
      intro s f
      induction s using Finset.induction_on with
      | empty =>
        have h0 : dirichletCovDeriv e a_q 0 = 0 := by
          have h := dirichletCovDeriv_smul e a_q 0 0
          simpa using h
        simp [h0]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, dirichletCovDeriv_add, ih]
    rw [hlin_cov]
    exact Finset.sum_congr rfl fun k _ => dirichletCovDeriv_smul e a_q _ _
  have hcov_ae : (dirichletCovDeriv e a_q sumDom : Vec3 → Vec3C) =ᵐ[volume]
      fun x => WithLp.toLp 2 fun μ : Fin 3 =>
        Complex.I * bandScalarKinFiber b hb n_e hn (-e) μ ψ Fb q x := by
    have hterm_ae : ∀ k : Fin N', (dirichletCovDeriv e a_q (vDom k) : Vec3 → Vec3C) =ᵐ[volume]
        fun x => WithLp.toLp 2 fun μ : Fin 3 =>
          fderiv ℝ (ψ k) x (stdBasis μ) +
            Complex.I * ((e * fieldContExt a_q x μ : ℝ) : ℂ) * ψ k x := fun k => by
      have huLp_ae : (uLp k : Vec3 → ℂ) =ᵐ[volume] ψ k := by
        rw [huLp k]; exact (memLp_of_contDiff_support_subset_cube' (hψ_cd k) (hψ_supp k)).coeFn_toLp
      have hgk : dirichletWeakGrad (vDom k) = gLp k :=
        dirichletWeakGrad_eq_of_hasWeakGrad (vDom k) (gLp k) (by
          have hcs := hasCompactSupport_of_support_subset_cube' (hψ_supp k)
          have hwg := HasWeakGradOn.of_contDiff_hasCompactSupport (Ω := Set.univ) (hψ_cd k) hcs
          exact hasWeakGradOn_congr_ae hwg huLp_ae.symm (hgFun_mem k).coeFn_toLp.symm)
      unfold dirichletCovDeriv
      rw [hgk]
      filter_upwards [Lp.coeFn_add (gLp k) (magPotentialMul e a_q (uLp k)),
        (hgFun_mem k).coeFn_toLp, (memLp_magPotentialMul e a_q (uLp k)).coeFn_toLp, huLp_ae] with x h1 h2 h3 h4
      rw [h1, Pi.add_apply]
      unfold magPotentialMul
      rw [h2, h3, h4]
      ext μ; rfl
    rw [hcov_eq]
    filter_upwards [lp_coeFn_finsetSum' Finset.univ (fun k : Fin N' =>
          ((fQ k : QSpace ι → ℂ) q) • dirichletCovDeriv e a_q (vDom k)),
      ae_all_iff.2 fun k => Lp.coeFn_smul ((fQ k : QSpace ι → ℂ) q) (dirichletCovDeriv e a_q (vDom k)),
      ae_all_iff.2 hterm_ae] with x hsum hsmul hterms
    rw [hsum]
    ext μ
    simp only [WithLp.ofLp_sum, Finset.sum_apply, hsmul, Pi.smul_apply, PiLp.smul_apply,
      smul_eq_mul, hterms, bandScalarKinFiber, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hx : x ∈ closedCenteredCube n_e
    · rw [fieldContExt_of_mem a_q hx, bandExtField_of_mem b hn q hx]
      change ((fQ k : QSpace ι → ℂ) q) * (fderiv ℝ (ψ k) x (stdBasis μ) +
          Complex.I * ((e * a_q ⟨x, hx⟩ μ : ℝ) : ℂ) * ψ k x) =
        Complex.I * ((-Complex.I * fderiv ℝ (ψ k) x (stdBasis μ) -
          ((-e : ℝ) : ℂ) * ((a_q ⟨x, hx⟩ μ : ℝ) : ℂ) * ψ k x) * ((fQ k : QSpace ι → ℂ) q))
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    · have hψ0 : ψ k x = 0 := by by_contra hne; exact hx (hψ_supp k hne)
      have hf0 : fderiv ℝ (ψ k) x = 0 := by
        have hev : ψ k =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isCompact_closedCenteredCube n_e).isClosed.isOpen_compl.mem_nhds hx] with y hy
          by_contra hne; exact hy (hψ_supp k hne)
        exact hev.fderiv_eq.trans (by simp)
      rw [hψ0, hf0]; simp
  have hnorm_kin : ‖dirichletCovDeriv e a_q sumDom‖ ^ 2 =
      ∑ μ : Fin 3, ∫ x : Vec3, ‖bandScalarKinFiber b hb n_e hn (-e) μ ψ Fb q x‖ ^ 2 ∂volume := by
    rw [DirectIntegral.norm_sq_eq_integral]
    have hpt : (fun x : Vec3 => ‖(dirichletCovDeriv e a_q sumDom : Vec3 → Vec3C) x‖ ^ 2) =ᵐ[volume]
        fun x => ∑ μ : Fin 3, ‖bandScalarKinFiber b hb n_e hn (-e) μ ψ Fb q x‖ ^ 2 := by
      filter_upwards [hcov_ae] with x hx
      rw [hx, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun μ _ => ?_
      change ‖Complex.I * bandScalarKinFiber b hb n_e hn (-e) μ ψ Fb q x‖ ^ 2 = _
      rw [norm_mul, Complex.norm_I, one_mul]
    have hint_all : Integrable (fun x : Vec3 =>
        ∑ μ : Fin 3, ‖bandScalarKinFiber b hb n_e hn (-e) μ ψ Fb q x‖ ^ 2) volume :=
      (DirectIntegral.integrable_norm_sq _).congr hpt
    have hint_μ : ∀ μ : Fin 3,
        Integrable (fun x : Vec3 => ‖bandScalarKinFiber b hb n_e hn (-e) μ ψ Fb q x‖ ^ 2) volume := fun μ => by
      have hmeas_μ : AEStronglyMeasurable
          (fun x : Vec3 => ‖bandScalarKinFiber b hb n_e hn (-e) μ ψ Fb q x‖ ^ 2) volume := by
        have h1 : AEStronglyMeasurable
            (fun x : Vec3 => ((WithLp.toLp 2 fun ν : Fin 3 =>
              Complex.I * bandScalarKinFiber b hb n_e hn (-e) ν ψ Fb q x : Vec3C) μ)) volume :=
          (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℂ) μ).comp_aestronglyMeasurable
            ((Lp.aestronglyMeasurable _).congr hcov_ae)
        refine (h1.norm.pow 2).congr (Eventually.of_forall fun x => ?_)
        change ‖Complex.I * bandScalarKinFiber b hb n_e hn (-e) μ ψ Fb q x‖ ^ 2 = _
        rw [norm_mul, Complex.norm_I, one_mul]
      refine hint_all.mono' hmeas_μ (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact Finset.single_le_sum
        (f := fun ν : Fin 3 => ‖bandScalarKinFiber b hb n_e hn (-e) ν ψ Fb q x‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ μ)
    rw [integral_congr_ae hpt, integral_finsetSum Finset.univ fun μ _ => hint_μ μ]
  have hev : E.evalForm a_q (∑ k : Fin N', ((fQ k : QSpace ι → ℂ) q) • vH k) =
      (lam / 2) * ‖dirichletCovDeriv e a_q sumDom‖ ^ 2 :=
    dirichletBoxForm_eval n_e lam hlam.le e a_q sumDom
  rw [hev, hnorm_kin]

private lemma hInfGroundEnergy_mul_norm_sq_le_ballField {n_e : ℝ} (hn : 0 < n_e)
    {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (E : ElectronCoupling n_e K) (hE_ne : ∃ u : E.dom, u.1 ≠ 0)
    {ι : Type*} (b : HilbertBasis ι ℂ BallFieldSpace)
    (hb : ∀ m : ι, ballFieldConj.toEquiv (b m) = b m)
    (Φ : Lp (FormH E) 2 (qMeasure ι)) :
    ENNReal.ofReal (hInfGroundEnergy (hn := hn) E) *
        ENNReal.ofReal (‖(formToHilbert E).compLp Φ‖ ^ 2) ≤
      dGammaTensorForm ballFieldConj b hb bandFreqOp bandFreqOp_isSemiboundedBelow_zero
          ((formToHilbert E).compLp Φ) +
        ∫⁻ q : QSpace ι, ENNReal.ofReal (E.evalForm
          ((bandContField b n_e hn : QSpace ι → FieldContSpace n_e) q)
          ((Φ : QSpace ι → FormH E) q)) ∂qMeasure ι := by
  rw [ofReal_hInfGroundEnergy E hE_ne, hInfGroundEnergyExt_eq_ballField E b hb]
  set r : ℝ := ‖(formToHilbert E).compLp Φ‖
  by_cases hr : r = 0
  · simp [hr, r]
  · have hr_pos : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr)
    let c : ℂ := ((r⁻¹ : ℝ) : ℂ)
    have hc_norm : ‖c‖ = r⁻¹ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le)]
    have hsmul : (formToHilbert E).compLp (c • Φ) = c • (formToHilbert E).compLp Φ :=
      map_smul ((formToHilbert E).compLpL 2 (qMeasure ι)) c Φ
    have hnorm1 : ‖(formToHilbert E).compLp (c • Φ)‖ = 1 := by
      rw [hsmul, norm_smul, hc_norm]; exact inv_mul_cancel₀ hr_pos.ne'
    have hle : (⨅ (Ψ : Lp (FormH E) 2 (qMeasure ι)) (_ : ‖(formToHilbert E).compLp Ψ‖ = 1),
          (dGammaTensorForm ballFieldConj b hb bandFreqOp bandFreqOp_isSemiboundedBelow_zero
              ((formToHilbert E).compLp Ψ) +
            ∫⁻ q, ENNReal.ofReal (E.evalForm ((bandContField b n_e hn : QSpace ι → FieldContSpace n_e) q)
              ((Ψ : QSpace ι → FormH E) q)) ∂qMeasure ι)) ≤
        dGammaTensorForm ballFieldConj b hb bandFreqOp bandFreqOp_isSemiboundedBelow_zero
            ((formToHilbert E).compLp (c • Φ)) +
          ∫⁻ q, ENNReal.ofReal (E.evalForm ((bandContField b n_e hn : QSpace ι → FieldContSpace n_e) q)
            ((c • Φ : Lp (FormH E) 2 (qMeasure ι)) q)) ∂qMeasure ι :=
      iInf₂_le (c • Φ) hnorm1
    have hsc : dGammaTensorForm ballFieldConj b hb bandFreqOp bandFreqOp_isSemiboundedBelow_zero
          ((formToHilbert E).compLp (c • Φ)) +
        ∫⁻ q, ENNReal.ofReal (E.evalForm ((bandContField b n_e hn : QSpace ι → FieldContSpace n_e) q)
          ((c • Φ : Lp (FormH E) 2 (qMeasure ι)) q)) ∂qMeasure ι =
        ENNReal.ofReal (r⁻¹ ^ 2) *
          (dGammaTensorForm ballFieldConj b hb bandFreqOp bandFreqOp_isSemiboundedBelow_zero
            ((formToHilbert E).compLp Φ) +
          ∫⁻ q, ENNReal.ofReal (E.evalForm ((bandContField b n_e hn : QSpace ι → FieldContSpace n_e) q)
            ((Φ : QSpace ι → FormH E) q)) ∂qMeasure ι) := by
      rw [hsmul, dGammaTensorForm_smul, hc_norm, mul_add]
      congr 1
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul c Φ] with q hq
      rw [hq, Pi.smul_apply, E.evalForm_smul, hc_norm, ENNReal.ofReal_mul (sq_nonneg _)]
    rw [hsc] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (zero_le (a := ENNReal.ofReal (r ^ 2)))
    refine hmul.trans_eq ?_
    rw [mul_comm (ENNReal.ofReal (r⁻¹ ^ 2)), mul_assoc,
      ← ENNReal.ofReal_mul (sq_nonneg _), inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hr_pos.ne'),
      ENNReal.ofReal_one, mul_one]

private lemma norm_sq_sum_prodState_eq_lpSmulVec {ℌ : Type*}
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
    rw [inner_finsetSum_finsetSum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [inner_prodState, (wisEquiv J b hb).inner_map_map, mul_comm]
  have h2 : ⟪∑ k : Fin N', lpSmulVec (uLp k) (Fb k),
        ∑ k : Fin N', lpSmulVec (uLp k) (Fb k)⟫_ℂ =
      ∑ j : Fin N', ∑ k : Fin N', ⟪uLp j, uLp k⟫_ℂ * ⟪Fb j, Fb k⟫_ℂ := by
    rw [inner_finsetSum_finsetSum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => inner_lpSmulVec _ _ _ _
  have hs1 : (⟪∑ k : Fin N', prodState (wisEquiv J b hb (Fb k)) (uLp k),
        ∑ k : Fin N', prodState (wisEquiv J b hb (Fb k)) (uLp k)⟫_ℂ).re =
      ‖∑ k : Fin N', prodState (wisEquiv J b hb (Fb k)) (uLp k)‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hs2 : (⟪∑ k : Fin N', lpSmulVec (uLp k) (Fb k),
        ∑ k : Fin N', lpSmulVec (uLp k) (Fb k)⟫_ℂ).re =
      ‖∑ k : Fin N', lpSmulVec (uLp k) (Fb k)‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  exact hs1.symm.trans ((congrArg Complex.re (h1.trans h2.symm)).trans hs2)

/-- **Continuum IMS Bridge (`lem:IMS` + `lem:Qform`)**:
for all `n_e > 0`, `lam > 0`, and `e : ℝ`,
`hInfGroundEnergy (dirichletCoupling n_e lam hlam e) - 3 π² lam / n_e² ≤ E0_working lam e`. -/
theorem hInfGroundEnergy_dirichletCoupling_sub_le_E0_working
    {n_e lam : ℝ} (hn : 0 < n_e) (hlam : 0 < lam) (e : ℝ) :
    hInfGroundEnergy (hn := hn) (dirichletCoupling n_e lam hlam e) -
        3 * Real.pi ^ 2 * lam / n_e ^ 2 ≤
      E0_working lam e := by
  classical
  let E := dirichletCoupling n_e lam hlam e
  obtain ⟨ι, b, hb⟩ := exists_ballField_real_hilbertBasis
  refine paperI_lemma_8_2_ims_working_of_box_bound b hb hn hlam e
    (hInfGroundEnergy (hn := hn) E) ?_
  intro N' ψ hψ_cd hψ_supp Fb
  let uLp : Fin N' → Lp ℂ 2 (volume : Measure Vec3) := fun k =>
    (memLp_of_contDiff_support_subset_cube' (hψ_cd k) (hψ_supp k)).toLp (ψ k)
  let gFun : Fin N' → Vec3 → Vec3C := fun k x =>
    (WithLp.equiv 2 (Fin 3 → ℂ)).symm (fun μ : Fin 3 => fderiv ℝ (ψ k) x (stdBasis μ))
  have hgFun_mem : ∀ k : Fin N', MemLp (gFun k) 2 volume := fun k => by
    have hcs := hasCompactSupport_of_support_subset_cube' (hψ_supp k)
    have hwg := HasWeakGradOn.of_contDiff_hasCompactSupport (Ω := Set.univ) (hψ_cd k) hcs
    simpa only [Measure.restrict_univ] using hwg.2.1
  let gLp : Fin N' → Lp Vec3C 2 (volume : Measure Vec3) := fun k => (hgFun_mem k).toLp (gFun k)
  have hu_dom : ∀ k : Fin N', uLp k ∈ dirichletBoxDom n_e := fun k => by
    refine ⟨?_, gLp k, ?_⟩
    · have hbdry : ∀ᵐ x ∂volume, x ∉ closedCenteredCube n_e \ openCenteredCube n_e := by
        rw [ae_iff]; simp only [not_not]
        exact volume_closedCenteredCube_sdiff_openCenteredCube hn
      filter_upwards [(memLp_of_contDiff_support_subset_cube' (hψ_cd k) (hψ_supp k)).coeFn_toLp,
        hbdry] with x hx hnb hnotop
      rw [hx]
      by_contra hne
      exact hnb ⟨hψ_supp k hne, hnotop⟩
    · have hcs := hasCompactSupport_of_support_subset_cube' (hψ_supp k)
      have hwg := HasWeakGradOn.of_contDiff_hasCompactSupport (Ω := Set.univ) (hψ_cd k) hcs
      exact hasWeakGradOn_congr_ae hwg
        (memLp_of_contDiff_support_subset_cube' (hψ_cd k) (hψ_supp k)).coeFn_toLp.symm
        (hgFun_mem k).coeFn_toLp.symm
  let vH : Fin N' → FormH E := fun k => ⟨⟨uLp k, hu_dom k⟩⟩
  let fQ : Fin N' → Lp ℂ 2 (qMeasure ι) := fun k => wisEquiv ballFieldConj b hb (Fb k).1
  let Φ : Lp (FormH E) 2 (qMeasure ι) := ∑ k : Fin N', prodState (fQ k) (vH k)
  have hcomp_Φ : (formToHilbert E).compLp Φ = ∑ k : Fin N', prodState (fQ k) (uLp k) := by
    rw [formToHilbert_compLp_sum_prodState E fQ vH]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [formToHilbert_apply E (vH k)]
  -- Step A: Exact norm match.
  have hnorm_sq : ‖(formToHilbert E).compLp Φ‖ ^ 2 =
      ‖bandScalarTensorState ψ hψ_cd hψ_supp Fb‖ ^ 2 :=
    (congrArg (fun x => ‖x‖ ^ 2) hcomp_Φ).trans
      (norm_sq_sum_prodState_eq_lpSmulVec ballFieldConj b hb uLp fun k => (Fb k).1)
  -- Step B: Exact field-energy match.
  have hdom_dG : bandScalarTensorState ψ hψ_cd hψ_supp Fb ∈
      (liftConstOp 3 (dGamma bandFreqOp)).toPMap.domain :=
    (bandScalarTensorState_mem_bandBoxDomain ψ hψ_cd hψ_supp Fb).2.1
  have hdG_eq : dGammaTensorForm ballFieldConj b hb bandFreqOp bandFreqOp_isSemiboundedBelow_zero
        ((formToHilbert E).compLp Φ) =
      ENNReal.ofReal (⟪bandScalarTensorState ψ hψ_cd hψ_supp Fb,
        (liftConstOp 3 (dGamma bandFreqOp)).toPMap
          ⟨bandScalarTensorState ψ hψ_cd hψ_supp Fb, hdom_dG⟩⟫_ℂ).re :=
    (congrArg (dGammaTensorForm ballFieldConj b hb bandFreqOp bandFreqOp_isSemiboundedBelow_zero)
      hcomp_Φ).trans
      (dGammaTensorForm_sum_prodState_eq ballFieldConj b hb bandFreqOp
        bandFreqOp_isSemiboundedBelow_zero uLp Fb hdom_dG)
  -- Step C: Exact electron kinetic energy match.
  have hkin_ae : ∀ᵐ q ∂qMeasure ι,
      E.evalForm ((bandContField b n_e hn : QSpace ι → FieldContSpace n_e) q)
        ((Φ : QSpace ι → FormH E) q) =
      (lam / 2) * ∑ μ : Fin 3,
        ∫ x : Vec3, ‖bandScalarKinFiber b hb n_e hn (-e) μ ψ Fb q x‖ ^ 2 ∂volume := by
    have hΦ_ae : ∀ᵐ q ∂qMeasure ι, (Φ : QSpace ι → FormH E) q =
        ∑ k : Fin N', ((fQ k : QSpace ι → ℂ) q) • vH k := by
      filter_upwards [lp_coeFn_finsetSum' Finset.univ (fun k : Fin N' => prodState (fQ k) (vH k)),
        ae_all_iff.2 fun k : Fin N' => prodState_coeFn (fQ k) (vH k)] with q hsum hprod
      rw [hsum]
      exact Finset.sum_congr rfl fun k _ => hprod k
    filter_upwards [hΦ_ae] with q hq
    rw [hq]
    exact dirichletCoupling_evalForm_bandScalar_eq hn hlam e b hb ψ hψ_cd hψ_supp Fb
      uLp (fun _ => rfl) hu_dom q
  -- Step D: Combine via `hInfGroundEnergy_mul_norm_sq_le_ballField` and `integrable_bandScalarKinFiber_sq`.
  have hbound_ext := hInfGroundEnergy_mul_norm_sq_le_ballField hn E
    (dirichletCoupling_nonempty hn hlam e) b hb Φ
  have hkin_int : Integrable (fun q : QSpace ι =>
      (lam / 2) * ∑ μ : Fin 3,
        ∫ x : Vec3, ‖bandScalarKinFiber b hb n_e hn (-e) μ ψ Fb q x‖ ^ 2 ∂volume) (qMeasure ι) :=
    (integrable_finsetSum Finset.univ fun μ _ =>
      integrable_bandScalarKinFiber_sq hn e b hb μ ψ hψ_cd hψ_supp Fb).const_mul (lam / 2)
  have hkin_lint : ∫⁻ q : QSpace ι, ENNReal.ofReal (E.evalForm
        ((bandContField b n_e hn : QSpace ι → FieldContSpace n_e) q)
        ((Φ : QSpace ι → FormH E) q)) ∂qMeasure ι =
      ENNReal.ofReal (∫ q : QSpace ι, ((lam / 2) * ∑ μ : Fin 3,
        ∫ x : Vec3, ‖bandScalarKinFiber b hb n_e hn (-e) μ ψ Fb q x‖ ^ 2 ∂volume) ∂qMeasure ι) := by
    rw [lintegral_congr_ae (hkin_ae.mono fun _ h => congrArg ENNReal.ofReal h)]
    exact (ofReal_integral_eq_lintegral_ofReal hkin_int (Eventually.of_forall fun _ =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _))).symm
  have hdG_nn : 0 ≤ (⟪bandScalarTensorState ψ hψ_cd hψ_supp Fb,
      (liftConstOp 3 (dGamma bandFreqOp)).toPMap
        ⟨bandScalarTensorState ψ hψ_cd hψ_supp Fb, hdom_dG⟩⟫_ℂ).re := by
    have h0 := (liftConstOp_isSemiboundedBelow (d := 3)
      (dGamma_isSemiboundedBelow_zero bandFreqOp bandFreqOp_isSemiboundedBelow_zero)).2
      ⟨bandScalarTensorState ψ hψ_cd hψ_supp Fb, hdom_dG⟩
    simpa using h0
  have hkin_nn : 0 ≤ ∫ q : QSpace ι, ((lam / 2) * ∑ μ : Fin 3,
      ∫ x : Vec3, ‖bandScalarKinFiber b hb n_e hn (-e) μ ψ Fb q x‖ ^ 2 ∂volume) ∂qMeasure ι :=
    integral_nonneg fun _ =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
  have hfinal_enn : ENNReal.ofReal (hInfGroundEnergy (hn := hn) E *
        ‖bandScalarTensorState ψ hψ_cd hψ_supp Fb‖ ^ 2) ≤
      ENNReal.ofReal ((⟪bandScalarTensorState ψ hψ_cd hψ_supp Fb,
          (liftConstOp 3 (dGamma bandFreqOp)).toPMap
            ⟨bandScalarTensorState ψ hψ_cd hψ_supp Fb, hdom_dG⟩⟫_ℂ).re +
        ∫ q : QSpace ι, ((lam / 2) * ∑ μ : Fin 3,
          ∫ x : Vec3, ‖bandScalarKinFiber b hb n_e hn (-e) μ ψ Fb q x‖ ^ 2 ∂volume) ∂qMeasure ι) := by
    calc ENNReal.ofReal (hInfGroundEnergy (hn := hn) E *
            ‖bandScalarTensorState ψ hψ_cd hψ_supp Fb‖ ^ 2)
        = ENNReal.ofReal (hInfGroundEnergy (hn := hn) E) *
            ENNReal.ofReal (‖(formToHilbert E).compLp Φ‖ ^ 2) := by
          rw [ENNReal.ofReal_mul (hInfGroundEnergy_nonneg (hn := hn) E), hnorm_sq]
      _ ≤ dGammaTensorForm ballFieldConj b hb bandFreqOp bandFreqOp_isSemiboundedBelow_zero
              ((formToHilbert E).compLp Φ) +
            ∫⁻ q : QSpace ι, ENNReal.ofReal (E.evalForm
              ((bandContField b n_e hn : QSpace ι → FieldContSpace n_e) q)
              ((Φ : QSpace ι → FormH E) q)) ∂qMeasure ι := hbound_ext
      _ = ENNReal.ofReal ((⟪bandScalarTensorState ψ hψ_cd hψ_supp Fb,
              (liftConstOp 3 (dGamma bandFreqOp)).toPMap
                ⟨bandScalarTensorState ψ hψ_cd hψ_supp Fb, hdom_dG⟩⟫_ℂ).re +
            ∫ q : QSpace ι, ((lam / 2) * ∑ μ : Fin 3,
              ∫ x : Vec3, ‖bandScalarKinFiber b hb n_e hn (-e) μ ψ Fb q x‖ ^ 2 ∂volume) ∂qMeasure ι) :=
          (congrArg₂ (· + ·) hdG_eq hkin_lint).trans (ENNReal.ofReal_add hdG_nn hkin_nn).symm
  have hfinal := (ENNReal.ofReal_le_ofReal_iff (add_nonneg hdG_nn hkin_nn)).1 hfinal_enn
  linarith

end ContinuumIMSBridge

/-! ### Section 3: Neumann Condition `(F)` Discharge and Generic Torus Vector Lift -/

section TorusVectorLift

/-- **Concrete discharge of `ConfigBO.NeumannLowerBoundCond` (`Condition (F)`)** from Paper I
Theorem 7.1 (`NeumannLower.paperI_theorem_7_1_neumann_torusPhysField`): holds for ALL
`1 ≤ s ≤ L`, `0 < lam`, `0 < e`, `0 < η < 1`, `1 ≤ ν`, and any shift `τ₀ : Vec3`. -/
theorem neumannLowerBoundCond_of_theorem_7_1
    {L s ν : ℕ} (hs : 1 ≤ s) (hsL : s ≤ L) (hν : 1 ≤ ν)
    {lam e η : ℝ} (hlam : 0 < lam) (he : 0 < e) (hη0 : 0 < η) (hη1 : η < 1) (τ₀ : Vec3) :
    let Υ : ℝ := 2 * Cw * (1 - η) * lam * e ^ 2 / (s : ℝ) ^ 3
    let D : ℕ := Nat.ceil (neumannC1 * (1 + (s : ℝ) + Real.log (1 + Υ)))
    let K_V : ℝ := 17 * (D : ℝ) ^ 6
    let N_b : ℝ := neumannCPrime * η * (s : ℝ) / K_V
    NeumannLowerBoundCond L s ν η e (N_b / ((ν : ℝ) ^ 2 * e ^ 2)) Υ τ₀ := by
  intro Υ D K_V N_b a₀ hs_pos q hgrad
  have hLpos : 0 < L := lt_of_lt_of_le (by omega) hsL
  have hs_real : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hsL_real : (s : ℝ) ≤ (L : ℝ) := by exact_mod_cast hsL
  have hΥ_nn : 0 ≤ Υ := by
    have hCw : (0 : ℝ) < Cw := by norm_num [Cw]
    dsimp only [Υ]; positivity
  have hfield_eq : torusPhysFieldReal L τ₀ q.ofLp = torusPhysFieldVecReal L τ₀ q.ofLp := by
    ext x i; rfl
  have hvecC_eq : (fun x => vecToComplex 3 (torusPhysFieldReal L τ₀ q.ofLp x)) =
      torusPhysFieldVec L τ₀ q.ofLp := by
    funext x
    rw [hfield_eq, vecToComplex_torusPhysFieldVecReal]
  have hB_mem : MemLp (fun x => vecToComplex 3 (torusPhysFieldReal L τ₀ q.ofLp x)) 2
      (volume.restrict (openCubeD (blockCenter a₀ s) (s : ℝ))) := by
    rw [hvecC_eq]
    exact memLp_openCube_of_continuous (continuous_torusPhysFieldVec L τ₀ q.ofLp)
      (blockCenter a₀ s) (s : ℝ)
  have hB_toLp : (hB_mem.toLp _ : VecFieldL2 (blockCube a₀ s)) = torusPhysFieldL2 L τ₀ a₀ s q.ofLp := by
    apply Lp.ext
    filter_upwards [hB_mem.coeFn_toLp, torusPhysFieldL2_coeFn_ae L τ₀ a₀ s q.ofLp] with x h1 h2
    exact h1.trans ((congrFun hvecC_eq x).trans h2.symm)
  have hmass_eq : torusBlockFieldMass L τ₀ a₀ s hs_pos q =
      ‖divFreeProjCube (blockCenter a₀ s) hs_pos (hB_mem.toLp _)‖ ^ 2 := by
    unfold torusBlockFieldMass
    rw [norm_sq_projFieldMapTorus_eq]
    exact congrArg (fun v => ‖divFreeProjCube (blockCenter a₀ s) hs_pos v‖ ^ 2) hB_toLp.symm
  have hcenter_sub : (fun j : Fin 3 => blockCenter a₀ s j - (s : ℝ) / 2) = fun j => a₀ j := by
    funext j; simp [blockCenter]
  have hgrad' : ∫ x in openOriginCube (L : ℝ),
      torusWeight (L : ℝ) (fun j => x j) (fun j => blockCenter a₀ s j - (s : ℝ) / 2) (s : ℝ) *
        ∑ α : Fin 3, ∑ i : Fin 3, ‖torusPhysFieldGrad L τ₀ q.ofLp x α i‖ ^ 2 ≤
      Υ * ‖divFreeProjCube (blockCenter a₀ s) (by linarith) (hB_mem.toLp _)‖ ^ 2 := by
    rw [hcenter_sub]
    simpa only [torusBlockGradEnergy, hmass_eq] using hgrad
  have hthm := (paperI_theorem_7_1_neumann_torusPhysField hLpos hs_real hsL_real hΥ_nn hη0 hη1.le
    he hν τ₀ (blockCenter a₀ s) q.ofLp hB_mem hgrad').2
  change _ ≤ neumannMagEnergy (openCube (blockCenter a₀ s) (s : ℝ))
    (fun x => ((ν : ℝ) * e) • torusPhysFieldVecReal L τ₀ q.ofLp x)
  rw [neumannMagEnergy_eq_E0Neumann (isOpen_openCube _ _)]
  change _ ≤ E0Neumann (openCubeD (blockCenter a₀ s) (s : ℝ))
    (fun x => ((ν : ℝ) * e) • torusPhysFieldVecReal L τ₀ q.ofLp x)
  rw [← hfield_eq, hmass_eq]
  exact hthm

/-- **Generic torus vector lift (`hTorusGroundEnergy_ge_of_schrodinger_lower`)**:
for ANY odd `L`, `n_e > 0`, nontrivial `ElectronCoupling n_e K` (for an arbitrary Hilbert space `K`),
continuous nonnegative potential `W : FieldContSpace n_e → ℝ` with fiberwise lower bound
`W a * ‖u‖² ≤ E.evalForm a u` and quadratic sinc bound, and ANY `C¹_c(ℝ^{3 L³})` lower bound `E0`
for `torusHfForm L halfVec volume + W ∘ torusPhysFieldCont`, we obtain `E0 ≤ hTorusGroundEnergy L E`. -/
theorem hTorusGroundEnergy_ge_of_schrodinger_lower
    {L : ℕ} (hL : Odd L) {n_e : ℝ} {hn : 0 < n_e}
    {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (E : ElectronCoupling n_e K) (hE_ne : ∃ u : E.dom, u.1 ≠ 0)
    {W : FieldContSpace n_e → ℝ} (hW_nn : ∀ a, 0 ≤ W a) (hW_cont : Continuous W)
    (hW_le : ∀ (a : FieldContSpace n_e) (u : FormH E),
      W a * ‖formToHilbert E u‖ ^ 2 ≤ E.evalForm a u)
    {A B : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hW_quad : ∀ q : EuclideanSpace ℝ (SincIdx L),
      W (torusPhysFieldCont L n_e halfVec q.ofLp) ≤ A + B * ‖q‖ ^ 2)
    {E0 : ℝ}
    (hschr : ∀ Ψ : EuclideanSpace ℝ (Fin (3 * L ^ 3)) → ℂ,
      ContDiff ℝ 1 Ψ → HasCompactSupport Ψ →
      Integrable (fun p => W (torusPhysFieldCont L n_e halfVec ((sincVecEquiv L).symm p).ofLp) *
        ‖Ψ p‖ ^ 2) volume →
      E0 * ∫ p, ‖Ψ p‖ ^ 2 ∂volume ≤
        torusHfForm L halfVec volume Ψ +
        ∫ p, W (torusPhysFieldCont L n_e halfVec ((sincVecEquiv L).symm p).ofLp) *
          ‖Ψ p‖ ^ 2 ∂volume) :
    E0 ≤ hTorusGroundEnergy L (hn := hn) E := by
  classical
  by_cases hE0 : E0 ≤ 0
  · exact hE0.trans (hTorusGroundEnergy_nonneg L E)
  push Not at hE0
  rw [← ENNReal.ofReal_le_ofReal_iff (hTorusGroundEnergy_nonneg L E),
    ofReal_hTorusGroundEnergy L E hE_ne]
  obtain ⟨r, b, hb⟩ := Foundations.Gaussian.exists_real_hilbertBasis (torusConj L)
  rw [hTorusGroundEnergyExt_eq L E b hb]
  unfold couplingGroundEnergyExt
  refine le_iInf fun Φ => le_iInf fun hΦ => ?_
  set Ψ : Lp K 2 (qMeasure (Fin r)) := (formToHilbert E).compLp Φ
  have hsupp := ae_norm_sq_eq_tsum_support (canonBasis K) Ψ
  let S : Set (canonIdx K) := {α : canonIdx K | (innerSL ℂ (canonBasis K α)).compLp Ψ ≠ 0}
  have _ : Countable S := hsupp.1.to_subtype
  -- Scalar lower bound for every coordinate `φ_α := ⟨e_α, Ψ⟩ ∈ Lp ℂ 2 (qMeasure (Fin r))`.
  have hcoord_le : ∀ α : S,
      ENNReal.ofReal E0 * ENNReal.ofReal (‖(innerSL ℂ (canonBasis K α.1)).compLp Ψ‖ ^ 2) ≤
        dGammaQExt (torusConj L) b hb (torusFreqOp L) (torusFreqOp_isSemiboundedBelow_zero L)
          ((innerSL ℂ (canonBasis K α.1)).compLp Ψ) +
        ∫⁻ q : QSpace (Fin r),
          ENNReal.ofReal (W (torusClassicalFieldCont L n_e b q) *
            ‖((innerSL ℂ (canonBasis K α.1)).compLp Ψ : QSpace (Fin r) → ℂ) q‖ ^ 2)
          ∂qMeasure (Fin r) := fun α =>
    torusQSpace_lower_of_schrodinger_lower hL hW_nn hW_cont hA0 hB0 hW_quad hschr b hb
      ((innerSL ℂ (canonBasis K α.1)).compLp Ψ)
  -- Sum over the countable support `S`.
  have hsum_le := ENNReal.tsum_le_tsum hcoord_le
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left] at hsum_le
  -- LHS sum equals `ENNReal.ofReal E0 * ENNReal.ofReal ‖Ψ‖² = ENNReal.ofReal E0`.
  have hnorm_sum : ∑' α : S, ENNReal.ofReal (‖(innerSL ℂ (canonBasis K α.1)).compLp Ψ‖ ^ 2) =
      ENNReal.ofReal (‖Ψ‖ ^ 2) := by
    have hmeas_α : ∀ α : S, AEMeasurable (fun q : QSpace (Fin r) =>
        ENNReal.ofReal (‖((innerSL ℂ (canonBasis K α.1)).compLp Ψ : QSpace (Fin r) → ℂ) q‖ ^ 2))
        (qMeasure (Fin r)) := fun α =>
      ((Lp.aestronglyMeasurable _).norm.pow 2).aemeasurable.ennreal_ofReal
    have hterm : ∀ α : S, ENNReal.ofReal (‖(innerSL ℂ (canonBasis K α.1)).compLp Ψ‖ ^ 2) =
        ∫⁻ q : QSpace (Fin r),
          ENNReal.ofReal (‖((innerSL ℂ (canonBasis K α.1)).compLp Ψ : QSpace (Fin r) → ℂ) q‖ ^ 2)
          ∂qMeasure (Fin r) := fun α => by
      rw [DirectIntegral.norm_sq_eq_integral,
        ofReal_integral_eq_lintegral_ofReal (DirectIntegral.integrable_norm_sq _)
          (Eventually.of_forall fun _ => sq_nonneg _)]
    simp_rw [hterm]
    rw [← lintegral_tsum hmeas_α, ← lintegral_congr_ae hsupp.2,
      DirectIntegral.norm_sq_eq_integral,
      ofReal_integral_eq_lintegral_ofReal (DirectIntegral.integrable_norm_sq Ψ)
        (Eventually.of_forall fun _ => sq_nonneg _)]
  rw [hnorm_sum, hΦ, one_pow, ENNReal.ofReal_one, mul_one] at hsum_le
  -- First RHS sum is `≤ dGammaTensorForm ... Ψ`.
  have hdG_le : ∑' α : S,
        dGammaQExt (torusConj L) b hb (torusFreqOp L) (torusFreqOp_isSemiboundedBelow_zero L)
          ((innerSL ℂ (canonBasis K α.1)).compLp Ψ) ≤
      dGammaTensorForm (torusConj L) b hb (torusFreqOp L)
        (torusFreqOp_isSemiboundedBelow_zero L) Ψ := by
    rw [dGammaTensorForm_eq_tsum_canon]
    exact ENNReal.tsum_comp_le_tsum_of_injective
      (Subtype.val_injective : Function.Injective (Subtype.val : S → canonIdx K))
      (fun α : canonIdx K =>
        dGammaQExt (torusConj L) b hb (torusFreqOp L) (torusFreqOp_isSemiboundedBelow_zero L)
          ((innerSL ℂ (canonBasis K α)).compLp Ψ))
  -- Second RHS sum equals `∫⁻ q, ENNReal.ofReal (W (torusClassicalFieldCont q) * ‖Ψ q‖²)` ≤ `∫⁻ q, ENNReal.ofReal (E.evalForm ...)`.
  have hW_meas : ∀ α : S, AEMeasurable (fun q : QSpace (Fin r) =>
      ENNReal.ofReal (W (torusClassicalFieldCont L n_e b q) *
        ‖((innerSL ℂ (canonBasis K α.1)).compLp Ψ : QSpace (Fin r) → ℂ) q‖ ^ 2))
      (qMeasure (Fin r)) := fun α => by
    have hcont_cl : Continuous (torusClassicalFieldCont L n_e b) := by
      have hsum : torusClassicalFieldCont L n_e b =
          fun q => ∑ a : Fin r, q a • torusBasisFieldCont L n_e (b a) := by
        funext q; ext z i
        simp only [ContinuousMap.coe_sum, Finset.sum_apply, WithLp.ofLp_sum,
          ContinuousMap.coe_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
        rfl
      rw [hsum]
      exact continuous_finsetSum Finset.univ fun a _ => (continuous_apply a).smul continuous_const
    exact (((hW_cont.comp hcont_cl).aestronglyMeasurable).mul
      ((Lp.aestronglyMeasurable _).norm.pow 2)).aemeasurable.ennreal_ofReal
  have hW_sum_le : ∑' α : S,
        ∫⁻ q : QSpace (Fin r),
          ENNReal.ofReal (W (torusClassicalFieldCont L n_e b q) *
            ‖((innerSL ℂ (canonBasis K α.1)).compLp Ψ : QSpace (Fin r) → ℂ) q‖ ^ 2)
          ∂qMeasure (Fin r) ≤
      ∫⁻ q : QSpace (Fin r),
        ENNReal.ofReal (E.evalForm (((torusSmoothField L n_e hn).fieldLp b :
          QSpace (Fin r) → FieldContSpace n_e) q) ((Φ : QSpace (Fin r) → FormH E) q))
        ∂qMeasure (Fin r) := by
    rw [← lintegral_tsum hW_meas]
    refine lintegral_mono_ae ?_
    filter_upwards [hsupp.2, (formToHilbert E).coeFn_compLp Φ,
      torusSmoothField_fieldLp_eq_torusClassicalFieldVec L hn b] with q hq_pars hq_comp hq_field
    have hfield_eq : ((torusSmoothField L n_e hn).fieldLp b :
        QSpace (Fin r) → FieldContSpace n_e) q = torusClassicalFieldCont L n_e b q := by
      ext z i
      exact congrArg (fun v : Vec3 => v i) (hq_field z)
    have hterm : ∀ α : S, ENNReal.ofReal (W (torusClassicalFieldCont L n_e b q) *
          ‖((innerSL ℂ (canonBasis K α.1)).compLp Ψ : QSpace (Fin r) → ℂ) q‖ ^ 2) =
        ENNReal.ofReal (W (torusClassicalFieldCont L n_e b q)) *
          ENNReal.ofReal (‖((innerSL ℂ (canonBasis K α.1)).compLp Ψ : QSpace (Fin r) → ℂ) q‖ ^ 2) := fun α =>
      ENNReal.ofReal_mul (hW_nn _)
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_left, ← hq_pars, ← ENNReal.ofReal_mul (hW_nn _), hfield_eq, hq_comp]
    exact ENNReal.ofReal_le_ofReal (hW_le _ _)
  exact hsum_le.trans (add_le_add hdG_le hW_sum_le)

/-- **Torus ground-state energy Block BO lower bound** for `dirichletCoupling` on a centered box
of side `n_e = 2 k_box s`: for every odd `L ≥ max (max 4 (2 k_box s)) (gramThresholdL s)`,
`blockBOLowerConst (2 k_box) s ν lam e η N_b ≤ hTorusGroundEnergy L (dirichletCoupling n_e lam hlam e)`. -/
theorem hTorusGroundEnergy_dirichletCoupling_ge_blockBO
    {L k_box s ν : ℕ} (hL : Odd L) (hL4 : 4 ≤ L) (hk : 1 ≤ k_box) (hs : 1 ≤ s)
    (hnbL : 2 * k_box * s ≤ L) (hLG : gramThresholdL s ≤ L) (hν : 1 ≤ ν)
    {lam e η : ℝ} (hlam : 0 < lam) (he : 0 < e) (hη0 : 0 < η) (hη1 : η < 1) :
    let m : ℕ := 2 * k_box
    let n_e : ℝ := ((m * s : ℕ) : ℝ)
    let Υ : ℝ := 2 * Cw * (1 - η) * lam * e ^ 2 / (s : ℝ) ^ 3
    let D : ℕ := Nat.ceil (neumannC1 * (1 + (s : ℝ) + Real.log (1 + Υ)))
    let K_V : ℝ := 17 * (D : ℝ) ^ 6
    let N_b : ℝ := neumannCPrime * η * (s : ℝ) / K_V
    have hn : 0 < n_e := by dsimp only [n_e]; exact_mod_cast (Nat.mul_pos (by omega : 0 < m) (by omega : 0 < s))
    blockBOLowerConst m s ν lam e η N_b ≤
      hTorusGroundEnergy L (hn := hn) (dirichletCoupling n_e lam hlam e) := by
  intro m n_e Υ D K_V N_b hn
  have hm : 0 < m := by omega
  have hsL : s ≤ L := (Nat.le_mul_of_pos_left s hm).trans hnbL
  have hD_pos : (0 : ℝ) < (D : ℝ) := by
    have h2 : (2 : ℝ) ≤ neumannC1 := two_le_neumannC1
    have hCw : (0 : ℝ) < Cw := by norm_num [Cw]
    have hΥ : 0 ≤ Υ := by dsimp only [Υ]; positivity
    have hlog : 0 ≤ Real.log (1 + Υ) := Real.log_nonneg (by linarith)
    have h1 : (1 : ℝ) ≤ neumannC1 * (1 + (s : ℝ) + Real.log (1 + Υ)) := by nlinarith
    exact lt_of_lt_of_le one_pos (h1.trans (Nat.le_ceil _))
  have hKV_pos : 0 < K_V := by dsimp only [K_V]; positivity
  have hNb_pos : 0 < N_b := by
    have hc' := neumannCPrime_pos
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    dsimp only [N_b]; positivity
  set n₀ : Fin 3 → ℤ := fun _ => -((k_box * s : ℕ) : ℤ)
  have hbox_eq : blockBox n₀ 0 m s = openCenteredCube n_e :=
    blockBox_centered_eq_openCenteredCube k_box s
  have hU_open : IsOpen (openCenteredCube n_e) := isOpen_openCenteredCube n_e
  have hU_ne : (openCenteredCube n_e).Nonempty := openCenteredCube_nonempty hn
  have hU_sub : openCenteredCube n_e ⊆ closedCenteredCube n_e :=
    openCenteredCube_subset_closedCenteredCube n_e
  have hF := neumannLowerBoundCond_of_theorem_7_1 hs hsL hν hlam he hη0 hη1 halfVec
  obtain ⟨A, B, hA0, hB0, hAB⟩ := electronGroundEnergy_quad_bound hU_open hU_ne hlam.le e L halfVec
  have hW_phys : ∀ q : EuclideanSpace ℝ (SincIdx L),
      magDirichletGroundEnergyCont (openCenteredCube n_e) n_e lam e
        (torusPhysFieldCont L n_e halfVec q.ofLp) =
      electronGroundEnergy (blockBox n₀ 0 m s) lam e L halfVec q := fun q => by
    rw [hbox_eq, magDirichletGroundEnergyCont_eq_of_subset hU_open.measurableSet hU_sub lam e _
      (torusPhysFieldVecReal L halfVec q.ofLp) (fun _ => rfl),
      magDirichletGroundEnergy_torusPhysField_eq]
  exact hTorusGroundEnergy_ge_of_schrodinger_lower hL (hn := hn)
    (dirichletCoupling n_e lam hlam e)
    (dirichletCoupling_nonempty hn hlam e)
    (fun a => magDirichletGroundEnergyCont_nonneg hlam.le e a)
    (continuous_magDirichletGroundEnergyCont hU_open hU_ne hU_sub hlam.le e)
    (fun a u => magDirichletGroundEnergyCont_mul_norm_sq_le_dirichletCoupling hn hlam e a u)
    hA0 hB0
    (fun q => by rw [hW_phys q, hbox_eq]; exact hAB q)
    (fun Ψ hcd hcs hint => by
      simp_rw [hW_phys] at hint ⊢
      exact paperI_corollary_6_10_blockBO hL hL4 hm hs hnbL hLG hν n₀ hlam he hη0 hη1 hNb_pos hF
        hcd hcs hint)

end TorusVectorLift

/-! ### Section 4: Periodization Limit, Proposition 8.3 (`prop:relerr`), and `FinalAssembly.RelErr` -/

section Proposition83

/-- **Continuum box ground-state energy Block BO lower bound** via odd-`L` periodization limit
(`Periodization.tendsto_hTorusGroundEnergy`). -/
theorem hInfGroundEnergy_dirichletCoupling_ge_blockBO
    {k_box s ν : ℕ} (hk : 1 ≤ k_box) (hs : 1 ≤ s) (hν : 1 ≤ ν)
    {lam e η : ℝ} (hlam : 0 < lam) (he : 0 < e) (hη0 : 0 < η) (hη1 : η < 1) :
    let m : ℕ := 2 * k_box
    let n_e : ℝ := ((m * s : ℕ) : ℝ)
    let Υ : ℝ := 2 * Cw * (1 - η) * lam * e ^ 2 / (s : ℝ) ^ 3
    let D : ℕ := Nat.ceil (neumannC1 * (1 + (s : ℝ) + Real.log (1 + Υ)))
    let K_V : ℝ := 17 * (D : ℝ) ^ 6
    let N_b : ℝ := neumannCPrime * η * (s : ℝ) / K_V
    have hn : 0 < n_e := by dsimp only [n_e]; exact_mod_cast (Nat.mul_pos (by omega : 0 < m) (by omega : 0 < s))
    blockBOLowerConst m s ν lam e η N_b ≤
      hInfGroundEnergy (hn := hn) (dirichletCoupling n_e lam hlam e) := by
  intro m n_e Υ D K_V N_b hn
  have htend := tendsto_hTorusGroundEnergy (hn := hn) (dirichletCoupling n_e lam hlam e)
    (dirichletCoupling_nonempty hn hlam e)
  have hodd_tend : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun N => ⟨N, fun n hn => by omega⟩
  have hsub := htend.comp hodd_tend
  set L_min : ℕ := max (max 4 (2 * k_box * s)) (gramThresholdL s)
  refine ge_of_tendsto hsub ?_
  filter_upwards [eventually_ge_atTop L_min] with n hn_ge
  have hL_ge : L_min ≤ 2 * n + 1 := by omega
  have hL4 : 4 ≤ 2 * n + 1 := ((le_max_left _ _).trans (le_max_left _ _)).trans hL_ge
  have hnbL : 2 * k_box * s ≤ 2 * n + 1 := ((le_max_right _ _).trans (le_max_left _ _)).trans hL_ge
  have hLG : gramThresholdL s ≤ 2 * n + 1 := (le_max_right _ _).trans hL_ge
  exact hTorusGroundEnergy_dirichletCoupling_ge_blockBO ⟨n, rfl⟩ hL4 hk hs hnbL hLG hν
    hlam he hη0 hη1

/-- **Combined IMS + Periodization + Block BO lower bound on `E0_working lam e`**. -/
theorem E0_working_ge_blockBO_sub_ims
    {k_box s ν : ℕ} (hk : 1 ≤ k_box) (hs : 1 ≤ s) (hν : 1 ≤ ν)
    {lam e η : ℝ} (hlam : 0 < lam) (he : 0 < e) (hη0 : 0 < η) (hη1 : η < 1) :
    let m : ℕ := 2 * k_box
    let n_e : ℝ := ((m * s : ℕ) : ℝ)
    let Υ : ℝ := 2 * Cw * (1 - η) * lam * e ^ 2 / (s : ℝ) ^ 3
    let D : ℕ := Nat.ceil (neumannC1 * (1 + (s : ℝ) + Real.log (1 + Υ)))
    let K_V : ℝ := 17 * (D : ℝ) ^ 6
    let N_b : ℝ := neumannCPrime * η * (s : ℝ) / K_V
    blockBOLowerConst m s ν lam e η N_b - 3 * Real.pi ^ 2 * lam / n_e ^ 2 ≤
      E0_working lam e := by
  intro m n_e Υ D K_V N_b
  have hn : 0 < n_e := by dsimp only [n_e]; exact_mod_cast (Nat.mul_pos (by omega : 0 < m) (by omega : 0 < s))
  have h1 := hInfGroundEnergy_dirichletCoupling_ge_blockBO hk hs hν hlam he hη0 hη1
  have h2 := hInfGroundEnergy_dirichletCoupling_sub_le_E0_working hn hlam e
  linarith

/-- Explicit threshold `s_0 := 1` for Proposition 8.3 (`prop:relerr`). -/
def paperI_s0 : ℕ := 1

/-- Explicit universal polynomial-loss constant `K_0 := 17 (8 C_1 + 1)^6` bounding `K_V`. -/
def paperI_K0 : ℝ := 17 * (8 * neumannC1 + 1) ^ 6

/-- Explicit absolute constant `C > 0` for Proposition 8.3 (`prop:relerr`) and `FinalAssembly.RelErr`. -/
def paperI_C : ℝ :=
  max (max 801 paperI_K0)
    (max (3 * Real.pi ^ 2 / c_F)
      (max (27 * (3 * Real.sqrt 3 * Real.pi / 2 + 30) / c_F)
        (27 * Real.pi ^ 2 / (2 * c_F * neumannCPrime))))

lemma paperI_C_pos : 0 < paperI_C := by
  have h801 : (801 : ℝ) ≤ paperI_C := (le_max_left _ _).trans (le_max_left _ _)
  linarith

/-- Working-unit relative error `1 - E_0(H^{(λ)}) / F_λ[β]` parameterized by `(e², ℓ)` with
`λ = e² ℓ⁷` and `e = √(e²)`. -/
def paperIWorkingRel (e2 ℓ : ℝ) : ℝ :=
  let lam : ℝ := e2 * ℓ ^ 7
  let e : ℝ := Real.sqrt e2
  let β : ℝ := (Real.pi / 6) * e * Real.sqrt lam
  1 - E0_working lam e / F_inf lam β

private lemma log_one_add_86_mul_le {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + 86 * x) ≤ 7 + Real.log (1 + x) := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ); linarith
  have h86 : (86 : ℝ) ≤ Real.exp 7 := by
    have hpow : (2 : ℝ) ^ 7 ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by positivity) h2e 7
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow ⊢
    linarith
  have h1 : 1 + 86 * x ≤ Real.exp 7 * (1 + x) := by nlinarith
  calc Real.log (1 + 86 * x)
      ≤ Real.log (Real.exp 7 * (1 + x)) := Real.log_le_log (by positivity) h1
    _ = 7 + Real.log (1 + x) := by
        rw [Real.log_mul (Real.exp_pos 7).ne' (by positivity), Real.log_exp]

private lemma K_V_le_paperI_K0 {s : ℕ} (hs : 1 ≤ s) {lam e η : ℝ}
    (hlam : 0 < lam) (he : 0 < e) (hη0 : 0 < η) (hη1 : η < 1) :
    let Υ : ℝ := 2 * Cw * (1 - η) * lam * e ^ 2 / (s : ℝ) ^ 3
    let D : ℕ := Nat.ceil (neumannC1 * (1 + (s : ℝ) + Real.log (1 + Υ)))
    let K_V : ℝ := 17 * (D : ℝ) ^ 6
    K_V ≤ paperI_K0 * (1 + (s : ℝ) + Real.log (1 + e ^ 2 * lam)) ^ 6 := by
  intro Υ D K_V
  have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hs3 : (1 : ℝ) ≤ (s : ℝ) ^ 3 := one_le_pow₀ hs_ge1
  have hCw : Cw = 43 := rfl
  have hΥ_nn : 0 ≤ Υ := by dsimp only [Υ]; rw [hCw]; positivity
  have hΥ_le : Υ ≤ 86 * (e ^ 2 * lam) := by
    dsimp only [Υ]; rw [hCw]
    have hnum : 2 * (43 : ℝ) * (1 - η) * lam * e ^ 2 ≤ 86 * (e ^ 2 * lam) := by
      nlinarith [mul_pos hlam (sq_pos_of_pos he)]
    exact (div_le_self (by positivity) hs3).trans hnum
  have hlog_le : Real.log (1 + Υ) ≤ 7 + Real.log (1 + e ^ 2 * lam) :=
    (Real.log_le_log (by positivity) (by linarith)).trans (log_one_add_86_mul_le (by positivity))
  have hX_ge1 : (1 : ℝ) ≤ 1 + (s : ℝ) + Real.log (1 + e ^ 2 * lam) := by
    have hlog0 : 0 ≤ Real.log (1 + e ^ 2 * lam) := Real.log_nonneg (by nlinarith [mul_pos (sq_pos_of_pos he) hlam])
    linarith
  have h1s_le : 1 + (s : ℝ) + Real.log (1 + Υ) ≤ 8 * (1 + (s : ℝ) + Real.log (1 + e ^ 2 * lam)) := by
    linarith
  have hC1_nn : 0 ≤ neumannC1 := le_trans (by norm_num) two_le_neumannC1
  have hD_le : (D : ℝ) ≤ (8 * neumannC1 + 1) * (1 + (s : ℝ) + Real.log (1 + e ^ 2 * lam)) := by
    have hceil : (D : ℝ) < neumannC1 * (1 + (s : ℝ) + Real.log (1 + Υ)) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hC1_nn (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + Υ)]))
    have hmul := mul_le_mul_of_nonneg_left h1s_le hC1_nn
    linarith
  dsimp only [K_V, paperI_K0]
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg D) hD_le 6
  rw [mul_pow] at hpow
  nlinarith

/-- **Paper I, Proposition 8.3 (`prop:relerr`)**:
unconditional relative-error bound for the working-unit Pauli–Fierz ground-state energy
`E0_working (e² ℓ⁷) (√(e²))` with explicit constants `paperI_s0 = 1` and `paperI_C > 0`. -/
theorem paperI_proposition_8_3_working
    {e2 ℓ : ℝ} (he2 : 0 < e2) (hℓ : 0 < ℓ)
    {s ν : ℕ} {η M : ℝ}
    (hs0 : paperI_s0 ≤ s) (hs : 1 ≤ s) (hν : 1 ≤ ν) (hη0 : 0 < η) (hη1 : η < 1)
    (hM : 1 ≤ M) (hsM : (s : ℝ) ≤ M * ℓ)
    (hsum1 : 1 / (ν : ℝ) ^ 2 + η + paperI_C * Real.log (2 + (s : ℝ)) / (s : ℝ) ≤ 1) :
    paperIWorkingRel e2 ℓ ≤
      1 / (ν : ℝ) ^ 2 + η + paperI_C * Real.log (2 + (s : ℝ)) / (s : ℝ) +
        paperI_C * (M ^ 3 / (e2 * ℓ ^ 2) + 1 / M ^ 2 +
          (ν : ℝ) ^ 2 * M ^ 3 * (s : ℝ) ^ 2 *
            (paperI_C * (1 + (s : ℝ) + Real.log (1 + e2 * (e2 * ℓ ^ 7))) ^ 6) /
            (η * ℓ ^ 2)) := by
  let _ := hs0
  set lam : ℝ := e2 * ℓ ^ 7
  set e : ℝ := Real.sqrt e2
  set β : ℝ := (Real.pi / 6) * e * Real.sqrt lam
  have he : 0 < e := Real.sqrt_pos.2 he2
  have he_sq : e ^ 2 = e2 := Real.sq_sqrt he2.le
  have hlam : 0 < lam := by dsimp only [lam]; positivity
  have hF_eq : F_inf lam β = c_F * e2 * ℓ ^ 5 := by
    have h := F_inf_working_eq_cF hlam he.ne'
    have hell_eq : (lam / e ^ 2) ^ (1 / 7 : ℝ) = ℓ := by
      rw [he_sq]
      have hdiv : lam / e2 = ℓ ^ (7 : ℕ) := by dsimp only [lam]; field_simp [he2.ne']
      rw [hdiv, ← Real.rpow_natCast ℓ 7, ← Real.rpow_mul hℓ.le]
      norm_num
    have hβ_eq : (Real.pi / 6) * |e| * Real.sqrt lam = β := by rw [abs_of_pos he]
    dsimp only at h
    rw [hell_eq, hβ_eq, he_sq] at h
    exact h
  have hcF_pos : 0 < c_F := by
    unfold c_F
    have hF1 := F1_pos
    positivity
  have hF_pos : 0 < F_inf lam β := by rw [hF_eq]; positivity
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos hM
  -- Choose box parameter `k_box := ⌈M ℓ / (2 s)⌉₊`, `m := 2 k_box`, `n_e := m s ∈ [M ℓ, 3 M ℓ]`.
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  set k_box : ℕ := Nat.ceil (M * ℓ / (2 * (s : ℝ)))
  have hk_ge1 : 1 ≤ k_box := by
    have hpos : (0 : ℝ) < M * ℓ / (2 * (s : ℝ)) := by positivity
    exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hpos).ne'
  set m : ℕ := 2 * k_box
  set n_e : ℝ := ((m * s : ℕ) : ℝ)
  have hne_ge : M * ℓ ≤ n_e := by
    have hceil : M * ℓ / (2 * (s : ℝ)) ≤ (k_box : ℝ) := Nat.le_ceil _
    have hmul := mul_le_mul_of_nonneg_left hceil (by positivity : 0 ≤ 2 * (s : ℝ))
    have hcancel : 2 * (s : ℝ) * (M * ℓ / (2 * (s : ℝ))) = M * ℓ := by field_simp [hs_pos.ne']
    rw [hcancel] at hmul
    have hne_eq : n_e = 2 * (s : ℝ) * (k_box : ℝ) := by dsimp only [n_e, m]; push_cast; ring
    linarith
  have hne_le : n_e ≤ 3 * M * ℓ := by
    have hceil : (k_box : ℝ) < M * ℓ / (2 * (s : ℝ)) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hmul := mul_lt_mul_of_pos_left hceil (by positivity : 0 < 2 * (s : ℝ))
    have hcancel : 2 * (s : ℝ) * (M * ℓ / (2 * (s : ℝ)) + 1) = M * ℓ + 2 * (s : ℝ) := by
      field_simp [hs_pos.ne']
    rw [hcancel] at hmul
    have hne_eq : n_e = 2 * (s : ℝ) * (k_box : ℝ) := by dsimp only [n_e, m]; push_cast; ring
    linarith
  have hn_pos : 0 < n_e := lt_of_lt_of_le (by positivity) hne_ge
  -- Apply combined IMS + Periodization + Block BO lower bound!
  set Υ : ℝ := 2 * Cw * (1 - η) * lam * e ^ 2 / (s : ℝ) ^ 3
  set D : ℕ := Nat.ceil (neumannC1 * (1 + (s : ℝ) + Real.log (1 + Υ)))
  set K_V : ℝ := 17 * (D : ℝ) ^ 6
  set N_b : ℝ := neumannCPrime * η * (s : ℝ) / K_V
  have hE0_ge := E0_working_ge_blockBO_sub_ims hk_ge1 hs hν hlam he hη0 hη1
  dsimp only at hE0_ge
  change blockBOLowerConst m s ν lam e η N_b - 3 * Real.pi ^ 2 * lam / n_e ^ 2 ≤ E0_working lam e at hE0_ge
  -- Divide by `F_inf lam β > 0` and match the 4 terms!
  have hrel_le : paperIWorkingRel e2 ℓ ≤
      (1 - min (1 - 1 / (ν : ℝ) ^ 2)
        (Real.sqrt (1 - η) * max 0 (1 - 801 * Real.log (2 + (s : ℝ)) / (s : ℝ)))) +
      (3 * Real.pi ^ 2 * lam / n_e ^ 2) / (c_F * e2 * ℓ ^ 5) +
      ((3 * Real.sqrt 3 * Real.pi / 2 + 30) * n_e ^ 3) / (c_F * e2 * ℓ ^ 5) +
      ((Real.pi ^ 2 / 2) * ((ν : ℝ) ^ 2 * e2 * n_e ^ 3 * (s : ℝ) ^ 3 / N_b)) /
        (c_F * e2 * ℓ ^ 5) := by
    have hdiv := div_le_div_of_nonneg_right hE0_ge hF_pos.le
    have hF_pf : pfFinfH1 3 lam β = F_inf lam β := rfl
    have hsplit : (blockBOLowerConst m s ν lam e η N_b - 3 * Real.pi ^ 2 * lam / n_e ^ 2) / F_inf lam β =
        min (1 - 1 / (ν : ℝ) ^ 2)
          (Real.sqrt (1 - η) * max 0 (1 - 801 * Real.log (2 + (s : ℝ)) / (s : ℝ))) -
        (3 * Real.pi ^ 2 * lam / n_e ^ 2) / (c_F * e2 * ℓ ^ 5) -
        ((3 * Real.sqrt 3 * Real.pi / 2 + 30) * n_e ^ 3) / (c_F * e2 * ℓ ^ 5) -
        ((Real.pi ^ 2 / 2) * ((ν : ℝ) ^ 2 * e2 * n_e ^ 3 * (s : ℝ) ^ 3 / N_b)) /
          (c_F * e2 * ℓ ^ 5) := by
      unfold blockBOLowerConst
      dsimp only
      have hβ_same : Real.pi / 6 * e * Real.sqrt lam = β := rfl
      have hne_same : ((m * s : ℕ) : ℝ) = n_e := rfl
      rw [hβ_same, hne_same, hF_pf, he_sq, hF_eq]
      have hden : c_F * e2 * ℓ ^ 5 ≠ 0 := by positivity
      field_simp [hden]; ring
    rw [hsplit] at hdiv
    change 1 - E0_working lam e / F_inf lam β ≤ _
    linarith
  -- Term 0 (leading factor): `1 - min(...) ≤ 1/ν² + η + paperI_C * log(2 + s) / s`.
  have hC_ge_801 : (801 : ℝ) ≤ paperI_C := (le_max_left _ _).trans (le_max_left _ _)
  have hlog2s_nn : 0 ≤ Real.log (2 + (s : ℝ)) := Real.log_nonneg (by linarith)
  have hterm0 : 1 - min (1 - 1 / (ν : ℝ) ^ 2)
        (Real.sqrt (1 - η) * max 0 (1 - 801 * Real.log (2 + (s : ℝ)) / (s : ℝ))) ≤
      1 / (ν : ℝ) ^ 2 + η + paperI_C * Real.log (2 + (s : ℝ)) / (s : ℝ) := by
    have h801_le_C : 801 * Real.log (2 + (s : ℝ)) / (s : ℝ) ≤
        paperI_C * Real.log (2 + (s : ℝ)) / (s : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge_801 hlog2s_nn) hs_pos.le
    have hlog_le1 : 801 * Real.log (2 + (s : ℝ)) / (s : ℝ) ≤ 1 := by
      have : 0 ≤ 1 / (ν : ℝ) ^ 2 + η := by positivity
      linarith
    have hmax_eq : max 0 (1 - 801 * Real.log (2 + (s : ℝ)) / (s : ℝ)) =
        1 - 801 * Real.log (2 + (s : ℝ)) / (s : ℝ) := max_eq_right (by linarith)
    rw [hmax_eq]
    have hsqrt_ge : 1 - η ≤ Real.sqrt (1 - η) := by
      have hsq : (1 - η) ^ 2 ≤ 1 - η := by nlinarith
      exact Real.le_sqrt_of_sq_le hsq
    have hprod_ge : 1 - η - 801 * Real.log (2 + (s : ℝ)) / (s : ℝ) ≤
        Real.sqrt (1 - η) * (1 - 801 * Real.log (2 + (s : ℝ)) / (s : ℝ)) := by
      have h1 : (1 - η) * (1 - 801 * Real.log (2 + (s : ℝ)) / (s : ℝ)) ≤
          Real.sqrt (1 - η) * (1 - 801 * Real.log (2 + (s : ℝ)) / (s : ℝ)) :=
        mul_le_mul_of_nonneg_right hsqrt_ge (by linarith)
      have h2 : 0 ≤ η * (801 * Real.log (2 + (s : ℝ)) / (s : ℝ)) := by positivity
      nlinarith
    have hmin_ge : 1 - (1 / (ν : ℝ) ^ 2 + η + paperI_C * Real.log (2 + (s : ℝ)) / (s : ℝ)) ≤
        min (1 - 1 / (ν : ℝ) ^ 2)
          (Real.sqrt (1 - η) * (1 - 801 * Real.log (2 + (s : ℝ)) / (s : ℝ))) := by
      refine le_min ?_ ?_
      · have : 0 ≤ paperI_C * Real.log (2 + (s : ℝ)) / (s : ℝ) := by
          have := paperI_C_pos; positivity
        linarith
      · have : 0 ≤ 1 / (ν : ℝ) ^ 2 := by positivity
        linarith
    linarith
  -- Term 1 (IMS): `(3 π² lam / n_e²) / (c_F e² ℓ⁵) ≤ paperI_C * (1 / M²)`.
  have hterm1 : (3 * Real.pi ^ 2 * lam / n_e ^ 2) / (c_F * e2 * ℓ ^ 5) ≤
      paperI_C * (1 / M ^ 2) := by
    have hC1 : 3 * Real.pi ^ 2 / c_F ≤ paperI_C :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hne_sq : (M * ℓ) ^ 2 ≤ n_e ^ 2 := pow_le_pow_left₀ (by positivity) hne_ge 2
    have hM_pos : 0 < M := lt_of_lt_of_le one_pos hM
    have heq : (3 * Real.pi ^ 2 * lam / n_e ^ 2) / (c_F * e2 * ℓ ^ 5) =
        (3 * Real.pi ^ 2 / c_F) * (ℓ ^ 2 / n_e ^ 2) := by
      dsimp only [lam]; field_simp [hcF_pos.ne', he2.ne', hℓ.ne', hn_pos.ne']
    have hfrac : ℓ ^ 2 / n_e ^ 2 ≤ 1 / M ^ 2 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) (sq_pos_of_pos hM_pos)]
      nlinarith
    rw [heq]
    exact mul_le_mul hC1 hfrac (by positivity) paperI_C_pos.le
  -- Term 2 (`D_θ + V_0`): `((3√3 π/2 + 30) n_e³) / (c_F e² ℓ⁵) ≤ paperI_C * (M³ / (e² ℓ²))`.
  have hterm2 : ((3 * Real.sqrt 3 * Real.pi / 2 + 30) * n_e ^ 3) / (c_F * e2 * ℓ ^ 5) ≤
      paperI_C * (M ^ 3 / (e2 * ℓ ^ 2)) := by
    have hC2 : 27 * (3 * Real.sqrt 3 * Real.pi / 2 + 30) / c_F ≤ paperI_C :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hne3 : n_e ^ 3 ≤ 27 * M ^ 3 * ℓ ^ 3 := by
      have h := pow_le_pow_left₀ hn_pos.le hne_le 3
      linarith [show (3 * M * ℓ) ^ 3 = 27 * M ^ 3 * ℓ ^ 3 by ring]
    have h1 : ((3 * Real.sqrt 3 * Real.pi / 2 + 30) * n_e ^ 3) / (c_F * e2 * ℓ ^ 5) ≤
        ((3 * Real.sqrt 3 * Real.pi / 2 + 30) * (27 * M ^ 3 * ℓ ^ 3)) / (c_F * e2 * ℓ ^ 5) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hne3 (by positivity)) (by positivity)
    have h2 : ((3 * Real.sqrt 3 * Real.pi / 2 + 30) * (27 * M ^ 3 * ℓ ^ 3)) / (c_F * e2 * ℓ ^ 5) =
        (27 * (3 * Real.sqrt 3 * Real.pi / 2 + 30) / c_F) * (M ^ 3 / (e2 * ℓ ^ 2)) := by
      field_simp [hcF_pos.ne', he2.ne', hℓ.ne']
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hC2 (by positivity))
  -- Term 3 (Neumann floor): `((π²/2) ν² e² n_e³ s³ / N_b) / (c_F e² ℓ⁵) ≤ paperI_C * (...)`.
  have hterm3 : ((Real.pi ^ 2 / 2) * ((ν : ℝ) ^ 2 * e2 * n_e ^ 3 * (s : ℝ) ^ 3 / N_b)) /
        (c_F * e2 * ℓ ^ 5) ≤
      paperI_C * ((ν : ℝ) ^ 2 * M ^ 3 * (s : ℝ) ^ 2 *
        (paperI_C * (1 + (s : ℝ) + Real.log (1 + e2 * (e2 * ℓ ^ 7))) ^ 6) /
        (η * ℓ ^ 2)) := by
    have hC3 : 27 * Real.pi ^ 2 / (2 * c_F * neumannCPrime) ≤ paperI_C :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hCK0 : paperI_K0 ≤ paperI_C := (le_max_right _ _).trans (le_max_left _ _)
    have hc'_pos : 0 < neumannCPrime := neumannCPrime_pos
    set KV_ub : ℝ := paperI_C * (1 + (s : ℝ) + Real.log (1 + e2 * (e2 * ℓ ^ 7))) ^ 6
    have hKV_bd : K_V ≤ KV_ub := by
      have h := K_V_le_paperI_K0 hs hlam he hη0 hη1
      dsimp only [K_V, D, Υ, KV_ub] at h ⊢
      have hlog0 : 0 ≤ Real.log (1 + e2 * (e2 * ℓ ^ 7)) :=
        Real.log_nonneg (le_add_of_nonneg_right (by positivity))
      have h_eq : Real.log (1 + e ^ 2 * lam) = Real.log (1 + e2 * (e2 * ℓ ^ 7)) := by
        rw [he_sq]
      rw [h_eq] at h
      exact h.trans (mul_le_mul_of_nonneg_right hCK0 (pow_nonneg (by linarith) 6))
    have hKV_pos : 0 < K_V := by
      have h2 : (2 : ℝ) ≤ neumannC1 := two_le_neumannC1
      have hCw : (0 : ℝ) < Cw := by norm_num [Cw]
      have hΥ_nn : 0 ≤ Υ := by dsimp only [Υ]; positivity
      have hlog_nn : 0 ≤ Real.log (1 + Υ) := Real.log_nonneg (le_add_of_nonneg_right hΥ_nn)
      have h1 : (1 : ℝ) ≤ neumannC1 * (1 + (s : ℝ) + Real.log (1 + Υ)) :=
        one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
      have hD_pos : (0 : ℝ) < (D : ℝ) := lt_of_lt_of_le one_pos (h1.trans (Nat.le_ceil _))
      dsimp only [K_V]; positivity
    have hne3 : n_e ^ 3 ≤ 27 * M ^ 3 * ℓ ^ 3 := by
      have h := pow_le_pow_left₀ hn_pos.le hne_le 3
      linarith [show (3 * M * ℓ) ^ 3 = 27 * M ^ 3 * ℓ ^ 3 by ring]
    have hsimp : ((Real.pi ^ 2 / 2) * ((ν : ℝ) ^ 2 * e2 * n_e ^ 3 * (s : ℝ) ^ 3 / N_b)) /
          (c_F * e2 * ℓ ^ 5) =
        (Real.pi ^ 2 / (2 * c_F * neumannCPrime)) *
          ((ν : ℝ) ^ 2 * n_e ^ 3 * (s : ℝ) ^ 2 * K_V / (η * ℓ ^ 5)) := by
      dsimp only [N_b]
      field_simp [hcF_pos.ne', he2.ne', hℓ.ne', hc'_pos.ne', hη0.ne', hs_pos.ne', hKV_pos.ne']
    rw [hsimp]
    have hnum_le : (ν : ℝ) ^ 2 * n_e ^ 3 * (s : ℝ) ^ 2 * K_V ≤
        27 * ((ν : ℝ) ^ 2 * M ^ 3 * (s : ℝ) ^ 2 * KV_ub) * ℓ ^ 3 := by
      have h1 : n_e ^ 3 * K_V ≤ (27 * M ^ 3 * ℓ ^ 3) * KV_ub :=
        mul_le_mul hne3 hKV_bd hKV_pos.le (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (ν : ℝ) ^ 2 * (s : ℝ) ^ 2)
      calc (ν : ℝ) ^ 2 * n_e ^ 3 * (s : ℝ) ^ 2 * K_V
          = (ν : ℝ) ^ 2 * (s : ℝ) ^ 2 * (n_e ^ 3 * K_V) := by ring
        _ ≤ (ν : ℝ) ^ 2 * (s : ℝ) ^ 2 * ((27 * M ^ 3 * ℓ ^ 3) * KV_ub) := h2
        _ = 27 * ((ν : ℝ) ^ 2 * M ^ 3 * (s : ℝ) ^ 2 * KV_ub) * ℓ ^ 3 := by ring
    have hfrac_le : (ν : ℝ) ^ 2 * n_e ^ 3 * (s : ℝ) ^ 2 * K_V / (η * ℓ ^ 5) ≤
        27 * ((ν : ℝ) ^ 2 * M ^ 3 * (s : ℝ) ^ 2 * KV_ub / (η * ℓ ^ 2)) := by
      have hdiv := div_le_div_of_nonneg_right hnum_le (by positivity : 0 ≤ η * ℓ ^ 5)
      refine hdiv.trans_eq ?_
      field_simp [hη0.ne', hℓ.ne']
    have hKV_ub_nn : 0 ≤ KV_ub := by
      have hCpos := paperI_C_pos
      have hlog0 : 0 ≤ Real.log (1 + e2 * (e2 * ℓ ^ 7)) :=
        Real.log_nonneg (le_add_of_nonneg_right (by positivity))
      dsimp only [KV_ub]; positivity
    calc (Real.pi ^ 2 / (2 * c_F * neumannCPrime)) *
          ((ν : ℝ) ^ 2 * n_e ^ 3 * (s : ℝ) ^ 2 * K_V / (η * ℓ ^ 5))
        ≤ (Real.pi ^ 2 / (2 * c_F * neumannCPrime)) *
            (27 * ((ν : ℝ) ^ 2 * M ^ 3 * (s : ℝ) ^ 2 * KV_ub / (η * ℓ ^ 2))) :=
          mul_le_mul_of_nonneg_left hfrac_le (by positivity)
      _ = (27 * Real.pi ^ 2 / (2 * c_F * neumannCPrime)) *
            ((ν : ℝ) ^ 2 * M ^ 3 * (s : ℝ) ^ 2 * KV_ub / (η * ℓ ^ 2)) := by ring
      _ ≤ paperI_C * ((ν : ℝ) ^ 2 * M ^ 3 * (s : ℝ) ^ 2 * KV_ub / (η * ℓ ^ 2)) :=
          mul_le_mul_of_nonneg_right hC3 (by positivity)
  calc paperIWorkingRel e2 ℓ
      ≤ (1 - min (1 - 1 / (ν : ℝ) ^ 2)
          (Real.sqrt (1 - η) * max 0 (1 - 801 * Real.log (2 + (s : ℝ)) / (s : ℝ)))) +
        (3 * Real.pi ^ 2 * lam / n_e ^ 2) / (c_F * e2 * ℓ ^ 5) +
        ((3 * Real.sqrt 3 * Real.pi / 2 + 30) * n_e ^ 3) / (c_F * e2 * ℓ ^ 5) +
        ((Real.pi ^ 2 / 2) * ((ν : ℝ) ^ 2 * e2 * n_e ^ 3 * (s : ℝ) ^ 3 / N_b)) /
          (c_F * e2 * ℓ ^ 5) := hrel_le
    _ ≤ (1 / (ν : ℝ) ^ 2 + η + paperI_C * Real.log (2 + (s : ℝ)) / (s : ℝ)) +
        paperI_C * (1 / M ^ 2) +
        paperI_C * (M ^ 3 / (e2 * ℓ ^ 2)) +
        paperI_C * ((ν : ℝ) ^ 2 * M ^ 3 * (s : ℝ) ^ 2 *
          (paperI_C * (1 + (s : ℝ) + Real.log (1 + e2 * (e2 * ℓ ^ 7))) ^ 6) /
          (η * ℓ ^ 2)) := by linarith
    _ = 1 / (ν : ℝ) ^ 2 + η + paperI_C * Real.log (2 + (s : ℝ)) / (s : ℝ) +
        paperI_C * (M ^ 3 / (e2 * ℓ ^ 2) + 1 / M ^ 2 +
          (ν : ℝ) ^ 2 * M ^ 3 * (s : ℝ) ^ 2 *
            (paperI_C * (1 + (s : ℝ) + Real.log (1 + e2 * (e2 * ℓ ^ 7))) ^ 6) /
            (η * ℓ ^ 2)) := by ring

/-- **Full unconditional discharge of `RelErr` (`FinalAssembly.lean`)** for `paperIWorkingRel`. -/
theorem paperI_relErr : RelErr paperIWorkingRel paperI_s0 paperI_C :=
  fun _ _ he2 hℓ _ _ _ _ hs0 hs hν hη0 hη1 hM hsM hsum1 =>
    paperI_proposition_8_3_working he2 hℓ hs0 hs hν hη0 hη1 hM hsM hsum1

end Proposition83

end PauliFierzUV.PaperI
