import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.ContinuousMap.Weierstrass
import PauliFierzUV.Foundations.Gaussian.QSpaceAlgebra
import PauliFierzUV.Foundations.Gaussian.SmoothField
import PauliFierzUV.Foundations.Operators.QuadraticForm

/-!
# Bosonic Q-Space Multiplier Calculus, Weighted Total Annihilation, and Class `𝒞`

This module develops the Malliavin / multiplier calculus on bosonic Fock space in the
Wiener–Itô–Segal Q-space representation:

1. **Weighted total annihilation `weightedAnnihilate S`** (for any `S : SelfAdjointOperator ℌ`,
   representing `ω^{1/2}`):
   - Maximal domain characterization `contractLeft φ (A_S ψ) = a(S φ) ψ` for all `φ ∈ D(S)`.
   - Closedness (`weightedAnnihilate_isClosed`), exponential-vector eigenrelation
     (`weightedAnnihilate_expVec`), dense domain (`weightedAnnihilate_isDenselyDefined`),
     exact Weyl / field-exponential shift (`weightedAnnihilate_weylOp`,
     `weightedAnnihilate_expField`), and `weightedAnnihilate id = totalAnnihilate`.
   - **Hille's theorem** for arbitrary closed `LinearPMap` between complex Hilbert spaces
     (`hille_closed_linearPMap`).
2. **Cylinder operators & Malliavin chain rule (`C_b^1(ℝ^n)`)**:
   - Exact Gaussian mollification + smooth compact cutoff of `C_b^1(ℝ^n)` functions.
   - Fourier-integral realization of Q-space multipliers (`fockMulOp_fourier_eq_integral`).
   - Exact cylinder chain rule `weightedAnnihilate_cylOp`:
     `A_S (F(Φ(h)) ψ) = (1 ⊗̂ F(Φ(h))) (A_S ψ) + ∑_j (S h_j) ⊗̂ (∂_j F(Φ(h)) ψ)`,
     carré du champ norm identity `norm_sq_cylGradOp`, and commutation `cylGradOp_comm_mul`.
3. **Class `𝒞`, Multiplier Lemma `(i)–(vi)`, and Phase Multipliers (`lem_phase_mult`)**:
   - `HasMalliavinGrad` `(C1)`, `carreDuChamp` (`Γ_G = 2 G† G ∈ InFieldAlgebra`),
     field double-commutator identity (`HasMalliavinGrad.field_double_commutator`).
   - `HasTransDeriv` `(C2)`, `lem_multiplier_ii` (`P (X ψ) = X (P ψ) - i D ψ`),
     `closed_velocity_commutator`, `velocity_double_commutator`, and `lem_multiplier_iii`.
   - Sufficient conditions `lem_multiplier_iv` (Fréchet `C¹` functionals of a Hilbert-valued
     Gaussian field), `lem_multiplier_v` / `lem_multiplier_v_of_deriv2` (uniform Lipschitz / `C²`
     translations), and `C¹` functional calculus `lem_multiplier_vi` (`exp`, `cos`, `sin` in `𝒞`).
   - Unitary phase multiplier `phaseMulOp` (`U_p = e^{i p X}`) and `lem_phase_mult_{i,momentum,ii,iii}`.
-/

noncomputable section

open MeasureTheory Filter Topology ENNReal Set UniformSpace
open scoped InnerProductSpace ComplexConjugate BigOperators LinearPMap TensorProduct Polynomial
open PauliFierzUV.Foundations.Fock
open PauliFierzUV.Foundations.Operators

namespace PauliFierzUV.Foundations.Gaussian

/-! ### 1. Left Contraction Adjointness, Closedness of `annihilate`, and Hille's Theorem -/

section WeightedAnnihilateCore

variable {ℌ E : Type*}
variable [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Left contraction is the Hilbert-space adjoint of `v ↦ φ ⊗̂ v`:
`⟪φ ⊗̂ v, z⟫ = ⟪v, contractLeft φ z⟫`. -/
lemma inner_tmulHilbert_eq_inner_contractLeft (φ : ℌ) (v : E) (z : HilbertTensor ℌ E) :
    ⟪tmulHilbert φ v, z⟫_ℂ = ⟪v, contractLeft φ z⟫_ℂ := by
  induction z using Completion.induction_on with
  | hp =>
    exact isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner (contractLeft φ).continuous)
  | ih w =>
    induction w using TensorProduct.inductionOn with
    | tmul g u =>
      change ⟪tmulHilbert φ v, tmulHilbert g u⟫_ℂ = ⟪v, contractLeft φ (tmulHilbert g u)⟫_ℂ
      rw [inner_tmulHilbert, contractLeft_tmulHilbert, inner_smul_right]
    | add a b ha hb =>
      rw [Completion.coe_add, inner_add_right, map_add, inner_add_right, ha, hb]

/-- If `contractLeft φ z = 0` for all `φ` in a dense subspace `D ⊆ ℌ`, then `z = 0`. -/
lemma eq_zero_of_forall_contractLeft_eq_zero {D : Submodule ℂ ℌ} (hD : Dense (D : Set ℌ))
    {z : HilbertTensor ℌ E} (hz : ∀ φ : D, contractLeft (φ : ℌ) z = 0) : z = 0 := by
  have hall : ∀ φ : ℌ, contractLeft φ z = 0 := by
    have hcont : Continuous (fun φ : ℌ => contractLeft φ z) := by
      rw [Metric.continuous_iff]
      intro φ ε hε
      refine ⟨ε / (‖z‖ + 1), by positivity, fun ψ hψ => ?_⟩
      rw [dist_eq_norm] at hψ ⊢
      have hsub : contractLeft ψ z - contractLeft φ z = contractLeft (ψ - φ) z := by
        have h1 : ψ = (ψ - φ) + φ := by abel
        conv_lhs => rw [h1, contractLeft_add, add_apply]
        abel
      rw [hsub]
      calc ‖contractLeft (ψ - φ) z‖
          ≤ ‖contractLeft (E := E) (ψ - φ)‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖ψ - φ‖ * ‖z‖ := mul_le_mul_of_nonneg_right (norm_contractLeft_le _) (norm_nonneg _)
        _ ≤ (ε / (‖z‖ + 1)) * ‖z‖ := mul_le_mul_of_nonneg_right hψ.le (norm_nonneg _)
        _ < (ε / (‖z‖ + 1)) * (‖z‖ + 1) :=
            mul_lt_mul_of_pos_left (by linarith) (div_pos hε (by positivity))
        _ = ε := by field_simp [show (‖z‖ + 1 : ℝ) ≠ 0 by positivity]
    have hcl : IsClosed {φ : ℌ | contractLeft φ z = 0} := isClosed_eq hcont continuous_const
    intro φ
    have hsub : (D : Set ℌ) ⊆ {φ : ℌ | contractLeft φ z = 0} := fun u hu => hz ⟨u, hu⟩
    have hmem : φ ∈ closure (D : Set ℌ) := by rw [hD.closure_eq]; trivial
    exact hcl.closure_subset_iff.mpr hsub hmem
  have hortho : ∀ w : HilbertTensor ℌ E, ⟪w, z⟫_ℂ = 0 := by
    intro w
    induction w using Completion.induction_on with
    | hp => exact isClosed_eq (continuous_id.inner continuous_const) continuous_const
    | ih u =>
      induction u using TensorProduct.inductionOn with
      | tmul φ v =>
        change ⟪tmulHilbert φ v, z⟫_ℂ = 0
        rw [inner_tmulHilbert_eq_inner_contractLeft, hall φ, inner_zero_right]
      | add a b ha hb =>
        rw [Completion.coe_add, inner_add_left, ha, hb, add_zero]
  exact inner_self_eq_zero.mp (hortho z)

omit [CompleteSpace E] in
/-- Left tensor multiplication `v ↦ g ⊗̂ v` as a bounded linear map `E →L[ℂ] HilbertTensor ℌ E`. -/
def tmulLeft (g : ℌ) : E →L[ℂ] HilbertTensor ℌ E :=
  LinearMap.mkContinuous
    { toFun := fun v => tmulHilbert g v
      map_add' := fun u v => by
        change (g ⊗ₜ[ℂ] (u + v) : HilbertTensor ℌ E) = _
        rw [TensorProduct.tmul_add, Completion.coe_add]; rfl
      map_smul' := fun c v => by
        change (g ⊗ₜ[ℂ] (c • v) : HilbertTensor ℌ E) = _
        rw [TensorProduct.tmul_smul, Completion.coe_smul]; rfl }
    ‖g‖
    (fun v => by simp [norm_tmulHilbert])

omit [CompleteSpace E] in
@[simp]
lemma tmulLeft_apply (g : ℌ) (v : E) : tmulLeft g v = tmulHilbert g v := rfl

omit [CompleteSpace E] in
lemma norm_tmulLeft_le (g : ℌ) : ‖tmulLeft (E := E) g‖ ≤ ‖g‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg g) _

lemma contractLeft_lTensor (T : E →L[ℂ] E) (φ : ℌ) (z : HilbertTensor ℌ E) :
    contractLeft φ (HilbertTensor.lTensor ℌ T z) = T (contractLeft φ z) := by
  induction z using Completion.induction_on with
  | hp =>
    exact isClosed_eq ((contractLeft φ).continuous.comp (HilbertTensor.lTensor ℌ T).continuous)
      (T.continuous.comp (contractLeft φ).continuous)
  | ih w =>
    induction w using TensorProduct.inductionOn with
    | tmul g v =>
      change contractLeft φ (HilbertTensor.lTensor ℌ T (tmulHilbert g v)) =
        T (contractLeft φ (tmulHilbert g v))
      rw [HilbertTensor.lTensor_tmulHilbert, contractLeft_tmulHilbert, contractLeft_tmulHilbert,
        map_smul]
    | add a b ha hb =>
      rw [Completion.coe_add, map_add, map_add, map_add, map_add, ha, hb]

omit [CompleteSpace E] in
lemma lTensor_tmulLeft (T : E →L[ℂ] E) (g : ℌ) (v : E) :
    HilbertTensor.lTensor ℌ T (tmulLeft g v) = tmulLeft g (T v) :=
  HilbertTensor.lTensor_tmulHilbert T g v

omit [CompleteSpace E] in
lemma lTensor_smul_apply (c : ℂ) (T : E →L[ℂ] E) (z : HilbertTensor ℌ E) :
    HilbertTensor.lTensor ℌ (c • T) z = c • HilbertTensor.lTensor ℌ T z := by
  induction z using Completion.induction_on with
  | hp =>
    exact isClosed_eq (HilbertTensor.lTensor ℌ (c • T)).continuous
      ((HilbertTensor.lTensor ℌ T).continuous.const_smul c)
  | ih w =>
    induction w using TensorProduct.inductionOn with
    | tmul g u =>
      change HilbertTensor.lTensor ℌ (c • T) (tmulHilbert g u) =
        c • HilbertTensor.lTensor ℌ T (tmulHilbert g u)
      rw [HilbertTensor.lTensor_tmulHilbert, HilbertTensor.lTensor_tmulHilbert]
      change tmulLeft g (c • T u) = c • tmulLeft g (T u)
      rw [map_smul]
    | add a₁ a₂ ha₁ ha₂ =>
      rw [Completion.coe_add, map_add, map_add, smul_add, ha₁, ha₂]

omit [CompleteSpace E] in
/-- Strong operator convergence lifts across `HilbertTensor.lTensor ℌ` under a uniform norm bound. -/
theorem lTensor_tendsto_strong {ι_f : Type*} {l : Filter ι_f}
    {T : ι_f → E →L[ℂ] E} {T₀ : E →L[ℂ] E} {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ᶠ k in l, ‖T k‖ ≤ C) (hbd₀ : ‖T₀‖ ≤ C)
    (hstrong : ∀ v : E, Tendsto (fun k => T k v) l (𝓝 (T₀ v)))
    (z : HilbertTensor ℌ E) :
    Tendsto (fun k => HilbertTensor.lTensor ℌ (T k) z) l (𝓝 (HilbertTensor.lTensor ℌ T₀ z)) := by
  have hnorm_lT : ∀ (S : E →L[ℂ] E), ‖S‖ ≤ C → ‖HilbertTensor.lTensor ℌ S‖ ≤ C := fun S hS => by
    refine (HilbertTensor.norm_mapCLM_le _ _).trans ?_
    calc ‖ContinuousLinearMap.id ℂ ℌ‖ * ‖S‖
        ≤ 1 * C := mul_le_mul ContinuousLinearMap.norm_id_le hS (norm_nonneg _) zero_le_one
      _ = C := one_mul C
  have hw_lim_all : ∀ w : ℌ ⊗[ℂ] E,
      Tendsto (fun k => HilbertTensor.lTensor ℌ (T k) (w : HilbertTensor ℌ E)) l
        (𝓝 (HilbertTensor.lTensor ℌ T₀ (w : HilbertTensor ℌ E))) := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul g u =>
      have h1 : ∀ k, HilbertTensor.lTensor ℌ (T k) (tmulHilbert g u) = tmulLeft g (T k u) :=
        fun k => HilbertTensor.lTensor_tmulHilbert _ g u
      have h2 : HilbertTensor.lTensor ℌ T₀ (tmulHilbert g u) = tmulLeft g (T₀ u) :=
        HilbertTensor.lTensor_tmulHilbert _ g u
      change Tendsto (fun k => HilbertTensor.lTensor ℌ (T k) (tmulHilbert g u)) l
        (𝓝 (HilbertTensor.lTensor ℌ T₀ (tmulHilbert g u)))
      simp_rw [h1, h2]
      exact ((tmulLeft g).continuous.tendsto _).comp (hstrong u)
    | add a₁ a₂ ha₁ ha₂ =>
      have h1 : ∀ k, HilbertTensor.lTensor ℌ (T k) ((a₁ + a₂ : ℌ ⊗[ℂ] E) : _) =
          HilbertTensor.lTensor ℌ (T k) (a₁ : _) + HilbertTensor.lTensor ℌ (T k) (a₂ : _) :=
        fun k => by rw [Completion.coe_add, map_add]
      have h2 : HilbertTensor.lTensor ℌ T₀ ((a₁ + a₂ : ℌ ⊗[ℂ] E) : _) =
          HilbertTensor.lTensor ℌ T₀ (a₁ : _) + HilbertTensor.lTensor ℌ T₀ (a₂ : _) := by
        rw [Completion.coe_add, map_add]
      simp_rw [h1, h2]
      exact ha₁.add ha₂
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hdense : Dense (Set.range (fun w : ℌ ⊗[ℂ] E => (w : HilbertTensor ℌ E))) :=
    Completion.denseRange_coe
  have hz_cl : z ∈ closure (Set.range (fun w : ℌ ⊗[ℂ] E => (w : HilbertTensor ℌ E))) := by
    rw [hdense.closure_eq]; trivial
  obtain ⟨_, ⟨w, rfl⟩, hw_dist⟩ := Metric.mem_closure_iff.mp hz_cl (δ / (3 * (C + 1))) (by positivity)
  have hzw : ‖z - (w : HilbertTensor ℌ E)‖ < δ / (3 * (C + 1)) := by
    rwa [dist_eq_norm] at hw_dist
  have hd3 : ‖HilbertTensor.lTensor ℌ T₀ (z - (w : HilbertTensor ℌ E))‖ < δ / 3 := by
    calc ‖HilbertTensor.lTensor ℌ T₀ (z - (w : HilbertTensor ℌ E))‖
        ≤ ‖HilbertTensor.lTensor ℌ T₀‖ * ‖z - (w : HilbertTensor ℌ E)‖ :=
          (HilbertTensor.lTensor ℌ T₀).le_opNorm _
      _ ≤ C * ‖z - (w : HilbertTensor ℌ E)‖ :=
          mul_le_mul_of_nonneg_right (hnorm_lT T₀ hbd₀) (norm_nonneg _)
      _ ≤ (C + 1) * ‖z - (w : HilbertTensor ℌ E)‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (C + 1) * (δ / (3 * (C + 1))) := mul_lt_mul_of_pos_left hzw (by positivity)
      _ = δ / 3 := by field_simp [show (C + 1 : ℝ) ≠ 0 by positivity]
  filter_upwards [hbd, Metric.tendsto_nhds.mp (hw_lim_all w) (δ / 3) (by positivity)] with k hbk hwk
  rw [dist_eq_norm] at hwk ⊢
  let Lk := HilbertTensor.lTensor ℌ (T k)
  let L0 := HilbertTensor.lTensor ℌ T₀
  have hdecomp : Lk z - L0 z =
      Lk (z - (w : HilbertTensor ℌ E)) + (Lk (w : HilbertTensor ℌ E) - L0 (w : HilbertTensor ℌ E)) -
        L0 (z - (w : HilbertTensor ℌ E)) := by
    simp only [map_sub]; abel
  have hd1 : ‖Lk (z - (w : HilbertTensor ℌ E))‖ < δ / 3 := by
    calc ‖Lk (z - (w : HilbertTensor ℌ E))‖
        ≤ ‖Lk‖ * ‖z - (w : HilbertTensor ℌ E)‖ := Lk.le_opNorm _
      _ ≤ C * ‖z - (w : HilbertTensor ℌ E)‖ :=
          mul_le_mul_of_nonneg_right (hnorm_lT (T k) hbk) (norm_nonneg _)
      _ ≤ (C + 1) * ‖z - (w : HilbertTensor ℌ E)‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (C + 1) * (δ / (3 * (C + 1))) := mul_lt_mul_of_pos_left hzw (by positivity)
      _ = δ / 3 := by field_simp [show (C + 1 : ℝ) ≠ 0 by positivity]
  calc ‖Lk z - L0 z‖
      = ‖Lk (z - (w : HilbertTensor ℌ E)) +
          (Lk (w : HilbertTensor ℌ E) - L0 (w : HilbertTensor ℌ E)) -
          L0 (z - (w : HilbertTensor ℌ E))‖ := by rw [hdecomp]
    _ ≤ ‖Lk (z - (w : HilbertTensor ℌ E)) +
          (Lk (w : HilbertTensor ℌ E) - L0 (w : HilbertTensor ℌ E))‖ +
          ‖L0 (z - (w : HilbertTensor ℌ E))‖ := norm_sub_le _ _
    _ ≤ (‖Lk (z - (w : HilbertTensor ℌ E))‖ +
          ‖Lk (w : HilbertTensor ℌ E) - L0 (w : HilbertTensor ℌ E)‖) +
          ‖L0 (z - (w : HilbertTensor ℌ E))‖ := by gcongr; exact norm_add_le _ _
    _ < δ / 3 + δ / 3 + δ / 3 := by linarith
    _ = δ := by ring

omit [CompleteSpace E] in
/-- Strong continuity of `x ↦ (1 ⊗̂ T x) z` from uniform boundedness and strong continuity of `T`. -/
lemma lTensor_continuous_of_strong {α : Type*} [TopologicalSpace α]
    {T : α → E →L[ℂ] E} {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ x, ‖T x‖ ≤ C)
    (hstrong : ∀ v : E, Continuous (fun x => T x v)) (z : HilbertTensor ℌ E) :
    Continuous (fun x => HilbertTensor.lTensor ℌ (T x) z) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  exact lTensor_tendsto_strong hC (Eventually.of_forall hbd) (hbd x₀)
    (fun v => (hstrong v).continuousAt) z

/-- Closedness of the bosonic annihilation operator `annihilate h` on its maximal domain
`createDomain h`. -/
theorem isClosed_annihilate (h : ℌ) : (annihilate h).IsClosed := by
  rw [LinearPMap.IsClosed, ← isSeqClosed_iff_isClosed]
  intro u p hu hlim
  have hu_ex : ∀ k, ∃ y : (annihilate h).domain, (y : FockSpace ℌ) = (u k).1 ∧ annihilate h y = (u k).2 :=
    fun k => (LinearPMap.mem_graph_iff (annihilate h)).mp (hu k)
  have h1 : Tendsto (fun k => (u k).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hlim
  have h2 : Tendsto (fun k => (u k).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hlim
  have hcoord : ∀ n : ℕ, annihilateSector n h (p.1 (n + 1)) = p.2 n := by
    intro n
    have hcont_eval : ∀ m : ℕ, Continuous (fun ψ : FockSpace ℌ => ψ m) := fun m => by
      rw [Metric.continuous_iff]
      intro ψ ε hε
      refine ⟨ε, hε, fun φ hφ => ?_⟩
      rw [dist_eq_norm] at hφ ⊢
      exact (lp.norm_apply_le_norm (by norm_num) (φ - ψ) m).trans_lt hφ
    have hL : Tendsto (fun k => annihilateSector n h ((u k).1 (n + 1))) atTop
        (𝓝 (annihilateSector n h (p.1 (n + 1)))) :=
      (((annihilateSector n h).continuous.comp (hcont_eval (n + 1))).tendsto p.1).comp h1
    have hR : Tendsto (fun k => (u k).2 n) atTop (𝓝 (p.2 n)) :=
      ((hcont_eval n).tendsto p.2).comp h2
    have hEq : (fun k => annihilateSector n h ((u k).1 (n + 1))) = fun k => (u k).2 n :=
      funext fun k => by
        obtain ⟨y, hy1, hy2⟩ := hu_ex k
        rw [← hy1, ← hy2]
        rfl
    rw [hEq] at hL
    exact tendsto_nhds_unique hL hR
  have hp_mem : p.1 ∈ createDomain h := by
    rw [mem_createDomain_iff]
    have hEq : (fun n : ℕ => annihilateSector n h (p.1 (n + 1))) = ⇑p.2 := funext hcoord
    rw [hEq]
    exact lp.memℓp p.2
  exact (LinearPMap.mem_graph_iff (annihilate h)).mpr ⟨⟨p.1, hp_mem⟩, rfl, lp.ext (funext hcoord)⟩

end WeightedAnnihilateCore

section HilleTheorem

variable {α H₁ H₂ : Type*} [MeasurableSpace α] {μ : Measure α}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- **Hille's theorem for closed linear operators on Hilbert spaces**: if `T : H₁ →ₗ.[ℂ] H₂` is
closed, `v : α → H₁` is Bochner-integrable with `v x ∈ T.domain` everywhere, and
`x ↦ T ⟨v x, _⟩` is Bochner-integrable, then `∫ v ∈ T.domain` and `T (∫ v) = ∫ T (v x)`. -/
theorem hille_closed_linearPMap {T : H₁ →ₗ.[ℂ] H₂} (hT : T.IsClosed)
    {v : α → H₁} (hv : Integrable v μ) (hv_dom : ∀ x, v x ∈ T.domain)
    (hTv : Integrable (fun x => T ⟨v x, hv_dom x⟩) μ) :
    ∃ hmem : (∫ x, v x ∂μ) ∈ T.domain,
      T ⟨∫ x, v x ∂μ, hmem⟩ = ∫ x, T ⟨v x, hv_dom x⟩ ∂μ := by
  let G : Submodule ℂ (WithLp 2 (H₁ × H₂)) :=
    { carrier := {w | (WithLp.ofLp w) ∈ T.graph}
      zero_mem' := T.graph.zero_mem
      add_mem' := fun {a b} ha hb => T.graph.add_mem ha hb
      smul_mem' := fun c {a} ha => T.graph.smul_mem c ha }
  have hG_closed : IsClosed (G : Set (WithLp 2 (H₁ × H₂))) := by
    have hcont : Continuous (fun w : WithLp 2 (H₁ × H₂) => WithLp.ofLp w) :=
      (WithLp.prodContinuousLinearEquiv 2 ℂ H₁ H₂).continuous
    exact hT.preimage hcont
  have : CompleteSpace G := hG_closed.completeSpace_coe
  let P : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂) := G.starProjection
  let toProd : (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ H₁ H₂).symm.toContinuousLinearMap
  let ofProd : WithLp 2 (H₁ × H₂) →L[ℂ] (H₁ × H₂) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ H₁ H₂).toContinuousLinearMap
  let p : α → WithLp 2 (H₁ × H₂) := fun x => toProd (v x, T ⟨v x, hv_dom x⟩)
  have hp_int : Integrable p μ := toProd.integrable_comp (hv.prodMk hTv)
  have hp_mem : ∀ x, p x ∈ G := fun x => LinearPMap.mem_graph T ⟨v x, hv_dom x⟩
  have hP_eq : P (∫ x, p x ∂μ) = ∫ x, p x ∂μ := by
    rw [← P.integral_comp_comm hp_int]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    exact Submodule.starProjection_eq_self_iff.mpr (hp_mem x)
  have hint_G : (∫ x, p x ∂μ) ∈ G := by
    rw [← hP_eq]
    exact Submodule.starProjection_apply_mem G _
  have hfst : (WithLp.ofLp (∫ x, p x ∂μ)).1 = ∫ x, v x ∂μ := by
    have h1 : (ContinuousLinearMap.fst ℂ H₁ H₂).comp ofProd (∫ x, p x ∂μ) =
        ∫ x, ((ContinuousLinearMap.fst ℂ H₁ H₂).comp ofProd) (p x) ∂μ :=
      (((ContinuousLinearMap.fst ℂ H₁ H₂).comp ofProd).integral_comp_comm hp_int).symm
    exact h1
  have hsnd : (WithLp.ofLp (∫ x, p x ∂μ)).2 = ∫ x, T ⟨v x, hv_dom x⟩ ∂μ := by
    have h1 : (ContinuousLinearMap.snd ℂ H₁ H₂).comp ofProd (∫ x, p x ∂μ) =
        ∫ x, ((ContinuousLinearMap.snd ℂ H₁ H₂).comp ofProd) (p x) ∂μ :=
      (((ContinuousLinearMap.snd ℂ H₁ H₂).comp ofProd).integral_comp_comm hp_int).symm
    exact h1
  obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff T).mp hint_G
  have hmem_p : (∫ x, v x ∂μ) ∈ T.domain := by rw [← hfst, ← hy1]; exact y.2
  refine ⟨hmem_p, ?_⟩
  have hsub : (⟨∫ x, v x ∂μ, hmem_p⟩ : T.domain) = y := Subtype.ext (hfst.symm.trans hy1.symm)
  rw [hsub, hy2, hsnd]

end HilleTheorem

/-! ### 2. Weighted Total Annihilation Operator `weightedAnnihilate S` -/

section WeightedAnnihilate

variable {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]

/-- Maximal domain of the weighted total annihilation operator `a_S = (S ⊗ 1) 𝔟` associated to a
self-adjoint one-particle weight `S : SelfAdjointOperator ℌ`:
`ψ ∈ D(a_S)` iff there exists `η ∈ HilbertTensor ℌ (FockSpace ℌ)` with
`contractLeft φ η = a(S φ) ψ` for all `φ ∈ D(S)`. -/
def weightedAnnihilateDomain (S : SelfAdjointOperator ℌ) : Submodule ℂ (FockSpace ℌ) where
  carrier := { ψ | ∃ η : HilbertTensor ℌ (FockSpace ℌ),
    ∀ φ : S.toPMap.domain,
      ∃ hψ : ψ ∈ createDomain (S.toPMap φ),
        contractLeft (φ : ℌ) η = annihilate (S.toPMap φ) ⟨ψ, hψ⟩ }
  zero_mem' := ⟨0, fun φ => ⟨(createDomain (S.toPMap φ)).zero_mem, by
    rw [map_zero]
    exact (LinearPMap.map_zero (annihilate (S.toPMap φ))).symm⟩⟩
  add_mem' := by
    rintro ψ₁ ψ₂ ⟨η₁, h₁⟩ ⟨η₂, h₂⟩
    refine ⟨η₁ + η₂, fun φ => ?_⟩
    obtain ⟨hd₁, he₁⟩ := h₁ φ
    obtain ⟨hd₂, he₂⟩ := h₂ φ
    refine ⟨(createDomain (S.toPMap φ)).add_mem hd₁ hd₂, ?_⟩
    rw [map_add, he₁, he₂]
    exact (LinearPMap.map_add (annihilate (S.toPMap φ)) ⟨ψ₁, hd₁⟩ ⟨ψ₂, hd₂⟩).symm
  smul_mem' := by
    rintro c ψ ⟨η, h⟩
    refine ⟨c • η, fun φ => ?_⟩
    obtain ⟨hd, he⟩ := h φ
    refine ⟨(createDomain (S.toPMap φ)).smul_mem c hd, ?_⟩
    rw [map_smul, he]
    exact (LinearPMap.map_smul (annihilate (S.toPMap φ)) c ⟨ψ, hd⟩).symm

/-- Uniqueness of the image vector `η` in `weightedAnnihilateDomain S`. -/
lemma weightedAnnihilate_unique (S : SelfAdjointOperator ℌ) {ψ : FockSpace ℌ}
    {η₁ η₂ : HilbertTensor ℌ (FockSpace ℌ)}
    (h₁ : ∀ φ : S.toPMap.domain, ∃ hψ : ψ ∈ createDomain (S.toPMap φ),
      contractLeft (φ : ℌ) η₁ = annihilate (S.toPMap φ) ⟨ψ, hψ⟩)
    (h₂ : ∀ φ : S.toPMap.domain, ∃ hψ : ψ ∈ createDomain (S.toPMap φ),
      contractLeft (φ : ℌ) η₂ = annihilate (S.toPMap φ) ⟨ψ, hψ⟩) :
    η₁ = η₂ := by
  have hsub : η₁ - η₂ = 0 := by
    refine eq_zero_of_forall_contractLeft_eq_zero S.isSelfAdjoint.dense_domain fun φ => ?_
    obtain ⟨hd₁, he₁⟩ := h₁ φ
    obtain ⟨hd₂, he₂⟩ := h₂ φ
    rw [map_sub, he₁, he₂, sub_self]
  exact sub_eq_zero.mp hsub

/-- Weighted total annihilation operator `a_S : FockSpace ℌ →ₗ.[ℂ] HilbertTensor ℌ (FockSpace ℌ)`. -/
def weightedAnnihilate (S : SelfAdjointOperator ℌ) :
    FockSpace ℌ →ₗ.[ℂ] HilbertTensor ℌ (FockSpace ℌ) where
  domain := weightedAnnihilateDomain S
  toFun :=
    { toFun := fun ψ => Classical.choose ψ.2
      map_add' := fun ψ₁ ψ₂ => by
        refine weightedAnnihilate_unique S (Classical.choose_spec (ψ₁ + ψ₂).2) fun φ => ?_
        obtain ⟨hd₁, he₁⟩ := Classical.choose_spec ψ₁.2 φ
        obtain ⟨hd₂, he₂⟩ := Classical.choose_spec ψ₂.2 φ
        refine ⟨(createDomain (S.toPMap φ)).add_mem hd₁ hd₂, ?_⟩
        rw [map_add, he₁, he₂]
        exact (LinearPMap.map_add (annihilate (S.toPMap φ)) ⟨ψ₁.1, hd₁⟩ ⟨ψ₂.1, hd₂⟩).symm
      map_smul' := fun c ψ => by
        refine weightedAnnihilate_unique S (Classical.choose_spec (c • ψ).2) fun φ => ?_
        obtain ⟨hd, he⟩ := Classical.choose_spec ψ.2 φ
        refine ⟨(createDomain (S.toPMap φ)).smul_mem c hd, ?_⟩
        rw [map_smul, he]
        exact (LinearPMap.map_smul (annihilate (S.toPMap φ)) c ⟨ψ.1, hd⟩).symm }

/-- Characterization of `weightedAnnihilate S` via `contractLeft φ`. -/
lemma weightedAnnihilate_contractLeft (S : SelfAdjointOperator ℌ)
    (ψ : (weightedAnnihilate S).domain) (φ : S.toPMap.domain) :
    ∃ hψ : ψ.1 ∈ createDomain (S.toPMap φ),
      contractLeft (φ : ℌ) (weightedAnnihilate S ψ) = annihilate (S.toPMap φ) ⟨ψ.1, hψ⟩ :=
  Classical.choose_spec ψ.2 φ

/-- Sufficient criterion for membership and evaluation of `weightedAnnihilate S`. -/
lemma weightedAnnihilate_eq_of_contractLeft (S : SelfAdjointOperator ℌ)
    {ψ : FockSpace ℌ} {η : HilbertTensor ℌ (FockSpace ℌ)}
    (h : ∀ φ : S.toPMap.domain, ∃ hψ : ψ ∈ createDomain (S.toPMap φ),
      contractLeft (φ : ℌ) η = annihilate (S.toPMap φ) ⟨ψ, hψ⟩) :
    ∃ hmem : ψ ∈ (weightedAnnihilate S).domain, weightedAnnihilate S ⟨ψ, hmem⟩ = η :=
  ⟨⟨η, h⟩, weightedAnnihilate_unique S (Classical.choose_spec (⟨η, h⟩ : ψ ∈ weightedAnnihilateDomain S)) h⟩

/-- Closedness of `weightedAnnihilate S`. -/
theorem weightedAnnihilate_isClosed (S : SelfAdjointOperator ℌ) :
    (weightedAnnihilate S).IsClosed := by
  rw [LinearPMap.IsClosed, ← isSeqClosed_iff_isClosed]
  intro u p hu hlim
  have h1 : Tendsto (fun k => (u k).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hlim
  have h2 : Tendsto (fun k => (u k).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hlim
  have hcrit : ∀ φ : S.toPMap.domain, ∃ hψ : p.1 ∈ createDomain (S.toPMap φ),
      contractLeft (φ : ℌ) p.2 = annihilate (S.toPMap φ) ⟨p.1, hψ⟩ := by
    intro φ
    have hseq_graph : ∀ k, ((u k).1, contractLeft (φ : ℌ) (u k).2) ∈ (annihilate (S.toPMap φ)).graph := by
      intro k
      obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff (weightedAnnihilate S)).mp (hu k)
      obtain ⟨hcrk, hctrk⟩ := weightedAnnihilate_contractLeft S y φ
      refine (LinearPMap.mem_graph_iff (annihilate (S.toPMap φ))).mpr ⟨⟨y.1, hcrk⟩, hy1, ?_⟩
      rw [← hctrk, hy2]
    have hseq_lim : Tendsto (fun k => ((u k).1, contractLeft (φ : ℌ) (u k).2)) atTop
        (𝓝 (p.1, contractLeft (φ : ℌ) p.2)) :=
      h1.prodMk_nhds (((contractLeft (φ : ℌ)).continuous.tendsto p.2).comp h2)
    have hp_graph : (p.1, contractLeft (φ : ℌ) p.2) ∈ (annihilate (S.toPMap φ)).graph :=
      (isClosed_annihilate (S.toPMap φ)).mem_of_tendsto hseq_lim (Eventually.of_forall hseq_graph)
    obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff (annihilate (S.toPMap φ))).mp hp_graph
    dsimp only at hy1 hy2
    have hmem_p : p.1 ∈ createDomain (S.toPMap φ) := hy1 ▸ y.2
    refine ⟨hmem_p, ?_⟩
    have hsub : (⟨p.1, hmem_p⟩ : (annihilate (S.toPMap φ)).domain) = y := Subtype.ext hy1.symm
    exact hy2.symm.trans (congrArg (annihilate (S.toPMap φ)) hsub.symm)
  obtain ⟨hmem, hEq⟩ := weightedAnnihilate_eq_of_contractLeft S hcrit
  exact (LinearPMap.mem_graph_iff (weightedAnnihilate S)).mpr ⟨⟨p.1, hmem⟩, rfl, hEq⟩

/-- Eigenvalue identity on exponential vectors `f ∈ D(S)`: `a_S (Exp f) = (S f) ⊗̂ Exp f`. -/
theorem weightedAnnihilate_expVec (S : SelfAdjointOperator ℌ) (f : S.toPMap.domain) :
    ∃ hmem : expVec (f : ℌ) ∈ (weightedAnnihilate S).domain,
      weightedAnnihilate S ⟨expVec (f : ℌ), hmem⟩ = tmulHilbert (S.toPMap f) (expVec (f : ℌ)) := by
  refine weightedAnnihilate_eq_of_contractLeft S fun φ => ⟨expVec_mem_createDomain _ _, ?_⟩
  rw [contractLeft_tmulHilbert, annihilate_expVec]
  congr 1
  exact ((isSelfAdjoint_isSymmetric S.isSelfAdjoint) φ f).symm

/-- `weightedAnnihilate S` is densely defined in `FockSpace ℌ`. -/
theorem weightedAnnihilate_isDenselyDefined (S : SelfAdjointOperator ℌ) :
    Dense ((weightedAnnihilate S).domain : Set (FockSpace ℌ)) := by
  rw [dense_iff_closure_eq]
  have hspan_sub : (Submodule.span ℂ (Set.range (expVec (ℌ := ℌ))) : Set (FockSpace ℌ)) ⊆
      closure ((weightedAnnihilate S).domain : Set (FockSpace ℌ)) := by
    have hcl_sub : Submodule.span ℂ (Set.range (expVec (ℌ := ℌ))) ≤
        (weightedAnnihilate S).domain.topologicalClosure := by
      rw [Submodule.span_le]
      rintro _ ⟨g, rfl⟩
      rw [Submodule.topologicalClosure_coe]
      have hmem_cl : g ∈ closure (S.toPMap.domain : Set ℌ) := by
        rw [S.isSelfAdjoint.dense_domain.closure_eq]; trivial
      have himg := image_closure_subset_closure_image continuous_expVec (Set.mem_image_of_mem expVec hmem_cl)
      refine closure_mono ?_ himg
      rintro _ ⟨f, hf, rfl⟩
      exact (weightedAnnihilate_expVec S ⟨f, hf⟩).1
    intro x hx
    have hx' : x ∈ (weightedAnnihilate S).domain.topologicalClosure := hcl_sub hx
    rwa [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hx'
  refine Set.eq_univ_iff_forall.mpr fun ψ => ?_
  have htop : closure (Submodule.span ℂ (Set.range (expVec (ℌ := ℌ))) : Set (FockSpace ℌ)) = Set.univ := by
    have h1 := dense_span_expVec ℌ
    rw [← Submodule.topologicalClosure_coe]
    rw [h1]; rfl
  have h1 : closure (Submodule.span ℂ (Set.range (expVec (ℌ := ℌ))) : Set (FockSpace ℌ)) ⊆
      closure ((weightedAnnihilate S).domain : Set (FockSpace ℌ)) :=
    isClosed_closure.closure_subset_iff.mpr hspan_sub
  exact h1 (by rw [htop]; trivial)

/-- Exact Weyl shift identity on the full domain of `weightedAnnihilate S`:
for every `g ∈ D(S)` and `ψ ∈ D(a_S)`, `W(g) ψ ∈ D(a_S)` and
`a_S (W(g) ψ) = (1 ⊗̂ W(g)) (a_S ψ + (S g) ⊗̂ ψ)`. -/
theorem weightedAnnihilate_weylOp (S : SelfAdjointOperator ℌ) (g : S.toPMap.domain)
    (ψ : (weightedAnnihilate S).domain) :
    ∃ hmem : weylOp (g : ℌ) ψ.1 ∈ (weightedAnnihilate S).domain,
      weightedAnnihilate S ⟨weylOp (g : ℌ) ψ.1, hmem⟩ =
        HilbertTensor.lTensor ℌ (weylOp (g : ℌ)).toLinearIsometry.toContinuousLinearMap
          (weightedAnnihilate S ψ + tmulHilbert (S.toPMap g) ψ.1) := by
  refine weightedAnnihilate_eq_of_contractLeft S fun φ => ?_
  obtain ⟨hψ_cr, hctr⟩ := weightedAnnihilate_contractLeft S ψ φ
  refine ⟨weylOp_mem_createDomain (g : ℌ) (S.toPMap φ) hψ_cr, ?_⟩
  rw [contractLeft_lTensor, map_add, hctr, contractLeft_tmulHilbert,
    annihilate_weylOp (g : ℌ) (S.toPMap φ) ⟨ψ.1, hψ_cr⟩]
  change weylOp (g : ℌ) _ = weylOp (g : ℌ) _
  congr 1
  congr 1
  congr 1
  exact ((isSelfAdjoint_isSymmetric S.isSelfAdjoint) φ g).symm

/-- Exact field-exponential shift identity on the full domain of `weightedAnnihilate S`:
for `t : ℝ` and `h ∈ D(S)`, `e^{i t Φ(h)} ψ ∈ D(a_S)` and
`a_S (e^{i t Φ(h)} ψ) = (1 ⊗̂ e^{i t Φ(h)}) (a_S ψ + (i t) • (S h) ⊗̂ ψ)`. -/
theorem weightedAnnihilate_expField (S : SelfAdjointOperator ℌ) (t : ℝ) (h : S.toPMap.domain)
    (ψ : (weightedAnnihilate S).domain) :
    ∃ hmem : expField t (h : ℌ) ψ.1 ∈ (weightedAnnihilate S).domain,
      weightedAnnihilate S ⟨expField t (h : ℌ) ψ.1, hmem⟩ =
        HilbertTensor.lTensor ℌ (expField t (h : ℌ)).toLinearIsometry.toContinuousLinearMap
          (weightedAnnihilate S ψ + (Complex.I * (t : ℂ)) • tmulHilbert (S.toPMap h) ψ.1) := by
  let g : S.toPMap.domain := (Complex.I * (t : ℂ)) • h
  obtain ⟨hmem, hEq⟩ := weightedAnnihilate_weylOp S g ψ
  have hSg : S.toPMap g = (Complex.I * (t : ℂ)) • S.toPMap h := S.toPMap.map_smul _ h
  refine ⟨hmem, ?_⟩
  change weightedAnnihilate S ⟨weylOp (g : ℌ) ψ.1, hmem⟩ = _
  rw [hEq, hSg]
  congr 2
  change (((Complex.I * (t : ℂ)) • S.toPMap h) ⊗ₜ[ℂ] ψ.1 : HilbertTensor ℌ (FockSpace ℌ)) = _
  rw [← TensorProduct.smul_tmul', Completion.coe_smul]
  rfl

end WeightedAnnihilate

/-! ### 3. Gaussian Mollification, Smooth Cutoffs, and Cylinder Operators -/

section GaussianMollifier

private lemma prod_le_prod_nonneg {ι_f : Type*} {s : Finset ι_f} {f g : ι_f → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfga := hfg a (Finset.mem_insert_self a s)
    have hs_nn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hs_le := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfga hs_le hs_nn (hfa.trans hfga)

private lemma prod_le_one_nonneg {ι_f : Type*} {s : Finset ι_f} {f : ι_f → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 :=
  (prod_le_prod_nonneg hf hf1).trans_eq (by simp)

/-- 1D normalized Gaussian heat kernel `g_ε(x) = (√(2π ε))⁻¹ exp(-x² / (2ε))`. -/
def gaussKernel1D (ε : ℝ) (x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * ε))⁻¹ * Real.exp (-(x ^ 2) / (2 * ε))

/-- `n`-dimensional product Gaussian heat kernel `g_ε(x) = ∏_j g_ε(x_j)` on `Fin n → ℝ`. -/
def gaussKernel (n : ℕ) (ε : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∏ j : Fin n, gaussKernel1D ε (x j)

lemma gaussKernel1D_pos {ε : ℝ} (hε : 0 < ε) (x : ℝ) : 0 < gaussKernel1D ε x := by
  unfold gaussKernel1D
  have h2pi : 0 < 2 * Real.pi * ε := by positivity
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr h2pi)) (Real.exp_pos _)

lemma gaussKernel_pos {n : ℕ} {ε : ℝ} (hε : 0 < ε) (x : Fin n → ℝ) : 0 < gaussKernel n ε x :=
  Finset.prod_pos fun j _ => gaussKernel1D_pos hε (x j)

lemma continuous_gaussKernel1D (ε : ℝ) : Continuous (gaussKernel1D ε) := by
  unfold gaussKernel1D; fun_prop

lemma continuous_gaussKernel (n : ℕ) (ε : ℝ) : Continuous (gaussKernel n ε) :=
  continuous_finsetProd _ fun j _ => (continuous_gaussKernel1D ε).comp (continuous_apply j)

/-- Exact 1D Gaussian Fourier identity via `Hermite1D.integral_cexp_mul_stdGauss1D`:
`(2π)⁻¹ ∫_ℝ exp(i ξ u) exp(-(ε/2) ξ²) dξ = gaussKernel1D ε u`. -/
theorem integral_cexp_mul_gauss1D {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
      ∫ ξ : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (u : ℂ)) *
        (Real.exp (-(ε / 2) * ξ ^ 2) : ℂ) =
      (gaussKernel1D ε u : ℂ) := by
  have hs_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hstd := integral_cexp_mul_stdGauss1D (Complex.I * ((u / Real.sqrt ε : ℝ) : ℂ))
  -- Rewrite `stdGauss1D` integral as Lebesgue integral with `gaussianPDFReal 0 1`
  have hdens : ∫ t : ℝ, Complex.exp (Complex.I * ((u / Real.sqrt ε : ℝ) : ℂ) * (t : ℂ)) ∂stdGauss1D =
      ∫ t : ℝ, (((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((u / Real.sqrt ε : ℝ) : ℂ) * (t : ℂ)) := by
    rw [stdGauss1D, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integral_withDensity_eq_integral_toReal_smul
        (ProbabilityTheory.measurable_gaussianPDF 0 1)
        (Eventually.of_forall fun x => ProbabilityTheory.gaussianPDF_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [ProbabilityTheory.toReal_gaussianPDF, ProbabilityTheory.gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero, Complex.real_smul]
  -- Change of variables `t = √ε * ξ` (`d t = √ε d ξ`)
  have hcov := Measure.integral_comp_mul_left
    (fun t : ℝ => (((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((u / Real.sqrt ε : ℝ) : ℂ) * (t : ℂ))) (Real.sqrt ε)
  have hcov' : ∫ ξ : ℝ, (((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((Real.sqrt ε * ξ) ^ 2) / 2) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((u / Real.sqrt ε : ℝ) : ℂ) * ((Real.sqrt ε * ξ : ℝ) : ℂ)) =
      (((Real.sqrt ε)⁻¹ : ℝ) : ℂ) * Complex.exp ((Complex.I * ((u / Real.sqrt ε : ℝ) : ℂ)) ^ 2 / 2) := by
    have h1 : ∫ t : ℝ, (((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((u / Real.sqrt ε : ℝ) : ℂ) * (t : ℂ)) =
        Complex.exp ((Complex.I * ((u / Real.sqrt ε : ℝ) : ℂ)) ^ 2 / 2) := by
      rw [← hdens, hstd]
    rw [h1, abs_of_pos (inv_pos.mpr hs_pos), Complex.real_smul] at hcov
    exact hcov
  -- Simplify the integrand and exponent
  have hexp_rhs : Complex.exp ((Complex.I * ((u / Real.sqrt ε : ℝ) : ℂ)) ^ 2 / 2) =
      (Real.exp (-(u ^ 2) / (2 * ε)) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    rw [mul_pow, Complex.I_sq, neg_one_mul, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
      ← Complex.ofReal_ofNat, ← Complex.ofReal_div]
    congr 1
    rw [div_pow, Real.sq_sqrt hε.le]
    field_simp [hε.ne']
  have hintegrand : ∀ ξ : ℝ,
      (((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((Real.sqrt ε * ξ) ^ 2) / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((u / Real.sqrt ε : ℝ) : ℂ) * ((Real.sqrt ε * ξ : ℝ) : ℂ)) =
      (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (ξ : ℂ) * (u : ℂ)) * (Real.exp (-(ε / 2) * ξ ^ 2) : ℂ)) := by
    intro ξ
    have hsq : -((Real.sqrt ε * ξ) ^ 2) / 2 = -(ε / 2) * ξ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hε.le]; ring
    have harg : Complex.I * ((u / Real.sqrt ε : ℝ) : ℂ) * ((Real.sqrt ε * ξ : ℝ) : ℂ) =
        Complex.I * (ξ : ℂ) * (u : ℂ) := by
      have hsne : (Real.sqrt ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      push_cast; field_simp [hsne]
    rw [hsq, harg, Complex.ofReal_mul]
    ring
  simp_rw [hintegrand, integral_const_mul] at hcov'
  rw [hexp_rhs] at hcov'
  have hint_val : ∫ ξ : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (u : ℂ)) *
        (Real.exp (-(ε / 2) * ξ ^ 2) : ℂ) =
      ((Real.sqrt (2 * Real.pi) * (Real.sqrt ε)⁻¹ : ℝ) : ℂ) * (Real.exp (-(u ^ 2) / (2 * ε)) : ℂ) := by
    have hmul := congrArg (fun z : ℂ => ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * z) hcov'
    have hcancel : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr Real.two_pi_pos).ne',
        Complex.ofReal_one]
    rw [← mul_assoc, hcancel, one_mul, ← mul_assoc, ← Complex.ofReal_mul] at hmul
    exact hmul
  rw [hint_val]
  unfold gaussKernel1D
  have hcoeff : ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ((Real.sqrt (2 * Real.pi) * (Real.sqrt ε)⁻¹ : ℝ) : ℂ) =
      ((Real.sqrt (2 * Real.pi * ε))⁻¹ : ℂ) := by
    have hreal : (2 * Real.pi)⁻¹ * (Real.sqrt (2 * Real.pi) * (Real.sqrt ε)⁻¹) =
        (Real.sqrt (2 * Real.pi * ε))⁻¹ := by
      rw [Real.sqrt_mul Real.two_pi_pos.le, mul_inv]
      have hs2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
      field_simp [hs2pi_ne, hs_pos.ne']
      exact Real.sq_sqrt Real.two_pi_pos.le
    have hcast := congrArg (fun r : ℝ => (r : ℂ)) hreal
    simpa [Complex.ofReal_mul, Complex.ofReal_inv] using hcast
  rw [← mul_assoc, hcoeff, ← Complex.ofReal_inv, ← Complex.ofReal_mul]

lemma integrable_gaussKernel1D {ε : ℝ} (hε : 0 < ε) : Integrable (gaussKernel1D ε) volume := by
  have h1 : Integrable (fun x : ℝ => Real.exp (-(2 * ε)⁻¹ * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by positivity)
  have h2 := h1.const_mul (Real.sqrt (2 * Real.pi * ε))⁻¹
  refine h2.congr (Eventually.of_forall fun x => ?_)
  dsimp only
  unfold gaussKernel1D
  congr 2; ring

lemma integral_gaussKernel1D {ε : ℝ} (hε : 0 < ε) : ∫ x : ℝ, gaussKernel1D ε x = 1 := by
  unfold gaussKernel1D
  rw [integral_const_mul]
  have heq : (fun x : ℝ => Real.exp (-(x ^ 2) / (2 * ε))) =
      fun x : ℝ => Real.exp (-(2 * ε)⁻¹ * x ^ 2) := funext fun x => by congr 1; ring
  rw [heq, integral_gaussian (2 * ε)⁻¹]
  have h1 : Real.pi / (2 * ε)⁻¹ = 2 * Real.pi * ε := by field_simp [hε.ne']
  rw [h1, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * ε)).ne']

lemma integrable_gaussKernel (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (gaussKernel n ε) volume :=
  Integrable.fin_nat_prod (μ := fun _ : Fin n => (volume : Measure ℝ)) fun _ =>
    integrable_gaussKernel1D hε

lemma integral_gaussKernel (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∫ x : Fin n → ℝ, gaussKernel n ε x = 1 := by
  unfold gaussKernel
  rw [integral_fin_nat_prod_volume_eq_prod]
  simp [integral_gaussKernel1D hε]

/-- Exact `n`-dimensional Gaussian Fourier identity on `Fin n → ℝ`:
`(2π)^{-n} ∫ exp(i ∑_j ξ_j u_j) (∏_j exp(-(ε/2) ξ_j²)) dξ = gaussKernel n ε u`. -/
theorem integral_cexp_mul_gauss {n : ℕ} {ε : ℝ} (hε : 0 < ε) (u : Fin n → ℝ) :
    (((2 * Real.pi) ^ n : ℝ)⁻¹ : ℂ) *
      ∫ ξ : Fin n → ℝ, Complex.exp (Complex.I * ∑ j : Fin n, (ξ j : ℂ) * (u j : ℂ)) *
        ((∏ j : Fin n, Real.exp (-(ε / 2) * (ξ j) ^ 2) : ℝ) : ℂ) =
      (gaussKernel n ε u : ℂ) := by
  have hprod : (fun ξ : Fin n → ℝ =>
      Complex.exp (Complex.I * ∑ j : Fin n, (ξ j : ℂ) * (u j : ℂ)) *
        ((∏ j : Fin n, Real.exp (-(ε / 2) * (ξ j) ^ 2) : ℝ) : ℂ)) =
      fun ξ => ∏ j : Fin n, Complex.exp (Complex.I * (ξ j : ℂ) * (u j : ℂ)) *
        (Real.exp (-(ε / 2) * (ξ j) ^ 2) : ℂ) := by
    ext ξ
    rw [Finset.mul_sum, Complex.exp_sum, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => by ring_nf
  rw [hprod, integral_fin_nat_prod_volume_eq_prod
    (f := fun j (t : ℝ) => Complex.exp (Complex.I * (t : ℂ) * (u j : ℂ)) * (Real.exp (-(ε / 2) * t ^ 2) : ℂ))]
  have hpow : (((2 * Real.pi) ^ n : ℝ)⁻¹ : ℂ) = ∏ _j : Fin n, ((2 * Real.pi : ℝ)⁻¹ : ℂ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Complex.ofReal_pow, inv_pow]
  rw [hpow, ← Finset.prod_mul_distrib]
  unfold gaussKernel
  rw [Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun j _ => integral_cexp_mul_gauss1D hε (u j)

/-- Gaussian mollification `G * g_ε` on `Fin n → ℝ`. -/
def gaussMollify {n : ℕ} (ε : ℝ) (G : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∫ y : Fin n → ℝ, G (x - y) * gaussKernel n ε y

lemma gaussMollify_eq_sub_right {n : ℕ} (ε : ℝ) (G : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    gaussMollify ε G x = ∫ z : Fin n → ℝ, G z * gaussKernel n ε (x - z) := by
  unfold gaussMollify
  have h := integral_sub_left_eq_self (μ := (volume : Measure (Fin n → ℝ)))
    (fun z : Fin n → ℝ => G z * gaussKernel n ε (x - z)) x
  have hfun : (fun y : Fin n → ℝ => G (x - y) * gaussKernel n ε (x - (x - y))) =
      fun y : Fin n → ℝ => G (x - y) * gaussKernel n ε y :=
    funext fun y => by congr 2; abel
  rwa [hfun] at h

/-- Integrability of `ξ ↦ (1 + ∑_j |ξ_j|) * ∏_j exp(-(ε/2) ξ_j²)` on `Fin n → ℝ`. -/
lemma integrable_weight_mul_gaussFreq (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun ξ : Fin n → ℝ =>
      (1 + ∑ j : Fin n, |ξ j|) * ∏ k : Fin n, Real.exp (-(ε / 2) * (ξ k) ^ 2)) volume := by
  have h0 : Integrable (fun t : ℝ => Real.exp (-(ε / 2) * t ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by positivity)
  have h1 : Integrable (fun t : ℝ => |t| * Real.exp (-(ε / 2) * t ^ 2)) volume := by
    have hsq : Integrable (fun t : ℝ => Real.exp (-(ε / 4) * t ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by positivity)
    have hC : ∃ C : ℝ, ∀ t : ℝ, |t| * Real.exp (-(ε / 4) * t ^ 2) ≤ C := by
      refine ⟨Real.sqrt (2 / ε), fun t => ?_⟩
      have harg : 0 ≤ (ε / 4) * t ^ 2 := by positivity
      have hexp : 1 + (ε / 4) * t ^ 2 ≤ Real.exp ((ε / 4) * t ^ 2) := by
        linarith [Real.add_one_le_exp ((ε / 4) * t ^ 2)]
      have hpos : 0 < Real.exp ((ε / 4) * t ^ 2) := Real.exp_pos _
      rw [show -(ε / 4) * t ^ 2 = -((ε / 4) * t ^ 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_le_iff₀ hpos]
      have htsq : |t| ≤ Real.sqrt (2 / ε) * (1 + (ε / 4) * t ^ 2) := by
        have h2 : 0 ≤ (Real.sqrt (ε / 2) * |t| - 1) ^ 2 := sq_nonneg _
        have hsq_eq : (Real.sqrt (ε / 2) * |t|) ^ 2 = (ε / 2) * t ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]
        have hlin : 2 * Real.sqrt (ε / 2) * |t| ≤ 1 + (ε / 2) * t ^ 2 := by nlinarith
        have hinv : Real.sqrt (2 / ε) * Real.sqrt (ε / 2) = 1 := by
          rw [← Real.sqrt_mul (by positivity), show (2 / ε) * (ε / 2) = 1 by field_simp [hε.ne'],
            Real.sqrt_one]
        have hmul := mul_le_mul_of_nonneg_left hlin (Real.sqrt_nonneg (2 / ε))
        have hL : Real.sqrt (2 / ε) * (2 * Real.sqrt (ε / 2) * |t|) = 2 * |t| := by
          calc Real.sqrt (2 / ε) * (2 * Real.sqrt (ε / 2) * |t|)
              = 2 * (Real.sqrt (2 / ε) * Real.sqrt (ε / 2)) * |t| := by ring
            _ = 2 * 1 * |t| := by rw [hinv]
            _ = 2 * |t| := by ring
        rw [hL] at hmul
        nlinarith [Real.sqrt_nonneg (2 / ε)]
      exact htsq.trans (mul_le_mul_of_nonneg_left hexp (Real.sqrt_nonneg _))
    obtain ⟨C, hC⟩ := hC
    refine (hsq.const_mul (max C 0)).mono' (by fun_prop) (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))]
    have hsplit : Real.exp (-(ε / 2) * t ^ 2) =
        Real.exp (-(ε / 4) * t ^ 2) * Real.exp (-(ε / 4) * t ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((hC t).trans (le_max_left C 0)) (Real.exp_nonneg _)
  have hbase : Integrable (fun ξ : Fin n → ℝ => ∏ k : Fin n, Real.exp (-(ε / 2) * (ξ k) ^ 2)) volume :=
    Integrable.fin_nat_prod (μ := fun _ : Fin n => (volume : Measure ℝ)) fun _ => h0
  have hterm : ∀ j : Fin n, Integrable (fun ξ : Fin n → ℝ =>
      |ξ j| * ∏ k : Fin n, Real.exp (-(ε / 2) * (ξ k) ^ 2)) volume := by
    intro j
    classical
    let f : Fin n → ℝ → ℝ := fun k t =>
      if k = j then |t| * Real.exp (-(ε / 2) * t ^ 2) else Real.exp (-(ε / 2) * t ^ 2)
    have heq : (fun ξ : Fin n → ℝ => |ξ j| * ∏ k : Fin n, Real.exp (-(ε / 2) * (ξ k) ^ 2)) =
        fun ξ => ∏ k : Fin n, f k (ξ k) := by
      ext ξ
      rw [← Finset.mul_prod_erase Finset.univ (fun k => f k (ξ k)) (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ (fun k => Real.exp (-(ε / 2) * (ξ k) ^ 2))
          (Finset.mem_univ j)]
      have hf1 : f j (ξ j) = |ξ j| * Real.exp (-(ε / 2) * (ξ j) ^ 2) := by simp [f]
      have hf2 : ∏ k ∈ Finset.univ.erase j, f k (ξ k) =
          ∏ k ∈ Finset.univ.erase j, Real.exp (-(ε / 2) * (ξ k) ^ 2) :=
        Finset.prod_congr rfl fun k hk => by simp [f, Finset.ne_of_mem_erase hk]
      rw [hf1, hf2]; ring
    rw [heq]
    refine Integrable.fin_nat_prod (μ := fun _ : Fin n => (volume : Measure ℝ)) fun k => ?_
    by_cases hkj : k = j
    · subst hkj; simpa [f] using h1
    · simpa [f, hkj] using h0
  have hsum := integrable_finsetSum Finset.univ fun j _ => hterm j
  refine (hbase.add hsum).congr (Eventually.of_forall fun ξ => ?_)
  simp [add_mul, Finset.sum_mul]

/-- Gaussian-damped Fourier amplitude of `G : (Fin n → ℝ) → ℝ`:
`φ_ε(ξ) = (2π)^{-n} (∏_k e^{-(ε/2) ξ_k²}) ∫ G(z) e^{-i ξ · z} dz`. -/
def gaussFourierCoeff {n : ℕ} (ε : ℝ) (G : (Fin n → ℝ) → ℝ) (ξ : Fin n → ℝ) : ℂ :=
  (((2 * Real.pi) ^ n : ℝ)⁻¹ : ℂ) *
    ((∏ k : Fin n, Real.exp (-(ε / 2) * (ξ k) ^ 2) : ℝ) : ℂ) *
    ∫ z : Fin n → ℝ, (G z : ℂ) *
      Complex.exp (-Complex.I * ∑ j : Fin n, (ξ j : ℂ) * (z j : ℂ))

/-- Exact Fourier representation of `gaussMollify ε G` for integrable `G : (Fin n → ℝ) → ℝ`,
together with `(1 + ∑ |ξ_j|)`-integrability of the Fourier amplitude `gaussFourierCoeff ε G`. -/
theorem gaussMollify_fourier {n : ℕ} {ε : ℝ} (hε : 0 < ε) {G : (Fin n → ℝ) → ℝ}
    (hG : Integrable G volume) :
    Continuous (gaussFourierCoeff ε G) ∧
      Integrable (fun ξ => (1 + ∑ j : Fin n, |ξ j|) * ‖gaussFourierCoeff ε G ξ‖) volume ∧
      ∀ x : Fin n → ℝ,
        (gaussMollify ε G x : ℂ) =
          ∫ ξ : Fin n → ℝ, gaussFourierCoeff ε G ξ *
            Complex.exp (Complex.I * ∑ j : Fin n, (ξ j : ℂ) * (x j : ℂ)) := by
  let φ : (Fin n → ℝ) → ℂ := gaussFourierCoeff ε G
  set M_G : ℝ := ∫ z : Fin n → ℝ, ‖G z‖
  have hM_nn : 0 ≤ M_G := integral_nonneg fun _ => norm_nonneg _
  have hφ_bd : ∀ ξ : Fin n → ℝ, ‖φ ξ‖ ≤
      ((2 * Real.pi) ^ n)⁻¹ * M_G * ∏ k : Fin n, Real.exp (-(ε / 2) * (ξ k) ^ 2) := by
    intro ξ
    have hint_le : ‖∫ z : Fin n → ℝ, (G z : ℂ) *
        Complex.exp (-Complex.I * ∑ j : Fin n, (ξ j : ℂ) * (z j : ℂ))‖ ≤ M_G := by
      refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun z => ?_)))
      dsimp only
      rw [norm_mul, Complex.norm_real, Complex.norm_exp]
      have hre : (-Complex.I * ∑ j : Fin n, (ξ j : ℂ) * (z j : ℂ)).re = 0 := by
        have hsum : ∑ j : Fin n, (ξ j : ℂ) * (z j : ℂ) = ((∑ j : Fin n, ξ j * z j : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hsum]; simp [Complex.mul_re]
      rw [hre, Real.exp_zero, mul_one]
    dsimp only [φ, gaussFourierCoeff]
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)]
    calc ((2 * Real.pi) ^ n)⁻¹ * (∏ k : Fin n, Real.exp (-(ε / 2) * (ξ k) ^ 2)) *
          ‖∫ z : Fin n → ℝ, (G z : ℂ) *
            Complex.exp (-Complex.I * ∑ j : Fin n, (ξ j : ℂ) * (z j : ℂ))‖
        ≤ ((2 * Real.pi) ^ n)⁻¹ * (∏ k : Fin n, Real.exp (-(ε / 2) * (ξ k) ^ 2)) * M_G :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = ((2 * Real.pi) ^ n)⁻¹ * M_G * ∏ k : Fin n, Real.exp (-(ε / 2) * (ξ k) ^ 2) := by ring
  have hφ_cont : Continuous φ := by
    have hcont_int : Continuous (fun ξ : Fin n → ℝ =>
        ∫ z : Fin n → ℝ, (G z : ℂ) *
          Complex.exp (-Complex.I * ∑ j : Fin n, (ξ j : ℂ) * (z j : ℂ))) := by
      refine continuous_of_dominated (bound := fun z => ‖G z‖)
        (fun ξ => (Complex.continuous_ofReal.comp_aestronglyMeasurable hG.aestronglyMeasurable).mul
          (Complex.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun j _ =>
            continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply j))))).aestronglyMeasurable)
        (fun ξ => Eventually.of_forall fun z => by
          rw [norm_mul, Complex.norm_real, Complex.norm_exp]
          have hsum : ∑ j : Fin n, (ξ j : ℂ) * (z j : ℂ) = ((∑ j : Fin n, ξ j * z j : ℝ) : ℂ) := by
            push_cast; rfl
          rw [hsum]; simp [Complex.mul_re])
        hG.norm
        (Eventually.of_forall fun z =>
          continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
            (continuous_finsetSum _ fun j _ =>
              (Complex.continuous_ofReal.comp (continuous_apply j)).mul continuous_const))))
    dsimp only [φ, gaussFourierCoeff]
    exact (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_finsetProd _ fun k _ => by fun_prop))).mul hcont_int
  refine ⟨hφ_cont, ?_, ?_⟩
  · have hdom := (integrable_weight_mul_gaussFreq n hε).const_mul (((2 * Real.pi) ^ n)⁻¹ * M_G)
    have hmeas_wt : AEStronglyMeasurable (fun ξ : Fin n → ℝ => (1 + ∑ j : Fin n, |ξ j|) * ‖φ ξ‖) volume :=
      ((continuous_const.add (continuous_finsetSum _ fun j _ =>
        continuous_abs.comp (continuous_apply j))).mul hφ_cont.norm).aestronglyMeasurable
    refine hdom.mono' hmeas_wt (Eventually.of_forall fun ξ => ?_)
    have hnn : 0 ≤ (1 + ∑ j : Fin n, |ξ j|) * ‖φ ξ‖ :=
      mul_nonneg (by positivity) (norm_nonneg _)
    rw [Real.norm_of_nonneg hnn]
    calc (1 + ∑ j : Fin n, |ξ j|) * ‖φ ξ‖
        ≤ (1 + ∑ j : Fin n, |ξ j|) *
            (((2 * Real.pi) ^ n)⁻¹ * M_G * ∏ k : Fin n, Real.exp (-(ε / 2) * (ξ k) ^ 2)) :=
          mul_le_mul_of_nonneg_left (hφ_bd ξ) (by positivity)
      _ = (((2 * Real.pi) ^ n)⁻¹ * M_G) *
            ((1 + ∑ j : Fin n, |ξ j|) * ∏ k : Fin n, Real.exp (-(ε / 2) * (ξ k) ^ 2)) := by ring
  · intro x
    have hint_conv : Integrable (fun z : Fin n → ℝ => G z * gaussKernel n ε (x - z)) volume := by
      have hker_bd : ∀ z : Fin n → ℝ, ‖gaussKernel n ε (x - z)‖ ≤
          ((Real.sqrt (2 * Real.pi * ε))⁻¹) ^ n := fun z => by
        rw [Real.norm_of_nonneg (gaussKernel_pos hε _).le]
        unfold gaussKernel gaussKernel1D
        calc ∏ j : Fin n, (Real.sqrt (2 * Real.pi * ε))⁻¹ * Real.exp (-((x - z) j) ^ 2 / (2 * ε))
            ≤ ∏ _j : Fin n, (Real.sqrt (2 * Real.pi * ε))⁻¹ := by
              refine prod_le_prod_nonneg (fun j _ => by positivity) fun j _ => ?_
              have hexp : Real.exp (-((x - z) j) ^ 2 / (2 * ε)) ≤ 1 :=
                Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
                  (by positivity))
              exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (mul_one _)
          _ = ((Real.sqrt (2 * Real.pi * ε))⁻¹) ^ n := by simp
      refine (hG.norm.const_mul (((Real.sqrt (2 * Real.pi * ε))⁻¹) ^ n)).mono'
        (hG.aestronglyMeasurable.mul
          ((continuous_gaussKernel n ε).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (Eventually.of_forall fun z => by
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hker_bd z) (norm_nonneg _))
    rw [gaussMollify_eq_sub_right]
    change Complex.ofRealCLM (∫ z : Fin n → ℝ, G z * gaussKernel n ε (x - z)) = _
    rw [← Complex.ofRealCLM.integral_comp_comm hint_conv]
    change ∫ z : Fin n → ℝ, ((G z * gaussKernel n ε (x - z) : ℝ) : ℂ) = _
    have hsubst : ∫ z : Fin n → ℝ, ((G z * gaussKernel n ε (x - z) : ℝ) : ℂ) =
        ∫ z : Fin n → ℝ, (G z : ℂ) *
          ((((2 * Real.pi) ^ n : ℝ)⁻¹ : ℂ) *
            ∫ ξ : Fin n → ℝ, Complex.exp (Complex.I * ∑ j : Fin n, (ξ j : ℂ) * ((x - z) j : ℂ)) *
              ((∏ k : Fin n, Real.exp (-(ε / 2) * (ξ k) ^ 2) : ℝ) : ℂ)) :=
      integral_congr_ae (Eventually.of_forall fun z => by
        dsimp only
        rw [Complex.ofReal_mul, ← integral_cexp_mul_gauss hε (x - z)])
    rw [hsubst]
    -- Fubini on `z` and `ξ`
    let F_prod : (Fin n → ℝ) × (Fin n → ℝ) → ℂ := fun p =>
      (((2 * Real.pi) ^ n : ℝ)⁻¹ : ℂ) * (G p.1 : ℂ) *
        Complex.exp (Complex.I * ∑ j : Fin n, (p.2 j : ℂ) * ((x j - p.1 j : ℝ) : ℂ)) *
        ((∏ k : Fin n, Real.exp (-(ε / 2) * (p.2 k) ^ 2) : ℝ) : ℂ)
    have hF_int : Integrable F_prod (volume.prod volume) := by
      have hgauss_int : Integrable (fun ξ : Fin n → ℝ =>
          ((2 * Real.pi) ^ n)⁻¹ * ∏ k : Fin n, Real.exp (-(ε / 2) * (ξ k) ^ 2)) volume :=
        (Integrable.fin_nat_prod (μ := fun _ : Fin n => (volume : Measure ℝ)) fun _ =>
          integrable_exp_neg_mul_sq (by positivity)).const_mul _
      have hprod_int := hG.norm.mul_prod hgauss_int
      have hmeas_F : AEStronglyMeasurable F_prod (volume.prod volume) := by
        have hG1 : AEStronglyMeasurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => (G p.1 : ℂ))
            (volume.prod volume) :=
          (Complex.continuous_ofReal.comp_aestronglyMeasurable hG.aestronglyMeasurable).comp_fst
        have hrest : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
            (((2 * Real.pi) ^ n : ℝ)⁻¹ : ℂ) *
              Complex.exp (Complex.I * ∑ j : Fin n, (p.2 j : ℂ) * ((x j - p.1 j : ℝ) : ℂ)) *
              ((∏ k : Fin n, Real.exp (-(ε / 2) * (p.2 k) ^ 2) : ℝ) : ℂ)) :=
          (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
            (continuous_finsetSum _ fun j _ =>
              (Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_snd)).mul
                (Complex.continuous_ofReal.comp (continuous_const.sub ((continuous_apply j).comp continuous_fst))))))).mul
            (Complex.continuous_ofReal.comp (continuous_finsetProd _ fun k _ => by fun_prop))
        refine (hG1.mul hrest.aestronglyMeasurable).congr (Eventually.of_forall fun p => ?_)
        change (G p.1 : ℂ) * _ = _
        dsimp only [F_prod]; ring
      refine hprod_int.mono' hmeas_F (Eventually.of_forall fun p => ?_)
      dsimp only [F_prod]
      rw [norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _), Complex.norm_exp]
      have hsum : ∑ j : Fin n, (p.2 j : ℂ) * ((x j - p.1 j : ℝ) : ℂ) =
          ((∑ j : Fin n, p.2 j * (x j - p.1 j) : ℝ) : ℂ) := by push_cast; rfl
      rw [hsum]
      simp only [Complex.I_mul_re, Complex.ofReal_im, neg_zero, Real.exp_zero, mul_one]
      have hring : ((2 * Real.pi) ^ n)⁻¹ * ‖G p.1‖ * ∏ k : Fin n, Real.exp (-(ε / 2) * (p.2 k) ^ 2) =
          ‖G p.1‖ * (((2 * Real.pi) ^ n)⁻¹ * ∏ k : Fin n, Real.exp (-(ε / 2) * (p.2 k) ^ 2)) := by
        ring
      exact le_of_eq hring
    have hL : ∫ z : Fin n → ℝ, (G z : ℂ) *
        ((((2 * Real.pi) ^ n : ℝ)⁻¹ : ℂ) *
          ∫ ξ : Fin n → ℝ, Complex.exp (Complex.I * ∑ j : Fin n, (ξ j : ℂ) * ((x - z) j : ℂ)) *
            ((∏ k : Fin n, Real.exp (-(ε / 2) * (ξ k) ^ 2) : ℝ) : ℂ)) =
        ∫ z : Fin n → ℝ, ∫ ξ : Fin n → ℝ, F_prod (z, ξ) := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [← mul_assoc, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only [F_prod, Pi.sub_apply]
      ring
    have hR : ∫ ξ : Fin n → ℝ, ∫ z : Fin n → ℝ, F_prod (z, ξ) =
        ∫ ξ : Fin n → ℝ, φ ξ * Complex.exp (Complex.I * ∑ j : Fin n, (ξ j : ℂ) * (x j : ℂ)) := by
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only [φ, gaussFourierCoeff]
      rw [mul_assoc, ← integral_mul_const, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only [F_prod]
      have hexp : Complex.exp (Complex.I * ∑ j : Fin n, (ξ j : ℂ) * ((x j - z j : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * ∑ j : Fin n, (ξ j : ℂ) * (z j : ℂ)) *
            Complex.exp (Complex.I * ∑ j : Fin n, (ξ j : ℂ) * (x j : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        have hsub : ∑ j : Fin n, (ξ j : ℂ) * ((x j - z j : ℝ) : ℂ) =
            (∑ j : Fin n, (ξ j : ℂ) * (x j : ℂ)) - ∑ j : Fin n, (ξ j : ℂ) * (z j : ℂ) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by push_cast; ring
        rw [hsub]; ring
      rw [hexp]; ring
    rw [hL, integral_integral_swap hF_int, hR]

/-- Smooth 1D compact bump function `bump1D t = smoothTransition(2 - t) * smoothTransition(2 + t)`,
equal to `1` on `[-1, 1]` and `0` outside `(-2, 2)`. -/
def bump1D (t : ℝ) : ℝ :=
  Real.smoothTransition (2 - t) * Real.smoothTransition (2 + t)

lemma bump1D_nonneg (t : ℝ) : 0 ≤ bump1D t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma bump1D_le_one (t : ℝ) : bump1D t ≤ 1 := by
  calc bump1D t ≤ 1 * 1 :=
      mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
        (Real.smoothTransition.nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma bump1D_eq_one_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) : bump1D t = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.mp ht
  unfold bump1D
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

lemma bump1D_eq_zero_of_two_le_abs {t : ℝ} (ht : 2 ≤ |t|) : bump1D t = 0 := by
  unfold bump1D
  rcases le_abs.mp ht with h1 | h2
  · rw [Real.smoothTransition.zero_of_nonpos (x := 2 - t) (by linarith), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (x := 2 + t) (by linarith), mul_zero]

lemma contDiff_bump1D : ContDiff ℝ 1 bump1D :=
  ((Real.smoothTransition.contDiff (n := 1)).comp (contDiff_const.sub contDiff_id)).mul
    ((Real.smoothTransition.contDiff (n := 1)).comp (contDiff_const.add contDiff_id))

lemma exists_bound_deriv_bump1D : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |deriv bump1D t| ≤ M := by
  have hcont : Continuous (deriv bump1D) := contDiff_bump1D.continuous_deriv (by norm_num)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.continuousOn (s := Set.Icc (-3) 3))
  refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : |t| ≤ 3
  · have hM' : |deriv bump1D t| ≤ M := by simpa [Real.norm_eq_abs] using hM t (abs_le.mp ht)
    exact hM'.trans (le_max_left _ _)
  · have h0 : deriv bump1D t = 0 := by
      have hnbd : bump1D =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        have hopen : IsOpen {s : ℝ | 2 < |s|} := isOpen_lt continuous_const continuous_abs
        have hmem : t ∈ {s : ℝ | 2 < |s|} := by
          change 2 < |t|
          have : 3 < |t| := not_le.mp ht; linarith
        filter_upwards [hopen.mem_nhds hmem] with s hs
        exact bump1D_eq_zero_of_two_le_abs hs.le
      rw [hnbd.deriv_eq, deriv_const]
    rw [h0, abs_zero]; exact le_max_right _ _

/-- `n`-dimensional smooth compact cutoff `bumpFin n R x = ∏_j bump1D (x_j / R)`. -/
def bumpFin (n : ℕ) (R : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∏ j : Fin n, bump1D (x j / R)

lemma bumpFin_nonneg (n : ℕ) (R : ℝ) (x : Fin n → ℝ) : 0 ≤ bumpFin n R x :=
  Finset.prod_nonneg fun _ _ => bump1D_nonneg _

lemma bumpFin_le_one (n : ℕ) (R : ℝ) (x : Fin n → ℝ) : bumpFin n R x ≤ 1 := by
  unfold bumpFin
  exact prod_le_one_nonneg (fun _ _ => bump1D_nonneg _) (fun _ _ => bump1D_le_one _)

lemma continuous_bumpFin (n : ℕ) (R : ℝ) : Continuous (bumpFin n R) :=
  continuous_finsetProd _ fun j _ =>
    contDiff_bump1D.continuous.comp ((continuous_apply (ι := Fin n) (A := fun _ => ℝ) j).div_const R)

lemma contDiff_bumpFin (n : ℕ) (R : ℝ) : ContDiff ℝ 1 (bumpFin n R) := by
  have hprod : ∀ s : Finset (Fin n),
      ContDiff ℝ 1 (fun x : Fin n → ℝ => ∏ j ∈ s, bump1D (x j / R)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simpa using (contDiff_const (c := (1 : ℝ)))
    | insert a s ha ih =>
      have hrew : (fun x : Fin n → ℝ => ∏ j ∈ insert a s, bump1D (x j / R)) =
          fun x => bump1D (x a / R) * ∏ j ∈ s, bump1D (x j / R) :=
        funext fun x => Finset.prod_insert ha
      rw [hrew]
      exact (contDiff_bump1D.comp ((contDiff_apply ℝ (fun _ : Fin n => ℝ) a).div_const R)).mul ih
  exact hprod Finset.univ

lemma hasCompactSupport_bumpFin (n : ℕ) {R : ℝ} (hR : 0 < R) : HasCompactSupport (bumpFin n R) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_univ_pi fun _ : Fin n => isCompact_Icc (a := -(2 * R)) (b := 2 * R)) ?_
  intro x hx j _
  have hne : bump1D (x j / R) ≠ 0 := fun h0 => by
    apply hx; unfold bumpFin
    exact Finset.prod_eq_zero (Finset.mem_univ j) h0
  have hlt : |x j / R| < 2 := by
    by_contra hge
    exact hne (bump1D_eq_zero_of_two_le_abs (not_lt.mp hge))
  rw [abs_div, abs_of_pos hR, div_lt_iff₀ hR] at hlt
  exact abs_le.mp hlt.le

/-- `C_b^1(ℝ^n)` regularity predicate for cylinder functions `F : (Fin n → ℝ) → ℝ`:
bounded, continuous, everywhere Fréchet differentiable with continuous bounded partial derivatives
`∂_j F x := fderiv ℝ F x (Pi.single j 1)`. -/
structure IsCb1 {n : ℕ} (F : (Fin n → ℝ) → ℝ) : Prop where
  contDiff : ContDiff ℝ 1 F
  bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Fin n → ℝ, |F x| ≤ M
  grad_bdd : ∃ M' : ℝ, 0 ≤ M' ∧ ∀ (x : Fin n → ℝ) (j : Fin n),
    |fderiv ℝ F x (Pi.single j 1)| ≤ M'

/-- Coordinate partial derivative `∂_j F(x) = fderiv ℝ F x (Pi.single j 1)`. -/
def partialDeriv {n : ℕ} (F : (Fin n → ℝ) → ℝ) (j : Fin n) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ F x (Pi.single j 1)

lemma IsCb1.hasDerivAt_coord {n : ℕ} {F : (Fin n → ℝ) → ℝ} (hF : IsCb1 F) (x : Fin n → ℝ)
    (j : Fin n) :
    HasDerivAt (fun t : ℝ => F (x + t • Pi.single j 1)) (partialDeriv F j x) 0 := by
  have hfd : HasFDerivAt F (fderiv ℝ F x) x :=
    (hF.contDiff.differentiable (by norm_num) x).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => x + t • (Pi.single j (1 : ℝ) : Fin n → ℝ))
      (Pi.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add x
  have hfd0 : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • (Pi.single j (1 : ℝ) : Fin n → ℝ)) := by
    simpa using hfd
  exact hfd0.comp_hasDerivAt 0 hline

lemma IsCb1.hasDerivAt_coord_at {n : ℕ} {F : (Fin n → ℝ) → ℝ} (hF : IsCb1 F) (x : Fin n → ℝ)
    (j : Fin n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => F (x + s • Pi.single j 1))
      (partialDeriv F j (x + t • Pi.single j 1)) t := by
  have hfd : HasFDerivAt F (fderiv ℝ F (x + t • Pi.single j 1)) (x + t • Pi.single j 1) :=
    (hF.contDiff.differentiable (by norm_num) _).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => x + s • (Pi.single j (1 : ℝ) : Fin n → ℝ))
      (Pi.single j 1) t := by
    simpa using ((hasDerivAt_id t).smul_const (Pi.single j (1 : ℝ))).const_add x
  exact hfd.comp_hasDerivAt t hline

lemma IsCb1.continuous_partialDeriv {n : ℕ} {F : (Fin n → ℝ) → ℝ} (hF : IsCb1 F) (j : Fin n) :
    Continuous (partialDeriv F j) :=
  (hF.contDiff.continuous_fderiv (by norm_num)).clm_apply continuous_const

/-- Exact partial derivative of `gaussMollify ε G` on compactly supported `C_b^1` functions `G`,
matching the `i ξ_j`-weighted Fourier representation! -/
theorem gaussMollify_partialDeriv_fourier {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {G : (Fin n → ℝ) → ℝ} (hG : IsCb1 G) (hGc : HasCompactSupport G) (j : Fin n) :
    ∀ x : Fin n → ℝ,
      (gaussMollify ε (partialDeriv G j) x : ℂ) =
        ∫ ξ : Fin n → ℝ, ((Complex.I * (ξ j : ℂ)) * gaussFourierCoeff ε G ξ) *
          Complex.exp (Complex.I * ∑ k : Fin n, (ξ k : ℂ) * (x k : ℂ)) := by
  intro x
  let φ : (Fin n → ℝ) → ℂ := gaussFourierCoeff ε G
  have hG_int : Integrable G volume := hG.contDiff.continuous.integrable_of_hasCompactSupport hGc
  obtain ⟨hφ_cont, hφ_wt, hfourier⟩ := gaussMollify_fourier hε hG_int
  obtain ⟨M', hM'_nn, hM'⟩ := hG.grad_bdd
  -- Derivative of `t ↦ gaussMollify ε G (x + t • e_j)` via the convolution formula
  have hderiv1 : HasDerivAt (fun t : ℝ => (gaussMollify ε G (x + t • Pi.single j 1) : ℂ))
      (gaussMollify ε (partialDeriv G j) x : ℂ) 0 := by
    have hreal : HasDerivAt (fun t : ℝ => gaussMollify ε G (x + t • Pi.single j 1))
        (gaussMollify ε (partialDeriv G j) x) 0 := by
      let e_j : Fin n → ℝ := Pi.single j 1
      have hm_F : ∀ t : ℝ, AEStronglyMeasurable
          (fun y : Fin n → ℝ => G (x + t • e_j - y) * gaussKernel n ε y) volume := fun t =>
        ((hG.contDiff.continuous.comp (continuous_const.sub continuous_id)).mul
          (continuous_gaussKernel n ε)).aestronglyMeasurable
      have hint_F0 : Integrable
          (fun y : Fin n → ℝ => G (x + (0 : ℝ) • e_j - y) * gaussKernel n ε y) volume := by
        obtain ⟨M, _, hM⟩ := hG.bdd
        refine ((integrable_gaussKernel n hε).const_mul M).mono' (hm_F 0)
          (Eventually.of_forall fun y => by
            rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (gaussKernel_pos hε y).le]
            exact mul_le_mul_of_nonneg_right (hM _) (gaussKernel_pos hε y).le)
      have hm_F'0 : AEStronglyMeasurable
          (fun y : Fin n → ℝ => partialDeriv G j (x + (0 : ℝ) • e_j - y) * gaussKernel n ε y)
          volume :=
        (((hG.continuous_partialDeriv j).comp (continuous_const.sub continuous_id)).mul
          (continuous_gaussKernel n ε)).aestronglyMeasurable
      have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := (0 : ℝ)) (s := Set.univ)
        Filter.univ_mem
        (F := fun (t : ℝ) (y : Fin n → ℝ) => G (x + t • e_j - y) * gaussKernel n ε y)
        (F' := fun (t : ℝ) (y : Fin n → ℝ) =>
          partialDeriv G j (x + t • e_j - y) * gaussKernel n ε y)
        (bound := fun y => M' * gaussKernel n ε y)
        (Eventually.of_forall hm_F)
        hint_F0
        hm_F'0
        (Eventually.of_forall fun y t _ => by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (gaussKernel_pos hε y).le]
          exact mul_le_mul_of_nonneg_right (hM' _ j) (gaussKernel_pos hε y).le)
        ((integrable_gaussKernel n hε).const_mul M')
        (Eventually.of_forall fun y t _ => by
          have hsub_eq : (fun s : ℝ => G (x + s • e_j - y) * gaussKernel n ε y) =
              fun s : ℝ => G ((x - y) + s • e_j) * gaussKernel n ε y :=
            funext fun s => by congr 2; abel
          rw [hsub_eq]
          have hd := (hG.hasDerivAt_coord_at (x - y) j t).mul_const (gaussKernel n ε y)
          have harg : (x - y) + t • e_j = x + t • e_j - y := by abel
          rwa [harg] at hd)
      have h2 := hdiff.2
      simp only [zero_smul, add_zero] at h2
      exact h2
    exact hreal.ofReal_comp
  -- Derivative of `t ↦ (gaussMollify ε G (x + t • e_j) : ℂ)` via the Fourier formula
  have hderiv2 : HasDerivAt (fun t : ℝ => (gaussMollify ε G (x + t • Pi.single j 1) : ℂ))
      (∫ ξ : Fin n → ℝ, ((Complex.I * (ξ j : ℂ)) * φ ξ) *
        Complex.exp (Complex.I * ∑ k : Fin n, (ξ k : ℂ) * (x k : ℂ))) 0 := by
    let e_j : Fin n → ℝ := Pi.single j 1
    have hfun_eq : (fun t : ℝ => (gaussMollify ε G (x + t • e_j) : ℂ)) =
        fun t : ℝ => ∫ ξ : Fin n → ℝ, φ ξ *
          Complex.exp (Complex.I * ∑ k : Fin n, (ξ k : ℂ) * ((x + t • e_j) k : ℂ)) :=
      funext fun t => hfourier (x + t • e_j)
    change HasDerivAt (fun t : ℝ => (gaussMollify ε G (x + t • e_j) : ℂ)) _ 0
    rw [hfun_eq]
    have hnorm_cexp : ∀ (t : ℝ) (ξ : Fin n → ℝ),
        ‖Complex.exp (Complex.I * ∑ k : Fin n, (ξ k : ℂ) * ((x + t • e_j) k : ℂ))‖ = 1 := by
      intro t ξ
      rw [Complex.norm_exp]
      have hsum : ∑ k : Fin n, (ξ k : ℂ) * ((x + t • e_j) k : ℂ) =
          ((∑ k : Fin n, ξ k * (x + t • e_j) k : ℝ) : ℂ) := by push_cast; rfl
      rw [hsum]; simp
    have hcont_cexp : ∀ t : ℝ, Continuous (fun ξ : Fin n → ℝ =>
        Complex.exp (Complex.I * ∑ k : Fin n, (ξ k : ℂ) * ((x + t • e_j) k : ℂ))) := fun t =>
      Complex.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun k _ =>
        (Complex.continuous_ofReal.comp (continuous_apply k)).mul continuous_const))
    have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := (0 : ℝ)) (s := Set.univ)
      Filter.univ_mem
      (F := fun (t : ℝ) (ξ : Fin n → ℝ) =>
        φ ξ * Complex.exp (Complex.I * ∑ k : Fin n, (ξ k : ℂ) * ((x + t • e_j) k : ℂ)))
      (F' := fun (t : ℝ) (ξ : Fin n → ℝ) =>
        ((Complex.I * (ξ j : ℂ)) * φ ξ) *
          Complex.exp (Complex.I * ∑ k : Fin n, (ξ k : ℂ) * ((x + t • e_j) k : ℂ)))
      (bound := fun ξ => (1 + ∑ k : Fin n, |ξ k|) * ‖φ ξ‖)
      (Eventually.of_forall fun t => (hφ_cont.mul (hcont_cexp t)).aestronglyMeasurable)
      (hφ_wt.mono' (hφ_cont.mul (hcont_cexp 0)).aestronglyMeasurable (Eventually.of_forall fun ξ => by
        rw [norm_mul, hnorm_cexp, mul_one]
        have h1 : 1 ≤ 1 + ∑ k : Fin n, |ξ k| := by
          linarith [Finset.sum_nonneg (s := Finset.univ) (f := fun k : Fin n => |ξ k|)
            (fun k _ => abs_nonneg _)]
        calc ‖φ ξ‖ = 1 * ‖φ ξ‖ := (one_mul _).symm
          _ ≤ (1 + ∑ k : Fin n, |ξ k|) * ‖φ ξ‖ :=
              mul_le_mul_of_nonneg_right h1 (norm_nonneg _)))
      (((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply j))).mul hφ_cont).mul
        (hcont_cexp 0)).aestronglyMeasurable
      (Eventually.of_forall fun ξ t _ => by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, hnorm_cexp, mul_one]
        have hle : |ξ j| ≤ 1 + ∑ k : Fin n, |ξ k| := by
          have hmem : |ξ j| ≤ ∑ k : Fin n, |ξ k| :=
            Finset.single_le_sum (f := fun k : Fin n => |ξ k|) (fun k _ => abs_nonneg _) (Finset.mem_univ j)
          linarith
        exact mul_le_mul_of_nonneg_right hle (norm_nonneg _))
      hφ_wt
      (Eventually.of_forall fun ξ t _ => by
        have hsum_eq : ∀ s : ℝ,
            Complex.I * ∑ k : Fin n, (ξ k : ℂ) * ((x + s • e_j) k : ℂ) =
              Complex.I * (∑ k : Fin n, (ξ k : ℂ) * (x k : ℂ)) +
                (Complex.I * (ξ j : ℂ)) * (s : ℂ) := by
          intro s
          have hs : ∑ k : Fin n, (ξ k : ℂ) * ((x + s • e_j) k : ℂ) =
              (∑ k : Fin n, (ξ k : ℂ) * (x k : ℂ)) + (ξ j : ℂ) * (s : ℂ) := by
            have hterm : ∀ k : Fin n,
                (ξ k : ℂ) * ((x + s • e_j) k : ℂ) =
                  (ξ k : ℂ) * (x k : ℂ) + (ξ k : ℂ) * (((s • e_j) k : ℝ) : ℂ) := by
              intro k; simp [Pi.add_apply, mul_add]
            simp_rw [hterm, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_eq_single j]
            · simp [e_j, Pi.smul_apply, Pi.single_eq_same]
            · intro k _ hkj
              simp [e_j, Pi.smul_apply, Pi.single_eq_of_ne hkj]
            · intro hj; exact absurd (Finset.mem_univ j) hj
          rw [hs]; ring
        have hd_arg : HasDerivAt
            (fun s : ℝ => Complex.I * ∑ k : Fin n, (ξ k : ℂ) * ((x + s • e_j) k : ℂ))
            (Complex.I * (ξ j : ℂ)) t := by
          simp_rw [hsum_eq]
          have h1 := ((hasDerivAt_id t).ofReal_comp).const_mul (Complex.I * (ξ j : ℂ))
          have h2 := h1.const_add (Complex.I * ∑ k : Fin n, (ξ k : ℂ) * (x k : ℂ))
          simpa using h2
        have hd_exp : HasDerivAt
            (fun s : ℝ => Complex.exp (Complex.I * ∑ k : Fin n, (ξ k : ℂ) * ((x + s • e_j) k : ℂ)))
            (Complex.exp (Complex.I * ∑ k : Fin n, (ξ k : ℂ) * ((x + t • e_j) k : ℂ)) *
              (Complex.I * (ξ j : ℂ))) t :=
          (Complex.hasDerivAt_exp _).comp t hd_arg
        have hd_mul := hd_exp.const_mul (φ ξ)
        have hderiv_eq : φ ξ * (Complex.exp (Complex.I * ∑ k : Fin n, (ξ k : ℂ) * ((x + t • e_j) k : ℂ)) *
              (Complex.I * (ξ j : ℂ))) =
            Complex.I * (ξ j : ℂ) * φ ξ *
              Complex.exp (Complex.I * ∑ k : Fin n, (ξ k : ℂ) * ((x + t • e_j) k : ℂ)) := by
          ring
        rwa [hderiv_eq] at hd_mul)
    have h2 := hdiff.2
    simp only [zero_smul, add_zero] at h2
    exact h2
  exact hderiv1.unique hderiv2

/-- Pointwise convergence `gaussMollify (1/(k+1)) G x → G x` for bounded continuous `G`. -/
theorem gaussMollify_tendsto {n : ℕ} {G : (Fin n → ℝ) → ℝ} (hG_cont : Continuous G)
    {M : ℝ} (_hM_nn : 0 ≤ M) (hG_bd : ∀ x, |G x| ≤ M) (x : Fin n → ℝ) :
    Tendsto (fun k : ℕ => gaussMollify (1 / ((k : ℝ) + 1)) G x) atTop (𝓝 (G x)) := by
  have hrew : ∀ k : ℕ, gaussMollify (1 / ((k : ℝ) + 1)) G x =
      ∫ y : Fin n → ℝ, G (x - (Real.sqrt (1 / ((k : ℝ) + 1))) • y) * gaussKernel n 1 y := by
    intro k
    set ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by positivity
    have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
    unfold gaussMollify
    have hcov := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Fin n → ℝ)))
      (fun u : Fin n → ℝ => G (x - u) * gaussKernel n ε u) (Real.sqrt ε) (hR := hs.le)
    have hfin : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
    rw [hfin] at hcov
    have hker : ∀ y : Fin n → ℝ,
        (Real.sqrt ε) ^ n * gaussKernel n ε ((Real.sqrt ε) • y) = gaussKernel n 1 y := by
      intro y
      unfold gaussKernel gaussKernel1D
      have hpow_prod : (Real.sqrt ε) ^ n = ∏ _j : Fin n, Real.sqrt ε := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hpow_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, mul_one]
      have h1 : Real.sqrt ε * (Real.sqrt (2 * Real.pi * ε))⁻¹ = (Real.sqrt (2 * Real.pi))⁻¹ := by
        rw [Real.sqrt_mul Real.two_pi_pos.le, mul_inv]
        field_simp [hs.ne', (Real.sqrt_pos.mpr Real.two_pi_pos).ne']
      have h2 : -((Real.sqrt ε * y j) ^ 2) / (2 * ε) = -(y j ^ 2) / 2 := by
        rw [mul_pow, Real.sq_sqrt hε.le]; field_simp [hε.ne']
      rw [← mul_assoc, h1, h2]
    have hscale : ∫ y : Fin n → ℝ, G (x - (Real.sqrt ε) • y) * gaussKernel n 1 y =
        (Real.sqrt ε) ^ n * ∫ y : Fin n → ℝ, G (x - (Real.sqrt ε) • y) * gaussKernel n ε ((Real.sqrt ε) • y) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [← hker y]; ring
    rw [hscale, hcov, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero n hs.ne'), one_mul]
  simp_rw [hrew]
  have hlim := tendsto_integral_of_dominated_convergence
    (F := fun (k : ℕ) (y : Fin n → ℝ) => G (x - (Real.sqrt (1 / ((k : ℝ) + 1))) • y) * gaussKernel n 1 y)
    (f := fun y : Fin n → ℝ => G x * gaussKernel n 1 y)
    (fun y => M * gaussKernel n 1 y)
    (fun k =>
      ((hG_cont.comp (continuous_const.sub (continuous_id.const_smul (Real.sqrt (1 / ((k : ℝ) + 1)))))).mul
        (continuous_gaussKernel n 1)).aestronglyMeasurable)
    ((integrable_gaussKernel n one_pos).const_mul M)
    (fun k => Eventually.of_forall fun y => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (gaussKernel_pos one_pos y).le]
      exact mul_le_mul_of_nonneg_right (hG_bd _) (gaussKernel_pos one_pos y).le)
    (Eventually.of_forall fun y => by
      have hsq0 : Tendsto (fun k : ℕ => Real.sqrt (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
        have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa [Real.sqrt_zero] using h0.sqrt
      have harg : Tendsto (fun k : ℕ => x - (Real.sqrt (1 / ((k : ℝ) + 1))) • y) atTop (𝓝 x) := by
        simpa [zero_smul, sub_zero] using tendsto_const_nhds.sub (hsq0.smul_const y)
      exact ((hG_cont.tendsto x).comp harg).mul tendsto_const_nhds)
  have hval : ∫ y : Fin n → ℝ, G x * gaussKernel n 1 y = G x := by
    rw [integral_const_mul, integral_gaussKernel n one_pos, mul_one]
  rwa [hval] at hlim

lemma abs_gaussMollify_le {n : ℕ} {ε : ℝ} (hε : 0 < ε) {G : (Fin n → ℝ) → ℝ}
    {M : ℝ} (_hM_nn : 0 ≤ M) (hG_bd : ∀ x, |G x| ≤ M) (x : Fin n → ℝ) :
    |gaussMollify ε G x| ≤ M := by
  unfold gaussMollify
  rw [← Real.norm_eq_abs]
  calc ‖∫ y : Fin n → ℝ, G (x - y) * gaussKernel n ε y‖
      ≤ ∫ y : Fin n → ℝ, ‖G (x - y) * gaussKernel n ε y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y : Fin n → ℝ, M * gaussKernel n ε y := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          ((integrable_gaussKernel n hε).const_mul M) (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (gaussKernel_pos hε y).le]
        exact mul_le_mul_of_nonneg_right (hG_bd _) (gaussKernel_pos hε y).le
    _ = M := by rw [integral_const_mul, integral_gaussKernel n hε, mul_one]

end GaussianMollifier

/-! ### 4. Fourier-Integral Realization and Cylinder Operator Chain Rule -/

section CylinderOps

variable {ι ℌ : Type*}
variable [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
variable (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)

/-- Real `n`-tuple of Q-space field evaluations `q ↦ (Re (qField b (h j) q))_j`. -/
def qFieldTuple {n : ℕ} (h : Fin n → ℌ) (q : QSpace ι) : Fin n → ℝ :=
  fun j => ((qField b (h j) : QSpace ι → ℂ) q).re

lemma aestronglyMeasurable_qFieldTuple {n : ℕ} (h : Fin n → ℌ) :
    AEStronglyMeasurable (qFieldTuple b h) (qMeasure ι) :=
  aestronglyMeasurable_iff_aemeasurable.mpr <|
    AEMeasurable.of_eval fun j =>
      (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (qField b (h j)))).aemeasurable

include hb in
/-- Linearity of `qField b` on finite real linear combinations of `J`-real vectors. -/
lemma qField_real_finset_sum_ae {n : ℕ} (h : Fin n → ℌ) (hh : ∀ j, J.IsReal (h j))
    (ξ : Fin n → ℝ) :
    (qField b (∑ j : Fin n, (ξ j : ℂ) • h j) : QSpace ι → ℂ) =ᵐ[qMeasure ι]
      fun q => ∑ j : Fin n, (ξ j : ℂ) * ((qFieldTuple b h q j : ℝ) : ℂ) := by
  have hlin : qField b (∑ j : Fin n, (ξ j : ℂ) • h j) =
      ∑ j : Fin n, (ξ j : ℂ) • qField b (h j) := by
    unfold qField
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [map_smul, map_smul]
  rw [hlin]
  have hsum_coe : ∀ s : Finset (Fin n),
      ((∑ j ∈ s, (ξ j : ℂ) • qField b (h j) : Lp ℂ 2 (qMeasure ι)) : QSpace ι → ℂ) =ᵐ[qMeasure ι]
        fun q => ∑ j ∈ s, (ξ j : ℂ) * ((qFieldTuple b h q j : ℝ) : ℂ) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero ℂ 2 (qMeasure ι)
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add ((ξ a : ℂ) • qField b (h a)) (∑ j ∈ s, (ξ j : ℂ) • qField b (h j)),
        Lp.coeFn_smul (ξ a : ℂ) (qField b (h a)), ih, qField_real_im_zero hb (hh a)] with q h1 h2 h3 h4
      have hre : (qField b (h a) : QSpace ι → ℂ) q = ((qFieldTuple b h q a : ℝ) : ℂ) :=
        (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr h4)).symm
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, hre, h3]
  exact hsum_coe Finset.univ

/-- **Fourier-integral realization of Q-space multipliers**: if `F(x) = ∫ φ(ξ) e^{i ξ · x} dξ`
with `φ ∈ L¹(ℝ^n; ℂ)`, then `fockMulOp (F ∘ qFieldTuple b h) ψ = ∫ φ(ξ) • expField 1 (∑ ξ_j h_j) ψ dξ`. -/
theorem fockMulOp_fourier_eq_integral {n : ℕ} {φ : (Fin n → ℝ) → ℂ} (hφ : Integrable φ volume)
    {F : (Fin n → ℝ) → ℂ}
    (hF : ∀ x : Fin n → ℝ,
      F x = ∫ ξ : Fin n → ℝ, φ ξ * Complex.exp (Complex.I * ∑ j : Fin n, (ξ j : ℂ) * (x j : ℂ)))
    (h : Fin n → ℌ) (hh : ∀ j, J.IsReal (h j)) (ψ : FockSpace ℌ) :
    ∃ hF_mem : MemLp (fun q => F (qFieldTuple b h q)) ⊤ (qMeasure ι),
      fockMulOp J b hb (fun q => F (qFieldTuple b h q)) hF_mem ψ =
        ∫ ξ : Fin n → ℝ, φ ξ • expField 1 (∑ j : Fin n, (ξ j : ℂ) • h j) ψ := by
  have hF_cont : Continuous F := by
    have heq : F = fun x => ∫ ξ : Fin n → ℝ, φ ξ *
        Complex.exp (Complex.I * ∑ j : Fin n, (ξ j : ℂ) * (x j : ℂ)) := funext hF
    rw [heq]
    refine continuous_of_dominated (bound := fun ξ => ‖φ ξ‖)
      (fun x => hφ.aestronglyMeasurable.mul
        (Complex.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun j _ =>
          (Complex.continuous_ofReal.comp (continuous_apply j)).mul continuous_const))).aestronglyMeasurable)
      (fun x => Eventually.of_forall fun ξ => by
        rw [norm_mul, Complex.norm_exp]
        have hsum : ∑ j : Fin n, (ξ j : ℂ) * (x j : ℂ) = ((∑ j : Fin n, ξ j * x j : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hsum]; simp)
      hφ.norm
      (Eventually.of_forall fun ξ =>
        continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
          (continuous_finsetSum _ fun j _ =>
            continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply j))))))
  have hF_bd : ∀ x : Fin n → ℝ, ‖F x‖ ≤ ∫ ξ : Fin n → ℝ, ‖φ ξ‖ := fun x => by
    rw [hF x]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun ξ => ?_)))
    dsimp only
    rw [norm_mul, Complex.norm_exp]
    have hsum : ∑ j : Fin n, (ξ j : ℂ) * (x j : ℂ) = ((∑ j : Fin n, ξ j * x j : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hsum]; simp
  have hF_mem : MemLp (fun q => F (qFieldTuple b h q)) ⊤ (qMeasure ι) :=
    memLp_top_of_bound (hF_cont.comp_aestronglyMeasurable (aestronglyMeasurable_qFieldTuple b h))
      (∫ ξ : Fin n → ℝ, ‖φ ξ‖) (Eventually.of_forall fun q => hF_bd _)
  refine ⟨hF_mem, ?_⟩
  have hlin_cont : Continuous (fun ξ : Fin n → ℝ => ∑ j : Fin n, (ξ j : ℂ) • h j) :=
    continuous_finsetSum _ fun j _ =>
      (Complex.continuous_ofReal.comp (continuous_apply j)).smul continuous_const
  have hexp_cont : Continuous (fun ξ : Fin n → ℝ => expField 1 (∑ j : Fin n, (ξ j : ℂ) • h j) ψ) := by
    have heq : (fun ξ : Fin n → ℝ => expField 1 (∑ j : Fin n, (ξ j : ℂ) • h j) ψ) =
        fun ξ => weylOp ((Complex.I * (1 : ℂ)) • ∑ j : Fin n, (ξ j : ℂ) • h j) ψ := rfl
    rw [heq]
    exact (continuous_weylOp_apply ψ).comp (continuous_const.smul hlin_cont)
  have hint_vec : Integrable (fun ξ : Fin n → ℝ =>
      φ ξ • expField 1 (∑ j : Fin n, (ξ j : ℂ) • h j) ψ) volume := by
    refine (hφ.norm.mul_const ‖ψ‖).mono' (hφ.aestronglyMeasurable.smul hexp_cont.aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    rw [norm_smul, (expField 1 _).norm_map]
  -- Check equality in `Lp ℂ 2 (qMeasure ι)` via inner products with all `u ∈ Lp ℂ 2 (qMeasure ι)`
  apply (wisEquiv J b hb).injective
  refine ext_inner_left ℂ fun u => ?_
  rw [wisEquiv_fockMulOp]
  let L : FockSpace ℌ →L[ℂ] ℂ := (innerSL ℂ u).comp (wisEquiv J b hb).toLinearIsometry.toContinuousLinearMap
  have hL_int : ⟪u, wisEquiv J b hb (∫ ξ : Fin n → ℝ, φ ξ • expField 1 (∑ j : Fin n, (ξ j : ℂ) • h j) ψ)⟫_ℂ =
      ∫ ξ : Fin n → ℝ, φ ξ * ⟪u, wisEquiv J b hb (expField 1 (∑ j : Fin n, (ξ j : ℂ) • h j) ψ)⟫_ℂ := by
    change L (∫ ξ : Fin n → ℝ, φ ξ • expField 1 (∑ j : Fin n, (ξ j : ℂ) • h j) ψ) = _
    rw [← L.integral_comp_comm hint_vec]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    change ⟪u, wisEquiv J b hb (φ ξ • expField 1 _ ψ)⟫_ℂ = _
    rw [map_smul, inner_smul_right]
  rw [hL_int]
  -- Substitute `wisEquiv_expField_real_coeFn` for each fixed `ξ` and swap integrals by Fubini
  have hreal_sum : ∀ ξ : Fin n → ℝ, J.IsReal (∑ j : Fin n, (ξ j : ℂ) • h j) := fun ξ => by
    change J.toEquiv (∑ j : Fin n, (ξ j : ℂ) • h j) = ∑ j : Fin n, (ξ j : ℂ) • h j
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => by
      rw [map_smulₛₗ, Complex.conj_ofReal, hh j]
  let G_prod : (Fin n → ℝ) × QSpace ι → ℂ := fun p =>
    φ p.1 * (starRingEnd ℂ (u p.2) *
      (Complex.exp (Complex.I * ∑ j : Fin n, (p.1 j : ℂ) * ((qFieldTuple b h p.2 j : ℝ) : ℂ)) *
        (wisEquiv J b hb ψ : QSpace ι → ℂ) p.2))
  have hG_int : Integrable G_prod (volume.prod (qMeasure ι)) := by
    have hq_int : Integrable (fun q : QSpace ι => ‖u q‖ * ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖)
        (qMeasure ι) :=
      ((Lp.memLp u).norm.integrable_mul (Lp.memLp (wisEquiv J b hb ψ)).norm)
    have hprod_dom := hφ.norm.mul_prod hq_int
    have hmeas_G : AEStronglyMeasurable G_prod (volume.prod (qMeasure ι)) := by
      have hm1 : AEStronglyMeasurable (fun p : (Fin n → ℝ) × QSpace ι => φ p.1)
          (volume.prod (qMeasure ι)) := hφ.aestronglyMeasurable.comp_fst
      have hm2 : AEStronglyMeasurable (fun p : (Fin n → ℝ) × QSpace ι => starRingEnd ℂ (u p.2))
          (volume.prod (qMeasure ι)) :=
        (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)).comp_snd
      have hm3 : AEStronglyMeasurable (fun p : (Fin n → ℝ) × QSpace ι =>
          Complex.exp (Complex.I * ∑ j : Fin n, (p.1 j : ℂ) * ((qFieldTuple b h p.2 j : ℝ) : ℂ)))
          (volume.prod (qMeasure ι)) := by
        have hsum_m : AEStronglyMeasurable (fun p : (Fin n → ℝ) × QSpace ι =>
            ∑ j : Fin n, (p.1 j : ℂ) * ((qFieldTuple b h p.2 j : ℝ) : ℂ))
            (volume.prod (qMeasure ι)) :=
          Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ =>
            (show AEStronglyMeasurable (fun p : (Fin n → ℝ) × QSpace ι => (p.1 j : ℂ))
                (volume.prod (qMeasure ι)) from
              ((Complex.continuous_ofReal.comp
                (continuous_apply (ι := Fin n) (A := fun _ => ℝ) j)).aestronglyMeasurable).comp_fst).mul
              (show AEStronglyMeasurable (fun p : (Fin n → ℝ) × QSpace ι => ((qFieldTuple b h p.2 j : ℝ) : ℂ))
                  (volume.prod (qMeasure ι)) from
                ((Complex.continuous_ofReal.comp
                  (continuous_apply (ι := Fin n) (A := fun _ => ℝ) j)).comp_aestronglyMeasurable
                  (aestronglyMeasurable_qFieldTuple b h)).comp_snd)
        exact Complex.continuous_exp.comp_aestronglyMeasurable (aestronglyMeasurable_const.mul hsum_m)
      have hm4 : AEStronglyMeasurable (fun p : (Fin n → ℝ) × QSpace ι =>
          (wisEquiv J b hb ψ : QSpace ι → ℂ) p.2) (volume.prod (qMeasure ι)) :=
        (Lp.aestronglyMeasurable (wisEquiv J b hb ψ)).comp_snd
      exact hm1.mul (hm2.mul (hm3.mul hm4))
    refine hprod_dom.mono' hmeas_G (Eventually.of_forall fun p => ?_)
    dsimp only [G_prod]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_exp]
    have hsum : ∑ j : Fin n, (p.1 j : ℂ) * ((qFieldTuple b h p.2 j : ℝ) : ℂ) =
        ((∑ j : Fin n, p.1 j * qFieldTuple b h p.2 j : ℝ) : ℂ) := by push_cast; rfl
    rw [hsum]
    simp only [Complex.I_mul_re, Complex.ofReal_im, neg_zero, Real.exp_zero, one_mul]
    exact le_rfl
  have hRHS_eq : ∫ ξ : Fin n → ℝ, φ ξ * ⟪u, wisEquiv J b hb (expField 1 (∑ j : Fin n, (ξ j : ℂ) • h j) ψ)⟫_ℂ =
      ∫ ξ : Fin n → ℝ, ∫ q : QSpace ι, G_prod (ξ, q) ∂qMeasure ι := by
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [wisEquiv_expField_real_coeFn J b hb 1 (hreal_sum ξ) ψ,
      qField_real_finset_sum_ae J b hb h hh ξ] with q h1 h2
    simp only [G_prod, RCLike.inner_apply, h1, h2, Complex.ofReal_one, mul_one]
    ring
  have hLHS_eq : ⟪u, qMulOp (fun q => F (qFieldTuple b h q)) hF_mem (wisEquiv J b hb ψ)⟫_ℂ =
      ∫ q : QSpace ι, ∫ ξ : Fin n → ℝ, G_prod (ξ, q) ∂volume ∂qMeasure ι := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [qMulOp_coeFn _ hF_mem (wisEquiv J b hb ψ)] with q hq
    rw [hq, RCLike.inner_apply, hF (qFieldTuple b h q)]
    have hpull : (∫ ξ : Fin n → ℝ, φ ξ *
        Complex.exp (Complex.I * ∑ j : Fin n, (ξ j : ℂ) * ((qFieldTuple b h q j : ℝ) : ℂ))) *
        (wisEquiv J b hb ψ : QSpace ι → ℂ) q * starRingEnd ℂ (u q) =
        ∫ ξ : Fin n → ℝ, G_prod (ξ, q) := by
      rw [← integral_mul_const, ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only [G_prod]; ring
    exact hpull
  rw [hLHS_eq, hRHS_eq, ← integral_integral_swap hG_int]

/-- `L^∞(Q)` membership of `q ↦ F(qFieldTuple b h q)` for `IsCb1 F`. -/
lemma cylMemLp {n : ℕ} (h : Fin n → ℌ) {F : (Fin n → ℝ) → ℝ} (hF : IsCb1 F) :
    MemLp (fun q => (F (qFieldTuple b h q) : ℂ)) ⊤ (qMeasure ι) := by
  obtain ⟨M, _, hM⟩ := hF.bdd
  exact memLp_top_of_bound
    ((Complex.continuous_ofReal.comp hF.contDiff.continuous).comp_aestronglyMeasurable
      (aestronglyMeasurable_qFieldTuple b h))
    M
    (Eventually.of_forall fun q => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hM _)

/-- `L^∞(Q)` membership of `q ↦ ∂_j F(qFieldTuple b h q)` for `IsCb1 F`. -/
lemma cylPartialMemLp {n : ℕ} (h : Fin n → ℌ) {F : (Fin n → ℝ) → ℝ} (hF : IsCb1 F) (j : Fin n) :
    MemLp (fun q => (partialDeriv F j (qFieldTuple b h q) : ℂ)) ⊤ (qMeasure ι) := by
  obtain ⟨M', _, hM'⟩ := hF.grad_bdd
  exact memLp_top_of_bound
    ((Complex.continuous_ofReal.comp (hF.continuous_partialDeriv j)).comp_aestronglyMeasurable
      (aestronglyMeasurable_qFieldTuple b h))
    M'
    (Eventually.of_forall fun q => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hM' _ j)

/-- Cylinder operator `cylOp J b hb h hF = fockMulOp (F ∘ qFieldTuple b h)`. -/
def cylOp {n : ℕ} (h : Fin n → ℌ) {F : (Fin n → ℝ) → ℝ} (hF : IsCb1 F) :
    FockSpace ℌ →L[ℂ] FockSpace ℌ :=
  fockMulOp J b hb (fun q => (F (qFieldTuple b h q) : ℂ)) (cylMemLp b h hF)

/-- Malliavin gradient operator `G = ∑_j (S h_j) ⊗̂ (∂_j F(Φ(h)) ·)` of a cylinder operator. -/
def cylGradOp (S : SelfAdjointOperator ℌ) {n : ℕ} (h : Fin n → S.toPMap.domain)
    {F : (Fin n → ℝ) → ℝ} (hF : IsCb1 F) :
    FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ) :=
  ∑ j : Fin n, (tmulLeft (S.toPMap (h j))).comp
    (fockMulOp J b hb (fun q => (partialDeriv F j (qFieldTuple b (fun k => (h k : ℌ)) q) : ℂ))
      (cylPartialMemLp b (fun k => (h k : ℌ)) hF j))

/-- `cylGradOp` commutes with every bounded Q-space multiplier `Y = fockMulOp g hg`:
`G (Y ψ) = (1 ⊗̂ Y) (G ψ)`. -/
theorem cylGradOp_comm_mul (S : SelfAdjointOperator ℌ) {n : ℕ} (h : Fin n → S.toPMap.domain)
    {F : (Fin n → ℝ) → ℝ} (hF : IsCb1 F) {g : QSpace ι → ℂ} (hg : MemLp g ⊤ (qMeasure ι))
    (ψ : FockSpace ℌ) :
    cylGradOp J b hb S h hF (fockMulOp J b hb g hg ψ) =
      HilbertTensor.lTensor ℌ (fockMulOp J b hb g hg) (cylGradOp J b hb S h hF ψ) := by
  simp only [cylGradOp, sum_apply, map_sum, ContinuousLinearMap.comp_apply, lTensor_tmulLeft]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [← ContinuousLinearMap.comp_apply, fockMulOp_comm J b hb _ hg, ContinuousLinearMap.comp_apply]

/-- Exact squared-norm formula for `cylGradOp`:
`‖G ψ‖² = Re ⟪ψ, (∑_{j, j'} ⟪S h_j, S h_{j'}⟫ ∂_j F · ∂_{j'} F) ψ⟫`. -/
theorem norm_sq_cylGradOp (S : SelfAdjointOperator ℌ) {n : ℕ} (h : Fin n → S.toPMap.domain)
    {F : (Fin n → ℝ) → ℝ} (hF : IsCb1 F) (ψ : FockSpace ℌ) :
    ‖cylGradOp J b hb S h hF ψ‖ ^ 2 =
      (∑ j : Fin n, ∑ j' : Fin n,
        ⟪S.toPMap (h j), S.toPMap (h j')⟫_ℂ *
          ⟪fockMulOp J b hb (fun q => (partialDeriv F j (qFieldTuple b (fun k => (h k : ℌ)) q) : ℂ))
              (cylPartialMemLp b (fun k => (h k : ℌ)) hF j) ψ,
            fockMulOp J b hb (fun q => (partialDeriv F j' (qFieldTuple b (fun k => (h k : ℌ)) q) : ℂ))
              (cylPartialMemLp b (fun k => (h k : ℌ)) hF j') ψ⟫_ℂ).re := by
  have hin : ⟪cylGradOp J b hb S h hF ψ, cylGradOp J b hb S h hF ψ⟫_ℂ =
      ((‖cylGradOp J b hb S h hF ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; simp [← Complex.ofReal_pow]
  have hre : ‖cylGradOp J b hb S h hF ψ‖ ^ 2 =
      (⟪cylGradOp J b hb S h hF ψ, cylGradOp J b hb S h hF ψ⟫_ℂ).re := by
    rw [hin, Complex.ofReal_re]
  rw [hre]
  congr 1
  simp only [cylGradOp, sum_apply, ContinuousLinearMap.comp_apply, tmulLeft_apply]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  exact inner_tmulHilbert (S.toPMap (h j)) (S.toPMap (h j')) _ _

omit [CompleteSpace ℌ] in
/-- Helper: `tmulHilbert` distributes over finite linear combinations on the left. -/
private lemma tmulHilbert_finset_sum_smul {n : ℕ} (v : Fin n → ℌ) (c : Fin n → ℂ) (u : FockSpace ℌ) :
    tmulHilbert (∑ j : Fin n, c j • v j) u = ∑ j : Fin n, c j • tmulHilbert (v j) u := by
  have ht : ∀ s : Finset (Fin n),
      tmulHilbert (∑ j ∈ s, c j • v j) u = ∑ j ∈ s, c j • tmulHilbert (v j) u := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      change ((0 : ℌ) ⊗ₜ[ℂ] u : HilbertTensor ℌ (FockSpace ℌ)) = 0
      rw [TensorProduct.zero_tmul, Completion.coe_zero]
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      change (((c a • v a + ∑ j ∈ s, c j • v j) ⊗ₜ[ℂ] u : ℌ ⊗[ℂ] FockSpace ℌ) :
        HilbertTensor ℌ (FockSpace ℌ)) = _
      rw [TensorProduct.add_tmul, Completion.coe_add, ← TensorProduct.smul_tmul',
        Completion.coe_smul]
      exact congrArg₂ (· + ·) rfl ih
  exact ht Finset.univ

/-- Helper: general Fourier-integral Malliavin chain rule for any continuous `(1 + ∑ |ξ_k|)`-integrable
Fourier amplitude `φ : (Fin n → ℝ) → ℂ`, applied via Hille's theorem. -/
private lemma weightedAnnihilate_fourier_integral (S : SelfAdjointOperator ℌ) {n : ℕ}
    (h : Fin n → S.toPMap.domain) (hh : ∀ j, J.IsReal (h j : ℌ))
    {φ : (Fin n → ℝ) → ℂ} (hφ_cont : Continuous φ)
    (hφ_wt : Integrable (fun ξ : Fin n → ℝ => (1 + ∑ k : Fin n, |ξ k|) * ‖φ ξ‖) volume)
    {F : (Fin n → ℝ) → ℂ} {Fd : Fin n → (Fin n → ℝ) → ℂ}
    (hF : ∀ x, F x = ∫ ξ : Fin n → ℝ, φ ξ * Complex.exp (Complex.I * ∑ k : Fin n, (ξ k : ℂ) * (x k : ℂ)))
    (hFd : ∀ j x, Fd j x =
      ∫ ξ : Fin n → ℝ, ((Complex.I * (ξ j : ℂ)) * φ ξ) *
        Complex.exp (Complex.I * ∑ k : Fin n, (ξ k : ℂ) * (x k : ℂ)))
    (ψ : (weightedAnnihilate S).domain) :
    ∃ (hM_mem : MemLp (fun q => F (qFieldTuple b (fun j => (h j : ℌ)) q)) ⊤ (qMeasure ι))
      (hMd_mem : ∀ j, MemLp (fun q => Fd j (qFieldTuple b (fun k => (h k : ℌ)) q)) ⊤ (qMeasure ι))
      (hdom : fockMulOp J b hb _ hM_mem ψ.1 ∈ (weightedAnnihilate S).domain),
      weightedAnnihilate S ⟨fockMulOp J b hb _ hM_mem ψ.1, hdom⟩ =
        HilbertTensor.lTensor ℌ (fockMulOp J b hb _ hM_mem) (weightedAnnihilate S ψ) +
          ∑ j : Fin n, tmulLeft (S.toPMap (h j))
            (fockMulOp J b hb _ (hMd_mem j) ψ.1) := by
  have hφ_int : Integrable φ volume := by
    refine hφ_wt.mono' hφ_cont.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    have h1 : 1 ≤ 1 + ∑ k : Fin n, |ξ k| := by
      linarith [Finset.sum_nonneg (s := Finset.univ) (f := fun k : Fin n => |ξ k|)
        (fun k _ => abs_nonneg _)]
    calc ‖φ ξ‖ = 1 * ‖φ ξ‖ := (one_mul _).symm
      _ ≤ (1 + ∑ k : Fin n, |ξ k|) * ‖φ ξ‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have hφj_int : ∀ j : Fin n, Integrable (fun ξ => (Complex.I * (ξ j : ℂ)) * φ ξ) volume := by
    intro j
    refine hφ_wt.mono'
      (((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply j))).mul
        hφ_cont).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hle : |ξ j| ≤ 1 + ∑ k : Fin n, |ξ k| := by
      linarith [Finset.single_le_sum (f := fun k : Fin n => |ξ k|)
        (fun k _ => abs_nonneg _) (Finset.mem_univ j)]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  obtain ⟨hM_mem, hM_eq⟩ := fockMulOp_fourier_eq_integral J b hb hφ_int hF
    (fun j => (h j : ℌ)) hh ψ.1
  have hMd_exists : ∀ j : Fin n,
      ∃ hmem : MemLp (fun q => Fd j (qFieldTuple b (fun k => (h k : ℌ)) q)) ⊤ (qMeasure ι),
        fockMulOp J b hb _ hmem ψ.1 =
          ∫ ξ : Fin n → ℝ, ((Complex.I * (ξ j : ℂ)) * φ ξ) •
            expField 1 (∑ k : Fin n, (ξ k : ℂ) • (h k : ℌ)) ψ.1 := fun j =>
    fockMulOp_fourier_eq_integral J b hb (hφj_int j) (hFd j) (fun k => (h k : ℌ)) hh ψ.1
  choose hMd_mem hMd_eq using hMd_exists
  -- Explicit coercion of `∑ k, ξ_k • h_k` from `S.toPMap.domain` to `ℌ`
  have hcoe_sum : ∀ ξ : Fin n → ℝ,
      ((∑ k : Fin n, (ξ k : ℂ) • h k : S.toPMap.domain) : ℌ) =
        ∑ k : Fin n, (ξ k : ℂ) • (h k : ℌ) := fun ξ => by simp
  have hdom_exp : ∀ ξ : Fin n → ℝ,
      expField 1 (∑ k : Fin n, (ξ k : ℂ) • (h k : ℌ)) ψ.1 ∈ (weightedAnnihilate S).domain := fun ξ => by
    rw [← hcoe_sum ξ]
    exact (weightedAnnihilate_expField S 1 (∑ k : Fin n, (ξ k : ℂ) • h k) ψ).1
  have hv_dom : ∀ ξ : Fin n → ℝ,
      φ ξ • expField 1 (∑ k : Fin n, (ξ k : ℂ) • (h k : ℌ)) ψ.1 ∈
        (weightedAnnihilate S).domain := fun ξ =>
    (weightedAnnihilate S).domain.smul_mem (φ ξ) (hdom_exp ξ)
  have hlin_cont : Continuous (fun ξ : Fin n → ℝ => ∑ k : Fin n, (ξ k : ℂ) • (h k : ℌ)) :=
    continuous_finsetSum _ fun k _ =>
      (Complex.continuous_ofReal.comp (continuous_apply k)).smul continuous_const
  have hexp_cont : ∀ u : FockSpace ℌ, Continuous (fun ξ : Fin n → ℝ =>
      expField 1 (∑ k : Fin n, (ξ k : ℂ) • (h k : ℌ)) u) := fun u => by
    have heq : (fun ξ : Fin n → ℝ => expField 1 (∑ k : Fin n, (ξ k : ℂ) • (h k : ℌ)) u) =
        fun ξ => weylOp ((Complex.I * (1 : ℂ)) • ∑ k : Fin n, (ξ k : ℂ) • (h k : ℌ)) u := rfl
    rw [heq]
    exact (continuous_weylOp_apply u).comp (continuous_const.smul hlin_cont)
  have hv_int : Integrable (fun ξ : Fin n → ℝ =>
      φ ξ • expField 1 (∑ k : Fin n, (ξ k : ℂ) • (h k : ℌ)) ψ.1) volume := by
    refine (hφ_int.norm.mul_const ‖ψ.1‖).mono'
      (hφ_cont.smul (hexp_cont ψ.1)).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    rw [norm_smul, (expField 1 _).norm_map]
  -- Pointwise formula for `a_S (v ξ)`
  have hAv_eq : ∀ ξ : Fin n → ℝ,
      weightedAnnihilate S ⟨φ ξ • expField 1 (∑ k : Fin n, (ξ k : ℂ) • (h k : ℌ)) ψ.1, hv_dom ξ⟩ =
        φ ξ • HilbertTensor.lTensor ℌ
          (expField 1 (∑ k : Fin n, (ξ k : ℂ) • (h k : ℌ))).toLinearIsometry.toContinuousLinearMap
            (weightedAnnihilate S ψ) +
        ∑ j : Fin n, tmulLeft (S.toPMap (h j))
          (((Complex.I * (ξ j : ℂ)) * φ ξ) •
            expField 1 (∑ k : Fin n, (ξ k : ℂ) • (h k : ℌ)) ψ.1) := by
    intro ξ
    have hshift0 := (weightedAnnihilate_expField S 1 (∑ k : Fin n, (ξ k : ℂ) • h k) ψ).2
    have hSsum : S.toPMap (∑ k : Fin n, (ξ k : ℂ) • h k) =
        ∑ k : Fin n, (ξ k : ℂ) • S.toPMap (h k) := by
      change S.toPMap.toFun (∑ k : Fin n, (ξ k : ℂ) • h k) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => S.toPMap.map_smul _ _
    have htmul_sum : (Complex.I * ((1 : ℝ) : ℂ)) • tmulHilbert (S.toPMap (∑ k : Fin n, (ξ k : ℂ) • h k)) ψ.1 =
        ∑ j : Fin n, (Complex.I * (ξ j : ℂ)) • tmulHilbert (S.toPMap (h j)) ψ.1 := by
      rw [hSsum, Complex.ofReal_one, mul_one, tmulHilbert_finset_sum_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [smul_smul]
    have hsub_xi : (⟨φ ξ • expField 1 (∑ k : Fin n, (ξ k : ℂ) • (h k : ℌ)) ψ.1, hv_dom ξ⟩ :
          (weightedAnnihilate S).domain) =
        φ ξ • ⟨expField 1 ((∑ k : Fin n, (ξ k : ℂ) • h k : S.toPMap.domain) : ℌ) ψ.1,
          (weightedAnnihilate_expField S 1 (∑ k : Fin n, (ξ k : ℂ) • h k) ψ).1⟩ :=
      Subtype.ext (by simp)
    rw [hsub_xi, LinearPMap.map_smul, hshift0, hcoe_sum ξ, map_add, htmul_sum, map_sum,
      smul_add, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, HilbertTensor.lTensor_tmulHilbert, smul_smul]
    change ((φ ξ * (Complex.I * (ξ j : ℂ))) • tmulLeft (S.toPMap (h j)) _) =
      tmulLeft (S.toPMap (h j)) (((Complex.I * (ξ j : ℂ)) * φ ξ) • _)
    rw [map_smul, mul_comm (φ ξ)]
    rfl
  -- Integrability of both terms
  have hterm1_int : Integrable (fun ξ : Fin n → ℝ =>
      φ ξ • HilbertTensor.lTensor ℌ
        (expField 1 (∑ k : Fin n, (ξ k : ℂ) • (h k : ℌ))).toLinearIsometry.toContinuousLinearMap
          (weightedAnnihilate S ψ)) volume := by
    have hcont1 : Continuous (fun ξ : Fin n → ℝ =>
        HilbertTensor.lTensor ℌ
          (expField 1 (∑ k : Fin n, (ξ k : ℂ) • (h k : ℌ))).toLinearIsometry.toContinuousLinearMap
            (weightedAnnihilate S ψ)) :=
      lTensor_continuous_of_strong zero_le_one
        (fun ξ => (expField 1 _).toLinearIsometry.norm_toContinuousLinearMap_le)
        hexp_cont (weightedAnnihilate S ψ)
    refine (hφ_int.norm.mul_const ‖weightedAnnihilate S ψ‖).mono'
      (hφ_cont.smul hcont1).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    rw [norm_smul]
    have hle1 : ‖HilbertTensor.lTensor ℌ
        (expField 1 (∑ k : Fin n, (ξ k : ℂ) • (h k : ℌ))).toLinearIsometry.toContinuousLinearMap‖ ≤ 1 := by
      refine (HilbertTensor.norm_mapCLM_le _ _).trans ?_
      have hU : ‖(expField 1 (∑ k : Fin n, (ξ k : ℂ) • (h k : ℌ))).toLinearIsometry.toContinuousLinearMap‖ ≤ 1 :=
        (expField 1 _).toLinearIsometry.norm_toContinuousLinearMap_le
      calc ‖ContinuousLinearMap.id ℂ ℌ‖ *
            ‖(expField 1 (∑ k : Fin n, (ξ k : ℂ) • (h k : ℌ))).toLinearIsometry.toContinuousLinearMap‖
          ≤ 1 * 1 := mul_le_mul ContinuousLinearMap.norm_id_le hU
            (ContinuousLinearMap.opNorm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    exact mul_le_mul_of_nonneg_left
      ((ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)).trans_eq (one_mul _))) (norm_nonneg _)
  have hvecj_int : ∀ j : Fin n, Integrable (fun ξ : Fin n → ℝ =>
      ((Complex.I * (ξ j : ℂ)) * φ ξ) •
        expField 1 (∑ k : Fin n, (ξ k : ℂ) • (h k : ℌ)) ψ.1) volume := fun j => by
    refine ((hφj_int j).norm.mul_const ‖ψ.1‖).mono'
      ((((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply j))).mul
        hφ_cont).smul (hexp_cont ψ.1)).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => by rw [norm_smul, (expField 1 _).norm_map])
  have hterm2_int : ∀ j : Fin n, Integrable (fun ξ : Fin n → ℝ =>
      tmulLeft (S.toPMap (h j)) (((Complex.I * (ξ j : ℂ)) * φ ξ) •
        expField 1 (∑ k : Fin n, (ξ k : ℂ) • (h k : ℌ)) ψ.1)) volume :=
    fun j => (tmulLeft (S.toPMap (h j))).integrable_comp (hvecj_int j)
  have hAv_int : Integrable (fun ξ : Fin n → ℝ =>
      weightedAnnihilate S ⟨φ ξ • expField 1 (∑ k : Fin n, (ξ k : ℂ) • (h k : ℌ)) ψ.1, hv_dom ξ⟩)
      volume :=
    (hterm1_int.add (integrable_finsetSum Finset.univ fun j _ => hterm2_int j)).congr
      (Eventually.of_forall fun ξ => (hAv_eq ξ).symm)
  -- Invoke Hille's theorem
  obtain ⟨hdom_int, hA_int⟩ :=
    hille_closed_linearPMap (weightedAnnihilate_isClosed S) hv_int hv_dom hAv_int
  have hdom : fockMulOp J b hb _ hM_mem ψ.1 ∈ (weightedAnnihilate S).domain := by rwa [hM_eq]
  refine ⟨hM_mem, hMd_mem, hdom, ?_⟩
  have hsub_arg : (⟨fockMulOp J b hb _ hM_mem ψ.1, hdom⟩ : (weightedAnnihilate S).domain) =
      ⟨∫ ξ : Fin n → ℝ, φ ξ • expField 1 (∑ k : Fin n, (ξ k : ℂ) • (h k : ℌ)) ψ.1, hdom_int⟩ :=
    Subtype.ext hM_eq
  refine (congrArg (weightedAnnihilate S) hsub_arg).trans (hA_int.trans ?_)
  have hsplit_int : ∫ ξ : Fin n → ℝ,
      weightedAnnihilate S ⟨φ ξ • expField 1 (∑ k : Fin n, (ξ k : ℂ) • (h k : ℌ)) ψ.1, hv_dom ξ⟩ =
      (∫ ξ : Fin n → ℝ, φ ξ • HilbertTensor.lTensor ℌ
        (expField 1 (∑ k : Fin n, (ξ k : ℂ) • (h k : ℌ))).toLinearIsometry.toContinuousLinearMap
          (weightedAnnihilate S ψ)) +
      ∑ j : Fin n, ∫ ξ : Fin n → ℝ, tmulLeft (S.toPMap (h j))
        (((Complex.I * (ξ j : ℂ)) * φ ξ) •
          expField 1 (∑ k : Fin n, (ξ k : ℂ) • (h k : ℌ)) ψ.1) := by
    rw [← integral_finsetSum Finset.univ (fun j _ => hterm2_int j),
      ← integral_add hterm1_int (integrable_finsetSum Finset.univ fun j _ => hterm2_int j)]
    exact integral_congr_ae (Eventually.of_forall hAv_eq)
  rw [hsplit_int]
  congr 1
  · have hsub0 : (∫ ξ : Fin n → ℝ, φ ξ • HilbertTensor.lTensor ℌ
        (expField 1 (∑ k : Fin n, (ξ k : ℂ) • (h k : ℌ))).toLinearIsometry.toContinuousLinearMap
          (weightedAnnihilate S ψ)) -
        HilbertTensor.lTensor ℌ (fockMulOp J b hb _ hM_mem) (weightedAnnihilate S ψ) = 0 := by
      refine eq_zero_of_forall_contractLeft_eq_zero (D := ⊤) dense_univ fun φ₀ => ?_
      rw [map_sub, ← (contractLeft (φ₀ : ℌ)).integral_comp_comm hterm1_int, contractLeft_lTensor]
      have hctr_eq : ∫ ξ : Fin n → ℝ, contractLeft (φ₀ : ℌ)
          (φ ξ • HilbertTensor.lTensor ℌ
            (expField 1 (∑ k : Fin n, (ξ k : ℂ) • (h k : ℌ))).toLinearIsometry.toContinuousLinearMap
              (weightedAnnihilate S ψ)) =
          fockMulOp J b hb _ hM_mem (contractLeft (φ₀ : ℌ) (weightedAnnihilate S ψ)) := by
        obtain ⟨hM_mem', hM_eq'⟩ := fockMulOp_fourier_eq_integral J b hb hφ_int hF
          (fun j => (h j : ℌ)) hh (contractLeft (φ₀ : ℌ) (weightedAnnihilate S ψ))
        rw [fockMulOp_congr_ae J b hb hM_mem hM_mem' EventuallyEq.rfl, hM_eq']
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        dsimp only
        rw [map_smul, contractLeft_lTensor]
        rfl
      rw [hctr_eq, sub_self]
    exact sub_eq_zero.mp hsub0
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [(tmulLeft (S.toPMap (h j))).integral_comp_comm (hvecj_int j), ← hMd_eq j]

/-- Step A1: Malliavin chain rule for Gaussian-mollified compactly supported `C_b^1` cylinder functions
via `weightedAnnihilate_fourier_integral`. -/
private lemma weightedAnnihilate_gaussMollify (S : SelfAdjointOperator ℌ) {n : ℕ}
    (h : Fin n → S.toPMap.domain) (hh : ∀ j, J.IsReal (h j : ℌ))
    {G : (Fin n → ℝ) → ℝ} (hG : IsCb1 G) (hGc : HasCompactSupport G)
    {ε : ℝ} (hε : 0 < ε) (ψ : (weightedAnnihilate S).domain) :
    ∃ (hM_mem : MemLp (fun q => (gaussMollify ε G (qFieldTuple b (fun j => (h j : ℌ)) q) : ℂ))
        ⊤ (qMeasure ι))
      (hMd_mem : ∀ j, MemLp (fun q => (gaussMollify ε (partialDeriv G j)
          (qFieldTuple b (fun k => (h k : ℌ)) q) : ℂ)) ⊤ (qMeasure ι))
      (hdom : fockMulOp J b hb _ hM_mem ψ.1 ∈ (weightedAnnihilate S).domain),
      weightedAnnihilate S ⟨fockMulOp J b hb _ hM_mem ψ.1, hdom⟩ =
        HilbertTensor.lTensor ℌ (fockMulOp J b hb _ hM_mem) (weightedAnnihilate S ψ) +
          ∑ j : Fin n, tmulLeft (S.toPMap (h j))
            (fockMulOp J b hb _ (hMd_mem j) ψ.1) := by
  have hG_int : Integrable G volume := hG.contDiff.continuous.integrable_of_hasCompactSupport hGc
  obtain ⟨hφ_cont, hφ_wt, hfourier⟩ := gaussMollify_fourier hε hG_int
  exact weightedAnnihilate_fourier_integral J b hb S h hh hφ_cont hφ_wt
    hfourier (fun j => gaussMollify_partialDeriv_fourier hε hG hGc j) ψ

/-- Step A2: Malliavin chain rule for compactly supported `C_b^1` cylinder functions by sending
`ε_k = 1 / (k + 1) → 0`. -/
private lemma weightedAnnihilate_cylOp_compact (S : SelfAdjointOperator ℌ) {n : ℕ}
    (h : Fin n → S.toPMap.domain) (hh : ∀ j, J.IsReal (h j : ℌ))
    {G : (Fin n → ℝ) → ℝ} (hG : IsCb1 G) (hGc : HasCompactSupport G)
    (ψ : (weightedAnnihilate S).domain) :
    ∃ hmem : cylOp J b hb (fun j => (h j : ℌ)) hG ψ.1 ∈ (weightedAnnihilate S).domain,
      weightedAnnihilate S ⟨cylOp J b hb (fun j => (h j : ℌ)) hG ψ.1, hmem⟩ =
        HilbertTensor.lTensor ℌ (cylOp J b hb (fun j => (h j : ℌ)) hG) (weightedAnnihilate S ψ) +
          cylGradOp J b hb S h hG ψ.1 := by
  obtain ⟨MG, hMG_nn, hMG⟩ := hG.bdd
  obtain ⟨MG', hMG'_nn, hMG'⟩ := hG.grad_bdd
  choose hM_mem hMd_mem hdom_k hA_k using fun k : ℕ =>
    weightedAnnihilate_gaussMollify J b hb S h hh hG hGc
      (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity) ψ
  have hX_strong : ∀ u : FockSpace ℌ,
      Tendsto (fun k : ℕ => fockMulOp J b hb _ (hM_mem k) u) atTop
        (𝓝 (cylOp J b hb (fun j => (h j : ℌ)) hG u)) := fun u =>
    fockMulOp_tendsto_strong J b hb hM_mem (cylMemLp b _ hG) hMG_nn
      (fun k => Eventually.of_forall fun q => by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact abs_gaussMollify_le (by positivity) hMG_nn hMG _)
      (Eventually.of_forall fun q =>
        (Complex.continuous_ofReal.tendsto _).comp
          (gaussMollify_tendsto hG.contDiff.continuous hMG_nn hMG _))
      u
  have hX_lim := hX_strong ψ.1
  have hlT_lim : Tendsto (fun k : ℕ => HilbertTensor.lTensor ℌ (fockMulOp J b hb _ (hM_mem k))
      (weightedAnnihilate S ψ)) atTop
      (𝓝 (HilbertTensor.lTensor ℌ (cylOp J b hb (fun j => (h j : ℌ)) hG) (weightedAnnihilate S ψ))) :=
    lTensor_tendsto_strong hMG_nn
      (Eventually.of_forall fun k =>
        norm_fockMulOp_le_of_ae_bound J b hb (hM_mem k) hMG_nn (Eventually.of_forall fun q => by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact abs_gaussMollify_le (by positivity) hMG_nn hMG _))
      (norm_fockMulOp_le_of_ae_bound J b hb (cylMemLp b _ hG) hMG_nn (Eventually.of_forall fun q => by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hMG _))
      hX_strong (weightedAnnihilate S ψ)
  have hgrad_lim : Tendsto (fun k : ℕ => ∑ j : Fin n, tmulLeft (S.toPMap (h j))
      (fockMulOp J b hb _ (hMd_mem k j) ψ.1)) atTop (𝓝 (cylGradOp J b hb S h hG ψ.1)) := by
    simp only [cylGradOp, sum_apply, ContinuousLinearMap.comp_apply]
    refine tendsto_finsetSum Finset.univ fun j _ => ?_
    exact ((tmulLeft (S.toPMap (h j))).continuous.tendsto _).comp
      (fockMulOp_tendsto_strong J b hb (fun k => hMd_mem k j) (cylPartialMemLp b _ hG j) hMG'_nn
        (fun k => Eventually.of_forall fun q => by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact abs_gaussMollify_le (by positivity) hMG'_nn (fun x => hMG' x j) _)
        (Eventually.of_forall fun q =>
          (Complex.continuous_ofReal.tendsto _).comp
            (gaussMollify_tendsto (hG.continuous_partialDeriv j) hMG'_nn (fun x => hMG' x j) _))
        ψ.1)
  have hgraph_lim := hX_lim.prodMk_nhds (hlT_lim.add hgrad_lim)
  have hgraph_mem : (cylOp J b hb (fun j => (h j : ℌ)) hG ψ.1,
      HilbertTensor.lTensor ℌ (cylOp J b hb (fun j => (h j : ℌ)) hG) (weightedAnnihilate S ψ) +
        cylGradOp J b hb S h hG ψ.1) ∈ (weightedAnnihilate S).graph :=
    (weightedAnnihilate_isClosed S).mem_of_tendsto hgraph_lim
      (Eventually.of_forall fun k =>
        (LinearPMap.mem_graph_iff (weightedAnnihilate S)).mpr
          ⟨⟨fockMulOp J b hb _ (hM_mem k) ψ.1, hdom_k k⟩, rfl, hA_k k⟩)
  obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff (weightedAnnihilate S)).mp hgraph_mem
  dsimp only at hy1 hy2
  have hmem : cylOp J b hb (fun j => (h j : ℌ)) hG ψ.1 ∈ (weightedAnnihilate S).domain := hy1 ▸ y.2
  refine ⟨hmem, ?_⟩
  rw [← hy2]; congr 1; exact Subtype.ext hy1.symm

/-- **Cylinder operator Malliavin chain rule (Step 2 of Multiplier Lemma)**:
for every `n : ℕ`, `J`-real `h : Fin n → D(S)`, `IsCb1 F`, and `ψ ∈ D(a_S)`:
`cylOp ... ψ ∈ D(a_S)` and `a_S (cylOp ... ψ) = (1 ⊗̂ cylOp ...) (a_S ψ) + cylGradOp ... ψ`. -/
theorem weightedAnnihilate_cylOp (S : SelfAdjointOperator ℌ) {n : ℕ}
    (h : Fin n → S.toPMap.domain) (hh : ∀ j, J.IsReal (h j : ℌ))
    {F : (Fin n → ℝ) → ℝ} (hF : IsCb1 F) (ψ : (weightedAnnihilate S).domain) :
    ∃ hmem : cylOp J b hb (fun j => (h j : ℌ)) hF ψ.1 ∈ (weightedAnnihilate S).domain,
      weightedAnnihilate S ⟨cylOp J b hb (fun j => (h j : ℌ)) hF ψ.1, hmem⟩ =
        HilbertTensor.lTensor ℌ (cylOp J b hb (fun j => (h j : ℌ)) hF) (weightedAnnihilate S ψ) +
          cylGradOp J b hb S h hF ψ.1 := by
  obtain ⟨MF, hMF_nn, hMF⟩ := hF.bdd
  obtain ⟨MF', hMF'_nn, hMF'⟩ := hF.grad_bdd
  obtain ⟨Mb, hMb_nn, hMb⟩ := exists_bound_deriv_bump1D
  let G_k : ℕ → (Fin n → ℝ) → ℝ := fun k x => bumpFin n ((k : ℝ) + 1) x * F x
  have hGk_grad_bd : ∀ (k : ℕ) (x : Fin n → ℝ) (j : Fin n),
      |partialDeriv (G_k k) j x| ≤ Mb * MF + MF' := by
    intro k x j
    set R : ℝ := (k : ℝ) + 1
    have hR : 0 < R := by positivity
    have hbump_cd : ContDiff ℝ 1 (bumpFin n R) := contDiff_bumpFin n R
    have hderiv_bump : HasDerivAt (fun t : ℝ => bumpFin n R (x + t • Pi.single j (1 : ℝ)))
        (R⁻¹ * deriv bump1D (x j / R) *
          ∏ i ∈ Finset.univ.erase j, bump1D (x i / R)) 0 := by
      have heq : (fun t : ℝ => bumpFin n R (x + t • Pi.single j (1 : ℝ))) =
          fun t : ℝ => bump1D ((x j + t) / R) * ∏ i ∈ Finset.univ.erase j, bump1D (x i / R) := by
        ext t
        unfold bumpFin
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        congr 1
        · simp [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same]
        · refine Finset.prod_congr rfl fun i hi => by
            simp [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
      rw [heq]
      have hd1 : HasDerivAt (fun t : ℝ => (x j + t) / R) (1 / R) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (x j)).div_const R
      have hd2 : HasDerivAt (fun t : ℝ => bump1D ((x j + t) / R))
          (deriv bump1D (x j / R) * (1 / R)) 0 := by
        have hcd : DifferentiableAt ℝ bump1D ((x j + 0) / R) := by
          rw [add_zero]; exact contDiff_bump1D.differentiable (by norm_num) (x j / R)
        have hcomp : HasDerivAt (bump1D ∘ fun t : ℝ => (x j + t) / R)
            (deriv bump1D ((x j + 0) / R) * (1 / R)) 0 := hcd.hasDerivAt.comp (0 : ℝ) hd1
        have hcomp' : HasDerivAt (fun t : ℝ => bump1D ((x j + t) / R))
            (deriv bump1D ((x j + 0) / R) * (1 / R)) 0 := hcomp
        rwa [add_zero] at hcomp'
      have hd3 := hd2.mul_const (∏ i ∈ Finset.univ.erase j, bump1D (x i / R))
      convert hd3 using 1; ring
    have hdG : HasDerivAt (fun t : ℝ => G_k k (x + t • Pi.single j (1 : ℝ)))
        ((R⁻¹ * deriv bump1D (x j / R) * ∏ i ∈ Finset.univ.erase j, bump1D (x i / R)) * F x +
          bumpFin n R x * partialDeriv F j x) 0 := by
      have h1 := hderiv_bump.fun_mul (hF.hasDerivAt_coord x j)
      simpa [G_k, R] using h1
    have hfdG : HasDerivAt (fun t : ℝ => G_k k (x + t • Pi.single j (1 : ℝ)))
        (partialDeriv (G_k k) j x) 0 := by
      have hfd := ((hbump_cd.mul hF.contDiff).differentiable (by norm_num) x).hasFDerivAt
      have hline : HasDerivAt (fun t : ℝ => x + t • (Pi.single j (1 : ℝ) : Fin n → ℝ))
          (Pi.single j 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add x
      have hfd0 : HasFDerivAt (G_k k) (fderiv ℝ (G_k k) x)
          (x + (0 : ℝ) • (Pi.single j (1 : ℝ) : Fin n → ℝ)) := by
        simpa [G_k, R] using hfd
      exact hfd0.comp_hasDerivAt 0 hline
    rw [hfdG.unique hdG]
    have hprod_le : |∏ i ∈ Finset.univ.erase j, bump1D (x i / R)| ≤ 1 := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => bump1D_nonneg _)]
      exact prod_le_one_nonneg (fun _ _ => bump1D_nonneg _) (fun _ _ => bump1D_le_one _)
    have hRinv : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by dsimp only [R]; linarith [Nat.cast_nonneg (α := ℝ) k])
    calc |(R⁻¹ * deriv bump1D (x j / R) * ∏ i ∈ Finset.univ.erase j, bump1D (x i / R)) * F x +
            bumpFin n R x * partialDeriv F j x|
        ≤ |(R⁻¹ * deriv bump1D (x j / R) * ∏ i ∈ Finset.univ.erase j, bump1D (x i / R)) * F x| +
            |bumpFin n R x * partialDeriv F j x| := abs_add_le _ _
      _ = R⁻¹ * |deriv bump1D (x j / R)| * |∏ i ∈ Finset.univ.erase j, bump1D (x i / R)| * |F x| +
            bumpFin n R x * |partialDeriv F j x| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hR),
            abs_of_nonneg (bumpFin_nonneg n R x)]
      _ ≤ 1 * Mb * 1 * MF + 1 * MF' := by
          have h1 : R⁻¹ * |deriv bump1D (x j / R)| ≤ 1 * Mb :=
            mul_le_mul hRinv (hMb _) (abs_nonneg _) zero_le_one
          have h2 : R⁻¹ * |deriv bump1D (x j / R)| * |∏ i ∈ Finset.univ.erase j, bump1D (x i / R)| ≤
              1 * Mb * 1 :=
            mul_le_mul h1 hprod_le (abs_nonneg _) (by positivity)
          have h3 := mul_le_mul h2 (hMF x) (abs_nonneg _) (by positivity)
          have h4 : bumpFin n R x * |partialDeriv F j x| ≤ 1 * MF' :=
            mul_le_mul (bumpFin_le_one n R x) (hMF' x j) (abs_nonneg _) zero_le_one
          linarith
      _ = Mb * MF + MF' := by ring
  have hGk_cb1 : ∀ k : ℕ, IsCb1 (G_k k) := by
    intro k
    set R : ℝ := (k : ℝ) + 1
    have hbump_cd : ContDiff ℝ 1 (bumpFin n R) := contDiff_bumpFin n R
    refine ⟨hbump_cd.mul hF.contDiff, ⟨MF, hMF_nn, fun x => ?_⟩,
      ⟨Mb * MF + MF', by positivity, fun x j => hGk_grad_bd k x j⟩⟩
    dsimp only [G_k]
    rw [abs_mul, abs_of_nonneg (bumpFin_nonneg n R x)]
    calc bumpFin n R x * |F x| ≤ 1 * MF :=
          mul_le_mul (bumpFin_le_one n R x) (hMF x) (abs_nonneg _) zero_le_one
      _ = MF := one_mul _
  have hGk_comp : ∀ k : ℕ, HasCompactSupport (G_k k) := fun k =>
    (hasCompactSupport_bumpFin n (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mul_right
  -- Pointwise eventual equality `G_k k x = F x` and `partialDeriv (G_k k) j x = partialDeriv F j x`
  have hGk_ev : ∀ x : Fin n → ℝ, ∀ᶠ k : ℕ in atTop,
      G_k k x = F x ∧ ∀ j : Fin n, partialDeriv (G_k k) j x = partialDeriv F j x := by
    intro x
    obtain ⟨K, hK⟩ := exists_nat_gt (∑ j : Fin n, |x j| + 1)
    refine eventually_atTop.mpr ⟨K, fun k hk => ?_⟩
    set R : ℝ := (k : ℝ) + 1
    have hR : 0 < R := by positivity
    have hsmall : ∀ j : Fin n, |x j| + 1 < R := fun j => by
      have h1 : |x j| ≤ ∑ i : Fin n, |x i| :=
        Finset.single_le_sum (f := fun i : Fin n => |x i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      have hk' : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      dsimp only [R]; linarith
    have heq_nbd : G_k k =ᶠ[𝓝 x] F := by
      have hopen : IsOpen (⋂ j : Fin n, {y : Fin n → ℝ | |y j| < R}) :=
        isOpen_iInter_of_finite fun j =>
          isOpen_lt (continuous_abs.comp (continuous_apply j)) continuous_const
      have hmem : x ∈ ⋂ j : Fin n, {y : Fin n → ℝ | |y j| < R} :=
        Set.mem_iInter.mpr fun j => by change |x j| < R; linarith [hsmall j]
      filter_upwards [hopen.mem_nhds hmem] with y hy
      dsimp only [G_k]
      have hb1 : bumpFin n R y = 1 := by
        unfold bumpFin
        refine Finset.prod_eq_one fun j _ => bump1D_eq_one_of_abs_le_one ?_
        rw [abs_div, abs_of_pos hR, div_le_one hR]
        exact (Set.mem_iInter.mp hy j).le
      rw [hb1, one_mul]
    refine ⟨heq_nbd.eq_of_nhds, fun j => ?_⟩
    unfold partialDeriv
    rw [heq_nbd.fderiv_eq]
  -- Pass `k → ∞` via `weightedAnnihilate_cylOp_compact` + DCT + `weightedAnnihilate_isClosed`
  choose hdom_k hA_k using fun k : ℕ =>
    weightedAnnihilate_cylOp_compact J b hb S h hh (hGk_cb1 k) (hGk_comp k) ψ
  have hX_strong : ∀ u : FockSpace ℌ,
      Tendsto (fun k : ℕ => cylOp J b hb (fun j => (h j : ℌ)) (hGk_cb1 k) u) atTop
        (𝓝 (cylOp J b hb (fun j => (h j : ℌ)) hF u)) := fun u =>
    fockMulOp_tendsto_strong J b hb (fun k => cylMemLp b _ (hGk_cb1 k)) (cylMemLp b _ hF) hMF_nn
      (fun k => Eventually.of_forall fun q => by
        rw [Complex.norm_real, Real.norm_eq_abs]
        dsimp only [G_k]
        rw [abs_mul, abs_of_nonneg (bumpFin_nonneg n _ _)]
        calc bumpFin n ((k : ℝ) + 1) _ * |F _| ≤ 1 * MF :=
              mul_le_mul (bumpFin_le_one n _ _) (hMF _) (abs_nonneg _) zero_le_one
          _ = MF := one_mul _)
      (Eventually.of_forall fun q =>
        tendsto_const_nhds.congr'
          ((hGk_ev (qFieldTuple b (fun j => (h j : ℌ)) q)).mono fun k hk => by
            dsimp only; rw [hk.1]))
      u
  have hX_lim := hX_strong ψ.1
  have hlT_lim : Tendsto (fun k : ℕ => HilbertTensor.lTensor ℌ
      (cylOp J b hb (fun j => (h j : ℌ)) (hGk_cb1 k)) (weightedAnnihilate S ψ)) atTop
      (𝓝 (HilbertTensor.lTensor ℌ (cylOp J b hb (fun j => (h j : ℌ)) hF) (weightedAnnihilate S ψ))) :=
    lTensor_tendsto_strong hMF_nn
      (Eventually.of_forall fun k =>
        norm_fockMulOp_le_of_ae_bound J b hb _ hMF_nn (Eventually.of_forall fun q => by
          rw [Complex.norm_real, Real.norm_eq_abs]
          dsimp only [G_k]
          rw [abs_mul, abs_of_nonneg (bumpFin_nonneg n _ _)]
          calc bumpFin n ((k : ℝ) + 1) _ * |F _| ≤ 1 * MF :=
                mul_le_mul (bumpFin_le_one n _ _) (hMF _) (abs_nonneg _) zero_le_one
            _ = MF := one_mul _))
      (norm_fockMulOp_le_of_ae_bound J b hb _ hMF_nn (Eventually.of_forall fun q => by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hMF _))
      hX_strong (weightedAnnihilate S ψ)
  have hgrad_lim : Tendsto (fun k : ℕ => cylGradOp J b hb S h (hGk_cb1 k) ψ.1) atTop
      (𝓝 (cylGradOp J b hb S h hF ψ.1)) := by
    simp only [cylGradOp, sum_apply, ContinuousLinearMap.comp_apply]
    refine tendsto_finsetSum Finset.univ fun j _ => ?_
    exact ((tmulLeft (S.toPMap (h j))).continuous.tendsto _).comp
      (fockMulOp_tendsto_strong J b hb
        (fun k => cylPartialMemLp b (fun i => (h i : ℌ)) (hGk_cb1 k) j)
        (cylPartialMemLp b (fun i => (h i : ℌ)) hF j)
        (by positivity : 0 ≤ Mb * MF + MF')
        (fun k => Eventually.of_forall fun q => by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact hGk_grad_bd k _ j)
        (Eventually.of_forall fun q =>
          tendsto_const_nhds.congr'
            ((hGk_ev (qFieldTuple b (fun i => (h i : ℌ)) q)).mono fun k hk => by
              dsimp only; rw [hk.2 j]))
        ψ.1)
  have hgraph_lim := hX_lim.prodMk_nhds (hlT_lim.add hgrad_lim)
  have hgraph_mem : (cylOp J b hb (fun j => (h j : ℌ)) hF ψ.1,
      HilbertTensor.lTensor ℌ (cylOp J b hb (fun j => (h j : ℌ)) hF) (weightedAnnihilate S ψ) +
        cylGradOp J b hb S h hF ψ.1) ∈ (weightedAnnihilate S).graph :=
    (weightedAnnihilate_isClosed S).mem_of_tendsto hgraph_lim
      (Eventually.of_forall fun k =>
        (LinearPMap.mem_graph_iff (weightedAnnihilate S)).mpr
          ⟨⟨cylOp J b hb (fun j => (h j : ℌ)) (hGk_cb1 k) ψ.1, hdom_k k⟩, rfl, hA_k k⟩)
  obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff (weightedAnnihilate S)).mp hgraph_mem
  dsimp only at hy1 hy2
  have hmem : cylOp J b hb (fun j => (h j : ℌ)) hF ψ.1 ∈ (weightedAnnihilate S).domain := hy1 ▸ y.2
  refine ⟨hmem, ?_⟩
  rw [← hy2]; congr 1; exact Subtype.ext hy1.symm

end CylinderOps

/-! ### 5. Weighted Total Annihilation Identity, Class `𝒞`, and Multiplier Lemma `(i)–(vi)` -/

section MultiplierAlgebra

variable {ℌ E : Type*}
variable [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace ℌ] [CompleteSpace E] in
/-- Composition rule for `HilbertTensor.lTensor ℌ`. -/
lemma lTensor_comp_apply (S T : E →L[ℂ] E) (z : HilbertTensor ℌ E) :
    HilbertTensor.lTensor ℌ (S.comp T) z =
      HilbertTensor.lTensor ℌ S (HilbertTensor.lTensor ℌ T z) := by
  induction z using Completion.induction_on with
  | hp =>
    exact isClosed_eq (HilbertTensor.lTensor ℌ (S.comp T)).continuous
      ((HilbertTensor.lTensor ℌ S).continuous.comp (HilbertTensor.lTensor ℌ T).continuous)
  | ih w =>
    induction w using TensorProduct.inductionOn with
    | tmul g u =>
      change HilbertTensor.lTensor ℌ (S.comp T) (tmulHilbert g u) =
        HilbertTensor.lTensor ℌ S (HilbertTensor.lTensor ℌ T (tmulHilbert g u))
      rw [HilbertTensor.lTensor_tmulHilbert, HilbertTensor.lTensor_tmulHilbert,
        HilbertTensor.lTensor_tmulHilbert]
      rfl
    | add a₁ a₂ ha₁ ha₂ =>
      rw [Completion.coe_add, map_add, map_add, map_add, ha₁, ha₂]

omit [CompleteSpace ℌ] [CompleteSpace E] in
/-- Additivity of `HilbertTensor.lTensor ℌ`. -/
lemma lTensor_add_apply (S T : E →L[ℂ] E) (z : HilbertTensor ℌ E) :
    HilbertTensor.lTensor ℌ (S + T) z =
      HilbertTensor.lTensor ℌ S z + HilbertTensor.lTensor ℌ T z := by
  induction z using Completion.induction_on with
  | hp =>
    exact isClosed_eq (HilbertTensor.lTensor ℌ (S + T)).continuous
      ((HilbertTensor.lTensor ℌ S).continuous.add (HilbertTensor.lTensor ℌ T).continuous)
  | ih w =>
    induction w using TensorProduct.inductionOn with
    | tmul g u =>
      change HilbertTensor.lTensor ℌ (S + T) (tmulHilbert g u) =
        HilbertTensor.lTensor ℌ S (tmulHilbert g u) + HilbertTensor.lTensor ℌ T (tmulHilbert g u)
      rw [HilbertTensor.lTensor_tmulHilbert, HilbertTensor.lTensor_tmulHilbert,
        HilbertTensor.lTensor_tmulHilbert, add_apply]
      change tmulLeft g (S u + T u) = tmulLeft g (S u) + tmulLeft g (T u)
      exact map_add (tmulLeft g) (S u) (T u)
    | add a₁ a₂ ha₁ ha₂ =>
      rw [Completion.coe_add, map_add, map_add, map_add, ha₁, ha₂]; abel

omit [CompleteSpace ℌ] in
/-- Adjoint identity for `HilbertTensor.lTensor ℌ`:
`⟪(1 ⊗̂ T) w, z⟫ = ⟪w, (1 ⊗̂ T†) z⟫`. -/
lemma inner_lTensor_left (T : E →L[ℂ] E) (w z : HilbertTensor ℌ E) :
    ⟪HilbertTensor.lTensor ℌ T w, z⟫_ℂ = ⟪w, HilbertTensor.lTensor ℌ T.adjoint z⟫_ℂ := by
  induction w using Completion.induction_on with
  | hp =>
    exact isClosed_eq ((HilbertTensor.lTensor ℌ T).continuous.inner continuous_const)
      (continuous_id.inner continuous_const)
  | ih u =>
    induction u using TensorProduct.inductionOn with
    | tmul g₁ v₁ =>
      induction z using Completion.induction_on with
      | hp =>
        exact isClosed_eq (continuous_const.inner continuous_id)
          (continuous_const.inner (HilbertTensor.lTensor ℌ T.adjoint).continuous)
      | ih u' =>
        induction u' using TensorProduct.inductionOn with
        | tmul g₂ v₂ =>
          change ⟪HilbertTensor.lTensor ℌ T (tmulHilbert g₁ v₁), tmulHilbert g₂ v₂⟫_ℂ =
            ⟪tmulHilbert g₁ v₁, HilbertTensor.lTensor ℌ T.adjoint (tmulHilbert g₂ v₂)⟫_ℂ
          rw [HilbertTensor.lTensor_tmulHilbert, HilbertTensor.lTensor_tmulHilbert,
            inner_tmulHilbert, inner_tmulHilbert, ContinuousLinearMap.adjoint_inner_right]
        | add b₁ b₂ hb₁ hb₂ =>
          rw [Completion.coe_add, inner_add_right, map_add, inner_add_right, hb₁, hb₂]
    | add a₁ a₂ ha₁ ha₂ =>
      rw [Completion.coe_add, map_add, inner_add_left, inner_add_left, ha₁, ha₂]

omit [CompleteSpace ℌ] in
/-- Self-adjointness of `1 ⊗̂ T` when `T† = T`. -/
lemma inner_lTensor_selfAdjoint {T : E →L[ℂ] E} (hT : T.adjoint = T)
    (w z : HilbertTensor ℌ E) :
    ⟪HilbertTensor.lTensor ℌ T w, z⟫_ℂ = ⟪w, HilbertTensor.lTensor ℌ T z⟫_ℂ := by
  rw [inner_lTensor_left, hT]

omit [CompleteSpace ℌ] in
/-- `1 ⊗̂ U` preserves norms when `U` is a unitary (`LinearIsometryEquiv`). -/
lemma norm_lTensor_unitary (U : E ≃ₗᵢ[ℂ] E) (z : HilbertTensor ℌ E) :
    ‖HilbertTensor.lTensor ℌ U.toLinearIsometry.toContinuousLinearMap z‖ = ‖z‖ := by
  have hAdj : U.toLinearIsometry.toContinuousLinearMap.adjoint.comp
      U.toLinearIsometry.toContinuousLinearMap = ContinuousLinearMap.id ℂ E := by
    ext v; refine ext_inner_left ℂ fun w => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.id_apply]
    exact U.inner_map_map w v
  have hsq : ‖HilbertTensor.lTensor ℌ U.toLinearIsometry.toContinuousLinearMap z‖ ^ 2 = ‖z‖ ^ 2 := by
    have h1 : ⟪HilbertTensor.lTensor ℌ U.toLinearIsometry.toContinuousLinearMap z,
        HilbertTensor.lTensor ℌ U.toLinearIsometry.toContinuousLinearMap z⟫_ℂ = ⟪z, z⟫_ℂ := by
      rw [inner_lTensor_left, ← lTensor_comp_apply, hAdj]
      have hid : HilbertTensor.lTensor ℌ (ContinuousLinearMap.id ℂ E) z = z := by
        induction z using Completion.induction_on with
        | hp => exact isClosed_eq (HilbertTensor.lTensor ℌ _).continuous continuous_id
        | ih u =>
          induction u using TensorProduct.inductionOn with
          | tmul g v =>
            change HilbertTensor.lTensor ℌ (ContinuousLinearMap.id ℂ E) (tmulHilbert g v) =
              tmulHilbert g v
            rw [HilbertTensor.lTensor_tmulHilbert]; rfl
          | add a₁ a₂ ha₁ ha₂ => rw [Completion.coe_add, map_add, ha₁, ha₂]
      rw [hid]
    have hre := congrArg Complex.re h1
    change RCLike.re ⟪HilbertTensor.lTensor ℌ U.toLinearIsometry.toContinuousLinearMap z,
        HilbertTensor.lTensor ℌ U.toLinearIsometry.toContinuousLinearMap z⟫_ℂ =
      RCLike.re ⟪z, z⟫_ℂ at hre
    rwa [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hre
  nlinarith [norm_nonneg (HilbertTensor.lTensor ℌ U.toLinearIsometry.toContinuousLinearMap z),
    norm_nonneg z]

/-- Identity operator bundled as a `SelfAdjointOperator ℌ`. -/
def idSelfAdjointOp : SelfAdjointOperator ℌ :=
  SelfAdjointOperator.ofCLM (ContinuousLinearMap.id ℂ ℌ) ContinuousLinearMap.adjoint_id

/-- **Identification `weightedAnnihilate id = totalAnnihilate`**: for weight `S = 1`, the maximal
weighted annihilation operator coincides identically with `Fock.totalAnnihilate` on `numFormDomain ℌ`. -/
theorem weightedAnnihilate_id_eq_totalAnnihilate :
    weightedAnnihilate (idSelfAdjointOp (ℌ := ℌ)) = totalAnnihilate := by
  have hle1 : totalAnnihilate ≤ weightedAnnihilate (idSelfAdjointOp (ℌ := ℌ)) := by
    have hdom : ∀ ψ : (totalAnnihilate (ℌ := ℌ)).domain,
        ∃ hmem : ψ.1 ∈ (weightedAnnihilate (idSelfAdjointOp (ℌ := ℌ))).domain,
          weightedAnnihilate (idSelfAdjointOp (ℌ := ℌ)) ⟨ψ.1, hmem⟩ = totalAnnihilate ψ := by
      intro ψ
      refine weightedAnnihilate_eq_of_contractLeft (idSelfAdjointOp (ℌ := ℌ)) fun φ => ?_
      refine ⟨numFormDomain_le_createDomain (φ : ℌ) ψ.2, ?_⟩
      exact contractLeft_totalAnnihilate (φ : ℌ) ψ
    refine ⟨fun ψ hψ => (hdom ⟨ψ, hψ⟩).1, ?_⟩
    intro x y hxy
    have h1 := (hdom x).2
    have hxy' : (⟨x.1, (hdom x).1⟩ : (weightedAnnihilate (idSelfAdjointOp (ℌ := ℌ))).domain) = y :=
      Subtype.ext hxy
    exact (hxy' ▸ h1).symm
  have hle2 : weightedAnnihilate (idSelfAdjointOp (ℌ := ℌ)) ≤ totalAnnihilate := by
    have hdom : ∀ ψ : (weightedAnnihilate (idSelfAdjointOp (ℌ := ℌ))).domain,
        ∃ hmem : ψ.1 ∈ (totalAnnihilate (ℌ := ℌ)).domain,
          totalAnnihilate ⟨ψ.1, hmem⟩ = weightedAnnihilate (idSelfAdjointOp (ℌ := ℌ)) ψ := by
      intro ψ
      set η : HilbertTensor ℌ (FockSpace ℌ) := weightedAnnihilate (idSelfAdjointOp (ℌ := ℌ)) ψ
      set w : lp (fun n : ℕ => HilbertTensor ℌ (SymHilbert n ℌ)) 2 := hilbertTensorFockEquiv ℌ η
      have hw_coord : ∀ n : ℕ,
          w n = (Real.sqrt (n + 1 : ℝ) : ℂ) • SymHilbert.splitHead n ℌ (ψ.1 (n + 1)) := by
        intro n
        have hsub0 : w n - (Real.sqrt (n + 1 : ℝ) : ℂ) • SymHilbert.splitHead n ℌ (ψ.1 (n + 1)) = 0 := by
          refine eq_zero_of_forall_contractLeft_eq_zero (D := ⊤) dense_univ fun φ => ?_
          rw [map_sub, map_smul]
          obtain ⟨hψ_cr, hctr⟩ := weightedAnnihilate_contractLeft (idSelfAdjointOp (ℌ := ℌ)) ψ
            ⟨(φ : ℌ), trivial⟩
          have h1 : contractLeft (φ : ℌ) (w n) = (contractLeft (φ : ℌ) η) n := by
            have hsym := contractLeft_hilbertTensorFockEquiv_symm (φ : ℌ) w n
            rw [LinearIsometryEquiv.symm_apply_apply] at hsym
            exact hsym.symm
          have h2 : (contractLeft (φ : ℌ) η) n = annihilateSector n (φ : ℌ) (ψ.1 (n + 1)) := by
            rw [hctr]; rfl
          have h3 : annihilateSector n (φ : ℌ) (ψ.1 (n + 1)) =
              (Real.sqrt (n + 1 : ℝ) : ℂ) •
                contractLeft (φ : ℌ) (SymHilbert.splitHead n ℌ (ψ.1 (n + 1))) := by
            rw [annihilateSector_eq_contractLeft_splitHead]
            rfl
          rw [h1, h2, h3, sub_self]
        exact sub_eq_zero.mp hsub0
      have hsumm_w : Summable fun n : ℕ => ‖w n‖ ^ 2 := by
        have hm := lp.memℓp w
        rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)] at hm
        simpa using hm
      have hsumm_shift : Summable fun n : ℕ => ((n + 1 : ℕ) : ℝ) * ‖ψ.1 (n + 1)‖ ^ 2 := by
        refine hsumm_w.congr fun n => ?_
        rw [hw_coord n, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          (SymHilbert.splitHead n ℌ).norm_map, mul_pow, Real.sq_sqrt (by positivity), Nat.cast_add,
          Nat.cast_one]
      have hmem : ψ.1 ∈ (totalAnnihilate (ℌ := ℌ)).domain := by
        change Summable fun n : ℕ => (n : ℝ) * ‖ψ.1 n‖ ^ 2
        exact (summable_nat_add_iff 1).mp hsumm_shift
      refine ⟨hmem, ?_⟩
      apply (hilbertTensorFockEquiv ℌ).injective
      refine lp.ext (funext fun n => ?_)
      rw [hilbertTensorFockEquiv_totalAnnihilate ⟨ψ.1, hmem⟩ n]
      exact (hw_coord n).symm
    refine ⟨fun ψ hψ => (hdom ⟨ψ, hψ⟩).1, ?_⟩
    intro x y hxy
    have h1 := (hdom x).2
    have hxy' : (⟨x.1, (hdom x).1⟩ : (totalAnnihilate (ℌ := ℌ)).domain) = y := Subtype.ext hxy
    exact (hxy' ▸ h1).symm
  exact le_antisymm hle2 hle1

/-- The **carré du champ** operator `Γ_G := 2 G† G : FockSpace ℌ →L[ℂ] FockSpace ℌ`
associated to a bounded Malliavin gradient `G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ)`,
normalized so that `‖G ψ‖² = (1 / 2) Re ⟪ψ, Γ_G ψ⟫`. -/
def carreDuChamp (G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ)) :
    FockSpace ℌ →L[ℂ] FockSpace ℌ :=
  (2 : ℂ) • (G.adjoint.comp G)

omit [CompleteSpace ℌ] in
lemma carreDuChamp_isSelfAdjoint (G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ)) :
    (carreDuChamp G).adjoint = carreDuChamp G := by
  unfold carreDuChamp
  rw [map_smulₛₗ, map_ofNat (starRingEnd ℂ) 2, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]

omit [CompleteSpace ℌ] in
lemma inner_carreDuChamp (G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ))
    (u v : FockSpace ℌ) :
    ⟪u, carreDuChamp G v⟫_ℂ = (2 : ℂ) * ⟪G u, G v⟫_ℂ := by
  unfold carreDuChamp
  rw [smul_apply, ContinuousLinearMap.comp_apply, inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right]

omit [CompleteSpace ℌ] in
lemma norm_sq_eq_half_re_inner_carreDuChamp
    (G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ)) (ψ : FockSpace ℌ) :
    ‖G ψ‖ ^ 2 = (1 / 2 : ℝ) * (⟪ψ, carreDuChamp G ψ⟫_ℂ).re := by
  rw [inner_carreDuChamp]
  have hre : ((2 : ℂ) * ⟪G ψ, G ψ⟫_ℂ).re = 2 * ‖G ψ‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    change ((2 : ℝ) * ((‖G ψ‖ : ℂ) ^ 2)).re = _
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre]; ring

omit [CompleteSpace ℌ] in
lemma carreDuChamp_nonneg (G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ))
    (ψ : FockSpace ℌ) :
    0 ≤ (⟪ψ, carreDuChamp G ψ⟫_ℂ).re := by
  have h := norm_sq_eq_half_re_inner_carreDuChamp G ψ
  nlinarith [sq_nonneg ‖G ψ‖]

end MultiplierAlgebra

section ClassCAndMultiplierLemma

variable {ι ℌ : Type*}
variable [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
variable (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)

/-- Exact Q-space multiplier formula for `carreDuChamp (cylGradOp ...)` showing it lies in
`InFieldAlgebra J b hb`. -/
theorem carreDuChamp_cylGradOp_mem_inFieldAlgebra (S : SelfAdjointOperator ℌ) {n : ℕ}
    (h : Fin n → S.toPMap.domain) {F : (Fin n → ℝ) → ℝ} (hF : IsCb1 F) :
    InFieldAlgebra J b hb (carreDuChamp (cylGradOp J b hb S h hF)) := by
  let dF : Fin n → QSpace ι → ℂ := fun j q =>
    (partialDeriv F j (qFieldTuple b (fun k => (h k : ℌ)) q) : ℂ)
  have hdF_mem : ∀ j : Fin n, MemLp (dF j) ⊤ (qMeasure ι) := fun j =>
    cylPartialMemLp b (fun k => (h k : ℌ)) hF j
  let g_sym : QSpace ι → ℂ := fun q =>
    (2 : ℂ) * ∑ j : Fin n, ∑ j' : Fin n,
      ⟪S.toPMap (h j), S.toPMap (h j')⟫_ℂ * (dF j q * dF j' q)
  have hg_mem : MemLp g_sym ⊤ (qMeasure ι) := by
    refine MemLp.const_mul ?_ (2 : ℂ)
    refine memLp_finsetSum Finset.univ fun j _ => ?_
    refine memLp_finsetSum Finset.univ fun j' _ => ?_
    exact (memLp_top_mul (hdF_mem j) (hdF_mem j')).const_mul ⟪S.toPMap (h j), S.toPMap (h j')⟫_ℂ
  refine ⟨g_sym, hg_mem, ?_⟩
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun u => ?_
  rw [inner_carreDuChamp]
  -- Evaluate LHS = `2 * ⟪cylGradOp u, cylGradOp v⟫` as a Q-space integral
  have hterm_int : ∀ j j' : Fin n,
      ⟪fockMulOp J b hb (dF j) (hdF_mem j) u, fockMulOp J b hb (dF j') (hdF_mem j') v⟫_ℂ =
        ∫ q : QSpace ι, (dF j q * dF j' q) *
          (starRingEnd ℂ ((wisEquiv J b hb u : QSpace ι → ℂ) q) *
            (wisEquiv J b hb v : QSpace ι → ℂ) q) ∂qMeasure ι := fun j j' => by
    rw [← (wisEquiv J b hb).inner_map_map, wisEquiv_fockMulOp, wisEquiv_fockMulOp, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [qMulOp_coeFn (dF j) (hdF_mem j) (wisEquiv J b hb u),
      qMulOp_coeFn (dF j') (hdF_mem j') (wisEquiv J b hb v)] with q h1 h2
    rw [h1, h2, RCLike.inner_apply, map_mul]
    have hconj : starRingEnd ℂ (dF j q) = dF j q := Complex.conj_ofReal _
    rw [hconj]; ring
  have hint_pair : ∀ j j' : Fin n, Integrable (fun q : QSpace ι =>
      ⟪S.toPMap (h j), S.toPMap (h j')⟫_ℂ * ((dF j q * dF j' q) *
        (starRingEnd ℂ ((wisEquiv J b hb u : QSpace ι → ℂ) q) *
          (wisEquiv J b hb v : QSpace ι → ℂ) q))) (qMeasure ι) := fun j j' => by
    have h1 : Integrable (fun q : QSpace ι =>
        ((qMulOp (dF j) (hdF_mem j) (wisEquiv J b hb u) : QSpace ι → ℂ) q |> starRingEnd ℂ) *
          (qMulOp (dF j') (hdF_mem j') (wisEquiv J b hb v) : QSpace ι → ℂ) q) (qMeasure ι) := by
      have hprod := (Lp.memLp (qMulOp (dF j) (hdF_mem j) (wisEquiv J b hb u))).integrable_mul
        (Lp.memLp (qMulOp (dF j') (hdF_mem j') (wisEquiv J b hb v)))
      refine hprod.norm.mono'
        ((Complex.continuous_conj.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable _)).mul (Lp.aestronglyMeasurable _))
        (Eventually.of_forall fun q => by
          rw [norm_mul, Complex.norm_conj, ← norm_mul]; exact le_rfl)
    refine (h1.const_mul ⟪S.toPMap (h j), S.toPMap (h j')⟫_ℂ).congr ?_
    filter_upwards [qMulOp_coeFn (dF j) (hdF_mem j) (wisEquiv J b hb u),
      qMulOp_coeFn (dF j') (hdF_mem j') (wisEquiv J b hb v)] with q h1q h2q
    rw [h1q, h2q, map_mul]
    have hconj : starRingEnd ℂ (dF j q) = dF j q := Complex.conj_ofReal _
    rw [hconj]; ring
  have hLHS : (2 : ℂ) * ⟪cylGradOp J b hb S h hF u, cylGradOp J b hb S h hF v⟫_ℂ =
      ∫ q : QSpace ι, g_sym q *
        (starRingEnd ℂ ((wisEquiv J b hb u : QSpace ι → ℂ) q) *
          (wisEquiv J b hb v : QSpace ι → ℂ) q) ∂qMeasure ι := by
    have hsum1 : ⟪cylGradOp J b hb S h hF u, cylGradOp J b hb S h hF v⟫_ℂ =
        ∑ j : Fin n, ∑ j' : Fin n,
          ∫ q : QSpace ι, ⟪S.toPMap (h j), S.toPMap (h j')⟫_ℂ * ((dF j q * dF j' q) *
            (starRingEnd ℂ ((wisEquiv J b hb u : QSpace ι → ℂ) q) *
              (wisEquiv J b hb v : QSpace ι → ℂ) q)) ∂qMeasure ι := by
      simp only [cylGradOp, sum_apply, ContinuousLinearMap.comp_apply, tmulLeft_apply]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [inner_tmulHilbert (S.toPMap (h j)) (S.toPMap (h j')), hterm_int j j', ← integral_const_mul]
    rw [hsum1]
    have hpull1 : ∑ j : Fin n, ∑ j' : Fin n,
        ∫ q : QSpace ι, ⟪S.toPMap (h j), S.toPMap (h j')⟫_ℂ * ((dF j q * dF j' q) *
          (starRingEnd ℂ ((wisEquiv J b hb u : QSpace ι → ℂ) q) *
            (wisEquiv J b hb v : QSpace ι → ℂ) q)) ∂qMeasure ι =
        ∫ q : QSpace ι, ∑ j : Fin n, ∑ j' : Fin n,
          ⟪S.toPMap (h j), S.toPMap (h j')⟫_ℂ * ((dF j q * dF j' q) *
            (starRingEnd ℂ ((wisEquiv J b hb u : QSpace ι → ℂ) q) *
              (wisEquiv J b hb v : QSpace ι → ℂ) q)) ∂qMeasure ι := by
      have hinner_pull : ∀ j : Fin n,
          ∑ j' : Fin n,
            ∫ q : QSpace ι, ⟪S.toPMap (h j), S.toPMap (h j')⟫_ℂ * ((dF j q * dF j' q) *
              (starRingEnd ℂ ((wisEquiv J b hb u : QSpace ι → ℂ) q) *
                (wisEquiv J b hb v : QSpace ι → ℂ) q)) ∂qMeasure ι =
            ∫ q : QSpace ι, ∑ j' : Fin n,
              ⟪S.toPMap (h j), S.toPMap (h j')⟫_ℂ * ((dF j q * dF j' q) *
                (starRingEnd ℂ ((wisEquiv J b hb u : QSpace ι → ℂ) q) *
                  (wisEquiv J b hb v : QSpace ι → ℂ) q)) ∂qMeasure ι := fun j =>
        (integral_finsetSum Finset.univ fun j' _ => hint_pair j j').symm
      simp_rw [hinner_pull]
      exact (integral_finsetSum Finset.univ fun j _ =>
        integrable_finsetSum Finset.univ fun j' _ => hint_pair j j').symm
    rw [hpull1, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only [g_sym]
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j' _ => by ring
  rw [hLHS, ← (wisEquiv J b hb).inner_map_map, wisEquiv_fockMulOp, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [qMulOp_coeFn g_sym hg_mem (wisEquiv J b hb v)] with q hq
  rw [hq, RCLike.inner_apply]; ring

/-- **Condition `(C1)` (Malliavin differentiability in Q-space)**: a bounded self-adjoint
field multiplier `X ∈ InFieldAlgebra J b hb` admits a sequence of uniformly bounded `C_b^1`
cylinder operators `X_k → X` strongly whose gradients `G_k` are uniformly bounded and converge
strongly to `G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ)`. -/
structure HasMalliavinGrad (S : SelfAdjointOperator ℌ)
    (X : FockSpace ℌ →L[ℂ] FockSpace ℌ)
    (G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ)) : Prop where
  mem_alg : InFieldAlgebra J b hb X
  selfAdj : X.adjoint = X
  approx : ∃ (n : ℕ → ℕ)
    (h : ∀ k, Fin (n k) → S.toPMap.domain)
    (_hh : ∀ k j, J.IsReal (h k j : ℌ))
    (F : ∀ k, (Fin (n k) → ℝ) → ℝ)
    (hF : ∀ k, IsCb1 (F k)),
    (∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖cylOp J b hb (fun j => (h k j : ℌ)) (hF k)‖ ≤ C) ∧
    (∃ C' : ℝ, 0 ≤ C' ∧ ∀ k, ‖cylGradOp J b hb S (h k) (hF k)‖ ≤ C') ∧
    (∀ ψ, Tendsto (fun k => cylOp J b hb (fun j => (h k j : ℌ)) (hF k) ψ) atTop (𝓝 (X ψ))) ∧
    (∀ ψ, Tendsto (fun k => cylGradOp J b hb S (h k) (hF k) ψ) atTop (𝓝 (G ψ)))

/-- **Multiplier Lemma (i), domain & Leibniz rule**: every `X` with `HasMalliavinGrad S X G`
preserves `D(a_S)` and satisfies `a_S (X ψ) = (1 ⊗̂ X)(a_S ψ) + G ψ`. -/
theorem HasMalliavinGrad.weightedAnnihilate_apply {S : SelfAdjointOperator ℌ}
    {X : FockSpace ℌ →L[ℂ] FockSpace ℌ}
    {G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ)}
    (hX : HasMalliavinGrad J b hb S X G) (ψ : (weightedAnnihilate S).domain) :
    ∃ hmem : X ψ.1 ∈ (weightedAnnihilate S).domain,
      weightedAnnihilate S ⟨X ψ.1, hmem⟩ =
        HilbertTensor.lTensor ℌ X (weightedAnnihilate S ψ) + G ψ.1 := by
  obtain ⟨n, h, hh, F, hF, ⟨C, hC_nn, hC⟩, _, hX_lim, hG_lim⟩ := hX.approx
  let C₀ : ℝ := max C ‖X‖
  have hC₀_nn : 0 ≤ C₀ := hC_nn.trans (le_max_left _ _)
  have hlT_lim : Tendsto (fun k => HilbertTensor.lTensor ℌ
      (cylOp J b hb (fun j => (h k j : ℌ)) (hF k)) (weightedAnnihilate S ψ)) atTop
      (𝓝 (HilbertTensor.lTensor ℌ X (weightedAnnihilate S ψ))) :=
    lTensor_tendsto_strong hC₀_nn
      (Eventually.of_forall fun k => (hC k).trans (le_max_left _ _))
      (le_max_right _ _) hX_lim (weightedAnnihilate S ψ)
  have hgraph_lim := (hX_lim ψ.1).prodMk_nhds (hlT_lim.add (hG_lim ψ.1))
  have hgraph_mem : (X ψ.1, HilbertTensor.lTensor ℌ X (weightedAnnihilate S ψ) + G ψ.1) ∈
      (weightedAnnihilate S).graph :=
    (weightedAnnihilate_isClosed S).mem_of_tendsto hgraph_lim
      (Eventually.of_forall fun k => by
        obtain ⟨hdomk, hAk⟩ := weightedAnnihilate_cylOp J b hb S (h k) (hh k) (hF k) ψ
        exact (LinearPMap.mem_graph_iff (weightedAnnihilate S)).mpr
          ⟨⟨cylOp J b hb (fun j => (h k j : ℌ)) (hF k) ψ.1, hdomk⟩, rfl, hAk⟩)
  obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff (weightedAnnihilate S)).mp hgraph_mem
  dsimp only at hy1 hy2
  have hmem : X ψ.1 ∈ (weightedAnnihilate S).domain := hy1 ▸ y.2
  refine ⟨hmem, ?_⟩
  rw [← hy2]; congr 1; exact Subtype.ext hy1.symm

/-- **Uniqueness of Malliavin gradient `G`** in `(C1)`: `G` is uniquely determined on the dense
domain `D(a_S)` as `a_S X - (1 ⊗̂ X) a_S`. -/
theorem HasMalliavinGrad.unique {S : SelfAdjointOperator ℌ}
    {X : FockSpace ℌ →L[ℂ] FockSpace ℌ}
    {G₁ G₂ : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ)}
    (h₁ : HasMalliavinGrad J b hb S X G₁) (h₂ : HasMalliavinGrad J b hb S X G₂) :
    G₁ = G₂ := by
  have hEq_dom : ∀ ψ : (weightedAnnihilate S).domain, G₁ ψ.1 = G₂ ψ.1 := by
    intro ψ
    obtain ⟨hm₁, hA₁⟩ := h₁.weightedAnnihilate_apply J b hb ψ
    obtain ⟨hm₂, hA₂⟩ := h₂.weightedAnnihilate_apply J b hb ψ
    have hsub : (⟨X ψ.1, hm₁⟩ : (weightedAnnihilate S).domain) = ⟨X ψ.1, hm₂⟩ := rfl
    have heq : HilbertTensor.lTensor ℌ X (weightedAnnihilate S ψ) + G₁ ψ.1 =
        HilbertTensor.lTensor ℌ X (weightedAnnihilate S ψ) + G₂ ψ.1 := by
      rw [← hA₁, ← hA₂, hsub]
    exact add_left_cancel heq
  refine ContinuousLinearMap.ext fun ψ => ?_
  have hcl : IsClosed {u : FockSpace ℌ | G₁ u = G₂ u} :=
    isClosed_eq G₁.continuous G₂.continuous
  have hsub : ((weightedAnnihilate S).domain : Set (FockSpace ℌ)) ⊆
      {u : FockSpace ℌ | G₁ u = G₂ u} := fun u hu => hEq_dom ⟨u, hu⟩
  have hmem : ψ ∈ closure ((weightedAnnihilate S).domain : Set (FockSpace ℌ)) := by
    rw [(weightedAnnihilate_isDenselyDefined S).closure_eq]; trivial
  exact hcl.closure_subset_iff.mpr hsub hmem

/-- **Commutation with `InFieldAlgebra`**: for every `Y ∈ InFieldAlgebra J b hb`,
`G (Y ψ) = (1 ⊗̂ Y) (G ψ)`. -/
theorem HasMalliavinGrad.comm_mul {S : SelfAdjointOperator ℌ}
    {X : FockSpace ℌ →L[ℂ] FockSpace ℌ}
    {G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ)}
    (hX : HasMalliavinGrad J b hb S X G)
    {Y : FockSpace ℌ →L[ℂ] FockSpace ℌ} (hY : InFieldAlgebra J b hb Y) (ψ : FockSpace ℌ) :
    G (Y ψ) = HilbertTensor.lTensor ℌ Y (G ψ) := by
  obtain ⟨g, hg, rfl⟩ := hY
  obtain ⟨n, h, _, F, hF, _, _, _, hG_lim⟩ := hX.approx
  have hL := hG_lim (fockMulOp J b hb g hg ψ)
  have hR := ((HilbertTensor.lTensor ℌ (fockMulOp J b hb g hg)).continuous.tendsto (G ψ)).comp
    (hG_lim ψ)
  have hEq : (fun k => cylGradOp J b hb S (h k) (hF k) (fockMulOp J b hb g hg ψ)) =
      fun k => HilbertTensor.lTensor ℌ (fockMulOp J b hb g hg)
        (cylGradOp J b hb S (h k) (hF k) ψ) :=
    funext fun k => cylGradOp_comm_mul J b hb S (h k) (hF k) hg ψ
  rw [hEq] at hL
  exact tendsto_nhds_unique hL hR

/-- **Multiplier Lemma (i), carré du champ in `𝔄`**: `carreDuChamp G ∈ InFieldAlgebra J b hb`. -/
theorem HasMalliavinGrad.carreDuChamp_mem_inFieldAlgebra {S : SelfAdjointOperator ℌ}
    {X : FockSpace ℌ →L[ℂ] FockSpace ℌ}
    {G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ)}
    (hX : HasMalliavinGrad J b hb S X G) :
    InFieldAlgebra J b hb (carreDuChamp G) := by
  obtain ⟨n, h, _, F, hF, _, _, _, hG_lim⟩ := hX.approx
  refine inFieldAlgebra_closed_wot J b hb
    (fun k => carreDuChamp_cylGradOp_mem_inFieldAlgebra J b hb S (h k) (hF k))
    (carreDuChamp G) fun u v => ?_
  simp_rw [inner_carreDuChamp]
  exact tendsto_const_nhds.mul ((hG_lim u).inner (hG_lim v))

/-- **Second-order Leibniz rule for `X²`** on `D(a_S)`:
`X² ψ ∈ D(a_S)` and `a_S (X² ψ) = (1 ⊗̂ X²)(a_S ψ) + 2 • (1 ⊗̂ X)(G ψ)`. -/
theorem HasMalliavinGrad.weightedAnnihilate_sq_apply {S : SelfAdjointOperator ℌ}
    {X : FockSpace ℌ →L[ℂ] FockSpace ℌ}
    {G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ)}
    (hX : HasMalliavinGrad J b hb S X G) (ψ : (weightedAnnihilate S).domain) :
    ∃ hmem : (X.comp X) ψ.1 ∈ (weightedAnnihilate S).domain,
      weightedAnnihilate S ⟨(X.comp X) ψ.1, hmem⟩ =
        HilbertTensor.lTensor ℌ (X.comp X) (weightedAnnihilate S ψ) +
          (2 : ℂ) • HilbertTensor.lTensor ℌ X (G ψ.1) := by
  obtain ⟨h1, hA1⟩ := hX.weightedAnnihilate_apply J b hb ψ
  obtain ⟨h2, hA2⟩ := hX.weightedAnnihilate_apply J b hb ⟨X ψ.1, h1⟩
  have h2' : (X.comp X) ψ.1 ∈ (weightedAnnihilate S).domain := h2
  refine ⟨h2', ?_⟩
  have hsub : (⟨(X.comp X) ψ.1, h2'⟩ : (weightedAnnihilate S).domain) = ⟨X (⟨X ψ.1, h1⟩ : (weightedAnnihilate S).domain).1, h2⟩ :=
    Subtype.ext rfl
  rw [hsub, hA2, hA1, map_add, ← lTensor_comp_apply, hX.comm_mul J b hb hX.mem_alg ψ.1, add_assoc]
  congr 1
  rw [two_smul]

/-- **Field-energy double-commutator identity (Step 3 of Multiplier Lemma)**:
`‖a_S (X ψ)‖² - Re ⟪a_S (X² ψ), a_S ψ⟫ = ‖G ψ‖² = (1 / 2) Re ⟪ψ, Γ_G ψ⟫`. -/
theorem HasMalliavinGrad.field_double_commutator {S : SelfAdjointOperator ℌ}
    {X : FockSpace ℌ →L[ℂ] FockSpace ℌ}
    {G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ)}
    (hX : HasMalliavinGrad J b hb S X G) (ψ : (weightedAnnihilate S).domain) :
    let h1 := (hX.weightedAnnihilate_apply J b hb ψ).1
    let h2 := (hX.weightedAnnihilate_sq_apply J b hb ψ).1
    ‖weightedAnnihilate S ⟨X ψ.1, h1⟩‖ ^ 2 -
        (⟪weightedAnnihilate S ⟨(X.comp X) ψ.1, h2⟩, weightedAnnihilate S ψ⟫_ℂ).re =
      (1 / 2 : ℝ) * (⟪ψ.1, carreDuChamp G ψ.1⟫_ℂ).re := by
  intro h1 h2
  have hA1 := (hX.weightedAnnihilate_apply J b hb ψ).2
  have hA2 := (hX.weightedAnnihilate_sq_apply J b hb ψ).2
  rw [hA1, hA2, ← norm_sq_eq_half_re_inner_carreDuChamp G ψ.1]
  set Y : HilbertTensor ℌ (FockSpace ℌ) := weightedAnnihilate S ψ
  set g : HilbertTensor ℌ (FockSpace ℌ) := G ψ.1
  have hnorm_add : ‖HilbertTensor.lTensor ℌ X Y + g‖ ^ 2 =
      ‖HilbertTensor.lTensor ℌ X Y‖ ^ 2 +
        2 * (⟪HilbertTensor.lTensor ℌ X Y, g⟫_ℂ).re + ‖g‖ ^ 2 :=
    norm_add_sq (𝕜 := ℂ) (HilbertTensor.lTensor ℌ X Y) g
  have hsq_term : (⟪HilbertTensor.lTensor ℌ (X.comp X) Y, Y⟫_ℂ).re =
      ‖HilbertTensor.lTensor ℌ X Y‖ ^ 2 := by
    rw [lTensor_comp_apply, inner_lTensor_selfAdjoint hX.selfAdj]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (HilbertTensor.lTensor ℌ X Y)
  have hcross : (⟪(2 : ℂ) • HilbertTensor.lTensor ℌ X g, Y⟫_ℂ).re =
      2 * (⟪HilbertTensor.lTensor ℌ X Y, g⟫_ℂ).re := by
    rw [inner_smul_left, inner_lTensor_selfAdjoint hX.selfAdj]
    have h2 : starRingEnd ℂ (2 : ℂ) = ((2 : ℝ) : ℂ) := by
      rw [map_ofNat (starRingEnd ℂ) 2, Complex.ofReal_ofNat]
    rw [h2, Complex.re_ofReal_mul, ← inner_conj_symm (HilbertTensor.lTensor ℌ X Y) g,
      Complex.conj_re]
  rw [hnorm_add, inner_add_left, Complex.add_re, hsq_term, hcross]
  ring

/-! #### Condition `(C2)` (Translation Differentiability) and Multiplier Lemma `(ii)–(iii)` -/

/-- Unitary conjugation `τ(U)(X) := U X U⁻¹` on `B(FockSpace ℌ)`. -/
def transConj (U : FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ) (X : FockSpace ℌ →L[ℂ] FockSpace ℌ) :
    FockSpace ℌ →L[ℂ] FockSpace ℌ :=
  U.toLinearIsometry.toContinuousLinearMap.comp
    (X.comp U.symm.toLinearIsometry.toContinuousLinearMap)

omit [CompleteSpace ℌ] in
lemma transConj_apply (U : FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ) (X : FockSpace ℌ →L[ℂ] FockSpace ℌ)
    (ψ : FockSpace ℌ) :
    transConj U X ψ = U (X (U.symm ψ)) := rfl

omit [CompleteSpace ℌ] in
lemma transConj_adjoint (U : FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ) (X : FockSpace ℌ →L[ℂ] FockSpace ℌ) :
    (transConj U X).adjoint = transConj U X.adjoint := by
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun u => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, transConj_apply, transConj_apply]
  calc ⟪U (X (U.symm u)), v⟫_ℂ
      = ⟪X (U.symm u), U.symm v⟫_ℂ := by
          rw [← U.symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply]
    _ = ⟪U.symm u, X.adjoint (U.symm v)⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_right X (U.symm u) (U.symm v)).symm
    _ = ⟪u, U (X.adjoint (U.symm v))⟫_ℂ := by
          rw [← U.inner_map_map, LinearIsometryEquiv.apply_symm_apply]

omit [CompleteSpace ℌ] in
lemma norm_transConj (U : FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ) (X : FockSpace ℌ →L[ℂ] FockSpace ℌ) :
    ‖transConj U X‖ = ‖X‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _) fun ψ => ?_
    rw [transConj_apply, U.norm_map]
    exact (X.le_opNorm _).trans_eq (by rw [U.symm.norm_map])
  · refine ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _) fun ψ => ?_
    have h1 : X ψ = U.symm (transConj U X (U ψ)) := by simp [transConj_apply]
    rw [h1, U.symm.norm_map]
    exact ((transConj U X).le_opNorm _).trans_eq (by rw [U.norm_map])

/-- **Condition `(C2)` along a 1-parameter unitary group `U : ℝ → (FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ)`**:
`t ↦ U(t) X U(-t)` is operator-norm differentiable at `t = 0` with derivative `D`. -/
def HasTransDeriv (U : ℝ → (FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ))
    (X D : FockSpace ℌ →L[ℂ] FockSpace ℌ) : Prop :=
  Tendsto (fun t : ℝ => ‖(t : ℂ)⁻¹ • (transConj (U t) X - X) - D‖) (𝓝[≠] 0) (𝓝 0)

omit [CompleteSpace ℌ] in
/-- **Self-adjointness of translation derivative `D`**: if `X† = X` and `HasTransDeriv U X D`,
then `D† = D`. -/
theorem HasTransDeriv.isSelfAdjoint {U : ℝ → (FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ)}
    {X D : FockSpace ℌ →L[ℂ] FockSpace ℌ}
    (hX : X.adjoint = X) (hD : HasTransDeriv U X D) : D.adjoint = D := by
  have hzero : ‖D.adjoint - D‖ = 0 := by
    refine le_antisymm ?_ (norm_nonneg (D.adjoint - D))
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hD) (ε / 2) (half_pos hε)
    have hlt := hδ (ne_of_gt (half_pos hδ_pos)) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]; linarith)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ContinuousLinearMap.opNorm_nonneg _)] at hlt
    set Q : FockSpace ℌ →L[ℂ] FockSpace ℌ :=
      ((δ / 2 : ℝ) : ℂ)⁻¹ • (transConj (U (δ / 2)) X - X)
    have hQ_sa : Q.adjoint = Q := by
      dsimp only [Q]
      rw [map_smulₛₗ, map_sub, transConj_adjoint, hX, ← Complex.ofReal_inv, Complex.conj_ofReal]
    have hnorm_adj : ‖Q - D.adjoint‖ = ‖Q - D‖ := by
      have h1 : (Q - D).adjoint = Q - D.adjoint := by rw [map_sub, hQ_sa]
      rw [← h1, LinearIsometryEquiv.norm_map]
    have hsplit : D.adjoint - D = (Q - D) - (Q - D.adjoint) := by abel
    calc ‖D.adjoint - D‖ = ‖(Q - D) - (Q - D.adjoint)‖ := by rw [hsplit]
      _ ≤ ‖Q - D‖ + ‖Q - D.adjoint‖ := norm_sub_le (Q - D) (Q - D.adjoint)
      _ = ‖Q - D‖ + ‖Q - D‖ := by rw [hnorm_adj]
      _ ≤ ε / 2 + ε / 2 := add_le_add hlt.le hlt.le
      _ = ε := add_halves ε
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- **Algebra membership of translation derivative `D`**: if `X ∈ 𝔄` and `τ(U t)(X) ∈ 𝔄` for all `t`,
then `D ∈ 𝔄`. -/
theorem HasTransDeriv.mem_inFieldAlgebra {U : ℝ → (FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ)}
    {X D : FockSpace ℌ →L[ℂ] FockSpace ℌ}
    (hX_alg : InFieldAlgebra J b hb X)
    (hU_alg : ∀ t : ℝ, InFieldAlgebra J b hb (transConj (U t) X))
    (hD : HasTransDeriv U X D) :
    InFieldAlgebra J b hb D := by
  let seq : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hseq_tend : Tendsto seq atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun k => ne_of_gt (by dsimp only [seq]; positivity))
  have hnorm_lim : Tendsto (fun k : ℕ => ‖(seq k : ℂ)⁻¹ • (transConj (U (seq k)) X - X) - D‖)
      atTop (𝓝 0) := hD.comp hseq_tend
  have hmem_k : ∀ k : ℕ, InFieldAlgebra J b hb ((seq k : ℂ)⁻¹ • (transConj (U (seq k)) X - X)) := by
    intro k
    obtain ⟨f₁, hf₁, hE₁⟩ := hU_alg (seq k)
    obtain ⟨f₂, hf₂, hE₂⟩ := hX_alg
    have hsub : MemLp (fun q => f₁ q - f₂ q) ⊤ (qMeasure ι) := hf₁.sub hf₂
    refine ⟨fun q => (seq k : ℂ)⁻¹ * (f₁ q - f₂ q), hsub.const_smul (seq k : ℂ)⁻¹, ?_⟩
    rw [fockMulOp_smul J b hb (seq k : ℂ)⁻¹ hsub, fockMulOp_sub J b hb hf₁ hf₂, ← hE₁, ← hE₂]
  refine inFieldAlgebra_closed_wot J b hb hmem_k D fun u v => ?_
  have hv : Tendsto (fun k : ℕ => ((seq k : ℂ)⁻¹ • (transConj (U (seq k)) X - X)) v)
      atTop (𝓝 (D v)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _)
      (fun k => by
        have h1 := ((seq k : ℂ)⁻¹ • (transConj (U (seq k)) X - X) - D).le_opNorm v
        simpa [sub_apply] using h1)
      (by simpa using hnorm_lim.mul_const ‖v‖)
  exact Tendsto.inner (𝕜 := ℂ) tendsto_const_nhds hv

omit [CompleteSpace ℌ] in
/-- **Multiplier Lemma (ii) (via self-adjointness `P† = P`, zero Stone converse needed)**:
if `P` is a self-adjoint generator of the unitary group `U` (so `t⁻¹ (U(t) φ - φ) → i P φ` on
`D(P)`, `U(-t) = U(t)⁻¹`, and `U(t) → 1` strongly as `t → 0`), and `HasTransDeriv U X D`, then
`X` preserves `D(P)` and satisfies `P (X ψ) = X (P ψ) - i D ψ` (i.e. `i [P, X] = D`). -/
theorem lem_multiplier_ii {P : SelfAdjointOperator (FockSpace ℌ)}
    {U : ℝ → (FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ)}
    (hU_inv : ∀ t : ℝ, U (-t) = (U t).symm)
    (hU_cont : ∀ ψ : FockSpace ℌ, Tendsto (fun t : ℝ => U t ψ) (𝓝 0) (𝓝 ψ))
    (hP_gen : ∀ φ : P.toPMap.domain,
      Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • (U t φ.1 - φ.1)) (𝓝[≠] 0) (𝓝 (Complex.I • P.toPMap φ)))
    {X D : FockSpace ℌ →L[ℂ] FockSpace ℌ} (hD : HasTransDeriv U X D)
    (ψ : P.toPMap.domain) :
    ∃ hmem : X ψ.1 ∈ P.toPMap.domain,
      P.toPMap ⟨X ψ.1, hmem⟩ = X (P.toPMap ψ) - Complex.I • D ψ.1 := by
  have hinner_all : ∀ φ : P.toPMap.domain,
      ⟪P.toPMap φ, X ψ.1⟫_ℂ = ⟪φ.1, X (P.toPMap ψ) - Complex.I • D ψ.1⟫_ℂ := by
    intro φ
    -- Left limit: `t⁻¹ (U (-t) φ - φ) → -i P φ`
    have hneg_tend : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using ((continuous_neg (G := ℝ)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun t ht => neg_ne_zero.mpr ht)
    have hL_vec : Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • (U (-t) φ.1 - φ.1)) (𝓝[≠] 0)
        (𝓝 (-(Complex.I • P.toPMap φ))) := by
      have h1 := ((hP_gen φ).comp hneg_tend).neg
      refine h1.congr' (eventually_nhdsWithin_of_forall fun t _ => ?_)
      simp only [Function.comp_apply, Complex.ofReal_neg, inv_neg, neg_smul, neg_neg]
    -- Right limit: `t⁻¹ (U t (X ψ) - X ψ) → D ψ + i X (P ψ)`
    have hR_vec : Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • (U t (X ψ.1) - X ψ.1)) (𝓝[≠] 0)
        (𝓝 (D ψ.1 + Complex.I • X (P.toPMap ψ))) := by
      have hterm1 : Tendsto (fun t : ℝ => ((t : ℂ)⁻¹ • (transConj (U t) X - X)) (U t ψ.1))
          (𝓝[≠] 0) (𝓝 (D ψ.1)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hU_norm : Tendsto (fun t : ℝ => ‖U t ψ.1 - ψ.1‖) (𝓝[≠] 0) (𝓝 0) :=
          (tendsto_iff_norm_sub_tendsto_zero.mp (hU_cont ψ.1)).mono_left nhdsWithin_le_nhds
        refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_)
          (by simpa using (hD.mul_const ‖ψ.1‖).add (hU_norm.const_mul ‖D‖))
        have hsplit : ((t : ℂ)⁻¹ • (transConj (U t) X - X)) (U t ψ.1) - D ψ.1 =
            ((t : ℂ)⁻¹ • (transConj (U t) X - X) - D) (U t ψ.1) + D (U t ψ.1 - ψ.1) := by
          rw [sub_apply, map_sub]; abel
        rw [hsplit]
        calc ‖((t : ℂ)⁻¹ • (transConj (U t) X - X) - D) (U t ψ.1) + D (U t ψ.1 - ψ.1)‖
            ≤ ‖((t : ℂ)⁻¹ • (transConj (U t) X - X) - D) (U t ψ.1)‖ + ‖D (U t ψ.1 - ψ.1)‖ :=
              norm_add_le _ _
          _ ≤ ‖(t : ℂ)⁻¹ • (transConj (U t) X - X) - D‖ * ‖U t ψ.1‖ + ‖D‖ * ‖U t ψ.1 - ψ.1‖ :=
              add_le_add (((t : ℂ)⁻¹ • (transConj (U t) X - X) - D).le_opNorm _) (D.le_opNorm _)
          _ = ‖(t : ℂ)⁻¹ • (transConj (U t) X - X) - D‖ * ‖ψ.1‖ + ‖D‖ * ‖U t ψ.1 - ψ.1‖ := by
              rw [(U t).norm_map]
      have hterm2 : Tendsto (fun t : ℝ => X ((t : ℂ)⁻¹ • (U t ψ.1 - ψ.1)))
          (𝓝[≠] 0) (𝓝 (Complex.I • X (P.toPMap ψ))) := by
        have h1 : Tendsto (fun t : ℝ => X ((t : ℂ)⁻¹ • (U t ψ.1 - ψ.1)))
            (𝓝[≠] 0) (𝓝 (X (Complex.I • P.toPMap ψ))) :=
          (X.continuous.tendsto _).comp (hP_gen ψ)
        rwa [map_smul] at h1
      refine (hterm1.add hterm2).congr' (eventually_nhdsWithin_of_forall fun t _ => ?_)
      simp only [smul_apply, sub_apply, transConj_apply,
        LinearIsometryEquiv.symm_apply_apply, map_smul, map_sub]
      rw [← smul_add, sub_add_sub_cancel]
    -- Unitary identity: `⟪t⁻¹ (U (-t) φ - φ), X ψ⟫ = ⟪φ, t⁻¹ (U t (X ψ) - X ψ)⟫`
    have hEq_t : ∀ t : ℝ,
        ⟪(t : ℂ)⁻¹ • (U (-t) φ.1 - φ.1), X ψ.1⟫_ℂ =
          ⟪φ.1, (t : ℂ)⁻¹ • (U t (X ψ.1) - X ψ.1)⟫_ℂ := fun t => by
      rw [inner_smul_left, inner_smul_right, ← Complex.ofReal_inv, Complex.conj_ofReal,
        inner_sub_left, inner_sub_right, hU_inv t]
      have hu : ⟪(U t).symm φ.1, X ψ.1⟫_ℂ = ⟪φ.1, U t (X ψ.1)⟫_ℂ := by
        rw [← (U t).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
      rw [hu]
    have hlimL := Tendsto.inner (𝕜 := ℂ) hL_vec (tendsto_const_nhds (x := X ψ.1))
    have hlimR := Tendsto.inner (𝕜 := ℂ) (tendsto_const_nhds (x := φ.1)) hR_vec
    simp_rw [hEq_t] at hlimL
    have heq := tendsto_nhds_unique hlimL hlimR
    -- Simplify `⟪-(i • P φ), X ψ⟫ = i * ⟪P φ, X ψ⟫` and multiply by `-i`
    rw [inner_neg_left, inner_smul_left, Complex.conj_I, neg_mul, neg_neg] at heq
    have hmul := congrArg (fun z : ℂ => -Complex.I * z) heq
    have hL_simp : -Complex.I * (Complex.I * ⟪P.toPMap φ, X ψ.1⟫_ℂ) = ⟪P.toPMap φ, X ψ.1⟫_ℂ := by
      rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    rw [hL_simp, ← inner_smul_right] at hmul
    rw [hmul]
    congr 1
    rw [smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul]
    abel
  -- Deduce `X ψ ∈ D(P†) = D(P)` and `P (X ψ) = P† (X ψ) = X (P ψ) - i D ψ`
  have hinner_adj : ∀ φ : P.toPMap.domain,
      ⟪X (P.toPMap ψ) - Complex.I • D ψ.1, φ.1⟫_ℂ = ⟪X ψ.1, P.toPMap φ⟫_ℂ := fun φ => by
    rw [← inner_conj_symm (X (P.toPMap ψ) - Complex.I • D ψ.1) φ.1,
      ← inner_conj_symm (X ψ.1) (P.toPMap φ), hinner_all φ]
  have hSA : P.toPMap† = P.toPMap := LinearPMap.isSelfAdjoint_def.mp P.isSelfAdjoint
  have hmem_adj : X ψ.1 ∈ (P.toPMap†).domain :=
    LinearPMap.mem_adjoint_domain_of_exists (X ψ.1)
      ⟨X (P.toPMap ψ) - Complex.I • D ψ.1, hinner_adj⟩
  have hval_adj : P.toPMap† ⟨X ψ.1, hmem_adj⟩ = X (P.toPMap ψ) - Complex.I • D ψ.1 :=
    LinearPMap.adjoint_apply_eq P.isSelfAdjoint.dense_domain ⟨X ψ.1, hmem_adj⟩ hinner_adj
  have hmem : X ψ.1 ∈ P.toPMap.domain := by rwa [hSA] at hmem_adj
  refine ⟨hmem, ?_⟩
  have hcast : ∀ (T₁ T₂ : FockSpace ℌ →ₗ.[ℂ] FockSpace ℌ) (hEq : T₁ = T₂) (u : FockSpace ℌ)
      (hu1 : u ∈ T₁.domain) (hu2 : u ∈ T₂.domain), T₁ ⟨u, hu1⟩ = T₂ ⟨u, hu2⟩ := by
    rintro T _ rfl u _ _; rfl
  rw [hcast P.toPMap (P.toPMap†) hSA.symm (X ψ.1) hmem hmem_adj, hval_adj]

omit [CompleteSpace ℌ] in
/-- **Multiplier Lemma (iii), closed velocity commutator**: if a closed operator `V` extends
`P - e A - p` with core `D(P) ∩ D(A)`, where `X` and `D` are commuting bounded operators in
`InFieldAlgebra J b hb` with `P (X ψ) = X (P ψ) - i D ψ` on `D(P)` and `A (X ψ) = X (A ψ)` on
`D(A)`, then `X` preserves `D(V)` and satisfies `V (X ψ) = X (V ψ) - i D ψ` for all `ψ ∈ D(V)`. -/
theorem closed_velocity_commutator
    {V : FockSpace ℌ →ₗ.[ℂ] FockSpace ℌ} (hV_closed : V.IsClosed)
    {core : Submodule ℂ (FockSpace ℌ)} (hcore_le : core ≤ V.domain)
    (hcore_dense : ∀ ψ : V.domain,
      (ψ.1, V ψ) ∈ closure {p : FockSpace ℌ × FockSpace ℌ |
        ∃ φ : core, p = (φ.1, V ⟨φ.1, hcore_le φ.2⟩)})
    {X D : FockSpace ℌ →L[ℂ] FockSpace ℌ}
    (hcore_comm : ∀ φ : core,
      ∃ hmem : X φ.1 ∈ V.domain,
        V ⟨X φ.1, hmem⟩ = X (V ⟨φ.1, hcore_le φ.2⟩) - Complex.I • D φ.1)
    (ψ : V.domain) :
    ∃ hmem : X ψ.1 ∈ V.domain,
      V ⟨X ψ.1, hmem⟩ = X (V ψ) - Complex.I • D ψ.1 := by
  -- Continuous map `(u, v) ↦ (X u, X v - i D u)` sends the core graph into `V.graph`
  let Φ : FockSpace ℌ × FockSpace ℌ → FockSpace ℌ × FockSpace ℌ :=
    fun p => (X p.1, X p.2 - Complex.I • D p.1)
  have hΦ_cont : Continuous Φ :=
    (X.continuous.comp continuous_fst).prodMk
      ((X.continuous.comp continuous_snd).sub
        ((D.continuous.comp continuous_fst).const_smul Complex.I))
  have himg_sub : Φ '' {p : FockSpace ℌ × FockSpace ℌ |
      ∃ φ : core, p = (φ.1, V ⟨φ.1, hcore_le φ.2⟩)} ⊆ (V.graph : Set _) := by
    rintro _ ⟨p, ⟨φ, rfl⟩, rfl⟩
    obtain ⟨hmem, hEq⟩ := hcore_comm φ
    exact (LinearPMap.mem_graph_iff V).mpr ⟨⟨X φ.1, hmem⟩, rfl, hEq⟩
  have hmem_cl : Φ (ψ.1, V ψ) ∈ closure (V.graph : Set _) :=
    closure_mono himg_sub (image_closure_subset_closure_image hΦ_cont (Set.mem_image_of_mem Φ (hcore_dense ψ)))
  rw [hV_closed.closure_eq] at hmem_cl
  obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff V).mp hmem_cl
  dsimp only [Φ] at hy1 hy2
  have hmem : X ψ.1 ∈ V.domain := hy1 ▸ y.2
  refine ⟨hmem, ?_⟩
  rw [← hy2]; congr 1; exact Subtype.ext hy1.symm

omit [CompleteSpace ℌ] in
/-- **Velocity double-commutator identity (Step 5 of Multiplier Lemma)**:
if `V (X ψ) = X (V ψ) - i D ψ` on `D(V)`, `X† = X`, `D† = D`, and `X D = D X`, then
`‖V (X ψ)‖² - Re ⟪V (X² ψ), V ψ⟫ = ‖D ψ‖²`. -/
theorem velocity_double_commutator
    {V : FockSpace ℌ →ₗ.[ℂ] FockSpace ℌ}
    {X D : FockSpace ℌ →L[ℂ] FockSpace ℌ}
    (hX_sa : X.adjoint = X) (hXD_comm : X.comp D = D.comp X)
    (hcomm : ∀ φ : V.domain, ∃ hmem : X φ.1 ∈ V.domain,
      V ⟨X φ.1, hmem⟩ = X (V φ) - Complex.I • D φ.1)
    (ψ : V.domain) :
    let h1 := (hcomm ψ).1
    let h2 : (X.comp X) ψ.1 ∈ V.domain := (hcomm ⟨X ψ.1, h1⟩).1
    ‖V ⟨X ψ.1, h1⟩‖ ^ 2 - (⟪V ⟨(X.comp X) ψ.1, h2⟩, V ψ⟫_ℂ).re = ‖D ψ.1‖ ^ 2 := by
  intro h1 h2
  have hV1 := (hcomm ψ).2
  have hV2 : V ⟨(X.comp X) ψ.1, h2⟩ = (X.comp X) (V ψ) - (2 * Complex.I) • X (D ψ.1) := by
    have h2' := (hcomm ⟨X ψ.1, h1⟩).2
    have hsub : (⟨(X.comp X) ψ.1, h2⟩ : V.domain) = ⟨X (⟨X ψ.1, h1⟩ : V.domain).1, (hcomm ⟨X ψ.1, h1⟩).1⟩ :=
      Subtype.ext rfl
    rw [hsub, h2', hV1, map_sub, map_smul]
    have hXD : D (X ψ.1) = X (D ψ.1) := congrArg (fun L => L ψ.1) hXD_comm.symm
    rw [hXD]
    change X (X (V ψ)) - Complex.I • X (D ψ.1) - Complex.I • X (D ψ.1) =
      X (X (V ψ)) - (2 * Complex.I) • X (D ψ.1)
    rw [sub_sub, ← add_smul, two_mul]
  rw [hV1, hV2]
  set v : FockSpace ℌ := V ψ
  set d : FockSpace ℌ := D ψ.1
  have hnorm_sub : ‖X v - Complex.I • d‖ ^ 2 =
      ‖X v‖ ^ 2 - 2 * (⟪X v, Complex.I • d⟫_ℂ).re + ‖d‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ) (X v) (Complex.I • d), norm_smul, Complex.norm_I, one_mul]
    rfl
  have hsq_term : (⟪(X.comp X) v, v⟫_ℂ).re = ‖X v‖ ^ 2 := by
    rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_right, hX_sa]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (X v)
  have hcross : (⟪(2 * Complex.I) • X d, v⟫_ℂ).re = 2 * (⟪X v, Complex.I • d⟫_ℂ).re := by
    rw [inner_smul_left, ← ContinuousLinearMap.adjoint_inner_right, hX_sa, inner_smul_right]
    have hc : starRingEnd ℂ (2 * Complex.I) = -((2 : ℂ) * Complex.I) := by
      rw [map_mul, map_ofNat (starRingEnd ℂ) 2, Complex.conj_I]; ring
    rw [hc, ← inner_conj_symm d (X v)]
    have h1 : -((2 : ℂ) * Complex.I) * starRingEnd ℂ ⟪X v, d⟫_ℂ =
        ((2 : ℝ) : ℂ) * starRingEnd ℂ (Complex.I * ⟪X v, d⟫_ℂ) := by
      rw [map_mul, Complex.conj_I]; push_cast; ring
    rw [h1, Complex.re_ofReal_mul, Complex.conj_re]
  rw [hnorm_sub, inner_sub_left, Complex.sub_re, hsq_term, hcross]
  ring

/-- **Multiplier Lemma (iii), combined Pauli–Fierz fiber form double-commutator identity**:
for `q_H[ψ] = (c / 2) ∑_{j : Fin 3} ‖V_j ψ‖² + ‖a_S ψ‖²`, every `X` satisfying `(C1)` and
commuting with each closed velocity `V_j` via `V_j (X ψ) = X (V_j ψ) - i D_j ψ` preserves the
fiber form domain `D(a_S) ∩ ⋂_j D(V_j)` and satisfies
`q_H[X ψ] = Re q_H(X² ψ, ψ) + (1 / 2) (c ∑_j ‖D_j ψ‖² + Re ⟪ψ, Γ_G ψ⟫)`. -/
theorem lem_multiplier_iii {S : SelfAdjointOperator ℌ}
    {V : Fin 3 → FockSpace ℌ →ₗ.[ℂ] FockSpace ℌ}
    {X : FockSpace ℌ →L[ℂ] FockSpace ℌ}
    {G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ)}
    {D : Fin 3 → FockSpace ℌ →L[ℂ] FockSpace ℌ}
    (hX_m : HasMalliavinGrad J b hb S X G)
    (hXD_comm : ∀ j : Fin 3, X.comp (D j) = (D j).comp X)
    (hV_comm : ∀ (j : Fin 3) (φ : (V j).domain), ∃ hmem : X φ.1 ∈ (V j).domain,
      V j ⟨X φ.1, hmem⟩ = X (V j φ) - Complex.I • D j φ.1)
    (c : ℝ) {ψ : FockSpace ℌ}
    (hψ_S : ψ ∈ (weightedAnnihilate S).domain) (hψ_V : ∀ j : Fin 3, ψ ∈ (V j).domain) :
    let h1_S := (hX_m.weightedAnnihilate_apply J b hb ⟨ψ, hψ_S⟩).1
    let h2_S := (hX_m.weightedAnnihilate_sq_apply J b hb ⟨ψ, hψ_S⟩).1
    let h1_V := fun j => (hV_comm j ⟨ψ, hψ_V j⟩).1
    let h2_V : ∀ j : Fin 3, (X.comp X) ψ ∈ (V j).domain := fun j => (hV_comm j ⟨X ψ, h1_V j⟩).1
    ((c / 2) * ∑ j : Fin 3, ‖V j ⟨X ψ, h1_V j⟩‖ ^ 2 +
        ‖weightedAnnihilate S ⟨X ψ, h1_S⟩‖ ^ 2) =
      ((c / 2) * ∑ j : Fin 3, (⟪V j ⟨(X.comp X) ψ, h2_V j⟩, V j ⟨ψ, hψ_V j⟩⟫_ℂ).re +
        (⟪weightedAnnihilate S ⟨(X.comp X) ψ, h2_S⟩, weightedAnnihilate S ⟨ψ, hψ_S⟩⟫_ℂ).re) +
      (1 / 2 : ℝ) * (c * ∑ j : Fin 3, ‖D j ψ‖ ^ 2 + (⟪ψ, carreDuChamp G ψ⟫_ℂ).re) := by
  intro h1_S h2_S h1_V h2_V
  have hfield := hX_m.field_double_commutator J b hb ⟨ψ, hψ_S⟩
  dsimp only at hfield
  have hvel : ∀ j : Fin 3,
      ‖V j ⟨X ψ, h1_V j⟩‖ ^ 2 - (⟪V j ⟨(X.comp X) ψ, h2_V j⟩, V j ⟨ψ, hψ_V j⟩⟫_ℂ).re =
        ‖D j ψ‖ ^ 2 := fun j =>
    velocity_double_commutator hX_m.selfAdj (hXD_comm j) (hV_comm j) ⟨ψ, hψ_V j⟩
  have hsum : (∑ j : Fin 3, ‖V j ⟨X ψ, h1_V j⟩‖ ^ 2) =
      (∑ j : Fin 3, (⟪V j ⟨(X.comp X) ψ, h2_V j⟩, V j ⟨ψ, hψ_V j⟩⟫_ℂ).re) +
        ∑ j : Fin 3, ‖D j ψ‖ ^ 2 := by
    have hsub : (∑ j : Fin 3, ‖V j ⟨X ψ, h1_V j⟩‖ ^ 2) -
        (∑ j : Fin 3, (⟪V j ⟨(X.comp X) ψ, h2_V j⟩, V j ⟨ψ, hψ_V j⟩⟫_ℂ).re) =
        ∑ j : Fin 3, ‖D j ψ‖ ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => hvel j
    linarith
  have hfield' : ‖weightedAnnihilate S ⟨X ψ, h1_S⟩‖ ^ 2 =
      (⟪weightedAnnihilate S ⟨(X.comp X) ψ, h2_S⟩, weightedAnnihilate S ⟨ψ, hψ_S⟩⟫_ℂ).re +
        (1 / 2 : ℝ) * (⟪ψ, carreDuChamp G ψ⟫_ℂ).re := by linarith
  rw [hsum, hfield']
  ring

/-! #### Sufficient Conditions `(iv)–(v)`, Functional Calculus `(vi)`, Class `𝒞`, and Phase Multipliers -/

private lemma norm_sq_Lp_eq_integral' {ι' : Type*} (F : Lp ℂ 2 (qMeasure ι')) :
    ‖F‖ ^ 2 = ∫ q : QSpace ι', ‖(F : QSpace ι' → ℂ) q‖ ^ 2 ∂qMeasure ι' := by
  have h1 := inner_self_eq_norm_sq (𝕜 := ℂ) F
  rw [L2.inner_def] at h1
  have hint : Integrable (fun q : QSpace ι' =>
      ⟪(F : QSpace ι' → ℂ) q, (F : QSpace ι' → ℂ) q⟫_ℂ) (qMeasure ι') := by
    refine (Complex.ofRealCLM.integrable_comp (Lp.memLp F).norm.integrable_sq).congr
      (Eventually.of_forall fun q => ?_)
    change ((‖(F : QSpace ι' → ℂ) q‖ ^ 2 : ℝ) : ℂ) =
      ⟪(F : QSpace ι' → ℂ) q, (F : QSpace ι' → ℂ) q⟫_ℂ
    rw [Complex.ofReal_pow]
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ((F : QSpace ι' → ℂ) q)).symm
  rw [← h1, ← integral_re hint]
  exact integral_congr_ae (Eventually.of_forall fun q =>
    inner_self_eq_norm_sq (𝕜 := ℂ) ((F : QSpace ι' → ℂ) q))

omit [CompleteSpace ℌ] in
lemma norm_lTensor_le (T : FockSpace ℌ →L[ℂ] FockSpace ℌ) :
    ‖HilbertTensor.lTensor ℌ T‖ ≤ ‖T‖ := by
  refine (HilbertTensor.norm_mapCLM_le _ _).trans ?_
  calc ‖ContinuousLinearMap.id ℂ ℌ‖ * ‖T‖
      ≤ 1 * ‖T‖ := mul_le_mul ContinuousLinearMap.norm_id_le le_rfl (norm_nonneg T) zero_le_one
    _ = ‖T‖ := one_mul _

/-- Exact Q-space integral identity for the squared Hilbert-tensor norm of a finite sum of
`tmulLeft (ι_S (v j)) (fockMulOp (a j) ψ)` with real bounded coefficients `a j`. -/
lemma norm_sq_finset_sum_tmulLeft_fockMulOp {E_R : Type*}
    [NormedAddCommGroup E_R] [InnerProductSpace ℝ E_R]
    (ι_S : E_R →L[ℝ] ℌ) {N : ℕ} (v : Fin N → E_R)
    (a : Fin N → QSpace ι → ℝ)
    (ha : ∀ j : Fin N, MemLp (fun q => (a j q : ℂ)) ⊤ (qMeasure ι))
    (ψ : FockSpace ℌ) :
    ‖∑ j : Fin N, tmulLeft (ι_S (v j))
        (fockMulOp J b hb (fun q => (a j q : ℂ)) (ha j) ψ)‖ ^ 2 =
      ∫ q : QSpace ι, ‖ι_S (∑ j : Fin N, a j q • v j)‖ ^ 2 *
        ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2 ∂qMeasure ι := by
  set z : HilbertTensor ℌ (FockSpace ℌ) :=
    ∑ j : Fin N, tmulLeft (ι_S (v j)) (fockMulOp J b hb (fun q => (a j q : ℂ)) (ha j) ψ)
  set F : Lp ℂ 2 (qMeasure ι) := wisEquiv J b hb ψ
  have hterm : ∀ j j' : Fin N,
      ⟪fockMulOp J b hb (fun q => (a j q : ℂ)) (ha j) ψ,
        fockMulOp J b hb (fun q => (a j' q : ℂ)) (ha j') ψ⟫_ℂ =
        ∫ q : QSpace ι, ((a j q : ℂ) * (a j' q : ℂ)) *
          ((‖(F : QSpace ι → ℂ) q‖ ^ 2 : ℝ) : ℂ) ∂qMeasure ι := fun j j' => by
    rw [← (wisEquiv J b hb).inner_map_map, wisEquiv_fockMulOp, wisEquiv_fockMulOp, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [qMulOp_coeFn (fun q => (a j q : ℂ)) (ha j) F,
      qMulOp_coeFn (fun q => (a j' q : ℂ)) (ha j') F] with q h1 h2
    rw [h1, h2, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    have hFsq : starRingEnd ℂ ((F : QSpace ι → ℂ) q) * (F : QSpace ι → ℂ) q =
        ((‖(F : QSpace ι → ℂ) q‖ ^ 2 : ℝ) : ℂ) := by
      have h0 : starRingEnd ℂ ((F : QSpace ι → ℂ) q) * (F : QSpace ι → ℂ) q =
          ((‖(F : QSpace ι → ℂ) q‖ : ℂ) ^ 2) := by
        rw [mul_comm, ← RCLike.inner_apply]
        exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ((F : QSpace ι → ℂ) q)
      rw [h0, Complex.ofReal_pow]
    calc (a j' q : ℂ) * (F : QSpace ι → ℂ) q * ((a j q : ℂ) * starRingEnd ℂ ((F : QSpace ι → ℂ) q))
        = (a j q : ℂ) * (a j' q : ℂ) * (starRingEnd ℂ ((F : QSpace ι → ℂ) q) * (F : QSpace ι → ℂ) q) := by
            ring
      _ = (a j q : ℂ) * (a j' q : ℂ) * ((‖(F : QSpace ι → ℂ) q‖ ^ 2 : ℝ) : ℂ) := by rw [hFsq]
  have hint_pair : ∀ j j' : Fin N, Integrable (fun q : QSpace ι =>
      ⟪ι_S (v j), ι_S (v j')⟫_ℂ *
        (((a j q : ℂ) * (a j' q : ℂ)) * ((‖(F : QSpace ι → ℂ) q‖ ^ 2 : ℝ) : ℂ)))
      (qMeasure ι) := fun j j' => by
    have h1 : Integrable (fun q : QSpace ι =>
        starRingEnd ℂ ((qMulOp (fun q => (a j q : ℂ)) (ha j) F : QSpace ι → ℂ) q) *
          (qMulOp (fun q => (a j' q : ℂ)) (ha j') F : QSpace ι → ℂ) q) (qMeasure ι) := by
      have hprod := (Lp.memLp (qMulOp (fun q => (a j q : ℂ)) (ha j) F)).integrable_mul
        (Lp.memLp (qMulOp (fun q => (a j' q : ℂ)) (ha j') F))
      refine hprod.norm.mono'
        ((Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).mul
          (Lp.aestronglyMeasurable _))
        (Eventually.of_forall fun q => by
          rw [norm_mul, Complex.norm_conj, ← norm_mul]; exact le_rfl)
    refine (h1.const_mul ⟪ι_S (v j), ι_S (v j')⟫_ℂ).congr ?_
    filter_upwards [qMulOp_coeFn (fun q => (a j q : ℂ)) (ha j) F,
      qMulOp_coeFn (fun q => (a j' q : ℂ)) (ha j') F] with q h1q h2q
    rw [h1q, h2q, map_mul, Complex.conj_ofReal]
    have hFsq : starRingEnd ℂ ((F : QSpace ι → ℂ) q) * (F : QSpace ι → ℂ) q =
        ((‖(F : QSpace ι → ℂ) q‖ ^ 2 : ℝ) : ℂ) := by
      have h0 : starRingEnd ℂ ((F : QSpace ι → ℂ) q) * (F : QSpace ι → ℂ) q =
          ((‖(F : QSpace ι → ℂ) q‖ : ℂ) ^ 2) := by
        rw [mul_comm, ← RCLike.inner_apply]
        exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ((F : QSpace ι → ℂ) q)
      rw [h0, Complex.ofReal_pow]
    rw [← hFsq]; ring
  have hpointwise : ∀ q : QSpace ι,
      ∑ j : Fin N, ∑ j' : Fin N, ⟪ι_S (v j), ι_S (v j')⟫_ℂ *
        (((a j q : ℂ) * (a j' q : ℂ)) * ((‖(F : QSpace ι → ℂ) q‖ ^ 2 : ℝ) : ℂ)) =
      ((‖ι_S (∑ j : Fin N, a j q • v j)‖ ^ 2 * ‖(F : QSpace ι → ℂ) q‖ ^ 2 : ℝ) : ℂ) := fun q => by
    have hvec_sq : ((‖ι_S (∑ j : Fin N, a j q • v j)‖ ^ 2 : ℝ) : ℂ) =
        ∑ j : Fin N, ∑ j' : Fin N,
          ⟪ι_S (v j), ι_S (v j')⟫_ℂ * ((a j q : ℂ) * (a j' q : ℂ)) := by
      have h0 : ((‖ι_S (∑ j : Fin N, a j q • v j)‖ ^ 2 : ℝ) : ℂ) =
          ⟪ι_S (∑ j : Fin N, a j q • v j), ι_S (∑ j' : Fin N, a j' q • v j')⟫_ℂ := by
        rw [Complex.ofReal_pow]
        exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (ι_S (∑ j : Fin N, a j q • v j))).symm
      rw [h0, map_sum, sum_inner]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [map_smul, map_smul, ← Complex.coe_smul (a j q), ← Complex.coe_smul (a j' q),
        inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      ring
    rw [Complex.ofReal_mul, hvec_sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j' _ => by ring
  have hint_tot : Integrable (fun q : QSpace ι =>
      ((‖ι_S (∑ j : Fin N, a j q • v j)‖ ^ 2 * ‖(F : QSpace ι → ℂ) q‖ ^ 2 : ℝ) : ℂ))
      (qMeasure ι) :=
    (integrable_finsetSum Finset.univ fun j _ =>
      integrable_finsetSum Finset.univ fun j' _ => hint_pair j j').congr
        (Eventually.of_forall hpointwise)
  have hinner_eq : ⟪z, z⟫_ℂ =
      ∫ q : QSpace ι,
        ((‖ι_S (∑ j : Fin N, a j q • v j)‖ ^ 2 * ‖(F : QSpace ι → ℂ) q‖ ^ 2 : ℝ) : ℂ)
        ∂qMeasure ι := by
    have hsum1 : ⟪z, z⟫_ℂ = ∑ j : Fin N, ∑ j' : Fin N,
        ∫ q : QSpace ι, ⟪ι_S (v j), ι_S (v j')⟫_ℂ *
          (((a j q : ℂ) * (a j' q : ℂ)) * ((‖(F : QSpace ι → ℂ) q‖ ^ 2 : ℝ) : ℂ))
          ∂qMeasure ι := by
      dsimp only [z]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [tmulLeft_apply, tmulLeft_apply, inner_tmulHilbert (ι_S (v j)) (ι_S (v j')),
        hterm j j', ← integral_const_mul]
    rw [hsum1]
    have hinner_pull : ∀ j : Fin N,
        ∑ j' : Fin N,
          ∫ q : QSpace ι, ⟪ι_S (v j), ι_S (v j')⟫_ℂ *
            (((a j q : ℂ) * (a j' q : ℂ)) * ((‖(F : QSpace ι → ℂ) q‖ ^ 2 : ℝ) : ℂ))
            ∂qMeasure ι =
          ∫ q : QSpace ι, ∑ j' : Fin N, ⟪ι_S (v j), ι_S (v j')⟫_ℂ *
            (((a j q : ℂ) * (a j' q : ℂ)) * ((‖(F : QSpace ι → ℂ) q‖ ^ 2 : ℝ) : ℂ))
            ∂qMeasure ι := fun j => (integral_finsetSum Finset.univ fun j' _ => hint_pair j j').symm
    simp_rw [hinner_pull]
    rw [← integral_finsetSum Finset.univ fun j _ =>
      integrable_finsetSum Finset.univ fun j' _ => hint_pair j j']
    exact integral_congr_ae (Eventually.of_forall hpointwise)
  have hnorm_re : ‖z‖ ^ 2 = (⟪z, z⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) z).symm
  rw [hnorm_re, hinner_eq, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_tot]
  exact integral_congr_ae (Eventually.of_forall fun q => Complex.ofReal_re _)

/-- Finite-rank orthogonal projection onto the first `N` vectors of a real `HilbertBasis ℕ ℝ E_R`. -/
def realHilbertProj {E_R : Type*} [NormedAddCommGroup E_R] [InnerProductSpace ℝ E_R]
    [CompleteSpace E_R] (e : HilbertBasis ℕ ℝ E_R) (N : ℕ) (x : E_R) : E_R :=
  ∑ j : Fin N, ⟪e j.1, x⟫_ℝ • e j.1

lemma norm_realHilbertProj_le {E_R : Type*} [NormedAddCommGroup E_R] [InnerProductSpace ℝ E_R]
    [CompleteSpace E_R] (e : HilbertBasis ℕ ℝ E_R) (N : ℕ) (x : E_R) :
    ‖realHilbertProj e N x‖ ≤ ‖x‖ := by
  have horth : ⟪realHilbertProj e N x, x - realHilbertProj e N x⟫_ℝ = 0 := by
    dsimp only [realHilbertProj]
    rw [sum_inner]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [real_inner_smul_left, inner_sub_right, inner_sum]
    have hdiag : ∑ j' : Fin N, ⟪e j.1, ⟪e j'.1, x⟫_ℝ • e j'.1⟫_ℝ = ⟪e j.1, x⟫_ℝ := by
      rw [Finset.sum_eq_single j]
      · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 j.1, one_pow, mul_one]
      · intro j' _ hne
        rw [real_inner_smul_right, e.orthonormal.2 (fun heq => hne (Fin.ext heq.symm)), mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ j) hmem
    rw [hdiag, sub_self, mul_zero]
  have hsq : ‖x‖ ^ 2 = ‖realHilbertProj e N x‖ ^ 2 + ‖x - realHilbertProj e N x‖ ^ 2 := by
    have hadd : x = realHilbertProj e N x + (x - realHilbertProj e N x) := by abel
    conv_lhs => rw [hadd]
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  nlinarith [sq_nonneg ‖x - realHilbertProj e N x‖, norm_nonneg (realHilbertProj e N x), norm_nonneg x]

lemma tendsto_realHilbertProj {E_R : Type*} [NormedAddCommGroup E_R] [InnerProductSpace ℝ E_R]
    [CompleteSpace E_R] (e : HilbertBasis ℕ ℝ E_R) (x : E_R) :
    Tendsto (fun N : ℕ => realHilbertProj e N x) atTop (𝓝 x) := by
  have hsum : HasSum (fun k : ℕ => ⟪e k, x⟫_ℝ • e k) x := by
    simpa [e.repr_apply_apply] using e.hasSum_repr x
  refine hsum.tendsto_sum_nat.congr fun N => ?_
  exact (Fin.sum_univ_eq_sum_range (fun k : ℕ => ⟪e k, x⟫_ℝ • e k) N).symm

/-- **Multiplier Lemma (iv) (Sufficient condition for `(C1)`)**:
if `E_R` is a real separable Hilbert space with ONB `e : HilbertBasis ℕ ℝ E_R`, `A : QSpace ι → E_R`
is paired coordinatewise with `J`-real fields `h k ∈ D(S)`, `ι_S : E_R →L[ℝ] ℌ` maps `e k ↦ S(h k)`,
and `Θ : E_R → ℝ` is bounded and Fréchet `C¹` with uniformly bounded derivative `‖fderiv ℝ Θ‖ ≤ M'`,
then `X = Θ(A)` satisfies `(C1)` (`HasMalliavinGrad`) with exact squared gradient norm
`‖G ψ‖² = ∫ ‖ι_S (∇Θ(A q))‖² ‖ψ(q)‖² dq` and carré du champ bound
`Re ⟪ψ, Γ_G ψ⟫ ≤ 2 (‖ι_S‖ M')² ‖ψ‖²`. -/
theorem lem_multiplier_iv {E_R : Type*}
    [NormedAddCommGroup E_R] [InnerProductSpace ℝ E_R] [CompleteSpace E_R]
    (e : HilbertBasis ℕ ℝ E_R) (S : SelfAdjointOperator ℌ)
    (h : ℕ → S.toPMap.domain) (hh_real : ∀ k : ℕ, J.IsReal (h k : ℌ))
    (ι_S : E_R →L[ℝ] ℌ) (hι_S : ∀ k : ℕ, ι_S (e k) = S.toPMap (h k))
    (A : QSpace ι → E_R)
    (hA_coord : ∀ k : ℕ, ∀ᵐ q ∂qMeasure ι,
      ⟪e k, A q⟫_ℝ = ((qField b (h k : ℌ) : QSpace ι → ℂ) q).re)
    {Θ : E_R → ℝ} (hΘ_c1 : ContDiff ℝ 1 Θ)
    {M M' : ℝ} (hM_nn : 0 ≤ M) (hM'_nn : 0 ≤ M')
    (hΘ_bd : ∀ v : E_R, |Θ v| ≤ M)
    (hΘ_grad_bd : ∀ v : E_R, ‖fderiv ℝ Θ v‖ ≤ M') :
    ∃ (hΘA : MemLp (fun q => (Θ (A q) : ℂ)) ⊤ (qMeasure ι))
      (G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ)),
      HasMalliavinGrad J b hb S (fockMulOp J b hb (fun q => (Θ (A q) : ℂ)) hΘA) G ∧
      (∀ ψ : FockSpace ℌ, ‖G ψ‖ ^ 2 =
        ∫ q : QSpace ι, ‖ι_S ((InnerProductSpace.toDual ℝ E_R).symm (fderiv ℝ Θ (A q)))‖ ^ 2 *
          ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2 ∂qMeasure ι) ∧
      (∀ ψ : FockSpace ℌ, (⟪ψ, carreDuChamp G ψ⟫_ℂ).re ≤
        2 * (‖ι_S‖ * M') ^ 2 * ‖ψ‖ ^ 2) := by
  let gradΘ : E_R → E_R := fun v => (InnerProductSpace.toDual ℝ E_R).symm (fderiv ℝ Θ v)
  have hgradΘ_cont : Continuous gradΘ :=
    (InnerProductSpace.toDual ℝ E_R).symm.continuous.comp
      (hΘ_c1.continuous_fderiv (by decide : (1 : WithTop ℕ∞) ≠ 0))
  have hgradΘ_bd : ∀ v : E_R, ‖gradΘ v‖ ≤ M' := fun v => by
    dsimp only [gradΘ]
    rw [(InnerProductSpace.toDual ℝ E_R).symm.norm_map]
    exact hΘ_grad_bd v
  have hgradΘ_inner : ∀ v w : E_R, ⟪w, gradΘ v⟫_ℝ = fderiv ℝ Θ v w := fun v w => by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  -- `A` is a.e. strongly measurable as the pointwise limit of its finite-rank projections
  have hA_ae_all : ∀ᵐ q ∂qMeasure ι,
      ∀ k : ℕ, ⟪e k, A q⟫_ℝ = ((qField b (h k : ℌ) : QSpace ι → ℂ) q).re :=
    ae_all_iff.mpr hA_coord
  have hproj_meas : ∀ N : ℕ, AEStronglyMeasurable (fun q : QSpace ι => realHilbertProj e N (A q))
      (qMeasure ι) := fun N => by
    have hsum_meas : AEStronglyMeasurable
        (fun q : QSpace ι => ∑ j : Fin N, ((qField b (h j.1 : ℌ) : QSpace ι → ℂ) q).re • e j.1)
        (qMeasure ι) := by
      have h1 := Finset.aestronglyMeasurable_sum Finset.univ fun (j : Fin N) _ =>
        ((continuous_id.smul (continuous_const (y := e j.1))).comp
          Complex.continuous_re).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable (qField b (h j.1 : ℌ)))
      refine h1.congr (Eventually.of_forall fun q => ?_)
      simp [Finset.sum_apply]
    refine hsum_meas.congr ?_
    filter_upwards [hA_ae_all] with q hq
    dsimp only [realHilbertProj]
    exact Finset.sum_congr rfl fun j _ => by rw [hq j.1]
  have hA_meas : AEStronglyMeasurable A (qMeasure ι) :=
    aestronglyMeasurable_of_tendsto_ae atTop hproj_meas
      (Eventually.of_forall fun q => tendsto_realHilbertProj e (A q))
  have hΘA : MemLp (fun q => (Θ (A q) : ℂ)) ⊤ (qMeasure ι) :=
    memLp_top_of_bound ((Complex.continuous_ofReal.comp hΘ_c1.continuous).comp_aestronglyMeasurable hA_meas)
      M (Eventually.of_forall fun q => by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hΘ_bd (A q))
  -- Finite-dimensional cylinder approximations `F_N (u) = Θ (∑ j, u j • e j)`
  let L : ∀ N : ℕ, (Fin N → ℝ) →L[ℝ] E_R := fun N =>
    ∑ j : Fin N, (ContinuousLinearMap.proj (R := ℝ) j).smulRight (e j.1)
  have hL_apply : ∀ (N : ℕ) (u : Fin N → ℝ), L N u = ∑ j : Fin N, u j • e j.1 := fun N u => by
    simp [L, ContinuousLinearMap.smulRight_apply]
  let F : ∀ N : ℕ, (Fin N → ℝ) → ℝ := fun N u => Θ (L N u)
  have hF_pderiv : ∀ (N : ℕ) (j : Fin N) (u : Fin N → ℝ),
      partialDeriv (F N) j u = ⟪e j.1, gradΘ (L N u)⟫_ℝ := fun N j u => by
    have hΘ_fd : HasFDerivAt Θ (fderiv ℝ Θ (L N u)) (L N u) :=
      (hΘ_c1.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0) (L N u)).hasFDerivAt
    have hF_fd : HasFDerivAt (F N) ((fderiv ℝ Θ (L N u)).comp (L N)) u :=
      hΘ_fd.comp u (L N).hasFDerivAt
    have hL_single : L N (Pi.single j (1 : ℝ)) = e j.1 := by
      rw [hL_apply, Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    rw [partialDeriv, hF_fd.fderiv, ContinuousLinearMap.comp_apply, hL_single, hgradΘ_inner]
  have hF : ∀ N : ℕ, IsCb1 (F N) := fun N =>
    { contDiff := hΘ_c1.comp (L N).contDiff
      bdd := ⟨M, hM_nn, fun u => hΘ_bd (L N u)⟩
      grad_bdd := ⟨M', hM'_nn, fun u j => by
        change |partialDeriv (F N) j u| ≤ M'
        rw [hF_pderiv N j u, hgradΘ_inner]
        calc |fderiv ℝ Θ (L N u) (e j.1)|
            = ‖fderiv ℝ Θ (L N u) (e j.1)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ Θ (L N u)‖ * ‖e j.1‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ Θ (L N u)‖ := by rw [e.orthonormal.1 j.1, mul_one]
          _ ≤ M' := hΘ_grad_bd (L N u)⟩ }
  -- Identify `L N (qFieldTuple ... q) = realHilbertProj e N (A q)` a.e.
  have hL_qField : ∀ N : ℕ, ∀ᵐ q ∂qMeasure ι,
      L N (qFieldTuple b (fun j : Fin N => (h j.1 : ℌ)) q) = realHilbertProj e N (A q) := fun N => by
    filter_upwards [hA_ae_all] with q hq
    rw [hL_apply]
    dsimp only [realHilbertProj, qFieldTuple]
    exact Finset.sum_congr rfl fun j _ => by rw [hq j.1]
  -- Cylinder operators `X_N` and gradients `G_N`
  let X_N : ℕ → FockSpace ℌ →L[ℂ] FockSpace ℌ :=
    fun N => cylOp J b hb (fun j : Fin N => (h j.1 : ℌ)) (hF N)
  let G_N : ℕ → FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ) :=
    fun N => cylGradOp J b hb S (fun j : Fin N => h j.1) (hF N)
  have hXN_bd : ∀ N : ℕ, ‖X_N N‖ ≤ M := fun N =>
    norm_fockMulOp_le_of_ae_bound J b hb _ hM_nn (Eventually.of_forall fun q => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hΘ_bd _)
  have hXN_strong : ∀ ψ : FockSpace ℌ,
      Tendsto (fun N => X_N N ψ) atTop
        (𝓝 (fockMulOp J b hb (fun q => (Θ (A q) : ℂ)) hΘA ψ)) := fun ψ => by
    refine fockMulOp_tendsto_strong J b hb
      (fun N => cylMemLp b (fun j : Fin N => (h j.1 : ℌ)) (hF N)) hΘA hM_nn
      (fun N => Eventually.of_forall fun q => by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hΘ_bd _) ?_ ψ
    filter_upwards [hA_ae_all] with q hq
    have hEq : (fun N => (F N (qFieldTuple b (fun j : Fin N => (h j.1 : ℌ)) q) : ℂ)) =
        fun N => (Θ (realHilbertProj e N (A q)) : ℂ) := funext fun N => by
      dsimp only [F]; congr 2
      rw [hL_apply]
      dsimp only [realHilbertProj, qFieldTuple]
      exact Finset.sum_congr rfl fun j _ => by rw [hq j.1]
    rw [hEq]
    exact ((Complex.continuous_ofReal.comp hΘ_c1.continuous).tendsto (A q)).comp
      (tendsto_realHilbertProj e (A q))
  -- Exact integral norm for `G_N ψ` and `G_N' ψ - G_N ψ`
  let w_N : ℕ → QSpace ι → E_R := fun N q => realHilbertProj e N (gradΘ (realHilbertProj e N (A q)))
  let w : QSpace ι → E_R := fun q => gradΘ (A q)
  have hwN_meas : ∀ N : ℕ, AEStronglyMeasurable (w_N N) (qMeasure ι) := fun N => by
    have hcont : Continuous (fun v : E_R => realHilbertProj e N (gradΘ v)) :=
      continuous_finsetSum Finset.univ fun j _ =>
        (Continuous.inner (𝕜 := ℝ) (continuous_const (y := e j.1)) hgradΘ_cont).smul continuous_const
    exact hcont.comp_aestronglyMeasurable (hproj_meas N)
  have hwN_norm_le : ∀ N q, ‖w_N N q‖ ≤ M' := fun N q =>
    (norm_realHilbertProj_le e N _).trans (hgradΘ_bd _)
  have hwN_tendsto : ∀ q : QSpace ι, Tendsto (fun N => w_N N q) atTop (𝓝 (w q)) := fun q => by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h1 : Tendsto (fun N => gradΘ (realHilbertProj e N (A q))) atTop (𝓝 (w q)) :=
      (hgradΘ_cont.tendsto (A q)).comp (tendsto_realHilbertProj e (A q))
    have h2 : Tendsto (fun N => realHilbertProj e N (w q)) atTop (𝓝 (w q)) :=
      tendsto_realHilbertProj e (w q)
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp h1) (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp h2) (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun N hN => ?_⟩
    rw [dist_eq_norm]
    have hlin : realHilbertProj e N (gradΘ (realHilbertProj e N (A q)) - w q) =
        realHilbertProj e N (gradΘ (realHilbertProj e N (A q))) - realHilbertProj e N (w q) := by
      dsimp only [realHilbertProj]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by rw [inner_sub_right, sub_smul]
    have hsplit : w_N N q - w q =
        realHilbertProj e N (gradΘ (realHilbertProj e N (A q)) - w q) +
          (realHilbertProj e N (w q) - w q) := by
      dsimp only [w_N]
      rw [hlin]; abel
    rw [hsplit]
    have ha : ‖realHilbertProj e N (gradΘ (realHilbertProj e N (A q)) - w q)‖ < ε / 2 :=
      (norm_realHilbertProj_le e N _).trans_lt (by
        simpa [dist_eq_norm] using hN₁ N ((le_max_left N₁ N₂).trans hN))
    have hb' : ‖realHilbertProj e N (w q) - w q‖ < ε / 2 := by
      simpa [dist_eq_norm] using hN₂ N ((le_max_right N₁ N₂).trans hN)
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hGN_norm_sq : ∀ (N : ℕ) (ψ : FockSpace ℌ),
      ‖G_N N ψ‖ ^ 2 = ∫ q : QSpace ι, ‖ι_S (w_N N q)‖ ^ 2 *
        ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2 ∂qMeasure ι := fun N ψ => by
    have hEq_GN : G_N N ψ = ∑ j : Fin N, tmulLeft (ι_S (e j.1))
        (fockMulOp J b hb (fun q => (partialDeriv (F N) j (qFieldTuple b (fun k : Fin N => (h k.1 : ℌ)) q) : ℂ))
          (cylPartialMemLp b (fun k : Fin N => (h k.1 : ℌ)) (hF N) j) ψ) := by
      dsimp only [G_N, cylGradOp]
      rw [sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ContinuousLinearMap.comp_apply, hι_S j.1]
    rw [hEq_GN, norm_sq_finset_sum_tmulLeft_fockMulOp J b hb ι_S (fun j : Fin N => e j.1)
      (fun j q => partialDeriv (F N) j (qFieldTuple b (fun k : Fin N => (h k.1 : ℌ)) q))
      (fun j => cylPartialMemLp b (fun k : Fin N => (h k.1 : ℌ)) (hF N) j) ψ]
    refine integral_congr_ae ?_
    filter_upwards [hL_qField N] with q hq
    have hvec : ∑ j : Fin N,
        partialDeriv (F N) j (qFieldTuple b (fun k : Fin N => (h k.1 : ℌ)) q) • e j.1 = w_N N q := by
      dsimp only [w_N]
      rw [← hq]
      dsimp only [realHilbertProj]
      exact Finset.sum_congr rfl fun j _ => by rw [hF_pderiv N j]
    rw [hvec]
  have hGN_op_bd : ∀ N : ℕ, ‖G_N N‖ ≤ ‖ι_S‖ * M' := fun N => by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) hM'_nn) fun ψ => ?_
    have hsq : ‖G_N N ψ‖ ^ 2 ≤ (‖ι_S‖ * M' * ‖ψ‖) ^ 2 := by
      rw [hGN_norm_sq N ψ]
      have hpw : ∀ q : QSpace ι, ‖ι_S (w_N N q)‖ ^ 2 * ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2 ≤
          (‖ι_S‖ * M') ^ 2 * ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2 := fun q => by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have h1 : ‖ι_S (w_N N q)‖ ≤ ‖ι_S‖ * M' :=
          (ι_S.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hwN_norm_le N q) (norm_nonneg _))
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) hM'_nn)).mpr h1
      have hmeas_L : AEStronglyMeasurable
          (fun q : QSpace ι => ‖ι_S (w_N N q)‖ ^ 2 * ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2)
          (qMeasure ι) :=
        ((ι_S.continuous.comp_aestronglyMeasurable (hwN_meas N)).norm.pow 2).mul
          ((Lp.aestronglyMeasurable (wisEquiv J b hb ψ)).norm.pow 2)
      have hint_R : Integrable
          (fun q : QSpace ι => (‖ι_S‖ * M') ^ 2 * ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2)
          (qMeasure ι) := (Lp.memLp (wisEquiv J b hb ψ)).norm.integrable_sq.const_mul _
      have hint_L : Integrable
          (fun q : QSpace ι => ‖ι_S (w_N N q)‖ ^ 2 * ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2)
          (qMeasure ι) :=
        hint_R.mono' hmeas_L (Eventually.of_forall fun q => by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]; exact hpw q)
      calc ∫ q, ‖ι_S (w_N N q)‖ ^ 2 * ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2 ∂qMeasure ι
          ≤ ∫ q, (‖ι_S‖ * M') ^ 2 * ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2 ∂qMeasure ι :=
            integral_mono hint_L hint_R hpw
        _ = (‖ι_S‖ * M') ^ 2 * ∫ q, ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2 ∂qMeasure ι :=
            integral_const_mul _ _
        _ = (‖ι_S‖ * M') ^ 2 * ‖wisEquiv J b hb ψ‖ ^ 2 := by rw [← norm_sq_Lp_eq_integral']
        _ = (‖ι_S‖ * M' * ‖ψ‖) ^ 2 := by rw [(wisEquiv J b hb).norm_map]; ring
    nlinarith [norm_nonneg (G_N N ψ), mul_nonneg (mul_nonneg (norm_nonneg ι_S) hM'_nn) (norm_nonneg ψ)]
  -- Difference norm `‖G_N N₂ ψ - G_N N₁ ψ‖²` for `N₁ ≤ N₂`
  have hGN_diff_sq : ∀ (N₁ N₂ : ℕ) (_ : N₁ ≤ N₂) (ψ : FockSpace ℌ),
      ‖G_N N₂ ψ - G_N N₁ ψ‖ ^ 2 =
        ∫ q : QSpace ι, ‖ι_S (w_N N₂ q - w_N N₁ q)‖ ^ 2 *
          ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2 ∂qMeasure ι := fun N₁ N₂ hle ψ => by
    let c : Fin N₂ → QSpace ι → ℝ := fun j q =>
      partialDeriv (F N₂) j (qFieldTuple b (fun k : Fin N₂ => (h k.1 : ℌ)) q) -
        if hj : j.1 < N₁ then
          partialDeriv (F N₁) ⟨j.1, hj⟩ (qFieldTuple b (fun k : Fin N₁ => (h k.1 : ℌ)) q)
        else 0
    have hc_mem : ∀ j : Fin N₂, MemLp (fun q => (c j q : ℂ)) ⊤ (qMeasure ι) := fun j => by
      have h1 := cylPartialMemLp b (fun k : Fin N₂ => (h k.1 : ℌ)) (hF N₂) j
      by_cases hj : j.1 < N₁
      · have h2 := cylPartialMemLp b (fun k : Fin N₁ => (h k.1 : ℌ)) (hF N₁) ⟨j.1, hj⟩
        refine (h1.sub h2).ae_eq (Eventually.of_forall fun q => ?_)
        simp [c, hj]
      · refine h1.ae_eq (Eventually.of_forall fun q => ?_)
        simp [c, hj]
    have hdiff_eq : G_N N₂ ψ - G_N N₁ ψ =
        ∑ j : Fin N₂, tmulLeft (ι_S (e j.1))
          (fockMulOp J b hb (fun q => (c j q : ℂ)) (hc_mem j) ψ) := by
      have hsub1 : G_N N₁ ψ = ∑ j : Fin N₂,
          if hj : j.1 < N₁ then
            tmulLeft (ι_S (e j.1))
              (fockMulOp J b hb
                (fun q => (partialDeriv (F N₁) ⟨j.1, hj⟩ (qFieldTuple b (fun k : Fin N₁ => (h k.1 : ℌ)) q) : ℂ))
                (cylPartialMemLp b (fun k : Fin N₁ => (h k.1 : ℌ)) (hF N₁) ⟨j.1, hj⟩) ψ)
          else 0 := by
        dsimp only [G_N, cylGradOp]
        rw [sum_apply]
        have hsub_s : ∑ j ∈ Finset.univ.image (Fin.castLE hle),
            (if hj : j.1 < N₁ then
              tmulLeft (ι_S (e j.1))
                (fockMulOp J b hb
                  (fun q => (partialDeriv (F N₁) ⟨j.1, hj⟩ (qFieldTuple b (fun k : Fin N₁ => (h k.1 : ℌ)) q) : ℂ))
                  (cylPartialMemLp b (fun k : Fin N₁ => (h k.1 : ℌ)) (hF N₁) ⟨j.1, hj⟩) ψ)
            else 0) =
            ∑ j : Fin N₂,
            (if hj : j.1 < N₁ then
              tmulLeft (ι_S (e j.1))
                (fockMulOp J b hb
                  (fun q => (partialDeriv (F N₁) ⟨j.1, hj⟩ (qFieldTuple b (fun k : Fin N₁ => (h k.1 : ℌ)) q) : ℂ))
                  (cylPartialMemLp b (fun k : Fin N₁ => (h k.1 : ℌ)) (hF N₁) ⟨j.1, hj⟩) ψ)
            else 0) :=
          Finset.sum_subset (Finset.subset_univ _) fun j _ hnot => by
            have hlt : ¬ j.1 < N₁ := fun hj =>
              hnot (Finset.mem_image.mpr ⟨⟨j.1, hj⟩, Finset.mem_univ _, rfl⟩)
            simp only [hlt, ↓reduceDIte]
        rw [← hsub_s, Finset.sum_image (fun a _ b _ hab => Fin.castLE_injective hle hab)]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk : (Fin.castLE hle k).1 < N₁ := k.2
        simp only [hk, ↓reduceDIte, ContinuousLinearMap.comp_apply]
        rw [← hι_S k.1]; rfl
      have hsub2 : G_N N₂ ψ = ∑ j : Fin N₂,
          tmulLeft (ι_S (e j.1))
            (fockMulOp J b hb
              (fun q => (partialDeriv (F N₂) j (qFieldTuple b (fun k : Fin N₂ => (h k.1 : ℌ)) q) : ℂ))
              (cylPartialMemLp b (fun k : Fin N₂ => (h k.1 : ℌ)) (hF N₂) j) ψ) := by
        dsimp only [G_N, cylGradOp]; rw [sum_apply]
        refine Finset.sum_congr rfl fun j _ => by rw [ContinuousLinearMap.comp_apply, hι_S j.1]
      rw [hsub2, hsub1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j.1 < N₁
      · simp only [hj, ↓reduceDIte]
        rw [← map_sub]
        congr 1
        have hEq_op : fockMulOp J b hb (fun q => (c j q : ℂ)) (hc_mem j) =
            fockMulOp J b hb
              (fun q => (partialDeriv (F N₂) j (qFieldTuple b (fun k : Fin N₂ => (h k.1 : ℌ)) q) : ℂ))
              (cylPartialMemLp b (fun k : Fin N₂ => (h k.1 : ℌ)) (hF N₂) j) -
            fockMulOp J b hb
              (fun q => (partialDeriv (F N₁) ⟨j.1, hj⟩ (qFieldTuple b (fun k : Fin N₁ => (h k.1 : ℌ)) q) : ℂ))
              (cylPartialMemLp b (fun k : Fin N₁ => (h k.1 : ℌ)) (hF N₁) ⟨j.1, hj⟩) := by
          rw [← fockMulOp_sub]
          exact fockMulOp_congr_ae J b hb _ _ (Eventually.of_forall fun q => by simp [c, hj])
        rw [hEq_op, sub_apply]
      · simp only [hj, ↓reduceDIte, sub_zero]
        congr 1
        have hEq_op : fockMulOp J b hb (fun q => (c j q : ℂ)) (hc_mem j) =
            fockMulOp J b hb
              (fun q => (partialDeriv (F N₂) j (qFieldTuple b (fun k : Fin N₂ => (h k.1 : ℌ)) q) : ℂ))
              (cylPartialMemLp b (fun k : Fin N₂ => (h k.1 : ℌ)) (hF N₂) j) :=
          fockMulOp_congr_ae J b hb _ _ (Eventually.of_forall fun q => by simp [c, hj])
        rw [hEq_op]
    rw [hdiff_eq, norm_sq_finset_sum_tmulLeft_fockMulOp J b hb ι_S (fun j : Fin N₂ => e j.1) c hc_mem ψ]
    refine integral_congr_ae ?_
    filter_upwards [hL_qField N₁, hL_qField N₂] with q hq1 hq2
    have hsum_c : ∑ j : Fin N₂, c j q • e j.1 =
        (∑ j : Fin N₂, partialDeriv (F N₂) j (qFieldTuple b (fun k : Fin N₂ => (h k.1 : ℌ)) q) • e j.1) -
          ∑ j : Fin N₂, (if hj : j.1 < N₁ then
            partialDeriv (F N₁) ⟨j.1, hj⟩ (qFieldTuple b (fun k : Fin N₁ => (h k.1 : ℌ)) q) • e j.1
            else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [c]; by_cases hj : j.1 < N₁ <;> simp [hj, sub_smul]
    have h2 : ∑ j : Fin N₂, (if hj : j.1 < N₁ then
        partialDeriv (F N₁) ⟨j.1, hj⟩ (qFieldTuple b (fun k : Fin N₁ => (h k.1 : ℌ)) q) • e j.1
        else 0) = w_N N₁ q := by
      have hsub_s : ∑ j ∈ Finset.univ.image (Fin.castLE hle),
          (if hj : j.1 < N₁ then
            partialDeriv (F N₁) ⟨j.1, hj⟩ (qFieldTuple b (fun k : Fin N₁ => (h k.1 : ℌ)) q) • e j.1
          else 0) =
          ∑ j : Fin N₂,
          (if hj : j.1 < N₁ then
            partialDeriv (F N₁) ⟨j.1, hj⟩ (qFieldTuple b (fun k : Fin N₁ => (h k.1 : ℌ)) q) • e j.1
          else 0) :=
        Finset.sum_subset (Finset.subset_univ _) fun j _ hnot => by
          have hlt : ¬ j.1 < N₁ := fun hj =>
            hnot (Finset.mem_image.mpr ⟨⟨j.1, hj⟩, Finset.mem_univ _, rfl⟩)
          simp only [hlt, ↓reduceDIte]
      rw [← hsub_s, Finset.sum_image (fun a _ b _ hab => Fin.castLE_injective hle hab)]
      dsimp only [w_N]; rw [← hq1]; dsimp only [realHilbertProj]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : (Fin.castLE hle k).1 < N₁ := k.2
      simp only [hk, ↓reduceDIte]
      exact congrArg (· • e k.1) (hF_pderiv N₁ k _)
    have h1 : ∑ j : Fin N₂, partialDeriv (F N₂) j (qFieldTuple b (fun k : Fin N₂ => (h k.1 : ℌ)) q) • e j.1 =
        w_N N₂ q := by
      dsimp only [w_N]; rw [← hq2]; dsimp only [realHilbertProj]
      exact Finset.sum_congr rfl fun j _ => by rw [hF_pderiv N₂ j]
    rw [hsum_c, h1, h2]
  -- `G_N ψ` is Cauchy for every `ψ`, hence converges to `G ψ := limUnder atTop (G_N · ψ)`
  have hGN_cauchy : ∀ ψ : FockSpace ℌ, CauchySeq (fun N => G_N N ψ) := fun ψ => by
    let I : ℕ → ℝ := fun N =>
      ∫ q : QSpace ι, ‖ι_S (w_N N q - w q)‖ ^ 2 *
        ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2 ∂qMeasure ι
    have hw_meas : AEStronglyMeasurable w (qMeasure ι) :=
      hgradΘ_cont.comp_aestronglyMeasurable hA_meas
    have hI_int : ∀ N, Integrable
        (fun q : QSpace ι => ‖ι_S (w_N N q - w q)‖ ^ 2 *
          ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2) (qMeasure ι) := fun N => by
      have hdom : Integrable
          (fun q : QSpace ι => (2 * ‖ι_S‖ * M') ^ 2 * ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2)
          (qMeasure ι) := (Lp.memLp (wisEquiv J b hb ψ)).norm.integrable_sq.const_mul _
      refine hdom.mono'
        (((ι_S.continuous.comp_aestronglyMeasurable ((hwN_meas N).sub hw_meas)).norm.pow 2).mul
          ((Lp.aestronglyMeasurable (wisEquiv J b hb ψ)).norm.pow 2))
        (Eventually.of_forall fun q => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h1 : ‖ι_S (w_N N q - w q)‖ ≤ 2 * ‖ι_S‖ * M' := by
        calc ‖ι_S (w_N N q - w q)‖ ≤ ‖ι_S‖ * ‖w_N N q - w q‖ := ι_S.le_opNorm _
          _ ≤ ‖ι_S‖ * (‖w_N N q‖ + ‖w q‖) :=
              mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
          _ ≤ ‖ι_S‖ * (M' + M') :=
              mul_le_mul_of_nonneg_left (add_le_add (hwN_norm_le N q) (hgradΘ_bd (A q)))
                (norm_nonneg _)
          _ = 2 * ‖ι_S‖ * M' := by ring
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h1
    have hI_zero : Tendsto I atTop (𝓝 0) := by
      have h1 := tendsto_integral_of_dominated_convergence
        (F := fun N q => ‖ι_S (w_N N q - w q)‖ ^ 2 * ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2)
        (f := fun _ => (0 : ℝ))
        (fun q => (2 * ‖ι_S‖ * M') ^ 2 * ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2)
        (fun N => (hI_int N).aestronglyMeasurable)
        ((Lp.memLp (wisEquiv J b hb ψ)).norm.integrable_sq.const_mul _)
        (fun N => Eventually.of_forall fun q => by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have h1 : ‖ι_S (w_N N q - w q)‖ ≤ 2 * ‖ι_S‖ * M' := by
            calc ‖ι_S (w_N N q - w q)‖ ≤ ‖ι_S‖ * ‖w_N N q - w q‖ := ι_S.le_opNorm _
              _ ≤ ‖ι_S‖ * (‖w_N N q‖ + ‖w q‖) :=
                  mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
              _ ≤ ‖ι_S‖ * (M' + M') :=
                  mul_le_mul_of_nonneg_left (add_le_add (hwN_norm_le N q) (hgradΘ_bd (A q)))
                    (norm_nonneg _)
              _ = 2 * ‖ι_S‖ * M' := by ring
          exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h1)
        (Eventually.of_forall fun q => by
          have hsub : Tendsto (fun N => w_N N q - w q) atTop (𝓝 (0 : E_R)) := by
            simpa using (hwN_tendsto q).sub (tendsto_const_nhds (x := w q))
          have h2 : Tendsto (fun N => ‖ι_S (w_N N q - w q)‖ ^ 2 *
              ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2) atTop
              (𝓝 (‖ι_S 0‖ ^ 2 * ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2)) :=
            ((((ι_S.continuous.tendsto 0).comp hsub).norm).pow 2).mul tendsto_const_nhds
          simpa using h2)
      simpa [I] using h1
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hI_zero) (ε ^ 2 / 5) (by positivity)
    refine ⟨N₀, fun m hm n hn => ?_⟩
    have hI_le : ∀ k ≥ N₀, I k < ε ^ 2 / 5 := fun k hk => by
      have hlt := hN₀ k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ =>
        mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hlt
      exact hlt
    have hpair_le : ∀ {a b_idx : ℕ}, a ≤ b_idx → N₀ ≤ a → ‖G_N b_idx ψ - G_N a ψ‖ ^ 2 ≤ 2 * I b_idx + 2 * I a := by
      intro a b_idx hab _
      rw [hGN_diff_sq a b_idx hab ψ]
      have hpw : ∀ q : QSpace ι,
          ‖ι_S (w_N b_idx q - w_N a q)‖ ^ 2 * ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2 ≤
            2 * (‖ι_S (w_N b_idx q - w q)‖ ^ 2 * ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2) +
            2 * (‖ι_S (w_N a q - w q)‖ ^ 2 * ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2) := fun q => by
        have htri : ‖ι_S (w_N b_idx q - w_N a q)‖ ≤
            ‖ι_S (w_N b_idx q - w q)‖ + ‖ι_S (w_N a q - w q)‖ := by
          have heq : ι_S (w_N b_idx q - w_N a q) =
              ι_S (w_N b_idx q - w q) - ι_S (w_N a q - w q) := by
            rw [← map_sub]; congr 1; abel
          rw [heq]; exact norm_sub_le _ _
        have hsq' : ‖ι_S (w_N b_idx q - w_N a q)‖ ^ 2 ≤
            2 * ‖ι_S (w_N b_idx q - w q)‖ ^ 2 + 2 * ‖ι_S (w_N a q - w q)‖ ^ 2 := by
          nlinarith [sq_nonneg (‖ι_S (w_N b_idx q - w q)‖ - ‖ι_S (w_N a q - w q)‖),
            norm_nonneg (ι_S (w_N b_idx q - w_N a q)),
            norm_nonneg (ι_S (w_N b_idx q - w q)), norm_nonneg (ι_S (w_N a q - w q))]
        have hmul := mul_le_mul_of_nonneg_right hsq' (sq_nonneg ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖)
        linarith
      have hIntR := ((hI_int b_idx).const_mul 2).add ((hI_int a).const_mul 2)
      have hIntL : Integrable (fun q => ‖ι_S (w_N b_idx q - w_N a q)‖ ^ 2 *
          ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2) (qMeasure ι) :=
        hIntR.mono'
          (((ι_S.continuous.comp_aestronglyMeasurable ((hwN_meas b_idx).sub (hwN_meas a))).norm.pow 2).mul
            ((Lp.aestronglyMeasurable (wisEquiv J b hb ψ)).norm.pow 2))
          (Eventually.of_forall fun q => by
            rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]; exact hpw q)
      calc ∫ q, ‖ι_S (w_N b_idx q - w_N a q)‖ ^ 2 * ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2 ∂qMeasure ι
          ≤ ∫ q, (2 * (‖ι_S (w_N b_idx q - w q)‖ ^ 2 * ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2) +
              2 * (‖ι_S (w_N a q - w q)‖ ^ 2 * ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2)) ∂qMeasure ι :=
            integral_mono hIntL hIntR hpw
        _ = 2 * I b_idx + 2 * I a := by
            rw [integral_add ((hI_int b_idx).const_mul 2) ((hI_int a).const_mul 2),
              integral_const_mul, integral_const_mul]
    rw [dist_eq_norm]
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    have hsq_lt : ‖G_N m ψ - G_N n ψ‖ ^ 2 < ε ^ 2 := by
      rcases le_total n m with hnm | hmn
      · have h1 := hpair_le hnm hn
        linarith [hI_le m hm, hI_le n hn]
      · rw [norm_sub_rev]
        have h1 := hpair_le hmn hm
        linarith [hI_le m hm, hI_le n hn]
    nlinarith [norm_nonneg (G_N m ψ - G_N n ψ)]
  have hGN_conv : ∀ ψ : FockSpace ℌ,
      Tendsto (fun N => G_N N ψ) atTop (𝓝 (limUnder atTop (fun N => G_N N ψ))) := fun ψ =>
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hGN_cauchy ψ))
  let G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ) :=
    LinearMap.mkContinuous
      { toFun := fun ψ => limUnder atTop (fun N => G_N N ψ)
        map_add' := fun u v => by
          have h1 : Tendsto (fun N => G_N N u + G_N N v) atTop
              (𝓝 (limUnder atTop (fun N => G_N N (u + v)))) :=
            (hGN_conv (u + v)).congr fun N => map_add (G_N N) u v
          exact tendsto_nhds_unique h1 ((hGN_conv u).add (hGN_conv v))
        map_smul' := fun c u => by
          have h1 : Tendsto (fun N => c • G_N N u) atTop
              (𝓝 (limUnder atTop (fun N => G_N N (c • u)))) :=
            (hGN_conv (c • u)).congr fun N => map_smul (G_N N) c u
          exact tendsto_nhds_unique h1 ((hGN_conv u).const_smul c) }
      (‖ι_S‖ * M') fun ψ =>
        le_of_tendsto (hGN_conv ψ).norm (Eventually.of_forall fun N =>
          (G_N N).le_opNorm ψ |>.trans (mul_le_mul_of_nonneg_right (hGN_op_bd N) (norm_nonneg ψ)))
  have hG_lim : ∀ ψ, Tendsto (fun N => G_N N ψ) atTop (𝓝 (G ψ)) := hGN_conv
  have hG_norm_sq : ∀ ψ : FockSpace ℌ, ‖G ψ‖ ^ 2 =
      ∫ q : QSpace ι, ‖ι_S (w q)‖ ^ 2 * ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2 ∂qMeasure ι := by
    intro ψ
    have hL : Tendsto (fun N => ‖G_N N ψ‖ ^ 2) atTop (𝓝 (‖G ψ‖ ^ 2)) := ((hG_lim ψ).norm).pow 2
    have hR : Tendsto (fun N => ∫ q : QSpace ι, ‖ι_S (w_N N q)‖ ^ 2 *
        ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2 ∂qMeasure ι) atTop
        (𝓝 (∫ q : QSpace ι, ‖ι_S (w q)‖ ^ 2 *
          ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2 ∂qMeasure ι)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun q => (‖ι_S‖ * M') ^ 2 * ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2) ?_
        ((Lp.memLp (wisEquiv J b hb ψ)).norm.integrable_sq.const_mul _) ?_ ?_
      · intro N
        exact ((ι_S.continuous.comp_aestronglyMeasurable (hwN_meas N)).norm.pow 2).mul
          ((Lp.aestronglyMeasurable (wisEquiv J b hb ψ)).norm.pow 2)
      · intro N
        refine Eventually.of_forall fun q => ?_
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have h1 : ‖ι_S (w_N N q)‖ ≤ ‖ι_S‖ * M' :=
          (ι_S.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hwN_norm_le N q) (norm_nonneg _))
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) hM'_nn)).mpr h1
      · refine Eventually.of_forall fun q => ?_
        exact ((((ι_S.continuous.tendsto (w q)).comp (hwN_tendsto q)).norm).pow 2).mul
          tendsto_const_nhds
    simp_rw [hGN_norm_sq _ ψ] at hL
    exact tendsto_nhds_unique hL hR
  refine ⟨hΘA, G, ?_, hG_norm_sq, fun ψ => ?_⟩
  · exact
      { mem_alg := ⟨_, hΘA, rfl⟩
        selfAdj := fockMulOp_isSelfAdjoint_of_real J b hb hΘA
          (Eventually.of_forall fun _ => Complex.ofReal_im _)
        approx := ⟨id, fun N j => h j.1, fun N j => hh_real j.1, F, hF,
          ⟨M, hM_nn, hXN_bd⟩, ⟨‖ι_S‖ * M', mul_nonneg (norm_nonneg _) hM'_nn, hGN_op_bd⟩,
          hXN_strong, hG_lim⟩ }
  · have h1 := norm_sq_eq_half_re_inner_carreDuChamp G ψ
    have h2 : ‖G ψ‖ ≤ (‖ι_S‖ * M') * ‖ψ‖ :=
      le_of_tendsto (hG_lim ψ).norm (Eventually.of_forall fun N =>
        (G_N N).le_opNorm ψ |>.trans (mul_le_mul_of_nonneg_right (hGN_op_bd N) (norm_nonneg ψ)))
    have hsq : ‖G ψ‖ ^ 2 ≤ (‖ι_S‖ * M') ^ 2 * ‖ψ‖ ^ 2 := by
      have h3 := (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (mul_nonneg (norm_nonneg ι_S) hM'_nn) (norm_nonneg ψ))).mpr h2
      simpa [mul_pow] using h3
    linarith

/-- **Multiplier Lemma (v) (Sufficient condition for `(C2)`, Lipschitz-derivative version)**:
if `τ(U t)(X) = fockMulOp (f t)` where `t ↦ f t q` is differentiable on `[-δ₀, δ₀]` a.e. with
uniformly Lipschitz derivative `|f' t q - f' 0 q| ≤ M₂ |t|`, then `HasTransDeriv U X (fockMulOp (f' 0))`. -/
theorem lem_multiplier_v {U : ℝ → (FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ)}
    {f f' : ℝ → QSpace ι → ℝ}
    (hf : ∀ t : ℝ, MemLp (fun q => (f t q : ℂ)) ⊤ (qMeasure ι))
    (hf'0 : MemLp (fun q => (f' 0 q : ℂ)) ⊤ (qMeasure ι))
    (hU_eq : ∀ t : ℝ, transConj (U t) (fockMulOp J b hb (fun q => (f 0 q : ℂ)) (hf 0)) =
      fockMulOp J b hb (fun q => (f t q : ℂ)) (hf t))
    {δ₀ M₂ : ℝ} (hδ₀ : 0 < δ₀) (hM₂ : 0 ≤ M₂)
    (hderiv : ∀ᵐ q ∂qMeasure ι, ∀ t ∈ Set.Icc (-δ₀) δ₀, HasDerivAt (fun s => f s q) (f' t q) t)
    (hlip : ∀ᵐ q ∂qMeasure ι, ∀ t ∈ Set.Icc (-δ₀) δ₀, |f' t q - f' 0 q| ≤ M₂ * |t|) :
    HasTransDeriv U (fockMulOp J b hb (fun q => (f 0 q : ℂ)) (hf 0))
      (fockMulOp J b hb (fun q => (f' 0 q : ℂ)) hf'0) := by
  rw [HasTransDeriv, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨min δ₀ (ε / (M₂ + 1)), lt_min hδ₀ (div_pos hε (by positivity)), fun t ht_ne ht_dist => ?_⟩
  rw [Real.dist_eq, sub_zero] at ht_dist
  have ht_le_δ : |t| ≤ δ₀ := (ht_dist.trans_le (min_le_left _ _)).le
  have ht_lt_ε : |t| < ε / (M₂ + 1) := ht_dist.trans_le (min_le_right _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ContinuousLinearMap.opNorm_nonneg _), hU_eq t]
  let rem : QSpace ι → ℂ := fun q =>
    (((t : ℝ)⁻¹ * (f t q - f 0 q) - f' 0 q : ℝ) : ℂ)
  have hsub_mem : MemLp (fun q => (f t q : ℂ) - (f 0 q : ℂ)) ⊤ (qMeasure ι) := (hf t).sub (hf 0)
  have hrem_mem : MemLp rem ⊤ (qMeasure ι) := by
    refine ((hsub_mem.const_smul (t : ℂ)⁻¹).sub hf'0).ae_eq (Eventually.of_forall fun q => ?_)
    simp [rem]
  have hop_eq : (t : ℂ)⁻¹ • (fockMulOp J b hb (fun q => (f t q : ℂ)) (hf t) -
      fockMulOp J b hb (fun q => (f 0 q : ℂ)) (hf 0)) -
      fockMulOp J b hb (fun q => (f' 0 q : ℂ)) hf'0 = fockMulOp J b hb rem hrem_mem := by
    rw [← fockMulOp_sub J b hb (hf t) (hf 0), ← fockMulOp_smul J b hb (t : ℂ)⁻¹ hsub_mem,
      ← fockMulOp_sub]
    exact fockMulOp_congr_ae J b hb _ _ (Eventually.of_forall fun q => by simp [rem])
  rw [hop_eq]
  have hbound : ‖fockMulOp J b hb rem hrem_mem‖ ≤ M₂ * |t| := by
    refine norm_fockMulOp_le_of_ae_bound J b hb hrem_mem (mul_nonneg hM₂ (abs_nonneg t)) ?_
    filter_upwards [hderiv, hlip] with q hdq hlq
    rw [Complex.norm_real, Real.norm_eq_abs]
    let ψq : ℝ → ℝ := fun s => f s q - f' 0 q * s
    have hsub_Icc : Set.uIcc 0 t ⊆ Set.Icc (-δ₀) δ₀ :=
      Set.uIcc_subset_Icc (by constructor <;> linarith) (abs_le.mp ht_le_δ)
    have hψ_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivWithinAt ψq (f' s q - f' 0 q) (Set.uIcc 0 t) s :=
      fun s hs => by
        have h1 := (hdq s (hsub_Icc hs)).fun_sub ((hasDerivAt_id s).const_mul (f' 0 q))
        simpa [ψq] using h1.hasDerivWithinAt
    have hψ_bd : ∀ s ∈ Set.uIcc 0 t, ‖f' s q - f' 0 q‖ ≤ M₂ * |t| := fun s hs => by
      rw [Real.norm_eq_abs]
      have hs_le : |s| ≤ |t| := by
        rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
        · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
      exact (hlq s (hsub_Icc hs)).trans (mul_le_mul_of_nonneg_left hs_le hM₂)
    have hmvt := (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
      hψ_deriv hψ_bd Set.left_mem_uIcc Set.right_mem_uIcc
    have hψ_sub : ψq t - ψq 0 = f t q - f 0 q - f' 0 q * t := by dsimp only [ψq]; ring
    rw [hψ_sub, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have ht_pos : 0 < |t| := abs_pos.mpr ht_ne
    have ht0 : t ≠ 0 := ht_ne
    have hrew : t⁻¹ * (f t q - f 0 q) - f' 0 q = t⁻¹ * (f t q - f 0 q - f' 0 q * t) := by
      field_simp [ht0]
    rw [hrew, abs_mul, abs_inv]
    calc |t|⁻¹ * |f t q - f 0 q - f' 0 q * t|
        ≤ |t|⁻¹ * (M₂ * |t| * |t|) := mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr ht_pos.le)
      _ = M₂ * |t| := by field_simp [ht_pos.ne']
  calc ‖fockMulOp J b hb rem hrem_mem‖ ≤ M₂ * |t| := hbound
    _ ≤ (M₂ + 1) * |t| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg t)
    _ < (M₂ + 1) * (ε / (M₂ + 1)) := mul_lt_mul_of_pos_left ht_lt_ε (by positivity)
    _ = ε := by field_simp [show (M₂ + 1 : ℝ) ≠ 0 by positivity]

/-- **Multiplier Lemma (v) (`C²` corollary)**: uniform bound `|f'' s q| ≤ M₂` on `[-δ₀, δ₀]`
implies the Lipschitz-derivative condition and hence `HasTransDeriv`. -/
theorem lem_multiplier_v_of_deriv2 {U : ℝ → (FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ)}
    {f f' f'' : ℝ → QSpace ι → ℝ}
    (hf : ∀ t : ℝ, MemLp (fun q => (f t q : ℂ)) ⊤ (qMeasure ι))
    (hf'0 : MemLp (fun q => (f' 0 q : ℂ)) ⊤ (qMeasure ι))
    (hU_eq : ∀ t : ℝ, transConj (U t) (fockMulOp J b hb (fun q => (f 0 q : ℂ)) (hf 0)) =
      fockMulOp J b hb (fun q => (f t q : ℂ)) (hf t))
    {δ₀ M₂ : ℝ} (hδ₀ : 0 < δ₀) (hM₂ : 0 ≤ M₂)
    (hderiv : ∀ᵐ q ∂qMeasure ι, ∀ t ∈ Set.Icc (-δ₀) δ₀, HasDerivAt (fun s => f s q) (f' t q) t)
    (hderiv2 : ∀ᵐ q ∂qMeasure ι, ∀ t ∈ Set.Icc (-δ₀) δ₀, HasDerivAt (fun s => f' s q) (f'' t q) t)
    (hbd2 : ∀ᵐ q ∂qMeasure ι, ∀ t ∈ Set.Icc (-δ₀) δ₀, |f'' t q| ≤ M₂) :
    HasTransDeriv U (fockMulOp J b hb (fun q => (f 0 q : ℂ)) (hf 0))
      (fockMulOp J b hb (fun q => (f' 0 q : ℂ)) hf'0) := by
  refine lem_multiplier_v J b hb hf hf'0 hU_eq hδ₀ hM₂ hderiv ?_
  filter_upwards [hderiv2, hbd2] with q hd2 hbd t ht
  have hsub : Set.uIcc 0 t ⊆ Set.Icc (-δ₀) δ₀ :=
    Set.uIcc_subset_Icc (by constructor <;> linarith) ht
  have hmvt := (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hd2 s (hsub hs)).hasDerivWithinAt)
    (fun s hs => by rw [Real.norm_eq_abs]; exact hbd s (hsub hs))
    Set.left_mem_uIcc Set.right_mem_uIcc
  simpa [Real.norm_eq_abs] using hmvt

/-! #### Functional Calculus Helpers & Multiplier Lemma `(vi)` -/

/-- A.e. essential supremum bound for a real `L^∞` Q-space symbol `f`. -/
lemma ae_abs_le_norm_fockMulOp {f : QSpace ι → ℝ}
    (hf : MemLp (fun q => (f q : ℂ)) ⊤ (qMeasure ι)) :
    ∀ᵐ q ∂qMeasure ι, |f q| ≤ ‖fockMulOp J b hb (fun q => (f q : ℂ)) hf‖ := by
  have hnorm : ‖fockMulOp J b hb (fun q => (f q : ℂ)) hf‖ =
      (eLpNorm (fun q => (f q : ℂ)) ⊤ (qMeasure ι)).toReal := norm_fockMulOp_eq J b hb _ hf
  have hae := ae_le_eLpNormEssSup (f := fun q => (f q : ℂ)) (μ := qMeasure ι)
  rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at hae
  filter_upwards [hae] with q hq
  have h1 := ENNReal.toReal_mono hf.eLpNorm_lt_top.ne hq
  rw [← hnorm, toReal_enorm, Complex.norm_real, Real.norm_eq_abs] at h1
  exact h1

/-- Composition of a bounded real Q-space symbol with any continuous `φ : ℝ → ℝ` lies in `L^∞`. -/
lemma memLp_top_comp_real {f : QSpace ι → ℝ}
    (hf : MemLp (fun q => (f q : ℂ)) ⊤ (qMeasure ι))
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    MemLp (fun q => (φ (f q) : ℂ)) ⊤ (qMeasure ι) := by
  set R : ℝ := (eLpNorm (fun q => (f q : ℂ)) ⊤ (qMeasure ι)).toReal
  have hbd : ∀ᵐ q ∂qMeasure ι, |f q| ≤ R := by
    have hae := ae_le_eLpNormEssSup (f := fun q => (f q : ℂ)) (μ := qMeasure ι)
    rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at hae
    filter_upwards [hae] with q hq
    have h1 := ENNReal.toReal_mono hf.eLpNorm_lt_top.ne hq
    rwa [toReal_enorm, Complex.norm_real, Real.norm_eq_abs] at h1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hφ.continuousOn (s := Set.Icc (-R) R))
  have hmeas : AEStronglyMeasurable (fun q => (φ (f q) : ℂ)) (qMeasure ι) :=
    (Complex.continuous_ofReal.comp (hφ.comp Complex.continuous_re)).comp_aestronglyMeasurable
      hf.aestronglyMeasurable
  refine memLp_top_of_bound hmeas M ?_
  filter_upwards [hbd] with q hq
  rw [Complex.norm_real]
  exact hM (f q) (abs_le.mp hq)

/-- Every self-adjoint operator in `InFieldAlgebra J b hb` admits a real-valued `L^∞` symbol. -/
lemma exists_real_symbol_of_inFieldAlgebra_selfAdjoint {Y : FockSpace ℌ →L[ℂ] FockSpace ℌ}
    (hY_alg : InFieldAlgebra J b hb Y) (hY_sa : Y.adjoint = Y) :
    ∃ (g : QSpace ι → ℝ) (hg : MemLp (fun q => (g q : ℂ)) ⊤ (qMeasure ι)),
      Y = fockMulOp J b hb (fun q => (g q : ℂ)) hg := by
  obtain ⟨h, hh, rfl⟩ := hY_alg
  have hconj_eq : fockMulOp J b hb (fun q => starRingEnd ℂ (h q)) (memLp_top_conj hh) =
      fockMulOp J b hb h hh := by
    rw [← fockMulOp_adjoint J b hb h hh, hY_sa]
  have hq_eq : qMulOp (fun q => starRingEnd ℂ (h q)) (memLp_top_conj hh)
      (Lp.const 2 (qMeasure ι) (1 : ℂ)) =
      qMulOp h hh (Lp.const 2 (qMeasure ι) (1 : ℂ)) := by
    have h1 := congrArg (fun L => wisEquiv J b hb (L ((wisEquiv J b hb).symm
      (Lp.const 2 (qMeasure ι) (1 : ℂ))))) hconj_eq
    simpa [wisEquiv_fockMulOp] using h1
  have hreal : ∀ᵐ q ∂qMeasure ι, h q = ((h q).re : ℂ) := by
    filter_upwards [qMulOp_apply_const_one _ (memLp_top_conj hh), qMulOp_apply_const_one h hh,
      EventuallyEq.of_eq (congrArg (fun u : Lp ℂ 2 (qMeasure ι) => (u : QSpace ι → ℂ)) hq_eq)]
      with q h1 h2 h3
    have hconj : starRingEnd ℂ (h q) = h q := by rw [← h1, h3, h2]
    exact (Complex.conj_eq_iff_re.mp hconj).symm
  have hg : MemLp (fun q => ((h q).re : ℂ)) ⊤ (qMeasure ι) :=
    hh.ae_eq hreal
  exact ⟨fun q => (h q).re, hg, fockMulOp_congr_ae J b hb hh hg hreal⟩

/-- Strong continuity of continuous functional calculus on uniformly bounded real Fock multipliers. -/
lemma fockMulOp_comp_tendsto_strong {f_n : ℕ → QSpace ι → ℝ} {f : QSpace ι → ℝ}
    (hf_n : ∀ n, MemLp (fun q => (f_n n q : ℂ)) ⊤ (qMeasure ι))
    (hf : MemLp (fun q => (f q : ℂ)) ⊤ (qMeasure ι))
    {R : ℝ}
    (hbd_n : ∀ n, ∀ᵐ q ∂qMeasure ι, |f_n n q| ≤ R)
    (hbd : ∀ᵐ q ∂qMeasure ι, |f q| ≤ R)
    (hstrong : ∀ ψ : FockSpace ℌ,
      Tendsto (fun n => fockMulOp J b hb (fun q => (f_n n q : ℂ)) (hf_n n) ψ) atTop
        (𝓝 (fockMulOp J b hb (fun q => (f q : ℂ)) hf ψ)))
    {φ : ℝ → ℝ} (hφ : Continuous φ) (ψ : FockSpace ℌ) :
    Tendsto (fun n => fockMulOp J b hb (fun q => (φ (f_n n q) : ℂ)) (memLp_top_comp_real (hf_n n) hφ) ψ)
      atTop (𝓝 (fockMulOp J b hb (fun q => (φ (f q) : ℂ)) (memLp_top_comp_real hf hφ) ψ)) := by
  have hstrong_q : ∀ g : Lp ℂ 2 (qMeasure ι),
      Tendsto (fun n => qMulOp (fun q => (f_n n q : ℂ)) (hf_n n) g) atTop
        (𝓝 (qMulOp (fun q => (f q : ℂ)) hf g)) := fun g => by
    have h1 := ((wisEquiv J b hb).continuous.tendsto _).comp (hstrong ((wisEquiv J b hb).symm g))
    simpa only [Function.comp_def, wisEquiv_fockMulOp, LinearIsometryEquiv.apply_symm_apply] using h1
  obtain ⟨hφ_n, hφ_f, hq_lim⟩ := qMulOp_comp_tendsto_strong hf_n hf hbd_n hbd hstrong_q hφ
  have h1 : Tendsto (fun n => (wisEquiv J b hb).symm
      (qMulOp (fun q => (φ (f_n n q) : ℂ)) (hφ_n n) (wisEquiv J b hb ψ))) atTop
      (𝓝 ((wisEquiv J b hb).symm (qMulOp (fun q => (φ (f q) : ℂ)) hφ_f (wisEquiv J b hb ψ)))) :=
    ((wisEquiv J b hb).symm.continuous.tendsto _).comp (hq_lim (wisEquiv J b hb ψ))
  have hEq_n : (fun n => (wisEquiv J b hb).symm (qMulOp (fun q => (φ (f_n n q) : ℂ)) (hφ_n n)
      (wisEquiv J b hb ψ))) =
      fun n => fockMulOp J b hb (fun q => (φ (f_n n q) : ℂ)) (memLp_top_comp_real (hf_n n) hφ) ψ :=
    funext fun n => congrArg (fun L => L ψ) (fockMulOp_congr_ae J b hb (hφ_n n) _ EventuallyEq.rfl)
  have hEq_f : (wisEquiv J b hb).symm (qMulOp (fun q => (φ (f q) : ℂ)) hφ_f (wisEquiv J b hb ψ)) =
      fockMulOp J b hb (fun q => (φ (f q) : ℂ)) (memLp_top_comp_real hf hφ) ψ :=
    congrArg (fun L => L ψ) (fockMulOp_congr_ae J b hb hφ_f _ EventuallyEq.rfl)
  rwa [hEq_n, hEq_f] at h1

/-- **Unitary conjugation commutes with continuous functional calculus on `InFieldAlgebra`**:
if `U X U⁻¹ = fockMulOp g` for bounded real symbols `f, g`, then `U φ(X) U⁻¹ = fockMulOp (φ ∘ g)`
for every continuous `φ : ℝ → ℝ` (via Weierstrass polynomial approximation on `[-‖X‖, ‖X‖]`). -/
theorem transConj_fockMulOp_comp (U : FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ)
    {f g : QSpace ι → ℝ}
    (hf : MemLp (fun q => (f q : ℂ)) ⊤ (qMeasure ι))
    (hg : MemLp (fun q => (g q : ℂ)) ⊤ (qMeasure ι))
    (hEq : transConj U (fockMulOp J b hb (fun q => (f q : ℂ)) hf) =
      fockMulOp J b hb (fun q => (g q : ℂ)) hg)
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    transConj U (fockMulOp J b hb (fun q => (φ (f q) : ℂ)) (memLp_top_comp_real hf hφ)) =
      fockMulOp J b hb (fun q => (φ (g q) : ℂ)) (memLp_top_comp_real hg hφ) := by
  have htc_add : ∀ A B : FockSpace ℌ →L[ℂ] FockSpace ℌ,
      transConj U (A + B) = transConj U A + transConj U B := fun A B => by
    ext ψ; simp [transConj_apply, map_add]
  have htc_sub : ∀ A B : FockSpace ℌ →L[ℂ] FockSpace ℌ,
      transConj U (A - B) = transConj U A - transConj U B := fun A B => by
    ext ψ; simp [transConj_apply, map_sub]
  have htc_smul : ∀ (c : ℂ) (A : FockSpace ℌ →L[ℂ] FockSpace ℌ),
      transConj U (c • A) = c • transConj U A := fun c A => by
    ext ψ; simp [transConj_apply, map_smul]
  have htc_comp : ∀ A B : FockSpace ℌ →L[ℂ] FockSpace ℌ,
      transConj U (A.comp B) = (transConj U A).comp (transConj U B) := fun A B => by
    ext ψ; simp [transConj_apply]
  have htc_id : transConj U (ContinuousLinearMap.id ℂ (FockSpace ℌ)) =
      ContinuousLinearMap.id ℂ (FockSpace ℌ) := by
    ext ψ; simp [transConj_apply]
  have hpow : ∀ k : ℕ,
      transConj U (fockMulOp J b hb (fun q => (((f q) ^ k : ℝ) : ℂ))
        (memLp_top_comp_real hf (continuous_pow k))) =
      fockMulOp J b hb (fun q => (((g q) ^ k : ℝ) : ℂ))
        (memLp_top_comp_real hg (continuous_pow k)) := by
    intro k
    induction k with
    | zero =>
      have hf0 : fockMulOp J b hb (fun q => (((f q) ^ 0 : ℝ) : ℂ))
          (memLp_top_comp_real hf (continuous_pow 0)) = ContinuousLinearMap.id ℂ (FockSpace ℌ) := by
        rw [← fockMulOp_one J b hb]
        exact fockMulOp_congr_ae J b hb _ _ (Eventually.of_forall fun _ => by simp)
      have hg0 : fockMulOp J b hb (fun q => (((g q) ^ 0 : ℝ) : ℂ))
          (memLp_top_comp_real hg (continuous_pow 0)) = ContinuousLinearMap.id ℂ (FockSpace ℌ) := by
        rw [← fockMulOp_one J b hb]
        exact fockMulOp_congr_ae J b hb _ _ (Eventually.of_forall fun _ => by simp)
      rw [hf0, hg0, htc_id]
    | succ k ih =>
      have hfs : fockMulOp J b hb (fun q => (((f q) ^ (k + 1) : ℝ) : ℂ))
          (memLp_top_comp_real hf (continuous_pow (k + 1))) =
          (fockMulOp J b hb (fun q => (((f q) ^ k : ℝ) : ℂ))
            (memLp_top_comp_real hf (continuous_pow k))).comp
          (fockMulOp J b hb (fun q => (f q : ℂ)) hf) := by
        rw [← fockMulOp_mul]
        exact fockMulOp_congr_ae J b hb _ _ (Eventually.of_forall fun q => by
          dsimp only; rw [pow_succ, Complex.ofReal_mul])
      have hgs : fockMulOp J b hb (fun q => (((g q) ^ (k + 1) : ℝ) : ℂ))
          (memLp_top_comp_real hg (continuous_pow (k + 1))) =
          (fockMulOp J b hb (fun q => (((g q) ^ k : ℝ) : ℂ))
            (memLp_top_comp_real hg (continuous_pow k))).comp
          (fockMulOp J b hb (fun q => (g q : ℂ)) hg) := by
        rw [← fockMulOp_mul]
        exact fockMulOp_congr_ae J b hb _ _ (Eventually.of_forall fun q => by
          dsimp only; rw [pow_succ, Complex.ofReal_mul])
      rw [hfs, hgs, htc_comp, ih, hEq]
  have hpoly : ∀ p : ℝ[X],
      transConj U (fockMulOp J b hb (fun q => ((p.eval (f q) : ℝ) : ℂ))
        (memLp_top_comp_real hf p.continuous)) =
      fockMulOp J b hb (fun q => ((p.eval (g q) : ℝ) : ℂ))
        (memLp_top_comp_real hg p.continuous) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      have h1 : fockMulOp J b hb (fun q => (((p₁ + p₂).eval (f q) : ℝ) : ℂ))
          (memLp_top_comp_real hf (p₁ + p₂).continuous) =
          fockMulOp J b hb (fun q => ((p₁.eval (f q) : ℝ) : ℂ)) (memLp_top_comp_real hf p₁.continuous) +
          fockMulOp J b hb (fun q => ((p₂.eval (f q) : ℝ) : ℂ)) (memLp_top_comp_real hf p₂.continuous) := by
        rw [← fockMulOp_add]
        exact fockMulOp_congr_ae J b hb _ _ (Eventually.of_forall fun q => by
          dsimp only; rw [Polynomial.eval_add, Complex.ofReal_add])
      have h2 : fockMulOp J b hb (fun q => (((p₁ + p₂).eval (g q) : ℝ) : ℂ))
          (memLp_top_comp_real hg (p₁ + p₂).continuous) =
          fockMulOp J b hb (fun q => ((p₁.eval (g q) : ℝ) : ℂ)) (memLp_top_comp_real hg p₁.continuous) +
          fockMulOp J b hb (fun q => ((p₂.eval (g q) : ℝ) : ℂ)) (memLp_top_comp_real hg p₂.continuous) := by
        rw [← fockMulOp_add]
        exact fockMulOp_congr_ae J b hb _ _ (Eventually.of_forall fun q => by
          dsimp only; rw [Polynomial.eval_add, Complex.ofReal_add])
      rw [h1, h2, htc_add, hp₁, hp₂]
    | monomial k a =>
      have h1 : fockMulOp J b hb (fun q => (((Polynomial.monomial k a).eval (f q) : ℝ) : ℂ))
          (memLp_top_comp_real hf (Polynomial.monomial k a).continuous) =
          (a : ℂ) • fockMulOp J b hb (fun q => (((f q) ^ k : ℝ) : ℂ))
            (memLp_top_comp_real hf (continuous_pow k)) := by
        rw [← fockMulOp_smul]
        exact fockMulOp_congr_ae J b hb _ _ (Eventually.of_forall fun q => by
          dsimp only; rw [Polynomial.eval_monomial, Complex.ofReal_mul])
      have h2 : fockMulOp J b hb (fun q => (((Polynomial.monomial k a).eval (g q) : ℝ) : ℂ))
          (memLp_top_comp_real hg (Polynomial.monomial k a).continuous) =
          (a : ℂ) • fockMulOp J b hb (fun q => (((g q) ^ k : ℝ) : ℂ))
            (memLp_top_comp_real hg (continuous_pow k)) := by
        rw [← fockMulOp_smul]
        exact fockMulOp_congr_ae J b hb _ _ (Eventually.of_forall fun q => by
          dsimp only; rw [Polynomial.eval_monomial, Complex.ofReal_mul])
      rw [h1, h2, htc_smul, hpow k]
  -- Uniform polynomial approximation on `[-R, R]` with `R = ‖fockMulOp f‖`
  set R : ℝ := ‖fockMulOp J b hb (fun q => (f q : ℂ)) hf‖
  have hf_ae : ∀ᵐ q ∂qMeasure ι, |f q| ≤ R := ae_abs_le_norm_fockMulOp J b hb hf
  have hg_ae : ∀ᵐ q ∂qMeasure ι, |g q| ≤ R := by
    have hnorm_g : ‖fockMulOp J b hb (fun q => (g q : ℂ)) hg‖ = R := by
      rw [← hEq, norm_transConj]
    simpa [hnorm_g] using ae_abs_le_norm_fockMulOp J b hb hg
  refine sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_))
  rw [zero_add]
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-R) R φ hφ.continuousOn (ε / 2) (half_pos hε)
  let Xφ := fockMulOp J b hb (fun q => (φ (f q) : ℂ)) (memLp_top_comp_real hf hφ)
  let Yφ := fockMulOp J b hb (fun q => (φ (g q) : ℂ)) (memLp_top_comp_real hg hφ)
  let Xp := fockMulOp J b hb (fun q => ((p.eval (f q) : ℝ) : ℂ)) (memLp_top_comp_real hf p.continuous)
  let Yp := fockMulOp J b hb (fun q => ((p.eval (g q) : ℝ) : ℂ)) (memLp_top_comp_real hg p.continuous)
  have hsplit : transConj U Xφ - Yφ = transConj U (Xφ - Xp) + (Yp - Yφ) := by
    rw [htc_sub, hpoly p]; abel
  have h1 : ‖Xφ - Xp‖ ≤ ε / 2 := by
    rw [← fockMulOp_sub]
    refine norm_fockMulOp_le_of_ae_bound J b hb _ (half_pos hε).le ?_
    filter_upwards [hf_ae] with q hq
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    exact (hp (f q) (abs_le.mp hq)).le
  have h2 : ‖Yp - Yφ‖ ≤ ε / 2 := by
    rw [← fockMulOp_sub]
    refine norm_fockMulOp_le_of_ae_bound J b hb _ (half_pos hε).le ?_
    filter_upwards [hg_ae] with q hq
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (hp (g q) (abs_le.mp hq)).le
  calc ‖transConj U Xφ - Yφ‖
      = ‖transConj U (Xφ - Xp) + (Yp - Yφ)‖ := by rw [hsplit]
    _ ≤ ‖transConj U (Xφ - Xp)‖ + ‖Yp - Yφ‖ := norm_add_le (transConj U (Xφ - Xp)) (Yp - Yφ)
    _ = ‖Xφ - Xp‖ + ‖Yp - Yφ‖ := by rw [norm_transConj]
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
    _ = ε := add_halves ε

omit [CompleteSpace ℌ] in
/-- **Carré du champ chain rule**: if `Y† = Y` commutes with `G` via `G (Y ψ) = (1 ⊗̂ Y)(G ψ)` and
commutes with `carreDuChamp G`, then `carreDuChamp ((1 ⊗̂ Y) ∘ G) = Y² ∘ carreDuChamp G`. -/
lemma carreDuChamp_lTensor_mul {G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ)}
    {Y : FockSpace ℌ →L[ℂ] FockSpace ℌ}
    (hY_sa : Y.adjoint = Y)
    (hY_comm_G : ∀ ψ : FockSpace ℌ, G (Y ψ) = HilbertTensor.lTensor ℌ Y (G ψ))
    (hY_comm_Γ : Y.comp (carreDuChamp G) = (carreDuChamp G).comp Y) :
    carreDuChamp ((HilbertTensor.lTensor ℌ Y).comp G) = (Y.comp Y).comp (carreDuChamp G) := by
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun u => ?_
  rw [inner_carreDuChamp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    inner_lTensor_selfAdjoint hY_sa, ← lTensor_comp_apply]
  have hYY : HilbertTensor.lTensor ℌ (Y.comp Y) (G v) = G (Y (Y v)) := by
    rw [lTensor_comp_apply, ← hY_comm_G v, ← hY_comm_G (Y v)]
  rw [hYY, ← inner_carreDuChamp]
  congr 1
  have h1 := congrArg (fun L => L v) hY_comm_Γ
  have h2 := congrArg (fun L => L (Y v)) hY_comm_Γ
  simp only [ContinuousLinearMap.comp_apply] at h1 h2
  change carreDuChamp G (Y (Y v)) = Y (Y (carreDuChamp G v))
  rw [← h2, ← h1]

/-- **Multiplier Lemma (vi), Malliavin part `(C1)`**: if `X = fockMulOp f` satisfies
`HasMalliavinGrad S X G` and `φ : ℝ → ℝ` is `C¹`, then `φ(X) = fockMulOp (φ ∘ f)` satisfies
`HasMalliavinGrad S (φ(X)) ((1 ⊗̂ φ'(X)) ∘ G)`. -/
theorem lem_multiplier_vi_malliavin {S : SelfAdjointOperator ℌ}
    {f : QSpace ι → ℝ} (hf : MemLp (fun q => (f q : ℂ)) ⊤ (qMeasure ι))
    {G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ)}
    (hX : HasMalliavinGrad J b hb S (fockMulOp J b hb (fun q => (f q : ℂ)) hf) G)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    HasMalliavinGrad J b hb S
      (fockMulOp J b hb (fun q => (φ (f q) : ℂ)) (memLp_top_comp_real hf hφ.continuous))
      ((HilbertTensor.lTensor ℌ
        (fockMulOp J b hb (fun q => ((deriv φ (f q) : ℝ) : ℂ))
          (memLp_top_comp_real hf (hφ.continuous_deriv le_rfl)))).comp G) := by
  obtain ⟨n, h, hh, F, hF, ⟨C, hC_nn, hC⟩, ⟨C', hC'_nn, hC'⟩, hX_lim, hG_lim⟩ := hX.approx
  let R : ℝ := max C ‖fockMulOp J b hb (fun q => (f q : ℂ)) hf‖ + 1
  have hR_pos : 0 < R := by
    have : 0 ≤ max C ‖fockMulOp J b hb (fun q => (f q : ℂ)) hf‖ := hC_nn.trans (le_max_left _ _)
    linarith
  have hC_le_R : C ≤ R := by linarith [le_max_left C ‖fockMulOp J b hb (fun q => (f q : ℂ)) hf‖]
  have hf_le_R : ∀ᵐ q ∂qMeasure ι, |f q| ≤ R := by
    filter_upwards [ae_abs_le_norm_fockMulOp J b hb hf] with q hq
    linarith [le_max_right C ‖fockMulOp J b hb (fun q => (f q : ℂ)) hf‖]
  have hFk_le_R : ∀ k : ℕ, ∀ᵐ q ∂qMeasure ι,
      |F k (qFieldTuple b (fun j => (h k j : ℌ)) q)| ≤ R := fun k => by
    filter_upwards [ae_abs_le_norm_fockMulOp J b hb (cylMemLp b (fun j => (h k j : ℌ)) (hF k))]
      with q hq
    exact hq.trans ((hC k).trans hC_le_R)
  -- Globally `C_b^1` cutoff `φ_c t := bump1D (t / (R + 1)) * φ t`
  let φ_c : ℝ → ℝ := fun t => bump1D (t / (R + 1)) * φ t
  have hφc_c1 : ContDiff ℝ 1 φ_c :=
    (contDiff_bump1D.comp (contDiff_id.div_const (R + 1))).mul hφ
  have hφc_eq_on : ∀ t : ℝ, |t| ≤ R → φ_c t = φ t := fun t ht => by
    dsimp only [φ_c]
    have hdiv : |t / (R + 1)| ≤ 1 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < R + 1), div_le_one (by positivity)]
      linarith
    rw [bump1D_eq_one_of_abs_le_one hdiv, one_mul]
  have hφc_deriv_eq_on : ∀ t : ℝ, |t| ≤ R → deriv φ_c t = deriv φ t := fun t ht => by
    refine Filter.EventuallyEq.deriv_eq ?_
    have hopen : IsOpen (Set.Ioo (-(R + 1)) (R + 1)) := isOpen_Ioo
    have ht_mem : t ∈ Set.Ioo (-(R + 1)) (R + 1) := by
      obtain ⟨h1, h2⟩ := abs_le.mp ht
      exact ⟨by linarith, by linarith⟩
    filter_upwards [hopen.mem_nhds ht_mem] with s hs
    dsimp only [φ_c]
    have hdiv : |s / (R + 1)| ≤ 1 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < R + 1), div_le_one (by positivity)]
      exact abs_le.mpr ⟨hs.1.le, hs.2.le⟩
    rw [bump1D_eq_one_of_abs_le_one hdiv, one_mul]
  have hφc_zero_out : ∀ t : ℝ, 2 * (R + 1) ≤ |t| → φ_c t = 0 := fun t ht => by
    dsimp only [φ_c]
    have hdiv : 2 ≤ |t / (R + 1)| := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < R + 1), le_div_iff₀ (by positivity)]
      exact ht
    rw [bump1D_eq_zero_of_two_le_abs hdiv, zero_mul]
  have hφc_deriv_zero_out : ∀ t : ℝ, 2 * (R + 1) < |t| → deriv φ_c t = 0 := fun t ht => by
    have hev : φ_c =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
      have hopen : IsOpen {s : ℝ | 2 * (R + 1) < |s|} :=
        isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds ht] with s hs
      exact hφc_zero_out s hs.le
    simpa [deriv_const] using hev.deriv_eq
  obtain ⟨B₀', hB₀'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hφc_c1.continuous.continuousOn (s := Set.Icc (-(2 * (R + 1))) (2 * (R + 1))))
  let B₀ : ℝ := max B₀' 0
  have hB₀_nn : 0 ≤ B₀ := le_max_right _ _
  have hφc_bd : ∀ t : ℝ, |φ_c t| ≤ B₀ := fun t => by
    by_cases ht : |t| ≤ 2 * (R + 1)
    · exact (by simpa [Real.norm_eq_abs] using hB₀' t (abs_le.mp ht) : |φ_c t| ≤ B₀').trans
        (le_max_left _ _)
    · rw [hφc_zero_out t (le_of_not_ge ht), abs_zero]; exact hB₀_nn
  obtain ⟨B₁', hB₁'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hφc_c1.continuous_deriv le_rfl).continuousOn (s := Set.Icc (-(2 * (R + 1))) (2 * (R + 1))))
  let B₁ : ℝ := max B₁' 0
  have hB₁_nn : 0 ≤ B₁ := le_max_right _ _
  have hφc_deriv_bd : ∀ t : ℝ, |deriv φ_c t| ≤ B₁ := fun t => by
    by_cases ht : |t| ≤ 2 * (R + 1)
    · exact (by simpa [Real.norm_eq_abs] using hB₁' t (abs_le.mp ht) : |deriv φ_c t| ≤ B₁').trans
        (le_max_left _ _)
    · rw [hφc_deriv_zero_out t (lt_of_not_ge ht), abs_zero]; exact hB₁_nn
  -- Composed cylinder functions `F_φ k := φ_c ∘ F k`
  let F_φ : ∀ k : ℕ, (Fin (n k) → ℝ) → ℝ := fun k x => φ_c (F k x)
  have hF_φ_pderiv : ∀ (k : ℕ) (j : Fin (n k)) (x : Fin (n k) → ℝ),
      partialDeriv (F_φ k) j x = deriv φ_c (F k x) * partialDeriv (F k) j x := fun k j x => by
    have hfd1 : HasFDerivAt φ_c (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv φ_c (F k x)))
        (F k x) :=
      ((hφc_c1.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0) (F k x)).hasDerivAt).hasFDerivAt
    have hfd2 : HasFDerivAt (F k) (fderiv ℝ (F k) x) x :=
      ((hF k).contDiff.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0) x).hasFDerivAt
    change (fderiv ℝ (φ_c ∘ F k) x) (Pi.single j 1) = deriv φ_c (F k x) * partialDeriv (F k) j x
    rw [(hfd1.comp x hfd2).fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul, mul_comm]
    rfl
  have hF_φ : ∀ k : ℕ, IsCb1 (F_φ k) := fun k =>
    { contDiff := hφc_c1.comp (hF k).contDiff
      bdd := ⟨B₀, hB₀_nn, fun x => hφc_bd (F k x)⟩
      grad_bdd := by
        obtain ⟨M_k, hM_k_nn, hM_k⟩ := (hF k).grad_bdd
        refine ⟨B₁ * M_k, mul_nonneg hB₁_nn hM_k_nn, fun x j => ?_⟩
        change |partialDeriv (F_φ k) j x| ≤ B₁ * M_k
        rw [hF_φ_pderiv k j x, abs_mul]
        exact mul_le_mul (hφc_deriv_bd _) (hM_k x j) (abs_nonneg _) hB₁_nn }
  -- Identify `cylOp (F_φ k)` and `cylGradOp (F_φ k)`
  let Y_k : ℕ → FockSpace ℌ →L[ℂ] FockSpace ℌ := fun k =>
    fockMulOp J b hb
      (fun q => ((deriv φ (F k (qFieldTuple b (fun j => (h k j : ℌ)) q)) : ℝ) : ℂ))
      (memLp_top_comp_real (cylMemLp b (fun j => (h k j : ℌ)) (hF k)) (hφ.continuous_deriv le_rfl))
  let Xφ' : FockSpace ℌ →L[ℂ] FockSpace ℌ :=
    fockMulOp J b hb (fun q => ((deriv φ (f q) : ℝ) : ℂ))
      (memLp_top_comp_real hf (hφ.continuous_deriv le_rfl))
  have hcyl_eq : ∀ k : ℕ,
      cylOp J b hb (fun j => (h k j : ℌ)) (hF_φ k) =
        fockMulOp J b hb
          (fun q => (φ (F k (qFieldTuple b (fun j => (h k j : ℌ)) q)) : ℂ))
          (memLp_top_comp_real (cylMemLp b (fun j => (h k j : ℌ)) (hF k)) hφ.continuous) := fun k =>
    fockMulOp_congr_ae J b hb _ _ (by
      filter_upwards [hFk_le_R k] with q hq
      dsimp only [F_φ]; rw [hφc_eq_on _ hq])
  have hgrad_eq : ∀ k : ℕ,
      cylGradOp J b hb S (h k) (hF_φ k) =
        (HilbertTensor.lTensor ℌ (Y_k k)).comp (cylGradOp J b hb S (h k) (hF k)) := fun k => by
    ext1 ψ
    rw [ContinuousLinearMap.comp_apply]
    dsimp only [cylGradOp]
    rw [sum_apply, sum_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, lTensor_tmulLeft]
    congr 1
    rw [← ContinuousLinearMap.comp_apply]
    dsimp only [Y_k]
    rw [← fockMulOp_mul]
    refine congrArg (fun L => L ψ) (fockMulOp_congr_ae J b hb _ _ ?_)
    filter_upwards [hFk_le_R k] with q hq
    rw [hF_φ_pderiv k j, hφc_deriv_eq_on _ hq, Complex.ofReal_mul]
  have hYk_bd : ∀ k : ℕ, ‖Y_k k‖ ≤ B₁ := fun k =>
    norm_fockMulOp_le_of_ae_bound J b hb _ hB₁_nn (by
      filter_upwards [hFk_le_R k] with q hq
      rw [Complex.norm_real, Real.norm_eq_abs, ← hφc_deriv_eq_on _ hq]
      exact hφc_deriv_bd _)
  have hXφ'_bd : ‖Xφ'‖ ≤ B₁ :=
    norm_fockMulOp_le_of_ae_bound J b hb _ hB₁_nn (by
      filter_upwards [hf_le_R] with q hq
      rw [Complex.norm_real, Real.norm_eq_abs, ← hφc_deriv_eq_on _ hq]
      exact hφc_deriv_bd _)
  have hYk_strong : ∀ ψ : FockSpace ℌ, Tendsto (fun k => Y_k k ψ) atTop (𝓝 (Xφ' ψ)) := fun ψ =>
    fockMulOp_comp_tendsto_strong J b hb
      (fun k => cylMemLp b (fun j => (h k j : ℌ)) (hF k)) hf hFk_le_R hf_le_R
      hX_lim (hφ.continuous_deriv le_rfl) ψ
  refine
    { mem_alg := ⟨_, memLp_top_comp_real hf hφ.continuous, rfl⟩
      selfAdj := fockMulOp_isSelfAdjoint_of_real J b hb _
        (Eventually.of_forall fun _ => Complex.ofReal_im _)
      approx := ⟨n, h, hh, F_φ, hF_φ,
        ⟨B₀, hB₀_nn, fun k => norm_fockMulOp_le_of_ae_bound J b hb _ hB₀_nn
          (Eventually.of_forall fun q => by
            rw [Complex.norm_real, Real.norm_eq_abs]; exact hφc_bd _)⟩,
        ⟨B₁ * C', mul_nonneg hB₁_nn hC'_nn, fun k => by
          rw [hgrad_eq k]
          calc ‖(HilbertTensor.lTensor ℌ (Y_k k)).comp (cylGradOp J b hb S (h k) (hF k))‖
              ≤ ‖HilbertTensor.lTensor ℌ (Y_k k)‖ * ‖cylGradOp J b hb S (h k) (hF k)‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ ‖Y_k k‖ * ‖cylGradOp J b hb S (h k) (hF k)‖ :=
                mul_le_mul_of_nonneg_right (norm_lTensor_le _)
                  (ContinuousLinearMap.opNorm_nonneg _)
            _ ≤ B₁ * C' := mul_le_mul (hYk_bd k) (hC' k)
                (ContinuousLinearMap.opNorm_nonneg _) hB₁_nn⟩,
        fun ψ => by
          simp_rw [hcyl_eq]
          exact fockMulOp_comp_tendsto_strong J b hb
            (fun k => cylMemLp b (fun j => (h k j : ℌ)) (hF k)) hf hFk_le_R hf_le_R
            hX_lim hφ.continuous ψ,
        fun ψ => by
          simp_rw [hgrad_eq, ContinuousLinearMap.comp_apply]
          have hlT_lim : Tendsto (fun k => HilbertTensor.lTensor ℌ (Y_k k) (G ψ)) atTop
              (𝓝 (HilbertTensor.lTensor ℌ Xφ' (G ψ))) :=
            lTensor_tendsto_strong hB₁_nn (Eventually.of_forall hYk_bd) hXφ'_bd hYk_strong (G ψ)
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp (hG_lim ψ)) (ε / (2 * (B₁ + 1))) (by positivity)
          obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.mp hlT_lim) (ε / 2) (half_pos hε)
          refine ⟨max K₁ K₂, fun k hk => ?_⟩
          rw [dist_eq_norm]
          have hsplit : HilbertTensor.lTensor ℌ (Y_k k) (cylGradOp J b hb S (h k) (hF k) ψ) -
              HilbertTensor.lTensor ℌ Xφ' (G ψ) =
              HilbertTensor.lTensor ℌ (Y_k k) (cylGradOp J b hb S (h k) (hF k) ψ - G ψ) +
              (HilbertTensor.lTensor ℌ (Y_k k) (G ψ) - HilbertTensor.lTensor ℌ Xφ' (G ψ)) := by
            rw [map_sub]; abel
          rw [hsplit]
          have h1 : ‖HilbertTensor.lTensor ℌ (Y_k k) (cylGradOp J b hb S (h k) (hF k) ψ - G ψ)‖ <
              ε / 2 := by
            calc ‖HilbertTensor.lTensor ℌ (Y_k k) (cylGradOp J b hb S (h k) (hF k) ψ - G ψ)‖
                ≤ ‖HilbertTensor.lTensor ℌ (Y_k k)‖ * ‖cylGradOp J b hb S (h k) (hF k) ψ - G ψ‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ ‖Y_k k‖ * ‖cylGradOp J b hb S (h k) (hF k) ψ - G ψ‖ :=
                  mul_le_mul_of_nonneg_right (norm_lTensor_le _) (norm_nonneg _)
              _ ≤ (B₁ + 1) * ‖cylGradOp J b hb S (h k) (hF k) ψ - G ψ‖ :=
                  mul_le_mul_of_nonneg_right (by linarith [hYk_bd k]) (norm_nonneg _)
              _ < (B₁ + 1) * (ε / (2 * (B₁ + 1))) :=
                  mul_lt_mul_of_pos_left (by
                    simpa [dist_eq_norm] using hK₁ k ((le_max_left K₁ K₂).trans hk)) (by positivity)
              _ = ε / 2 := by field_simp [show (B₁ + 1 : ℝ) ≠ 0 by positivity]
          have h2 : ‖HilbertTensor.lTensor ℌ (Y_k k) (G ψ) - HilbertTensor.lTensor ℌ Xφ' (G ψ)‖ <
              ε / 2 := by
            simpa [dist_eq_norm] using hK₂ k ((le_max_right K₁ K₂).trans hk)
          exact (norm_add_le _ _).trans_lt (by linarith)⟩ }

/-- **Multiplier Lemma (vi), translation part `(C2)`**: if `X = fockMulOp f` satisfies
`HasTransDeriv U X D`, `τ(U t)(X) ∈ InFieldAlgebra` for all `t`, and `φ : ℝ → ℝ` is `C¹`, then
`φ(X) = fockMulOp (φ ∘ f)` satisfies `HasTransDeriv U (φ(X)) (φ'(X) ∘ D)`. -/
theorem lem_multiplier_vi_trans {U : ℝ → (FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ)}
    {f : QSpace ι → ℝ} (hf : MemLp (fun q => (f q : ℂ)) ⊤ (qMeasure ι))
    {D : FockSpace ℌ →L[ℂ] FockSpace ℌ}
    (hU_alg : ∀ t : ℝ, InFieldAlgebra J b hb (transConj (U t) (fockMulOp J b hb (fun q => (f q : ℂ)) hf)))
    (hD : HasTransDeriv U (fockMulOp J b hb (fun q => (f q : ℂ)) hf) D)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    HasTransDeriv U
      (fockMulOp J b hb (fun q => (φ (f q) : ℂ)) (memLp_top_comp_real hf hφ.continuous))
      ((fockMulOp J b hb (fun q => ((deriv φ (f q) : ℝ) : ℂ))
        (memLp_top_comp_real hf (hφ.continuous_deriv le_rfl))).comp D) := by
  let X := fockMulOp J b hb (fun q => (f q : ℂ)) hf
  let Xφ := fockMulOp J b hb (fun q => (φ (f q) : ℂ)) (memLp_top_comp_real hf hφ.continuous)
  let Xφ' := fockMulOp J b hb (fun q => ((deriv φ (f q) : ℝ) : ℂ))
    (memLp_top_comp_real hf (hφ.continuous_deriv le_rfl))
  have hX_sa : X.adjoint = X :=
    fockMulOp_isSelfAdjoint_of_real J b hb hf (Eventually.of_forall fun _ => Complex.ofReal_im _)
  set R : ℝ := ‖X‖
  have hf_ae : ∀ᵐ q ∂qMeasure ι, |f q| ≤ R := ae_abs_le_norm_fockMulOp J b hb hf
  -- Helper: `‖c • T‖ = ‖c‖ * ‖T‖` on `FockSpace ℌ →L[ℂ] FockSpace ℌ`
  have hopNorm_smul : ∀ (c : ℂ) (T : FockSpace ℌ →L[ℂ] FockSpace ℌ), ‖c • T‖ = ‖c‖ * ‖T‖ := by
    intro c T
    have hle : ∀ (a : ℂ) (S : FockSpace ℌ →L[ℂ] FockSpace ℌ), ‖a • S‖ ≤ ‖a‖ * ‖S‖ := fun a S =>
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg a)
        (ContinuousLinearMap.opNorm_nonneg S)) fun ψ => by
        rw [smul_apply, norm_smul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (S.le_opNorm ψ) (norm_nonneg a)
    refine le_antisymm (hle c T) ?_
    by_cases hc : c = 0
    · rw [hc, norm_zero, zero_mul]
      exact ContinuousLinearMap.opNorm_nonneg _
    · have hinv : T = c⁻¹ • (c • T) := by ext1 ψ; simp [inv_smul_smul₀ hc]
      have h1 : ‖T‖ ≤ ‖c‖⁻¹ * ‖c • T‖ := by
        conv_lhs => rw [hinv]
        simpa [norm_inv] using hle c⁻¹ (c • T)
      have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      have h2 := mul_le_mul_of_nonneg_left h1 hc_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at h2
  -- `‖transConj (U t) X - X‖ → 0` as `t → 0` (`t ≠ 0`)
  have hdiff_zero_norm : Tendsto (fun t : ℝ => ‖transConj (U t) X - X‖) (𝓝[≠] 0) (𝓝 0) := by
    have habs_zero : Tendsto (fun t : ℝ => |t|) (𝓝[≠] 0) (𝓝 (0 : ℝ)) := by
      simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hupper : Tendsto (fun t : ℝ => |t| * (‖(t : ℂ)⁻¹ • (transConj (U t) X - X) - D‖ + ‖D‖))
        (𝓝[≠] 0) (𝓝 0) := by
      simpa using habs_zero.mul (hD.add (tendsto_const_nhds (x := ‖D‖)))
    refine squeeze_zero' (Eventually.of_forall fun _ => ContinuousLinearMap.opNorm_nonneg _) ?_ hupper
    refine eventually_nhdsWithin_of_forall fun t ht => ?_
    have hmul : ‖transConj (U t) X - X‖ = |t| * ‖(t : ℂ)⁻¹ • (transConj (U t) X - X)‖ := by
      rw [hopNorm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc,
        mul_inv_cancel₀ (abs_ne_zero.mpr ht), one_mul]
    rw [hmul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
    have h1 := norm_sub_norm_le ((t : ℂ)⁻¹ • (transConj (U t) X - X)) D
    linarith
  rw [HasTransDeriv, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let ε₁ : ℝ := ε / (2 * (‖D‖ + 1))
  have hε₁_pos : 0 < ε₁ := by positivity
  obtain ⟨δ_t, hδ_t_pos, hTaylor⟩ := qMulOp_comp_norm_taylor (ι := ι) (R := R)
    (φ := φ) (φ' := deriv φ)
    (fun x _ => (hφ.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0) x).hasDerivAt)
    (hφ.continuous_deriv le_rfl).continuousOn hε₁_pos
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hdiff_zero_norm) δ_t hδ_t_pos
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hD)
    (min 1 (ε / (2 * (‖Xφ'‖ + 1)))) (lt_min one_pos (by positivity))
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun t ht_ne ht_dist => ?_⟩
  have hdiff_lt : ‖transConj (U t) X - X‖ < δ_t := by
    have h := hδ₁ ht_ne (ht_dist.trans_le (min_le_left _ _))
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (ContinuousLinearMap.opNorm_nonneg _)] at h
  have hD_close : ‖(t : ℂ)⁻¹ • (transConj (U t) X - X) - D‖ < min 1 (ε / (2 * (‖Xφ'‖ + 1))) := by
    have h := hδ₂ ht_ne (ht_dist.trans_le (min_le_right _ _))
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (ContinuousLinearMap.opNorm_nonneg _)] at h
  have hQ_le : ‖(t : ℂ)⁻¹ • (transConj (U t) X - X)‖ ≤ ‖D‖ + 1 := by
    have h1 := norm_sub_norm_le ((t : ℂ)⁻¹ • (transConj (U t) X - X)) D
    linarith [hD_close.trans_le (min_le_left _ _)]
  have hD_eps : ‖(t : ℂ)⁻¹ • (transConj (U t) X - X) - D‖ < ε / (2 * (‖Xφ'‖ + 1)) :=
    hD_close.trans_le (min_le_right _ _)
  -- Extract real symbol `g` of `transConj (U t) X`
  have hUt_sa : (transConj (U t) X).adjoint = transConj (U t) X := by
    rw [transConj_adjoint, hX_sa]
  obtain ⟨g, hg, hUt_eq⟩ := exists_real_symbol_of_inFieldAlgebra_selfAdjoint J b hb (hU_alg t) hUt_sa
  have hg_ae : ∀ᵐ q ∂qMeasure ι, |g q| ≤ R := by
    have hng : ‖fockMulOp J b hb (fun q => (g q : ℂ)) hg‖ = R := by
      rw [← hUt_eq, norm_transConj]
    simpa [hng] using ae_abs_le_norm_fockMulOp J b hb hg
  have hUt_φ : transConj (U t) Xφ =
      fockMulOp J b hb (fun q => (φ (g q) : ℂ)) (memLp_top_comp_real hg hφ.continuous) :=
    transConj_fockMulOp_comp J b hb (U t) hf hg hUt_eq hφ.continuous
  -- Apply `qMulOp_comp_norm_taylor` transferred along `wisEquiv`
  have hnorm_q_eq : ∀ (A : FockSpace ℌ →L[ℂ] FockSpace ℌ) (B : Lp ℂ 2 (qMeasure ι) →L[ℂ] Lp ℂ 2 (qMeasure ι)),
      (∀ ψ, wisEquiv J b hb (A ψ) = B (wisEquiv J b hb ψ)) → ‖A‖ = ‖B‖ := fun A B hAB => by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun ψ => ?_
      rw [← (wisEquiv J b hb).norm_map (A ψ), hAB ψ]
      exact (B.le_opNorm _).trans_eq (by rw [(wisEquiv J b hb).norm_map])
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun u => ?_
      have h1 : B u = wisEquiv J b hb (A ((wisEquiv J b hb).symm u)) := by
        rw [hAB, LinearIsometryEquiv.apply_symm_apply]
      rw [h1, (wisEquiv J b hb).norm_map]
      exact (A.le_opNorm _).trans_eq (by rw [(wisEquiv J b hb).symm.norm_map])
  have hnorm_diff_q : ‖qMulOp (fun q => (g q : ℂ)) hg - qMulOp (fun q => (f q : ℂ)) hf‖ =
      ‖transConj (U t) X - X‖ := by
    symm
    refine hnorm_q_eq (transConj (U t) X - X) _ fun ψ => ?_
    rw [sub_apply, sub_apply, hUt_eq, map_sub, wisEquiv_fockMulOp, wisEquiv_fockMulOp]
  have hnorm_rem_q : ‖transConj (U t) Xφ - Xφ - Xφ'.comp (transConj (U t) X - X)‖ =
      ‖qMulOp (fun q => (φ (g q) : ℂ)) (memLp_top_comp_real hg hφ.continuous) -
        qMulOp (fun q => (φ (f q) : ℂ)) (memLp_top_comp_real hf hφ.continuous) -
        (qMulOp (fun q => ((deriv φ (f q) : ℝ) : ℂ))
          (memLp_top_comp_real hf (hφ.continuous_deriv le_rfl))).comp
          (qMulOp (fun q => (g q : ℂ)) hg - qMulOp (fun q => (f q : ℂ)) hf)‖ := by
    refine hnorm_q_eq _ _ fun ψ => ?_
    simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub, hUt_φ]
    dsimp only [Xφ, Xφ', X]
    simp only [hUt_eq, wisEquiv_fockMulOp]
  have hrem_bd : ‖transConj (U t) Xφ - Xφ - Xφ'.comp (transConj (U t) X - X)‖ ≤
      ε₁ * ‖transConj (U t) X - X‖ := by
    rw [hnorm_rem_q, ← hnorm_diff_q]
    exact hTaylor hf hg hf_ae hg_ae
      (memLp_top_comp_real hf hφ.continuous)
      (memLp_top_comp_real hg hφ.continuous)
      (memLp_top_comp_real hf (hφ.continuous_deriv le_rfl))
      (hnorm_diff_q.symm ▸ hdiff_lt)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ContinuousLinearMap.opNorm_nonneg _)]
  have hsplit : (t : ℂ)⁻¹ • (transConj (U t) Xφ - Xφ) - Xφ'.comp D =
      (t : ℂ)⁻¹ • (transConj (U t) Xφ - Xφ - Xφ'.comp (transConj (U t) X - X)) +
      Xφ'.comp ((t : ℂ)⁻¹ • (transConj (U t) X - X) - D) := by
    ext1 ψ
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply, map_sub, map_smul]
    rw [smul_sub, smul_sub, smul_sub]
    abel
  rw [hsplit]
  have hterm1 : ‖(t : ℂ)⁻¹ • (transConj (U t) Xφ - Xφ - Xφ'.comp (transConj (U t) X - X))‖ ≤
      ε / 2 := by
    rw [hopNorm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    calc |t|⁻¹ * ‖transConj (U t) Xφ - Xφ - Xφ'.comp (transConj (U t) X - X)‖
        ≤ |t|⁻¹ * (ε₁ * ‖transConj (U t) X - X‖) :=
          mul_le_mul_of_nonneg_left hrem_bd (inv_nonneg.mpr (abs_nonneg t))
      _ = ε₁ * ‖(t : ℂ)⁻¹ • (transConj (U t) X - X)‖ := by
          rw [hopNorm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs]; ring
      _ ≤ ε₁ * (‖D‖ + 1) := mul_le_mul_of_nonneg_left hQ_le hε₁_pos.le
      _ = ε / 2 := by dsimp only [ε₁]; field_simp [show (‖D‖ + 1 : ℝ) ≠ 0 by positivity]
  have hterm2 : ‖Xφ'.comp ((t : ℂ)⁻¹ • (transConj (U t) X - X) - D)‖ < ε / 2 := by
    calc ‖Xφ'.comp ((t : ℂ)⁻¹ • (transConj (U t) X - X) - D)‖
        ≤ ‖Xφ'‖ * ‖(t : ℂ)⁻¹ • (transConj (U t) X - X) - D‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖Xφ'‖ + 1) * ‖(t : ℂ)⁻¹ • (transConj (U t) X - X) - D‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (ContinuousLinearMap.opNorm_nonneg _)
      _ < (‖Xφ'‖ + 1) * (ε / (2 * (‖Xφ'‖ + 1))) :=
          mul_lt_mul_of_pos_left hD_eps (by positivity)
      _ = ε / 2 := by field_simp [show (‖Xφ'‖ + 1 : ℝ) ≠ 0 by positivity]
  exact (norm_add_le
    ((t : ℂ)⁻¹ • (transConj (U t) Xφ - Xφ - Xφ'.comp (transConj (U t) X - X)))
    (Xφ'.comp ((t : ℂ)⁻¹ • (transConj (U t) X - X) - D))).trans_lt (by linarith)

/-- **The Multiplier Class `𝒞` (Paper II, Definition `def:class-C`)**:
a bounded self-adjoint field multiplier `X ∈ InFieldAlgebra` satisfying both `(C1)`
(`HasMalliavinGrad S X G`) and `(C2)` (`HasTransDeriv (U j) X (D j)` along all 3 spatial
translation groups `U : Fin 3 → ℝ → (FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ)` preserving `InFieldAlgebra`). -/
structure InClassC (S : SelfAdjointOperator ℌ)
    (U : Fin 3 → ℝ → (FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ))
    (X : FockSpace ℌ →L[ℂ] FockSpace ℌ)
    (G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ))
    (D : Fin 3 → FockSpace ℌ →L[ℂ] FockSpace ℌ) : Prop where
  malliavin : HasMalliavinGrad J b hb S X G
  trans_alg : ∀ (j : Fin 3) (t : ℝ), InFieldAlgebra J b hb (transConj (U j t) X)
  trans_deriv : ∀ j : Fin 3, HasTransDeriv (U j) X (D j)

/-- **Multiplier Lemma (vi) (Full class `𝒞` closure under `C¹` functional calculus)**:
if `X = fockMulOp f ∈ 𝒞` with Malliavin gradient `G` and translation derivatives `D j`, and
`φ : ℝ → ℝ` is `C¹`, then `φ(X) ∈ 𝒞` with gradient `(1 ⊗̂ φ'(X)) ∘ G`, translation derivatives
`φ'(X) ∘ D j`, and carré du champ `Γ_{φ(X)} = φ'(X)² Γ_X`. -/
theorem lem_multiplier_vi {S : SelfAdjointOperator ℌ}
    {U : Fin 3 → ℝ → (FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ)}
    {f : QSpace ι → ℝ} (hf : MemLp (fun q => (f q : ℂ)) ⊤ (qMeasure ι))
    {G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ)}
    {D : Fin 3 → FockSpace ℌ →L[ℂ] FockSpace ℌ}
    (hX : InClassC J b hb S U (fockMulOp J b hb (fun q => (f q : ℂ)) hf) G D)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    InClassC J b hb S U
      (fockMulOp J b hb (fun q => (φ (f q) : ℂ)) (memLp_top_comp_real hf hφ.continuous))
      ((HilbertTensor.lTensor ℌ
        (fockMulOp J b hb (fun q => ((deriv φ (f q) : ℝ) : ℂ))
          (memLp_top_comp_real hf (hφ.continuous_deriv le_rfl)))).comp G)
      (fun j => (fockMulOp J b hb (fun q => ((deriv φ (f q) : ℝ) : ℂ))
        (memLp_top_comp_real hf (hφ.continuous_deriv le_rfl))).comp (D j)) := by
  have hX_sa : (fockMulOp J b hb (fun q => (f q : ℂ)) hf).adjoint =
      fockMulOp J b hb (fun q => (f q : ℂ)) hf :=
    fockMulOp_isSelfAdjoint_of_real J b hb hf (Eventually.of_forall fun _ => Complex.ofReal_im _)
  refine
    { malliavin := lem_multiplier_vi_malliavin J b hb hf hX.malliavin hφ
      trans_alg := fun j t => by
        have hUt_sa : (transConj (U j t) (fockMulOp J b hb (fun q => (f q : ℂ)) hf)).adjoint =
            transConj (U j t) (fockMulOp J b hb (fun q => (f q : ℂ)) hf) := by
          rw [transConj_adjoint, hX_sa]
        obtain ⟨g, hg, hEq⟩ := exists_real_symbol_of_inFieldAlgebra_selfAdjoint J b hb
          (hX.trans_alg j t) hUt_sa
        rw [transConj_fockMulOp_comp J b hb (U j t) hf hg hEq hφ.continuous]
        exact ⟨_, memLp_top_comp_real hg hφ.continuous, rfl⟩
      trans_deriv := fun j =>
        lem_multiplier_vi_trans J b hb hf (hX.trans_alg j) (hX.trans_deriv j) hφ }

/-- Specialization of `lem_multiplier_vi`: `exp(X) ∈ 𝒞` (Agmon weight). -/
theorem exp_mem_inClassC {S : SelfAdjointOperator ℌ}
    {U : Fin 3 → ℝ → (FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ)}
    {f : QSpace ι → ℝ} (hf : MemLp (fun q => (f q : ℂ)) ⊤ (qMeasure ι))
    {G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ)}
    {D : Fin 3 → FockSpace ℌ →L[ℂ] FockSpace ℌ}
    (hX : InClassC J b hb S U (fockMulOp J b hb (fun q => (f q : ℂ)) hf) G D) :
    let X_exp := fockMulOp J b hb (fun q => (Real.exp (f q) : ℂ))
      (memLp_top_comp_real hf Real.continuous_exp)
    InClassC J b hb S U X_exp ((HilbertTensor.lTensor ℌ X_exp).comp G)
      (fun j => X_exp.comp (D j)) := by
  have h1 := lem_multiplier_vi J b hb hf hX (Real.contDiff_exp (n := 1))
  have hder : fockMulOp J b hb (fun q => ((deriv Real.exp (f q) : ℝ) : ℂ))
      (memLp_top_comp_real hf ((Real.contDiff_exp (n := 1)).continuous_deriv le_rfl)) =
      fockMulOp J b hb (fun q => (Real.exp (f q) : ℂ))
        (memLp_top_comp_real hf Real.continuous_exp) :=
    fockMulOp_congr_ae J b hb _ _ (Eventually.of_forall fun q => by dsimp only; rw [Real.deriv_exp])
  simpa only [hder] using h1

/-- Specialization of `lem_multiplier_vi`: `cos(p X) ∈ 𝒞`. -/
theorem cos_mem_inClassC {S : SelfAdjointOperator ℌ}
    {U : Fin 3 → ℝ → (FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ)}
    {f : QSpace ι → ℝ} (hf : MemLp (fun q => (f q : ℂ)) ⊤ (qMeasure ι))
    {G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ)}
    {D : Fin 3 → FockSpace ℌ →L[ℂ] FockSpace ℌ}
    (hX : InClassC J b hb S U (fockMulOp J b hb (fun q => (f q : ℂ)) hf) G D) (p : ℝ) :
    let X_cos := fockMulOp J b hb (fun q => (Real.cos (p * f q) : ℂ))
      (memLp_top_comp_real hf (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    let X_sin := fockMulOp J b hb (fun q => (Real.sin (p * f q) : ℂ))
      (memLp_top_comp_real hf (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
    InClassC J b hb S U X_cos
      ((HilbertTensor.lTensor ℌ ((-(p : ℂ)) • X_sin)).comp G)
      (fun j => ((-(p : ℂ)) • X_sin).comp (D j)) := by
  have hc1 : ContDiff ℝ 1 (fun t : ℝ => Real.cos (p * t)) :=
    (Real.contDiff_cos (n := 1)).comp (contDiff_const.mul contDiff_id)
  have h1 := lem_multiplier_vi J b hb hf hX hc1
  have hder_fn : ∀ t : ℝ, deriv (fun s : ℝ => Real.cos (p * s)) t = -(p * Real.sin (p * t)) := fun t => by
    have hd := (Real.hasDerivAt_cos (p * t)).comp t ((hasDerivAt_id t).const_mul p)
    simpa [Function.comp_def, mul_comm, mul_neg] using hd.deriv
  have hder : fockMulOp J b hb (fun q => ((deriv (fun s => Real.cos (p * s)) (f q) : ℝ) : ℂ))
      (memLp_top_comp_real hf (hc1.continuous_deriv le_rfl)) =
      (-(p : ℂ)) • fockMulOp J b hb (fun q => (Real.sin (p * f q) : ℂ))
        (memLp_top_comp_real hf (Real.continuous_sin.comp (continuous_const.mul continuous_id))) := by
    rw [← fockMulOp_smul]
    exact fockMulOp_congr_ae J b hb _ _ (Eventually.of_forall fun q => by
      dsimp only; rw [hder_fn (f q)]; push_cast; ring)
  simpa only [hder] using h1

/-- Specialization of `lem_multiplier_vi`: `sin(p X) ∈ 𝒞`. -/
theorem sin_mem_inClassC {S : SelfAdjointOperator ℌ}
    {U : Fin 3 → ℝ → (FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ)}
    {f : QSpace ι → ℝ} (hf : MemLp (fun q => (f q : ℂ)) ⊤ (qMeasure ι))
    {G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ)}
    {D : Fin 3 → FockSpace ℌ →L[ℂ] FockSpace ℌ}
    (hX : InClassC J b hb S U (fockMulOp J b hb (fun q => (f q : ℂ)) hf) G D) (p : ℝ) :
    let X_cos := fockMulOp J b hb (fun q => (Real.cos (p * f q) : ℂ))
      (memLp_top_comp_real hf (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    let X_sin := fockMulOp J b hb (fun q => (Real.sin (p * f q) : ℂ))
      (memLp_top_comp_real hf (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
    InClassC J b hb S U X_sin
      ((HilbertTensor.lTensor ℌ ((p : ℂ) • X_cos)).comp G)
      (fun j => ((p : ℂ) • X_cos).comp (D j)) := by
  have hc1 : ContDiff ℝ 1 (fun t : ℝ => Real.sin (p * t)) :=
    (Real.contDiff_sin (n := 1)).comp (contDiff_const.mul contDiff_id)
  have h1 := lem_multiplier_vi J b hb hf hX hc1
  have hder_fn : ∀ t : ℝ, deriv (fun s : ℝ => Real.sin (p * s)) t = p * Real.cos (p * t) := fun t => by
    have hd := (Real.hasDerivAt_sin (p * t)).comp t ((hasDerivAt_id t).const_mul p)
    simpa [Function.comp_def, mul_comm] using hd.deriv
  have hder : fockMulOp J b hb (fun q => ((deriv (fun s => Real.sin (p * s)) (f q) : ℝ) : ℂ))
      (memLp_top_comp_real hf (hc1.continuous_deriv le_rfl)) =
      (p : ℂ) • fockMulOp J b hb (fun q => (Real.cos (p * f q) : ℂ))
        (memLp_top_comp_real hf (Real.continuous_cos.comp (continuous_const.mul continuous_id))) := by
    rw [← fockMulOp_smul]
    exact fockMulOp_congr_ae J b hb _ _ (Eventually.of_forall fun q => by
      dsimp only; rw [hder_fn (f q)]; push_cast; ring)
  simpa only [hder] using h1

/-! #### Phase Multiplier `U_p = e^{i p X}` and Lemma `lem:phase-mult` -/

lemma memLp_top_cexp_real {f : QSpace ι → ℝ} (hf : MemLp (fun q => (f q : ℂ)) ⊤ (qMeasure ι))
    (p : ℝ) :
    MemLp (fun q => Complex.exp (Complex.I * (p : ℂ) * (f q : ℂ))) ⊤ (qMeasure ι) := by
  have hmeas : AEStronglyMeasurable
      (fun q => Complex.exp (Complex.I * (p : ℂ) * (f q : ℂ))) (qMeasure ι) :=
    (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
      hf.aestronglyMeasurable
  refine memLp_top_of_bound hmeas 1 (Eventually.of_forall fun q => ?_)
  rw [Complex.norm_exp]
  have hre : (Complex.I * (p : ℂ) * (f q : ℂ)).re = 0 := by
    rw [mul_assoc, ← Complex.ofReal_mul, Complex.I_mul_re, Complex.ofReal_im, neg_zero]
  rw [hre, Real.exp_zero]

/-- Unitary phase multiplier `U_p = e^{i p X}` on `FockSpace ℌ` for a bounded real Q-space symbol `f`. -/
def phaseMulOp (f : QSpace ι → ℝ) (hf : MemLp (fun q => (f q : ℂ)) ⊤ (qMeasure ι)) (p : ℝ) :
    FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ where
  toLinearEquiv :=
    { toLinearMap := (fockMulOp J b hb (fun q => Complex.exp (Complex.I * (p : ℂ) * (f q : ℂ)))
        (memLp_top_cexp_real hf p)).toLinearMap
      invFun := fockMulOp J b hb (fun q => Complex.exp (Complex.I * ((-p : ℝ) : ℂ) * (f q : ℂ)))
        (memLp_top_cexp_real hf (-p))
      left_inv := fun ψ => by
        change ((fockMulOp J b hb _ (memLp_top_cexp_real hf (-p))).comp
          (fockMulOp J b hb _ (memLp_top_cexp_real hf p))) ψ = ψ
        rw [← fockMulOp_mul]
        have h1 : fockMulOp J b hb (fun q => Complex.exp (Complex.I * ((-p : ℝ) : ℂ) * (f q : ℂ)) *
            Complex.exp (Complex.I * (p : ℂ) * (f q : ℂ)))
            (memLp_top_mul (memLp_top_cexp_real hf (-p)) (memLp_top_cexp_real hf p)) =
            ContinuousLinearMap.id ℂ (FockSpace ℌ) := by
          rw [← fockMulOp_one J b hb]
          exact fockMulOp_congr_ae J b hb _ _ (Eventually.of_forall fun q => by
            dsimp only; rw [← Complex.exp_add]; push_cast
            have h0 : Complex.I * -(p : ℂ) * (f q : ℂ) + Complex.I * (p : ℂ) * (f q : ℂ) = 0 := by
              ring
            rw [h0, Complex.exp_zero])
        rw [h1, ContinuousLinearMap.id_apply]
      right_inv := fun ψ => by
        change ((fockMulOp J b hb _ (memLp_top_cexp_real hf p)).comp
          (fockMulOp J b hb _ (memLp_top_cexp_real hf (-p)))) ψ = ψ
        rw [← fockMulOp_mul]
        have h1 : fockMulOp J b hb (fun q => Complex.exp (Complex.I * (p : ℂ) * (f q : ℂ)) *
            Complex.exp (Complex.I * ((-p : ℝ) : ℂ) * (f q : ℂ)))
            (memLp_top_mul (memLp_top_cexp_real hf p) (memLp_top_cexp_real hf (-p))) =
            ContinuousLinearMap.id ℂ (FockSpace ℌ) := by
          rw [← fockMulOp_one J b hb]
          exact fockMulOp_congr_ae J b hb _ _ (Eventually.of_forall fun q => by
            dsimp only; rw [← Complex.exp_add]; push_cast
            have h0 : Complex.I * (p : ℂ) * (f q : ℂ) + Complex.I * -(p : ℂ) * (f q : ℂ) = 0 := by
              ring
            rw [h0, Complex.exp_zero])
        rw [h1, ContinuousLinearMap.id_apply] }
  norm_map' := fun ψ => by
    change ‖fockMulOp J b hb _ (memLp_top_cexp_real hf p) ψ‖ = ‖ψ‖
    have hsq : ‖fockMulOp J b hb _ (memLp_top_cexp_real hf p) ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [← (wisEquiv J b hb).norm_map, wisEquiv_fockMulOp, norm_sq_Lp_eq_integral',
        ← (wisEquiv J b hb).norm_map ψ, norm_sq_Lp_eq_integral']
      refine integral_congr_ae ?_
      filter_upwards [qMulOp_coeFn _ (memLp_top_cexp_real hf p) (wisEquiv J b hb ψ)] with q hq
      rw [hq, norm_mul, Complex.norm_exp]
      have hre : (Complex.I * (p : ℂ) * (f q : ℂ)).re = 0 := by
        rw [mul_assoc, ← Complex.ofReal_mul, Complex.I_mul_re, Complex.ofReal_im, neg_zero]
      rw [hre, Real.exp_zero, one_mul]
    nlinarith [norm_nonneg (fockMulOp J b hb _ (memLp_top_cexp_real hf p) ψ), norm_nonneg ψ]

lemma phaseMulOp_toCLM_eq_fockMulOp (f : QSpace ι → ℝ)
    (hf : MemLp (fun q => (f q : ℂ)) ⊤ (qMeasure ι)) (p : ℝ) :
    (phaseMulOp J b hb f hf p).toLinearIsometry.toContinuousLinearMap =
      fockMulOp J b hb (fun q => Complex.exp (Complex.I * (p : ℂ) * (f q : ℂ)))
        (memLp_top_cexp_real hf p) := by
  ext ψ; rfl

lemma phaseMulOp_mem_inFieldAlgebra (f : QSpace ι → ℝ)
    (hf : MemLp (fun q => (f q : ℂ)) ⊤ (qMeasure ι)) (p : ℝ) :
    InFieldAlgebra J b hb (phaseMulOp J b hb f hf p).toLinearIsometry.toContinuousLinearMap :=
  ⟨_, memLp_top_cexp_real hf p, phaseMulOp_toCLM_eq_fockMulOp J b hb f hf p⟩

lemma phaseMulOp_eq_cos_add_I_sin (f : QSpace ι → ℝ)
    (hf : MemLp (fun q => (f q : ℂ)) ⊤ (qMeasure ι)) (p : ℝ) :
    (phaseMulOp J b hb f hf p).toLinearIsometry.toContinuousLinearMap =
      fockMulOp J b hb (fun q => (Real.cos (p * f q) : ℂ))
        (memLp_top_comp_real hf (Real.continuous_cos.comp (continuous_const.mul continuous_id))) +
      Complex.I • fockMulOp J b hb (fun q => (Real.sin (p * f q) : ℂ))
        (memLp_top_comp_real hf (Real.continuous_sin.comp (continuous_const.mul continuous_id))) := by
  rw [phaseMulOp_toCLM_eq_fockMulOp, ← fockMulOp_smul, ← fockMulOp_add]
  refine fockMulOp_congr_ae J b hb _ _ (Eventually.of_forall fun q => ?_)
  dsimp only
  have h1 : Complex.I * (p : ℂ) * (f q : ℂ) = ((p * f q : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring

/-- **Paper II, Lemma `lem:phase-mult` (i)**: `U_p = e^{i p X}` preserves `D(a_S)` and satisfies
`a_S (U_p ψ) = (1 ⊗̂ U_p) (a_S ψ + (i p) • G ψ)`. -/
theorem lem_phase_mult_i {S : SelfAdjointOperator ℌ}
    {U : Fin 3 → ℝ → (FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ)}
    {f : QSpace ι → ℝ} (hf : MemLp (fun q => (f q : ℂ)) ⊤ (qMeasure ι))
    {G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ)}
    {D : Fin 3 → FockSpace ℌ →L[ℂ] FockSpace ℌ}
    (hX : InClassC J b hb S U (fockMulOp J b hb (fun q => (f q : ℂ)) hf) G D)
    (p : ℝ) (ψ : (weightedAnnihilate S).domain) :
    ∃ hmem : phaseMulOp J b hb f hf p ψ.1 ∈ (weightedAnnihilate S).domain,
      weightedAnnihilate S ⟨phaseMulOp J b hb f hf p ψ.1, hmem⟩ =
        HilbertTensor.lTensor ℌ
          (phaseMulOp J b hb f hf p).toLinearIsometry.toContinuousLinearMap
          (weightedAnnihilate S ψ + (Complex.I * (p : ℂ)) • G ψ.1) := by
  set X_cos := fockMulOp J b hb (fun q => (Real.cos (p * f q) : ℂ))
    (memLp_top_comp_real hf (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  set X_sin := fockMulOp J b hb (fun q => (Real.sin (p * f q) : ℂ))
    (memLp_top_comp_real hf (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  obtain ⟨hc_mem, hc_eq⟩ := (cos_mem_inClassC J b hb hf hX p).malliavin.weightedAnnihilate_apply J b hb ψ
  obtain ⟨hs_mem, hs_eq⟩ := (sin_mem_inClassC J b hb hf hX p).malliavin.weightedAnnihilate_apply J b hb ψ
  have hUp_vec : phaseMulOp J b hb f hf p ψ.1 = X_cos ψ.1 + Complex.I • X_sin ψ.1 := by
    have h1 := congrArg (fun L => L ψ.1) (phaseMulOp_eq_cos_add_I_sin J b hb f hf p)
    simpa [X_cos, X_sin] using h1
  have hmem : phaseMulOp J b hb f hf p ψ.1 ∈ (weightedAnnihilate S).domain := by
    rw [hUp_vec]
    exact (weightedAnnihilate S).domain.add_mem hc_mem ((weightedAnnihilate S).domain.smul_mem _ hs_mem)
  refine ⟨hmem, ?_⟩
  have hsub : (⟨phaseMulOp J b hb f hf p ψ.1, hmem⟩ : (weightedAnnihilate S).domain) =
      ⟨X_cos ψ.1, hc_mem⟩ + Complex.I • ⟨X_sin ψ.1, hs_mem⟩ :=
    Subtype.ext hUp_vec
  rw [hsub, (weightedAnnihilate S).map_add, (weightedAnnihilate S).map_smul]
  dsimp only [X_cos, X_sin]
  rw [hc_eq, hs_eq]
  rw [phaseMulOp_eq_cos_add_I_sin J b hb f hf p, map_add, map_smul,
    lTensor_add_apply, lTensor_add_apply, lTensor_smul_apply, lTensor_smul_apply]
  simp only [ContinuousLinearMap.comp_apply, lTensor_smul_apply, smul_add, smul_smul]
  have hI_sq : Complex.I * (p : ℂ) * Complex.I = -((p : ℂ)) := by
    rw [mul_right_comm, Complex.I_mul_I]; ring
  rw [hI_sq]
  abel

/-- **Paper II, Lemma `lem:phase-mult` (momentum commutator)**: for each self-adjoint momentum
generator `P_j` of `U j`, `U_p = e^{i p X}` preserves `D(P_j)` and satisfies
`P_j (U_p ψ) = U_p (P_j ψ + p • D_j ψ)`. -/
theorem lem_phase_mult_momentum {S : SelfAdjointOperator ℌ}
    {U : Fin 3 → ℝ → (FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ)}
    {P : Fin 3 → SelfAdjointOperator (FockSpace ℌ)}
    (hU_inv : ∀ (j : Fin 3) (t : ℝ), U j (-t) = (U j t).symm)
    (hU_cont : ∀ (j : Fin 3) (ψ : FockSpace ℌ), Tendsto (fun t : ℝ => U j t ψ) (𝓝 0) (𝓝 ψ))
    (hP_gen : ∀ (j : Fin 3) (φ : (P j).toPMap.domain),
      Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • (U j t φ.1 - φ.1)) (𝓝[≠] 0)
        (𝓝 (Complex.I • (P j).toPMap φ)))
    {f : QSpace ι → ℝ} (hf : MemLp (fun q => (f q : ℂ)) ⊤ (qMeasure ι))
    {G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ)}
    {D : Fin 3 → FockSpace ℌ →L[ℂ] FockSpace ℌ}
    (hX : InClassC J b hb S U (fockMulOp J b hb (fun q => (f q : ℂ)) hf) G D)
    (p : ℝ) (j : Fin 3) (ψ : (P j).toPMap.domain) :
    ∃ hmem : phaseMulOp J b hb f hf p ψ.1 ∈ (P j).toPMap.domain,
      (P j).toPMap ⟨phaseMulOp J b hb f hf p ψ.1, hmem⟩ =
        phaseMulOp J b hb f hf p ((P j).toPMap ψ + (p : ℂ) • D j ψ.1) := by
  set X_cos := fockMulOp J b hb (fun q => (Real.cos (p * f q) : ℂ))
    (memLp_top_comp_real hf (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  set X_sin := fockMulOp J b hb (fun q => (Real.sin (p * f q) : ℂ))
    (memLp_top_comp_real hf (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  obtain ⟨hc_mem, hc_eq⟩ := lem_multiplier_ii (hU_inv j) (hU_cont j) (hP_gen j)
    ((cos_mem_inClassC J b hb hf hX p).trans_deriv j) ψ
  obtain ⟨hs_mem, hs_eq⟩ := lem_multiplier_ii (hU_inv j) (hU_cont j) (hP_gen j)
    ((sin_mem_inClassC J b hb hf hX p).trans_deriv j) ψ
  have hUp_vec : ∀ v : FockSpace ℌ, phaseMulOp J b hb f hf p v = X_cos v + Complex.I • X_sin v :=
    fun v => by
      have h1 := congrArg (fun L => L v) (phaseMulOp_eq_cos_add_I_sin J b hb f hf p)
      simpa [X_cos, X_sin] using h1
  have hmem : phaseMulOp J b hb f hf p ψ.1 ∈ (P j).toPMap.domain := by
    rw [hUp_vec ψ.1]
    exact (P j).toPMap.domain.add_mem hc_mem ((P j).toPMap.domain.smul_mem _ hs_mem)
  refine ⟨hmem, ?_⟩
  have hsub : (⟨phaseMulOp J b hb f hf p ψ.1, hmem⟩ : (P j).toPMap.domain) =
      ⟨X_cos ψ.1, hc_mem⟩ + Complex.I • ⟨X_sin ψ.1, hs_mem⟩ :=
    Subtype.ext (hUp_vec ψ.1)
  rw [hsub, (P j).toPMap.map_add, (P j).toPMap.map_smul]
  dsimp only [X_cos, X_sin]
  rw [hc_eq, hs_eq, hUp_vec]
  dsimp only [X_cos, X_sin]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, map_add, map_smul, smul_add, smul_sub,
    smul_smul]
  have h1 : -(Complex.I * -(p : ℂ)) = Complex.I * (p : ℂ) := by ring
  have h2 : -(Complex.I * (Complex.I * (p : ℂ))) = (p : ℂ) := by
    rw [← mul_assoc, Complex.I_mul_I]; ring
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_smul, ← neg_smul, h1, h2]
  abel

omit [CompleteSpace ℌ] in
/-- **Paper II, Lemma `lem:phase-mult` (ii) (closed velocity shift)**:
if a closed operator `V` has core `core` on which `V (U_p φ) = U_p (V φ + p • D φ)`, then
`U_p` preserves `D(V)` and satisfies `V (U_p ψ) = U_p (V ψ + p • D ψ)` for all `ψ ∈ D(V)`. -/
theorem lem_phase_mult_ii
    {V : FockSpace ℌ →ₗ.[ℂ] FockSpace ℌ} (hV_closed : V.IsClosed)
    {core : Submodule ℂ (FockSpace ℌ)} (hcore_le : core ≤ V.domain)
    (hcore_dense : ∀ ψ : V.domain,
      (ψ.1, V ψ) ∈ closure {q : FockSpace ℌ × FockSpace ℌ |
        ∃ φ : core, q = (φ.1, V ⟨φ.1, hcore_le φ.2⟩)})
    (Up : FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ) (D : FockSpace ℌ →L[ℂ] FockSpace ℌ) (p : ℝ)
    (hcore_shift : ∀ φ : core,
      ∃ hmem : Up φ.1 ∈ V.domain,
        V ⟨Up φ.1, hmem⟩ = Up (V ⟨φ.1, hcore_le φ.2⟩ + (p : ℂ) • D φ.1))
    (ψ : V.domain) :
    ∃ hmem : Up ψ.1 ∈ V.domain,
      V ⟨Up ψ.1, hmem⟩ = Up (V ψ + (p : ℂ) • D ψ.1) := by
  let Φ : FockSpace ℌ × FockSpace ℌ → FockSpace ℌ × FockSpace ℌ :=
    fun q => (Up q.1, Up (q.2 + (p : ℂ) • D q.1))
  have hΦ_cont : Continuous Φ :=
    (Up.continuous.comp continuous_fst).prodMk
      (Up.continuous.comp (continuous_snd.add
        ((D.continuous.comp continuous_fst).const_smul (p : ℂ))))
  have himg_sub : Φ '' {q : FockSpace ℌ × FockSpace ℌ |
      ∃ φ : core, q = (φ.1, V ⟨φ.1, hcore_le φ.2⟩)} ⊆ (V.graph : Set _) := by
    rintro _ ⟨q, ⟨φ, rfl⟩, rfl⟩
    obtain ⟨hmem, hEq⟩ := hcore_shift φ
    exact (LinearPMap.mem_graph_iff V).mpr ⟨⟨Up φ.1, hmem⟩, rfl, hEq⟩
  have hmem_cl : Φ (ψ.1, V ψ) ∈ closure (V.graph : Set _) :=
    closure_mono himg_sub
      (image_closure_subset_closure_image hΦ_cont (Set.mem_image_of_mem Φ (hcore_dense ψ)))
  rw [hV_closed.closure_eq] at hmem_cl
  obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff V).mp hmem_cl
  dsimp only [Φ] at hy1 hy2
  have hmem : Up ψ.1 ∈ V.domain := hy1 ▸ y.2
  refine ⟨hmem, ?_⟩
  rw [← hy2]; congr 1; exact Subtype.ext hy1.symm

/-- **Paper II, Lemma `lem:phase-mult` (iii) (exact boosted fiber form identity)**:
for `U_p = e^{i p X}`, any `ψ ∈ D(a_S) ∩ ⋂_j D(V_j)` has `U_p ψ ∈ D(a_S) ∩ ⋂_j D(V_j)` and
`(c/2) ∑_j ‖(V_j - p δ_j) (U_p ψ)‖² + ‖a_S (U_p ψ)‖² =
 (c/2) ∑_j ‖V_j ψ + p (D_j - δ_j) ψ‖² + ‖a_S ψ + i p G ψ‖²`. -/
theorem lem_phase_mult_iii {S : SelfAdjointOperator ℌ}
    {U : Fin 3 → ℝ → (FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ)}
    {V : Fin 3 → FockSpace ℌ →ₗ.[ℂ] FockSpace ℌ}
    {f : QSpace ι → ℝ} (hf : MemLp (fun q => (f q : ℂ)) ⊤ (qMeasure ι))
    {G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ)}
    {D : Fin 3 → FockSpace ℌ →L[ℂ] FockSpace ℌ}
    (hX : InClassC J b hb S U (fockMulOp J b hb (fun q => (f q : ℂ)) hf) G D)
    (p : ℝ)
    (hV_shift : ∀ (j : Fin 3) (φ : (V j).domain),
      ∃ hmem : phaseMulOp J b hb f hf p φ.1 ∈ (V j).domain,
        V j ⟨phaseMulOp J b hb f hf p φ.1, hmem⟩ =
          phaseMulOp J b hb f hf p (V j φ + (p : ℂ) • D j φ.1))
    (c : ℝ) (δ : Fin 3 → ℝ) {ψ : FockSpace ℌ}
    (hψ_S : ψ ∈ (weightedAnnihilate S).domain) (hψ_V : ∀ j : Fin 3, ψ ∈ (V j).domain) :
    let hS := (lem_phase_mult_i J b hb hf hX p ⟨ψ, hψ_S⟩).1
    let hV := fun j => (hV_shift j ⟨ψ, hψ_V j⟩).1
    (c / 2) * (∑ j : Fin 3,
        ‖V j ⟨phaseMulOp J b hb f hf p ψ, hV j⟩ -
          ((p * δ j : ℝ) : ℂ) • phaseMulOp J b hb f hf p ψ‖ ^ 2) +
        ‖weightedAnnihilate S ⟨phaseMulOp J b hb f hf p ψ, hS⟩‖ ^ 2 =
      (c / 2) * (∑ j : Fin 3,
        ‖V j ⟨ψ, hψ_V j⟩ + (p : ℂ) • (D j ψ - (δ j : ℂ) • ψ)‖ ^ 2) +
        ‖weightedAnnihilate S ⟨ψ, hψ_S⟩ + (Complex.I * (p : ℂ)) • G ψ‖ ^ 2 := by
  intro hS hV
  have hA := (lem_phase_mult_i J b hb hf hX p ⟨ψ, hψ_S⟩).2
  rw [hA, norm_lTensor_unitary]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hVj := (hV_shift j ⟨ψ, hψ_V j⟩).2
  rw [hVj]
  have hrew : phaseMulOp J b hb f hf p (V j ⟨ψ, hψ_V j⟩ + (p : ℂ) • D j ψ) -
      ((p * δ j : ℝ) : ℂ) • phaseMulOp J b hb f hf p ψ =
      phaseMulOp J b hb f hf p (V j ⟨ψ, hψ_V j⟩ + (p : ℂ) • (D j ψ - (δ j : ℂ) • ψ)) := by
    rw [← (phaseMulOp J b hb f hf p).map_smul, ← (phaseMulOp J b hb f hf p).map_sub]
    congr 1
    rw [smul_sub, smul_smul, Complex.ofReal_mul]
    abel
  rw [hrew, (phaseMulOp J b hb f hf p).norm_map]

end ClassCAndMultiplierLemma

end PauliFierzUV.Foundations.Gaussian
