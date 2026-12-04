import PauliFierzUV.Foundations.Gaussian.MultiplierCalculus
import PauliFierzUV.PaperII.PartII.BoostFramework
import PauliFierzUV.PaperII.PartII.SurgeryAlgebra

/-!
# Paper II, Section 7: Concrete Q-Space Multiplier Bridge (Class `𝒞` → Boost, Agmon, IMS)

This module connects the concrete bosonic Q-space Malliavin and multiplier calculus of
`Foundations.Gaussian.MultiplierCalculus` (`InClassC`, `phaseMulOp`, `exp_mem_inClassC`,
`lem_phase_mult_iii`, `lem_multiplier_iii`, `carreDuChamp`) directly to the Part II operator
and probabilistic assemblies in `PaperII.PartII.{BoostFramework,SurgeryAlgebra}`
(`arXiv:2610.34125`, Section 7):

1. **Born state measure `stateMeasure J b hb ψ` on `QSpace ι`**:
   - Finite measure (probability measure when `‖ψ‖ = 1`) with density `|W_WIS ψ|² dμ_Q`.
   - Exact expectation identities for bounded real multipliers `fockMulOp g`, squared norms
     `‖fockMulOp g ψ‖² = ∫ g² dP_ψ`, and event probabilities `P_ψ(E) = ‖1_E ψ‖²`.
2. **Concrete Lemma 7.2 (`lem:consumer`) for `InClassC` estimators**:
   - `lem_consumer_inClassC_expansion`: exact quadratic expansion of the boosted fiber form
     `q_{p e_z}[e^{i p X} ψ]` on `D(a_S) ∩ ⋂_j D(V_j)` for any `X ∈ 𝒞`.
   - `lem_consumer_inClassC_quad_eq_integral`: Born-expectation formula for the curvature
     coefficient `c ∑_j ‖(D_j - δ_{j,2}) ψ‖² + Re ⟪ψ, Γ_G ψ⟫`.
   - `lem_consumer_inClassC_approx` and `lem_consumer_inClassC_exact`: zero-loss approximate-GS
     and exact-GS closures directly producing the `ENNReal` effective-mass lower bound
     `ENNReal.ofReal c / ENNReal.ofReal B_* ≤ hLsOf E (1 / c)`.
3. **Concrete Eq. (7.3) (`eq:agmonmetric`), Lemma 7.4 (`lem:agmon`), and Corollary 7.5
   (`cor:agmonquad`) for `e^f` (`f ∈ 𝒞`)**:
   - `exp_inClassC_double_commutator`: exact double-commutator identity for `X = e^f` using
     `exp_mem_inClassC`, `carreDuChamp_lTensor_mul`, and `lem_multiplier_iii`.
   - `agmon_exp_inClassC_form_bound`: converts an approximate-GS residual `r = H ψ - E ψ` and
     potential lower bound `V - c₀` into the exact Born-measure Agmon integral inequality
     `∫ e^{2f} (V - c₀ - E - (1/2) G_Ag) dP_ψ ≤ e^{2 F_max} ‖r‖`.
   - `lem_agmon_inClassC_approx` and `cor_agmonquad_inClassC_approx`: end-to-end concrete Q-space
     exponential probability bounds for `P_ψ(f ≥ F)`.
4. **Concrete IMS / Softmax Partition-of-Unity Identity (Lemmas 7.6 & 7.7)**:
   - `ims_inClassC_partition_identity`: exact localization identity for any finite family
     `X_k = fockMulOp χ_k ∈ 𝒞` with `∑_k χ_k² = 1` a.e.
-/

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped InnerProductSpace BigOperators ComplexConjugate ENNReal TensorProduct

namespace PauliFierzUV.PaperII

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Operators
open PauliFierzUV.Foundations.Fock
open PauliFierzUV.Foundations.Gaussian

/-! ### 1. Born Probability Measure `stateMeasure` on `QSpace ι` -/

section BornMeasure

variable {ι ℌ : Type*}
variable [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
variable (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)

/-- Strongly measurable representative of the Q-space wavefunction `wisEquiv J b hb ψ`. -/
def stateWaveRep (ψ : FockSpace ℌ) : QSpace ι → ℂ :=
  (Lp.aestronglyMeasurable (wisEquiv J b hb ψ)).mk (wisEquiv J b hb ψ)

lemma stronglyMeasurable_stateWaveRep (ψ : FockSpace ℌ) :
    StronglyMeasurable (stateWaveRep J b hb ψ) :=
  (Lp.aestronglyMeasurable (wisEquiv J b hb ψ)).stronglyMeasurable_mk

lemma stateWaveRep_ae_eq (ψ : FockSpace ℌ) :
    (wisEquiv J b hb ψ : QSpace ι → ℂ) =ᵐ[qMeasure ι] stateWaveRep J b hb ψ :=
  (Lp.aestronglyMeasurable (wisEquiv J b hb ψ)).ae_eq_mk

/-- Measurable density `q ↦ ENNReal.ofReal (‖(W_WIS ψ)(q)‖²)` for the Born measure of `ψ`. -/
def stateDensity (ψ : FockSpace ℌ) (q : QSpace ι) : ℝ≥0∞ :=
  ENNReal.ofReal (‖stateWaveRep J b hb ψ q‖ ^ 2)

lemma measurable_stateDensity (ψ : FockSpace ℌ) : Measurable (stateDensity J b hb ψ) :=
  ENNReal.measurable_ofReal.comp
    ((stronglyMeasurable_stateWaveRep J b hb ψ).norm.measurable.pow_const 2)

lemma stateDensity_lt_top (ψ : FockSpace ℌ) (q : QSpace ι) :
    stateDensity J b hb ψ q < ⊤ :=
  ENNReal.ofReal_lt_top

lemma stateDensity_toReal (ψ : FockSpace ℌ) (q : QSpace ι) :
    (stateDensity J b hb ψ q).toReal = ‖stateWaveRep J b hb ψ q‖ ^ 2 :=
  ENNReal.toReal_ofReal (sq_nonneg _)

/-- **Born measure `P_ψ` on `QSpace ι`**: `dP_ψ(q) = |W_WIS ψ(q)|² dμ_Q(q)`. -/
def stateMeasure (ψ : FockSpace ℌ) : Measure (QSpace ι) :=
  (qMeasure ι).withDensity (stateDensity J b hb ψ)

private lemma norm_sq_wisEquiv_eq_integral (ψ : FockSpace ℌ) :
    ‖ψ‖ ^ 2 = ∫ q : QSpace ι, ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2 ∂qMeasure ι := by
  rw [← (wisEquiv J b hb).norm_map ψ, norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex,
    L2.inner_def, ← Complex.reCLM_apply,
    (Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)).symm]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  change (⟪(wisEquiv J b hb ψ : QSpace ι → ℂ) q, (wisEquiv J b hb ψ : QSpace ι → ℂ) q⟫_ℂ).re = _
  rw [← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)]

lemma integrable_stateWaveRep_norm_sq (ψ : FockSpace ℌ) :
    Integrable (fun q : QSpace ι => ‖stateWaveRep J b hb ψ q‖ ^ 2) (qMeasure ι) := by
  refine ((Lp.memLp (wisEquiv J b hb ψ)).norm.integrable_sq).congr ?_
  filter_upwards [stateWaveRep_ae_eq J b hb ψ] with q hq
  rw [hq]

lemma stateMeasure_univ (ψ : FockSpace ℌ) :
    stateMeasure J b hb ψ Set.univ = ENNReal.ofReal (‖ψ‖ ^ 2) := by
  rw [stateMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h1 := ofReal_integral_eq_lintegral_ofReal (integrable_stateWaveRep_norm_sq J b hb ψ)
    (Eventually.of_forall fun q => sq_nonneg _)
  unfold stateDensity
  rw [← h1]
  congr 1
  rw [norm_sq_wisEquiv_eq_integral J b hb ψ]
  refine integral_congr_ae ?_
  filter_upwards [stateWaveRep_ae_eq J b hb ψ] with q hq
  rw [hq]

instance stateMeasure_isFiniteMeasure (ψ : FockSpace ℌ) :
    IsFiniteMeasure (stateMeasure J b hb ψ) :=
  ⟨by rw [stateMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

lemma stateMeasure_isProbabilityMeasure {ψ : FockSpace ℌ} (hψ : ‖ψ‖ = 1) :
    IsProbabilityMeasure (stateMeasure J b hb ψ) :=
  ⟨by rw [stateMeasure_univ, hψ, one_pow, ENNReal.ofReal_one]⟩

/-- Exact Born-integral identity for ANY real-valued function `g : QSpace ι → ℝ`. -/
theorem integral_stateMeasure_eq (ψ : FockSpace ℌ) (g : QSpace ι → ℝ) :
    ∫ q, g q ∂stateMeasure J b hb ψ =
      ∫ q, g q * ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2 ∂qMeasure ι := by
  rw [stateMeasure,
    integral_withDensity_eq_integral_toReal_smul (measurable_stateDensity J b hb ψ)
      (Eventually.of_forall (stateDensity_lt_top J b hb ψ))]
  refine integral_congr_ae ?_
  filter_upwards [stateWaveRep_ae_eq J b hb ψ] with q hq
  rw [stateDensity_toReal, smul_eq_mul, hq, mul_comm]

/-- Integrability criterion with respect to `stateMeasure J b hb ψ`. -/
lemma integrable_stateMeasure_of_mul (ψ : FockSpace ℌ) {g : QSpace ι → ℝ}
    (hg_m : AEStronglyMeasurable g (qMeasure ι))
    (hg_int : Integrable (fun q => g q * ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2) (qMeasure ι)) :
    Integrable g (stateMeasure J b hb ψ) := by
  refine ⟨hg_m.mono_ac (withDensity_absolutelyContinuous (qMeasure ι) (stateDensity J b hb ψ)), ?_⟩
  rw [HasFiniteIntegral, stateMeasure,
    lintegral_withDensity_eq_lintegral_mul₀ (measurable_stateDensity J b hb ψ).aemeasurable
      hg_m.enorm]
  have hfin : ∫⁻ q, ‖g q * ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2‖ₑ ∂qMeasure ι < ⊤ :=
    hg_int.hasFiniteIntegral
  refine lt_of_le_of_lt (le_of_eq ?_) hfin
  refine lintegral_congr_ae ?_
  filter_upwards [stateWaveRep_ae_eq J b hb ψ] with q hq
  unfold stateDensity
  rw [hq, enorm_mul, Real.enorm_eq_ofReal (sq_nonneg _), mul_comm]
  rfl

/-- Every bounded real `L^∞` symbol is integrable with respect to `stateMeasure J b hb ψ`. -/
lemma integrable_stateMeasure_of_memLp_top (ψ : FockSpace ℌ) {g : QSpace ι → ℝ}
    (hg : MemLp (fun q => (g q : ℂ)) ⊤ (qMeasure ι)) :
    Integrable g (stateMeasure J b hb ψ) := by
  have hg_m : AEStronglyMeasurable g (qMeasure ι) := by
    have h1 := Complex.reCLM.continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable
    exact h1.congr (Eventually.of_forall fun _ => rfl)
  set C : ℝ := ‖fockMulOp J b hb (fun q => (g q : ℂ)) hg‖
  have hbd : ∀ᵐ q ∂qMeasure ι, |g q| ≤ C := ae_abs_le_norm_fockMulOp J b hb hg
  refine integrable_stateMeasure_of_mul J b hb ψ hg_m ?_
  have hdom : Integrable (fun q => C * ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2) (qMeasure ι) :=
    (Lp.memLp (wisEquiv J b hb ψ)).norm.integrable_sq.const_mul C
  refine hdom.mono' (hg_m.mul ((Lp.aestronglyMeasurable (wisEquiv J b hb ψ)).norm.pow 2)) ?_
  filter_upwards [hbd] with q hq
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖)]
  exact mul_le_mul_of_nonneg_right hq (sq_nonneg _)

/-- Exact Born expectation of a bounded real Fock multiplier `fockMulOp g`:
`Re ⟪ψ, M_g ψ⟫ = ∫ g dP_ψ`. -/
theorem re_inner_fockMulOp_eq_integral_stateMeasure (ψ : FockSpace ℌ) {g : QSpace ι → ℝ}
    (hg : MemLp (fun q => (g q : ℂ)) ⊤ (qMeasure ι)) :
    (⟪ψ, fockMulOp J b hb (fun q => (g q : ℂ)) hg ψ⟫_ℂ).re =
      ∫ q, g q ∂stateMeasure J b hb ψ := by
  rw [integral_stateMeasure_eq J b hb ψ g, ← (wisEquiv J b hb).inner_map_map,
    wisEquiv_fockMulOp, L2.inner_def, ← Complex.reCLM_apply,
    (Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)).symm]
  refine integral_congr_ae ?_
  filter_upwards [qMulOp_coeFn (fun q => (g q : ℂ)) hg (wisEquiv J b hb ψ)] with q hq
  change (⟪(wisEquiv J b hb ψ : QSpace ι → ℂ) q,
    (qMulOp (fun q => (g q : ℂ)) hg (wisEquiv J b hb ψ) : QSpace ι → ℂ) q⟫_ℂ).re = _
  rw [hq, show (g q : ℂ) * (wisEquiv J b hb ψ : QSpace ι → ℂ) q =
      (g q : ℂ) • (wisEquiv J b hb ψ : QSpace ι → ℂ) q from rfl,
    inner_smul_right, Complex.re_ofReal_mul, ← RCLike.re_to_complex,
    ← norm_sq_eq_re_inner (𝕜 := ℂ)]

/-- Exact squared-norm Born identity for a bounded real Fock multiplier `fockMulOp g`:
`‖M_g ψ‖² = ∫ g² dP_ψ`. -/
theorem norm_fockMulOp_sq_eq_integral_stateMeasure (ψ : FockSpace ℌ) {g : QSpace ι → ℝ}
    (hg : MemLp (fun q => (g q : ℂ)) ⊤ (qMeasure ι)) :
    ‖fockMulOp J b hb (fun q => (g q : ℂ)) hg ψ‖ ^ 2 =
      ∫ q, (g q) ^ 2 ∂stateMeasure J b hb ψ := by
  rw [integral_stateMeasure_eq J b hb ψ (fun q => (g q) ^ 2),
    ← (wisEquiv J b hb).norm_map, wisEquiv_fockMulOp, norm_sq_eq_re_inner (𝕜 := ℂ),
    RCLike.re_to_complex, L2.inner_def, ← Complex.reCLM_apply,
    (Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)).symm]
  refine integral_congr_ae ?_
  filter_upwards [qMulOp_coeFn (fun q => (g q : ℂ)) hg (wisEquiv J b hb ψ)] with q hq
  change (⟪(qMulOp (fun q => (g q : ℂ)) hg (wisEquiv J b hb ψ) : QSpace ι → ℂ) q,
    (qMulOp (fun q => (g q : ℂ)) hg (wisEquiv J b hb ψ) : QSpace ι → ℂ) q⟫_ℂ).re = _
  rw [← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ), hq, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Exact Born probability formula `P_ψ(E) = ‖1_E ψ‖²` for any measurable event `E ⊆ QSpace ι`. -/
theorem stateMeasure_real_eq_norm_indicator_sq (ψ : FockSpace ℌ)
    {E : Set (QSpace ι)} (hE : MeasurableSet E) :
    (stateMeasure J b hb ψ).real E =
      ‖fockMulOp J b hb (E.indicator (fun _ => (1 : ℂ))) (memLp_top_indicator_one hE) ψ‖ ^ 2 := by
  let indR : QSpace ι → ℝ := E.indicator (fun _ => (1 : ℝ))
  have hmem : MemLp (fun q => (indR q : ℂ)) ⊤ (qMeasure ι) := by
    refine (memLp_top_indicator_one hE).ae_eq (Eventually.of_forall fun q => ?_)
    by_cases hq : q ∈ E <;> simp [indR, hq]
  have heq_op : fockMulOp J b hb (E.indicator (fun _ => (1 : ℂ))) (memLp_top_indicator_one hE) =
      fockMulOp J b hb (fun q => (indR q : ℂ)) hmem :=
    fockMulOp_congr_ae J b hb _ _ (Eventually.of_forall fun q => by by_cases hq : q ∈ E <;> simp [indR, hq])
  rw [heq_op, norm_fockMulOp_sq_eq_integral_stateMeasure J b hb ψ hmem]
  have hsq : (fun q => (indR q) ^ 2) = indR := by
    ext q; by_cases hq : q ∈ E <;> simp [indR, hq]
  rw [hsq, integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]

/-- Every `InClassC` multiplier's translation derivatives `D j` and carré du champ `Γ_G` possess
real-valued `L^∞` Q-space symbols. -/
lemma inClassC_exists_real_symbols {S : SelfAdjointOperator ℌ}
    {U : Fin 3 → ℝ → (FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ)}
    {X : FockSpace ℌ →L[ℂ] FockSpace ℌ}
    {G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ)}
    {D : Fin 3 → FockSpace ℌ →L[ℂ] FockSpace ℌ}
    (hX : InClassC J b hb S U X G D) :
    (∀ j : Fin 3, ∃ (d : QSpace ι → ℝ) (hd : MemLp (fun q => (d q : ℂ)) ⊤ (qMeasure ι)),
      D j = fockMulOp J b hb (fun q => (d q : ℂ)) hd) ∧
    (∃ (γ : QSpace ι → ℝ) (hγ : MemLp (fun q => (γ q : ℂ)) ⊤ (qMeasure ι)),
      carreDuChamp G = fockMulOp J b hb (fun q => (γ q : ℂ)) hγ ∧
        ∀ᵐ q ∂qMeasure ι, 0 ≤ γ q) := by
  constructor
  · intro j
    have hD_alg : InFieldAlgebra J b hb (D j) :=
      (hX.trans_deriv j).mem_inFieldAlgebra J b hb hX.malliavin.mem_alg (hX.trans_alg j)
    have hD_sa : (D j).adjoint = D j :=
      (hX.trans_deriv j).isSelfAdjoint hX.malliavin.selfAdj
    exact exists_real_symbol_of_inFieldAlgebra_selfAdjoint J b hb hD_alg hD_sa
  · have hΓ_alg : InFieldAlgebra J b hb (carreDuChamp G) :=
      hX.malliavin.carreDuChamp_mem_inFieldAlgebra J b hb
    have hΓ_sa : (carreDuChamp G).adjoint = carreDuChamp G := carreDuChamp_isSelfAdjoint G
    obtain ⟨γ, hγ, hEq⟩ := exists_real_symbol_of_inFieldAlgebra_selfAdjoint J b hb hΓ_alg hΓ_sa
    refine ⟨γ, hγ, hEq, ?_⟩
    have hnn := ae_real_nonneg_of_qMulOp_nonneg hγ
      (fun u v => by
        rw [← (wisEquiv J b hb).symm.inner_map_map, ← (wisEquiv J b hb).symm.inner_map_map]
        have h1 : (wisEquiv J b hb).symm (qMulOp (fun q => (γ q : ℂ)) hγ u) =
            carreDuChamp G ((wisEquiv J b hb).symm u) := by
          rw [hEq]; simp [fockMulOp]
        have h2 : (wisEquiv J b hb).symm (qMulOp (fun q => (γ q : ℂ)) hγ v) =
            carreDuChamp G ((wisEquiv J b hb).symm v) := by
          rw [hEq]; simp [fockMulOp]
        rw [h1, h2, ← ContinuousLinearMap.adjoint_inner_right, hΓ_sa])
      (fun u => by
        rw [← (wisEquiv J b hb).symm.inner_map_map]
        have h2 : (wisEquiv J b hb).symm (qMulOp (fun q => (γ q : ℂ)) hγ u) =
            carreDuChamp G ((wisEquiv J b hb).symm u) := by
          rw [hEq]; simp [fockMulOp]
        rw [h2]
        exact carreDuChamp_nonneg G _)
    filter_upwards [hnn] with q hq
    simpa using hq.2

end BornMeasure

/-! ### 2. Concrete Lemma 7.2 (`lem:consumer`) for `InClassC` Boost Estimators -/

section ConcreteConsumer

variable {ι ℌ : Type*}
variable [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
variable (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)

/-- **Paper II, Lemma 7.2 (`lem:consumer`) exact quadratic expansion for `X ∈ 𝒞`**:
for any `X = fockMulOp f ∈ 𝒞` with gradient `G` and translation derivatives `D j`, and any
`ψ ∈ D(a_S) ∩ ⋂_j D(V_j)`, the phase-boosted state `U_p ψ = e^{i p X} ψ` stays in
`D(a_S) ∩ ⋂_j D(V_j)` and satisfies
`q_{p e_z}[U_p ψ] = q_0[ψ] + p c₁(ψ) + (p² / 2) (c ∑_j ‖(D_j - δ_{j,2}) ψ‖² + Re ⟪ψ, Γ_G ψ⟫)`. -/
theorem lem_consumer_inClassC_expansion {S : SelfAdjointOperator ℌ}
    {U : Fin 3 → ℝ → (FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ)}
    {V : Fin 3 → FockSpace ℌ →ₗ.[ℂ] FockSpace ℌ}
    {f : QSpace ι → ℝ} (hf : MemLp (fun q => (f q : ℂ)) ⊤ (qMeasure ι))
    {G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ)}
    {D : Fin 3 → FockSpace ℌ →L[ℂ] FockSpace ℌ}
    (hX : InClassC J b hb S U (fockMulOp J b hb (fun q => (f q : ℂ)) hf) G D)
    (hV_shift : ∀ (p : ℝ) (j : Fin 3) (φ : (V j).domain),
      ∃ hmem : phaseMulOp J b hb f hf p φ.1 ∈ (V j).domain,
        V j ⟨phaseMulOp J b hb f hf p φ.1, hmem⟩ =
          phaseMulOp J b hb f hf p (V j φ + (p : ℂ) • D j φ.1))
    (c : ℝ) {ψ : FockSpace ℌ}
    (hψ_S : ψ ∈ (weightedAnnihilate S).domain) (hψ_V : ∀ j : Fin 3, ψ ∈ (V j).domain) (p : ℝ) :
    let hS := (lem_phase_mult_i J b hb hf hX p ⟨ψ, hψ_S⟩).1
    let hV := fun j => (hV_shift p j ⟨ψ, hψ_V j⟩).1
    let d : Fin 3 → FockSpace ℌ := fun j => D j ψ - ((stdBasis 2 j : ℝ) : ℂ) • ψ
    (c / 2) * (∑ j : Fin 3,
        ‖V j ⟨phaseMulOp J b hb f hf p ψ, hV j⟩ -
          (((p • stdBasis 2) j : ℝ) : ℂ) • phaseMulOp J b hb f hf p ψ‖ ^ 2) +
        ‖weightedAnnihilate S ⟨phaseMulOp J b hb f hf p ψ, hS⟩‖ ^ 2 =
      ((c / 2) * (∑ j : Fin 3, ‖V j ⟨ψ, hψ_V j⟩‖ ^ 2) +
        ‖weightedAnnihilate S ⟨ψ, hψ_S⟩‖ ^ 2) +
      p * (c * (∑ j : Fin 3, (⟪V j ⟨ψ, hψ_V j⟩, d j⟫_ℂ).re) -
        2 * (⟪weightedAnnihilate S ⟨ψ, hψ_S⟩, G ψ⟫_ℂ).im) +
      (p ^ 2 / 2) * (c * (∑ j : Fin 3, ‖d j‖ ^ 2) + (⟪ψ, carreDuChamp G ψ⟫_ℂ).re) := by
  intro hS hV d
  have hpm := lem_phase_mult_iii J b hb hf hX p (hV_shift p) c (fun j => stdBasis 2 j) hψ_S hψ_V
  have hcoord : ∀ j : Fin 3, ((p • stdBasis 2) j : ℝ) = p * stdBasis 2 j := fun j => by
    simp [PiLp.smul_apply]
  simp_rw [hcoord]
  rw [hpm, phase_boost_form_expansion (fun j => V j ⟨ψ, hψ_V j⟩) d
    (weightedAnnihilate S ⟨ψ, hψ_S⟩) (G ψ) p]
  have hG : 2 * ‖G ψ‖ ^ 2 = (⟪ψ, carreDuChamp G ψ⟫_ℂ).re := by
    have h1 := norm_sq_eq_half_re_inner_carreDuChamp G ψ
    linarith
  rw [hG]

/-- Exact Born-expectation formula for the curvature coefficient of `lem_consumer_inClassC_expansion`
in terms of real symbols `d_j` for `D_j` and `γ_X` for `Γ_G`. -/
theorem lem_consumer_inClassC_quad_eq_integral
    {G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ)}
    {D : Fin 3 → FockSpace ℌ →L[ℂ] FockSpace ℌ}
    {d : Fin 3 → QSpace ι → ℝ} (hd : ∀ j, MemLp (fun q => (d j q : ℂ)) ⊤ (qMeasure ι))
    (hD : ∀ j, D j = fockMulOp J b hb (fun q => (d j q : ℂ)) (hd j))
    {γ : QSpace ι → ℝ} (hγ : MemLp (fun q => (γ q : ℂ)) ⊤ (qMeasure ι))
    (hΓ : carreDuChamp G = fockMulOp J b hb (fun q => (γ q : ℂ)) hγ)
    (c : ℝ) (ψ : FockSpace ℌ) :
    c * (∑ j : Fin 3, ‖D j ψ - ((stdBasis 2 j : ℝ) : ℂ) • ψ‖ ^ 2) +
        (⟪ψ, carreDuChamp G ψ⟫_ℂ).re =
      ∫ q, (c * (∑ j : Fin 3, (d j q - stdBasis 2 j) ^ 2) + γ q) ∂stateMeasure J b hb ψ := by
  have hsub_mem : ∀ j : Fin 3,
      MemLp (fun q => ((d j q - stdBasis 2 j : ℝ) : ℂ)) ⊤ (qMeasure ι) := fun j => by
    refine ((hd j).sub (memLp_const ((stdBasis 2 j : ℝ) : ℂ))).ae_eq
      (Eventually.of_forall fun q => by simp)
  have hsub_norm : ∀ j : Fin 3,
      ‖D j ψ - ((stdBasis 2 j : ℝ) : ℂ) • ψ‖ ^ 2 =
        ∫ q, (d j q - stdBasis 2 j) ^ 2 ∂stateMeasure J b hb ψ := fun j => by
    have heq : D j ψ - ((stdBasis 2 j : ℝ) : ℂ) • ψ =
        fockMulOp J b hb (fun q => ((d j q - stdBasis 2 j : ℝ) : ℂ)) (hsub_mem j) ψ := by
      have h1 : fockMulOp J b hb (fun q => ((d j q - stdBasis 2 j : ℝ) : ℂ)) (hsub_mem j) =
          D j - ((stdBasis 2 j : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (FockSpace ℌ) := by
        rw [hD j, ← fockMulOp_one J b hb, ← fockMulOp_smul, ← fockMulOp_sub]
        exact fockMulOp_congr_ae J b hb _ _ (Eventually.of_forall fun q => by simp)
      rw [h1]; rfl
    rw [heq, norm_fockMulOp_sq_eq_integral_stateMeasure J b hb ψ (hsub_mem j)]
  have hsq_int : ∀ j : Fin 3,
      Integrable (fun q => (d j q - stdBasis 2 j) ^ 2) (stateMeasure J b hb ψ) := fun j => by
    have hsq_mem : MemLp (fun q => (((d j q - stdBasis 2 j) ^ 2 : ℝ) : ℂ)) ⊤ (qMeasure ι) := by
      refine (memLp_top_mul (hsub_mem j) (hsub_mem j)).ae_eq (Eventually.of_forall fun q => by
        push_cast; ring)
    exact integrable_stateMeasure_of_memLp_top J b hb ψ hsq_mem
  have hγ_int : Integrable γ (stateMeasure J b hb ψ) :=
    integrable_stateMeasure_of_memLp_top J b hb ψ hγ
  simp_rw [hsub_norm]
  rw [hΓ, re_inner_fockMulOp_eq_integral_stateMeasure J b hb ψ hγ,
    ← integral_finsetSum Finset.univ (fun j _ => hsq_int j),
    ← integral_const_mul,
    ← integral_add ((integrable_finsetSum Finset.univ fun j _ => hsq_int j).const_mul c) hγ_int]

/-- **Paper II, Lemma 7.2 (`lem:consumer`) for `InClassC` with approximate ground-state sequence**:
given `X = fockMulOp f ∈ 𝒞`, a fiber ground-state energy `E : Vec3 → ℝ` satisfying diamagnetic
`E(p e_z) ≥ E(0)` and the variational upper bound `E(p e_z) ≤ q_{p e_z}[U_p ψ]` on `D(a_S) ∩ ⋂_j D(V_j)`,
if for every `δ > 0` there is an approximate ground state `ψ ∈ D(a_S) ∩ ⋂_j D(V_j)` with
`q_0[ψ] ≤ E(0) + δ` and curvature `c ∑_j ‖(D_j - δ_{j,2}) ψ‖² + Re ⟪ψ, Γ_G ψ⟫ ≤ B_* + δ`,
then with ZERO loss:
`∀ p, E(p e_z) - E(0) ≤ (p² / 2) B_*` AND `ENNReal.ofReal c / ENNReal.ofReal B_* ≤ hLsOf E (1/c)`. -/
theorem lem_consumer_inClassC_approx {S : SelfAdjointOperator ℌ}
    {U : Fin 3 → ℝ → (FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ)}
    {V : Fin 3 → FockSpace ℌ →ₗ.[ℂ] FockSpace ℌ}
    {f : QSpace ι → ℝ} (hf : MemLp (fun q => (f q : ℂ)) ⊤ (qMeasure ι))
    {G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ)}
    {D : Fin 3 → FockSpace ℌ →L[ℂ] FockSpace ℌ}
    (hX : InClassC J b hb S U (fockMulOp J b hb (fun q => (f q : ℂ)) hf) G D)
    (hV_shift : ∀ (p : ℝ) (j : Fin 3) (φ : (V j).domain),
      ∃ hmem : phaseMulOp J b hb f hf p φ.1 ∈ (V j).domain,
        V j ⟨phaseMulOp J b hb f hf p φ.1, hmem⟩ =
          phaseMulOp J b hb f hf p (V j φ + (p : ℂ) • D j φ.1))
    {E : Vec3 → ℝ} {c B_star : ℝ} (hc : 0 < c) (hBstar : 0 ≤ B_star)
    (hdiam : ∀ p : ℝ, E 0 ≤ E (p • stdBasis 2))
    (hvar : ∀ (p : ℝ) (φ : FockSpace ℌ)
      (hφ_S : φ ∈ (weightedAnnihilate S).domain) (hφ_V : ∀ j : Fin 3, φ ∈ (V j).domain),
      ‖φ‖ = 1 →
      E (p • stdBasis 2) ≤
        (c / 2) * (∑ j : Fin 3, ‖V j ⟨φ, hφ_V j⟩ - (((p • stdBasis 2) j : ℝ) : ℂ) • φ‖ ^ 2) +
          ‖weightedAnnihilate S ⟨φ, hφ_S⟩‖ ^ 2)
    (happrox : ∀ δ : ℝ, 0 < δ →
      ∃ (ψ : FockSpace ℌ) (hψ_S : ψ ∈ (weightedAnnihilate S).domain)
        (hψ_V : ∀ j : Fin 3, ψ ∈ (V j).domain),
        ‖ψ‖ = 1 ∧
        (c / 2) * (∑ j : Fin 3, ‖V j ⟨ψ, hψ_V j⟩‖ ^ 2) + ‖weightedAnnihilate S ⟨ψ, hψ_S⟩‖ ^ 2 ≤
          E 0 + δ ∧
        c * (∑ j : Fin 3, ‖D j ψ - ((stdBasis 2 j : ℝ) : ℂ) • ψ‖ ^ 2) +
          (⟪ψ, carreDuChamp G ψ⟫_ℂ).re ≤ B_star + δ) :
    (∀ p : ℝ, E (p • stdBasis 2) - E 0 ≤ p ^ 2 / 2 * B_star) ∧
    ENNReal.ofReal c / hLsOf E (1 / c) ≤ ENNReal.ofReal B_star ∧
    ENNReal.ofReal c / ENNReal.ofReal B_star ≤ hLsOf E (1 / c) := by
  refine lem_consumer_approx_seq hc hBstar hdiam fun δ hδ => ?_
  obtain ⟨ψ, hψ_S, hψ_V, hψ_norm, hq0_le, hB_le⟩ := happrox δ hδ
  let q0 : ℝ := (c / 2) * (∑ j : Fin 3, ‖V j ⟨ψ, hψ_V j⟩‖ ^ 2) +
    ‖weightedAnnihilate S ⟨ψ, hψ_S⟩‖ ^ 2
  let d : Fin 3 → FockSpace ℌ := fun j => D j ψ - ((stdBasis 2 j : ℝ) : ℂ) • ψ
  let c₁ : ℝ := c * (∑ j : Fin 3, (⟪V j ⟨ψ, hψ_V j⟩, d j⟫_ℂ).re) -
    2 * (⟪weightedAnnihilate S ⟨ψ, hψ_S⟩, G ψ⟫_ℂ).im
  let B : ℝ := c * (∑ j : Fin 3, ‖d j‖ ^ 2) + (⟪ψ, carreDuChamp G ψ⟫_ℂ).re
  have hq0_ge : E 0 ≤ q0 := by
    have h0 := hvar 0 ψ hψ_S hψ_V hψ_norm
    simpa [q0] using h0
  have hq0_le' : q0 ≤ E 0 + δ := hq0_le
  have hB_nn : 0 ≤ B :=
    add_nonneg (mul_nonneg hc.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (carreDuChamp_nonneg G ψ)
  refine ⟨q0 - E 0, c₁, B, sub_nonneg.2 hq0_ge, by linarith [hq0_le'], hB_nn, hB_le, fun p => ?_⟩
  have hUp_norm : ‖phaseMulOp J b hb f hf p ψ‖ = 1 := by
    rw [(phaseMulOp J b hb f hf p).norm_map, hψ_norm]
  have hv := hvar p (phaseMulOp J b hb f hf p ψ)
    (lem_phase_mult_i J b hb hf hX p ⟨ψ, hψ_S⟩).1
    (fun j => (hV_shift p j ⟨ψ, hψ_V j⟩).1) hUp_norm
  have hexp := lem_consumer_inClassC_expansion J b hb hf hX hV_shift c hψ_S hψ_V p
  dsimp only [q0, c₁, B, d] at hexp ⊢
  linarith

/-- **Paper II, Lemma 7.2 (`lem:consumer`) for `InClassC` with an exact ground state `ψ₀`**:
immediate specialization of `lem_consumer_inClassC_approx`. -/
theorem lem_consumer_inClassC_exact {S : SelfAdjointOperator ℌ}
    {U : Fin 3 → ℝ → (FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ)}
    {V : Fin 3 → FockSpace ℌ →ₗ.[ℂ] FockSpace ℌ}
    {f : QSpace ι → ℝ} (hf : MemLp (fun q => (f q : ℂ)) ⊤ (qMeasure ι))
    {G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ)}
    {D : Fin 3 → FockSpace ℌ →L[ℂ] FockSpace ℌ}
    (hX : InClassC J b hb S U (fockMulOp J b hb (fun q => (f q : ℂ)) hf) G D)
    (hV_shift : ∀ (p : ℝ) (j : Fin 3) (φ : (V j).domain),
      ∃ hmem : phaseMulOp J b hb f hf p φ.1 ∈ (V j).domain,
        V j ⟨phaseMulOp J b hb f hf p φ.1, hmem⟩ =
          phaseMulOp J b hb f hf p (V j φ + (p : ℂ) • D j φ.1))
    {E : Vec3 → ℝ} {c : ℝ} (hc : 0 < c)
    (hdiam : ∀ p : ℝ, E 0 ≤ E (p • stdBasis 2))
    (hvar : ∀ (p : ℝ) (φ : FockSpace ℌ)
      (hφ_S : φ ∈ (weightedAnnihilate S).domain) (hφ_V : ∀ j : Fin 3, φ ∈ (V j).domain),
      ‖φ‖ = 1 →
      E (p • stdBasis 2) ≤
        (c / 2) * (∑ j : Fin 3, ‖V j ⟨φ, hφ_V j⟩ - (((p • stdBasis 2) j : ℝ) : ℂ) • φ‖ ^ 2) +
          ‖weightedAnnihilate S ⟨φ, hφ_S⟩‖ ^ 2)
    {ψ₀ : FockSpace ℌ} (hψ_S : ψ₀ ∈ (weightedAnnihilate S).domain)
    (hψ_V : ∀ j : Fin 3, ψ₀ ∈ (V j).domain) (hψ_norm : ‖ψ₀‖ = 1)
    (hgs : (c / 2) * (∑ j : Fin 3, ‖V j ⟨ψ₀, hψ_V j⟩‖ ^ 2) +
      ‖weightedAnnihilate S ⟨ψ₀, hψ_S⟩‖ ^ 2 = E 0) :
    let B := c * (∑ j : Fin 3, ‖D j ψ₀ - ((stdBasis 2 j : ℝ) : ℂ) • ψ₀‖ ^ 2) +
      (⟪ψ₀, carreDuChamp G ψ₀⟫_ℂ).re
    (∀ p : ℝ, E (p • stdBasis 2) - E 0 ≤ p ^ 2 / 2 * B) ∧
    ENNReal.ofReal c / hLsOf E (1 / c) ≤ ENNReal.ofReal B ∧
    ENNReal.ofReal c / ENNReal.ofReal B ≤ hLsOf E (1 / c) := by
  intro B
  have hB_nn : 0 ≤ B :=
    add_nonneg (mul_nonneg hc.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (carreDuChamp_nonneg G ψ₀)
  exact lem_consumer_inClassC_approx J b hb hf hX hV_shift hc hB_nn hdiam hvar fun δ hδ =>
    ⟨ψ₀, hψ_S, hψ_V, hψ_norm, by linarith, by linarith⟩

end ConcreteConsumer

/-! ### 3. Concrete Eq. (7.3) (`eq:agmonmetric`), Lemma 7.4 (`lem:agmon`), and Corollary 7.5 -/

section ConcreteAgmon

variable {ι ℌ : Type*}
variable [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
variable (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)

/-- **Paper II, Eq. (7.3) (`eq:agmonmetric`) & double-commutator identity for `e^f` (`f ∈ 𝒞`)**:
for any bounded real `f` with `fockMulOp f ∈ 𝒞` (gradient `G`, translation derivatives `D j`),
the exponential weight `X = fockMulOp (exp ∘ f)` belongs to `𝒞`, preserves `D(a_S) ∩ ⋂_j D(V_j)`,
and satisfies
`q_0[e^f ψ] = Re q_0(e^{2f} ψ, ψ) + (1 / 2) * (c ∑_j ‖e^f (D_j ψ)‖² + Re ⟪ψ, e^{2f} Γ_G ψ⟫)`. -/
theorem exp_inClassC_double_commutator {S : SelfAdjointOperator ℌ}
    {U : Fin 3 → ℝ → (FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ)}
    {V : Fin 3 → FockSpace ℌ →ₗ.[ℂ] FockSpace ℌ}
    {f : QSpace ι → ℝ} (hf : MemLp (fun q => (f q : ℂ)) ⊤ (qMeasure ι))
    {G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ)}
    {D : Fin 3 → FockSpace ℌ →L[ℂ] FockSpace ℌ}
    (hX : InClassC J b hb S U (fockMulOp J b hb (fun q => (f q : ℂ)) hf) G D)
    (hV_comm : ∀ (j : Fin 3) (φ : (V j).domain),
      let X_exp := fockMulOp J b hb (fun q => (Real.exp (f q) : ℂ))
        (memLp_top_comp_real hf Real.continuous_exp)
      ∃ hmem : X_exp φ.1 ∈ (V j).domain,
        V j ⟨X_exp φ.1, hmem⟩ = X_exp (V j φ) - Complex.I • X_exp (D j φ.1))
    (c : ℝ) {ψ : FockSpace ℌ}
    (hψ_S : ψ ∈ (weightedAnnihilate S).domain) (hψ_V : ∀ j : Fin 3, ψ ∈ (V j).domain) :
    let X_exp := fockMulOp J b hb (fun q => (Real.exp (f q) : ℂ))
      (memLp_top_comp_real hf Real.continuous_exp)
    let hX_exp := exp_mem_inClassC J b hb hf hX
    let h1_S := (hX_exp.malliavin.weightedAnnihilate_apply J b hb ⟨ψ, hψ_S⟩).1
    let h2_S := (hX_exp.malliavin.weightedAnnihilate_sq_apply J b hb ⟨ψ, hψ_S⟩).1
    let h1_V := fun j => (hV_comm j ⟨ψ, hψ_V j⟩).1
    let h2_V : ∀ j : Fin 3, (X_exp.comp X_exp) ψ ∈ (V j).domain :=
      fun j => (hV_comm j ⟨X_exp ψ, h1_V j⟩).1
    ((c / 2) * ∑ j : Fin 3, ‖V j ⟨X_exp ψ, h1_V j⟩‖ ^ 2 +
        ‖weightedAnnihilate S ⟨X_exp ψ, h1_S⟩‖ ^ 2) =
      ((c / 2) * ∑ j : Fin 3, (⟪V j ⟨(X_exp.comp X_exp) ψ, h2_V j⟩, V j ⟨ψ, hψ_V j⟩⟫_ℂ).re +
        (⟪weightedAnnihilate S ⟨(X_exp.comp X_exp) ψ, h2_S⟩,
          weightedAnnihilate S ⟨ψ, hψ_S⟩⟫_ℂ).re) +
      (1 / 2 : ℝ) * (c * ∑ j : Fin 3, ‖X_exp (D j ψ)‖ ^ 2 +
        (⟪ψ, (X_exp.comp X_exp) (carreDuChamp G ψ)⟫_ℂ).re) := by
  intro X_exp hX_exp h1_S h2_S h1_V h2_V
  have hX_sa : X_exp.adjoint = X_exp :=
    fockMulOp_isSelfAdjoint_of_real J b hb _ (Eventually.of_forall fun _ => Complex.ofReal_im _)
  have hXD_comm : ∀ j : Fin 3, X_exp.comp (X_exp.comp (D j)) = (X_exp.comp (D j)).comp X_exp := by
    intro j
    have hD_alg : InFieldAlgebra J b hb (D j) :=
      (hX.trans_deriv j).mem_inFieldAlgebra J b hb hX.malliavin.mem_alg (hX.trans_alg j)
    obtain ⟨g, hg, hEq⟩ := hD_alg
    have hc : X_exp.comp (D j) = (D j).comp X_exp := by
      rw [hEq]; exact fockMulOp_comm J b hb _ hg
    ext1 φ; simp only [ContinuousLinearMap.comp_apply]
    have h1 := congrArg (fun L => L φ) hc
    simp only [ContinuousLinearMap.comp_apply] at h1
    rw [h1]
  have hX_comm_Γ : X_exp.comp (carreDuChamp G) = (carreDuChamp G).comp X_exp := by
    obtain ⟨g, hg, hEq⟩ := hX.malliavin.carreDuChamp_mem_inFieldAlgebra J b hb
    rw [hEq]; exact fockMulOp_comm J b hb _ hg
  have hΓ_exp : carreDuChamp ((HilbertTensor.lTensor ℌ X_exp).comp G) =
      (X_exp.comp X_exp).comp (carreDuChamp G) :=
    carreDuChamp_lTensor_mul hX_sa (hX.malliavin.comm_mul J b hb ⟨_, _, rfl⟩) hX_comm_Γ
  have hmult := lem_multiplier_iii J b hb hX_exp.malliavin hXD_comm hV_comm c hψ_S hψ_V
  rw [hΓ_exp] at hmult
  exact hmult

/-- Exact Born-measure Agmon integral inequality for `f ∈ 𝒞` and any normalized approximate
ground state `ψ` (`‖ψ‖ = 1`, residual `r = H ψ - E ψ`):
from `q_0[e^f ψ] ≥ ∫ e^{2f} (V - c₀) dP_ψ` and `Re q_0(e^{2f} ψ, ψ) = Re ⟪e^{2f} ψ, E ψ + r⟫`,
deduce `∫ e^{2f} (V - c₀ - E - (1/2) G_Ag) dP_ψ ≤ e^{2 F_max} ‖r‖`, where
`G_Ag q = c ∑_j (d j q)² + γ q`. -/
theorem agmon_exp_inClassC_form_bound {S : SelfAdjointOperator ℌ}
    {U : Fin 3 → ℝ → (FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ)}
    {V : Fin 3 → FockSpace ℌ →ₗ.[ℂ] FockSpace ℌ}
    {f : QSpace ι → ℝ} (hf : MemLp (fun q => (f q : ℂ)) ⊤ (qMeasure ι))
    {G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ)}
    {D : Fin 3 → FockSpace ℌ →L[ℂ] FockSpace ℌ}
    (hX : InClassC J b hb S U (fockMulOp J b hb (fun q => (f q : ℂ)) hf) G D)
    (hV_comm : ∀ (j : Fin 3) (φ : (V j).domain),
      let X_exp := fockMulOp J b hb (fun q => (Real.exp (f q) : ℂ))
        (memLp_top_comp_real hf Real.continuous_exp)
      ∃ hmem : X_exp φ.1 ∈ (V j).domain,
        V j ⟨X_exp φ.1, hmem⟩ = X_exp (V j φ) - Complex.I • X_exp (D j φ.1))
    {d : Fin 3 → QSpace ι → ℝ} (hd : ∀ j, MemLp (fun q => (d j q : ℂ)) ⊤ (qMeasure ι))
    (hD : ∀ j, D j = fockMulOp J b hb (fun q => (d j q : ℂ)) (hd j))
    {γ : QSpace ι → ℝ} (hγ : MemLp (fun q => (γ q : ℂ)) ⊤ (qMeasure ι))
    (hΓ : carreDuChamp G = fockMulOp J b hb (fun q => (γ q : ℂ)) hγ)
    {c E c₀ F_max : ℝ} (hf_le : ∀ q, f q ≤ F_max)
    {ψ r : FockSpace ℌ} (hψ_norm : ‖ψ‖ = 1)
    (hψ_S : ψ ∈ (weightedAnnihilate S).domain) (hψ_V : ∀ j : Fin 3, ψ ∈ (V j).domain)
    (hH_res :
      let X_exp := fockMulOp J b hb (fun q => (Real.exp (f q) : ℂ))
        (memLp_top_comp_real hf Real.continuous_exp)
      let hX_exp := exp_mem_inClassC J b hb hf hX
      let h2_S := (hX_exp.malliavin.weightedAnnihilate_sq_apply J b hb ⟨ψ, hψ_S⟩).1
      let h1_V := fun j => (hV_comm j ⟨ψ, hψ_V j⟩).1
      let h2_V : ∀ j : Fin 3, (X_exp.comp X_exp) ψ ∈ (V j).domain :=
        fun j => (hV_comm j ⟨X_exp ψ, h1_V j⟩).1
      (c / 2) * ∑ j : Fin 3, (⟪V j ⟨(X_exp.comp X_exp) ψ, h2_V j⟩, V j ⟨ψ, hψ_V j⟩⟫_ℂ).re +
        (⟪weightedAnnihilate S ⟨(X_exp.comp X_exp) ψ, h2_S⟩,
          weightedAnnihilate S ⟨ψ, hψ_S⟩⟫_ℂ).re =
      (⟪(X_exp.comp X_exp) ψ, (E : ℂ) • ψ + r⟫_ℂ).re)
    {V_sym : QSpace ι → ℝ}
    (hInt_V : Integrable (fun q => Real.exp (2 * f q) * (V_sym q - c₀)) (stateMeasure J b hb ψ))
    (hV_lower :
      let X_exp := fockMulOp J b hb (fun q => (Real.exp (f q) : ℂ))
        (memLp_top_comp_real hf Real.continuous_exp)
      let hX_exp := exp_mem_inClassC J b hb hf hX
      let h1_S := (hX_exp.malliavin.weightedAnnihilate_apply J b hb ⟨ψ, hψ_S⟩).1
      let h1_V := fun j => (hV_comm j ⟨ψ, hψ_V j⟩).1
      ∫ q, Real.exp (2 * f q) * (V_sym q - c₀) ∂stateMeasure J b hb ψ ≤
        (c / 2) * ∑ j : Fin 3, ‖V j ⟨X_exp ψ, h1_V j⟩‖ ^ 2 +
          ‖weightedAnnihilate S ⟨X_exp ψ, h1_S⟩‖ ^ 2) :
    let G_Ag : QSpace ι → ℝ := fun q => c * (∑ j : Fin 3, (d j q) ^ 2) + γ q
    Integrable (fun q => Real.exp (2 * f q) * (V_sym q - c₀ - E - (1 / 2) * G_Ag q))
      (stateMeasure J b hb ψ) ∧
    ∫ q, Real.exp (2 * f q) * (V_sym q - c₀ - E - (1 / 2) * G_Ag q) ∂stateMeasure J b hb ψ ≤
      Real.exp (2 * F_max) * ‖r‖ := by
  intro G_Ag
  set X_exp := fockMulOp J b hb (fun q => (Real.exp (f q) : ℂ))
    (memLp_top_comp_real hf Real.continuous_exp)
  have hX_sa : X_exp.adjoint = X_exp :=
    fockMulOp_isSelfAdjoint_of_real J b hb _ (Eventually.of_forall fun _ => Complex.ofReal_im _)
  have hexp2_mem : MemLp (fun q => (Real.exp (2 * f q) : ℂ)) ⊤ (qMeasure ι) := by
    refine (memLp_top_mul (memLp_top_comp_real hf Real.continuous_exp)
      (memLp_top_comp_real hf Real.continuous_exp)).ae_eq (Eventually.of_forall fun q => ?_)
    dsimp only; rw [← Complex.ofReal_mul, ← Real.exp_add, two_mul]
  have hX2_eq : X_exp.comp X_exp = fockMulOp J b hb (fun q => (Real.exp (2 * f q) : ℂ)) hexp2_mem := by
    rw [← fockMulOp_mul]
    exact fockMulOp_congr_ae J b hb _ _ (Eventually.of_forall fun q => by
      dsimp only; rw [← Complex.ofReal_mul, ← Real.exp_add, two_mul])
  have hX2_norm : ‖(X_exp.comp X_exp) ψ‖ ≤ Real.exp (2 * F_max) * ‖ψ‖ := by
    rw [hX2_eq]
    have hbd : ‖fockMulOp J b hb (fun q => (Real.exp (2 * f q) : ℂ)) hexp2_mem‖ ≤
        Real.exp (2 * F_max) :=
      norm_fockMulOp_le_of_ae_bound J b hb hexp2_mem (Real.exp_pos _).le
        (Eventually.of_forall fun q => by
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.2 (by linarith [hf_le q]))
    exact (ContinuousLinearMap.le_opNorm _ ψ).trans
      (mul_le_mul_of_nonneg_right hbd (norm_nonneg ψ))
  have hX2_inner : (⟪(X_exp.comp X_exp) ψ, (E : ℂ) • ψ⟫_ℂ).re = E * ‖X_exp ψ‖ ^ 2 := by
    rw [inner_smul_right, Complex.re_ofReal_mul, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_right, hX_sa, ← RCLike.re_to_complex,
      ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hdouble := exp_inClassC_double_commutator J b hb hf hX hV_comm c hψ_S hψ_V
  dsimp only at hdouble hH_res hV_lower
  rw [hH_res] at hdouble
  -- Rewrite `‖X_exp ψ‖²` and `c ∑ ‖X_exp (D j ψ)‖² + Re ⟪ψ, X_exp² Γ ψ⟫` as Born integrals
  have hX_norm_int : ‖X_exp ψ‖ ^ 2 = ∫ q, Real.exp (2 * f q) ∂stateMeasure J b hb ψ := by
    rw [norm_fockMulOp_sq_eq_integral_stateMeasure J b hb ψ (memLp_top_comp_real hf Real.continuous_exp)]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only; rw [sq, ← Real.exp_add, two_mul]
  have hXD_mem : ∀ j : Fin 3,
      MemLp (fun q => ((Real.exp (f q) * d j q : ℝ) : ℂ)) ⊤ (qMeasure ι) := fun j =>
    (memLp_top_mul (memLp_top_comp_real hf Real.continuous_exp) (hd j)).ae_eq
      (Eventually.of_forall fun q => by dsimp only; rw [Complex.ofReal_mul])
  have hXD_norm : ∀ j : Fin 3,
      ‖X_exp (D j ψ)‖ ^ 2 = ∫ q, Real.exp (2 * f q) * (d j q) ^ 2 ∂stateMeasure J b hb ψ := fun j => by
    have heq : X_exp (D j ψ) =
        fockMulOp J b hb (fun q => ((Real.exp (f q) * d j q : ℝ) : ℂ)) (hXD_mem j) ψ := by
      rw [hD j, ← ContinuousLinearMap.comp_apply, ← fockMulOp_mul]
      refine congrArg (fun L => L ψ) (fockMulOp_congr_ae J b hb _ _ (Eventually.of_forall fun q => ?_))
      rw [Complex.ofReal_mul]
    rw [heq, norm_fockMulOp_sq_eq_integral_stateMeasure J b hb ψ (hXD_mem j)]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only; rw [mul_pow, sq (Real.exp (f q)), ← Real.exp_add, two_mul]
  have hX2Γ_mem : MemLp (fun q => ((Real.exp (2 * f q) * γ q : ℝ) : ℂ)) ⊤ (qMeasure ι) :=
    (memLp_top_mul hexp2_mem hγ).ae_eq (Eventually.of_forall fun q => by dsimp only; rw [Complex.ofReal_mul])
  have hX2Γ_re : (⟪ψ, (X_exp.comp X_exp) (carreDuChamp G ψ)⟫_ℂ).re =
      ∫ q, Real.exp (2 * f q) * γ q ∂stateMeasure J b hb ψ := by
    have heq : (X_exp.comp X_exp) (carreDuChamp G ψ) =
        fockMulOp J b hb (fun q => ((Real.exp (2 * f q) * γ q : ℝ) : ℂ)) hX2Γ_mem ψ := by
      rw [hX2_eq, hΓ, ← ContinuousLinearMap.comp_apply, ← fockMulOp_mul]
      refine congrArg (fun L => L ψ) (fockMulOp_congr_ae J b hb _ _ (Eventually.of_forall fun q => ?_))
      rw [Complex.ofReal_mul]
    rw [heq, re_inner_fockMulOp_eq_integral_stateMeasure J b hb ψ hX2Γ_mem]
  have hInt_exp2 : Integrable (fun q => Real.exp (2 * f q)) (stateMeasure J b hb ψ) :=
    integrable_stateMeasure_of_memLp_top J b hb ψ hexp2_mem
  have hInt_d2 : ∀ j : Fin 3,
      Integrable (fun q => Real.exp (2 * f q) * (d j q) ^ 2) (stateMeasure J b hb ψ) := fun j => by
    have hm : MemLp (fun q => ((Real.exp (2 * f q) * (d j q) ^ 2 : ℝ) : ℂ)) ⊤ (qMeasure ι) :=
      (memLp_top_mul (hXD_mem j) (hXD_mem j)).ae_eq (Eventually.of_forall fun q => by
        dsimp only; rw [← Complex.ofReal_mul, mul_mul_mul_comm, ← Real.exp_add, two_mul, sq])
    exact integrable_stateMeasure_of_memLp_top J b hb ψ hm
  have hInt_γ : Integrable (fun q => Real.exp (2 * f q) * γ q) (stateMeasure J b hb ψ) :=
    integrable_stateMeasure_of_memLp_top J b hb ψ hX2Γ_mem
  have hInt_GAg : Integrable (fun q => Real.exp (2 * f q) * G_Ag q) (stateMeasure J b hb ψ) := by
    have heq : (fun q => Real.exp (2 * f q) * G_Ag q) =
        fun q => c * (∑ j : Fin 3, Real.exp (2 * f q) * (d j q) ^ 2) + Real.exp (2 * f q) * γ q := by
      ext q; dsimp only [G_Ag]
      rw [mul_add, ← mul_assoc, mul_comm (Real.exp (2 * f q)) c, mul_assoc, Finset.mul_sum]
    rw [heq]
    exact ((integrable_finsetSum Finset.univ fun j _ => hInt_d2 j).const_mul c).add hInt_γ
  have hGAg_eq : c * (∑ j : Fin 3, ‖X_exp (D j ψ)‖ ^ 2) +
      (⟪ψ, (X_exp.comp X_exp) (carreDuChamp G ψ)⟫_ℂ).re =
      ∫ q, Real.exp (2 * f q) * G_Ag q ∂stateMeasure J b hb ψ := by
    simp_rw [hXD_norm]
    rw [hX2Γ_re, ← integral_finsetSum Finset.univ (fun j _ => hInt_d2 j),
      ← integral_const_mul,
      ← integral_add ((integrable_finsetSum Finset.univ fun j _ => hInt_d2 j).const_mul c) hInt_γ]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only [G_Ag]
    conv_rhs => rw [mul_add, ← mul_assoc, mul_comm (Real.exp (2 * f q)) c, mul_assoc, Finset.mul_sum]
  have hInt_total : Integrable
      (fun q => Real.exp (2 * f q) * (V_sym q - c₀ - E - (1 / 2) * G_Ag q))
      (stateMeasure J b hb ψ) := by
    have heq : (fun q => Real.exp (2 * f q) * (V_sym q - c₀ - E - (1 / 2) * G_Ag q)) =
        fun q => Real.exp (2 * f q) * (V_sym q - c₀) - E * Real.exp (2 * f q) -
          (1 / 2) * (Real.exp (2 * f q) * G_Ag q) := by
      ext q; ring
    rw [heq]
    exact (hInt_V.sub (hInt_exp2.const_mul E)).sub (hInt_GAg.const_mul (1 / 2))
  have hInt_eq : ∫ q, Real.exp (2 * f q) * (V_sym q - c₀ - E - (1 / 2) * G_Ag q)
        ∂stateMeasure J b hb ψ =
      (∫ q, Real.exp (2 * f q) * (V_sym q - c₀) ∂stateMeasure J b hb ψ) -
      E * ‖X_exp ψ‖ ^ 2 -
      (1 / 2) * (c * (∑ j : Fin 3, ‖X_exp (D j ψ)‖ ^ 2) +
        (⟪ψ, (X_exp.comp X_exp) (carreDuChamp G ψ)⟫_ℂ).re) := by
    have hInt_sub1 : Integrable
        (fun q => Real.exp (2 * f q) * (V_sym q - c₀) - E * Real.exp (2 * f q))
        (stateMeasure J b hb ψ) := hInt_V.sub (hInt_exp2.const_mul E)
    rw [hX_norm_int, hGAg_eq, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub hInt_V (hInt_exp2.const_mul E),
      ← integral_sub hInt_sub1 (hInt_GAg.const_mul (1 / 2))]
    refine integral_congr_ae (Eventually.of_forall fun q => by ring)
  refine ⟨hInt_total, ?_⟩
  rw [hInt_eq]
  exact agmon_approx_gs_energy_le hψ_norm hX2_norm hX2_inner hdouble hV_lower

/-- **Paper II, Lemma 7.4 (`lem:agmon`) in concrete Q-space for `f ∈ 𝒞` (approximate-GS)**:
combines `agmon_exp_inClassC_form_bound` directly with `BoostFramework.agmon_deficit_bound_approx`. -/
theorem lem_agmon_inClassC_approx {S : SelfAdjointOperator ℌ}
    {U : Fin 3 → ℝ → (FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ)}
    {V : Fin 3 → FockSpace ℌ →ₗ.[ℂ] FockSpace ℌ}
    {f : QSpace ι → ℝ} (hf : MemLp (fun q => (f q : ℂ)) ⊤ (qMeasure ι))
    {G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ)}
    {D : Fin 3 → FockSpace ℌ →L[ℂ] FockSpace ℌ}
    (hX : InClassC J b hb S U (fockMulOp J b hb (fun q => (f q : ℂ)) hf) G D)
    (hV_comm : ∀ (j : Fin 3) (φ : (V j).domain),
      let X_exp := fockMulOp J b hb (fun q => (Real.exp (f q) : ℂ))
        (memLp_top_comp_real hf Real.continuous_exp)
      ∃ hmem : X_exp φ.1 ∈ (V j).domain,
        V j ⟨X_exp φ.1, hmem⟩ = X_exp (V j φ) - Complex.I • X_exp (D j φ.1))
    {d : Fin 3 → QSpace ι → ℝ} (hd : ∀ j, MemLp (fun q => (d j q : ℂ)) ⊤ (qMeasure ι))
    (hD : ∀ j, D j = fockMulOp J b hb (fun q => (d j q : ℂ)) (hd j))
    {γ : QSpace ι → ℝ} (hγ : MemLp (fun q => (γ q : ℂ)) ⊤ (qMeasure ι))
    (hΓ : carreDuChamp G = fockMulOp J b hb (fun q => (γ q : ℂ)) hγ)
    {c E c₀ m_Ag F F_max : ℝ} (hc : 0 ≤ c) (hm : 0 < m_Ag) (hF : 0 < F) (hFmax : 0 ≤ F_max)
    (hf_nn : ∀ q, 0 ≤ f q) (hf_le : ∀ q, f q ≤ F_max) (hγ_nn : ∀ q, 0 ≤ γ q)
    {V_sym L_exc : QSpace ι → ℝ} (hL_nn : ∀ q, 0 ≤ L_exc q)
    {ψ r : FockSpace ℌ} (hψ_norm : ‖ψ‖ = 1)
    (hψ_S : ψ ∈ (weightedAnnihilate S).domain) (hψ_V : ∀ j : Fin 3, ψ ∈ (V j).domain)
    (hH_res :
      let X_exp := fockMulOp J b hb (fun q => (Real.exp (f q) : ℂ))
        (memLp_top_comp_real hf Real.continuous_exp)
      let hX_exp := exp_mem_inClassC J b hb hf hX
      let h2_S := (hX_exp.malliavin.weightedAnnihilate_sq_apply J b hb ⟨ψ, hψ_S⟩).1
      let h1_V := fun j => (hV_comm j ⟨ψ, hψ_V j⟩).1
      let h2_V : ∀ j : Fin 3, (X_exp.comp X_exp) ψ ∈ (V j).domain :=
        fun j => (hV_comm j ⟨X_exp ψ, h1_V j⟩).1
      (c / 2) * ∑ j : Fin 3, (⟪V j ⟨(X_exp.comp X_exp) ψ, h2_V j⟩, V j ⟨ψ, hψ_V j⟩⟫_ℂ).re +
        (⟪weightedAnnihilate S ⟨(X_exp.comp X_exp) ψ, h2_S⟩,
          weightedAnnihilate S ⟨ψ, hψ_S⟩⟫_ℂ).re =
      (⟪(X_exp.comp X_exp) ψ, (E : ℂ) • ψ + r⟫_ℂ).re)
    (hInt_V : Integrable (fun q => Real.exp (2 * f q) * (V_sym q - c₀)) (stateMeasure J b hb ψ))
    (hV_lower :
      let X_exp := fockMulOp J b hb (fun q => (Real.exp (f q) : ℂ))
        (memLp_top_comp_real hf Real.continuous_exp)
      let hX_exp := exp_mem_inClassC J b hb hf hX
      let h1_S := (hX_exp.malliavin.weightedAnnihilate_apply J b hb ⟨ψ, hψ_S⟩).1
      let h1_V := fun j => (hV_comm j ⟨ψ, hψ_V j⟩).1
      ∫ q, Real.exp (2 * f q) * (V_sym q - c₀) ∂stateMeasure J b hb ψ ≤
        (c / 2) * ∑ j : Fin 3, ‖V j ⟨X_exp ψ, h1_V j⟩‖ ^ 2 +
          ‖weightedAnnihilate S ⟨X_exp ψ, h1_S⟩‖ ^ 2)
    (hmargin : ∀ q, 0 < f q ∨ 0 < (c * (∑ j : Fin 3, (d j q) ^ 2) + γ q) →
      m_Ag - L_exc q ≤ V_sym q - c₀ - E - (1 / 2) * (c * (∑ j : Fin 3, (d j q) ^ 2) + γ q))
    (hInt_pos : Integrable (fun q => max (E + c₀ - V_sym q) 0) (stateMeasure J b hb ψ))
    (hInt_L : Integrable (fun q => Real.exp (2 * f q) * L_exc q) (stateMeasure J b hb ψ))
    (hZ_meas : MeasurableSet {q | 0 < f q ∨ 0 < (c * (∑ j : Fin 3, (d j q) ^ 2) + γ q)})
    (hF_meas : MeasurableSet {q | F ≤ f q}) :
    let μ := stateMeasure J b hb ψ
    let G_Ag : QSpace ι → ℝ := fun q => c * (∑ j : Fin 3, (d j q) ^ 2) + γ q
    m_Ag * Real.exp (2 * F) * μ.real {q | F ≤ f q} ≤
      (∫ q in {q | 0 < f q ∨ 0 < G_Ag q}ᶜ, max (E + c₀ - V_sym q) 0 ∂μ) +
      Real.exp (2 * F_max) * (∫ q in {q | 0 < f q ∨ 0 < G_Ag q}, L_exc q ∂μ) +
      Real.exp (2 * F_max) * ‖r‖ := by
  intro μ G_Ag
  obtain ⟨hInt_lhs, hform⟩ :=
    agmon_exp_inClassC_form_bound J b hb hf hX hV_comm hd hD hγ hΓ hf_le hψ_norm hψ_S hψ_V
      hH_res hInt_V hV_lower
  have hexp2_mem : MemLp (fun q => (Real.exp (2 * f q) : ℂ)) ⊤ (qMeasure ι) := by
    refine (memLp_top_mul (memLp_top_comp_real hf Real.continuous_exp)
      (memLp_top_comp_real hf Real.continuous_exp)).ae_eq (Eventually.of_forall fun q => ?_)
    dsimp only; rw [← Complex.ofReal_mul, ← Real.exp_add, two_mul]
  have hInt_exp : Integrable (fun q => Real.exp (2 * f q)) μ :=
    integrable_stateMeasure_of_memLp_top J b hb ψ hexp2_mem
  have hG_nn : ∀ q, 0 ≤ G_Ag q := fun q =>
    add_nonneg (mul_nonneg hc (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (hγ_nn q)
  exact agmon_deficit_bound_approx hm hF hFmax (mul_nonneg (Real.exp_pos _).le (norm_nonneg r))
    hf_nn hf_le hG_nn hL_nn hmargin hInt_lhs hInt_pos hInt_L hInt_exp hZ_meas hF_meas hform

/-- **Paper II, Corollary 7.5 (`cor:agmonquad`) in concrete Q-space for `f ∈ 𝒞` (approximate-GS)**:
combines `agmon_exp_inClassC_form_bound` directly with `SurgeryAlgebra.cor_agmonquad_approx`. -/
theorem cor_agmonquad_inClassC_approx {S : SelfAdjointOperator ℌ}
    {U : Fin 3 → ℝ → (FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ)}
    {V : Fin 3 → FockSpace ℌ →ₗ.[ℂ] FockSpace ℌ}
    {f : QSpace ι → ℝ} (hf : MemLp (fun q => (f q : ℂ)) ⊤ (qMeasure ι))
    {G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ)}
    {D : Fin 3 → FockSpace ℌ →L[ℂ] FockSpace ℌ}
    (hX : InClassC J b hb S U (fockMulOp J b hb (fun q => (f q : ℂ)) hf) G D)
    (hV_comm : ∀ (j : Fin 3) (φ : (V j).domain),
      let X_exp := fockMulOp J b hb (fun q => (Real.exp (f q) : ℂ))
        (memLp_top_comp_real hf Real.continuous_exp)
      ∃ hmem : X_exp φ.1 ∈ (V j).domain,
        V j ⟨X_exp φ.1, hmem⟩ = X_exp (V j φ) - Complex.I • X_exp (D j φ.1))
    {d : Fin 3 → QSpace ι → ℝ} (hd : ∀ j, MemLp (fun q => (d j q : ℂ)) ⊤ (qMeasure ι))
    (hD : ∀ j, D j = fockMulOp J b hb (fun q => (d j q : ℂ)) (hd j))
    {γ : QSpace ι → ℝ} (hγ : MemLp (fun q => (γ q : ℂ)) ⊤ (qMeasure ι))
    (hΓ : carreDuChamp G = fockMulOp J b hb (fun q => (γ q : ℂ)) hγ)
    {R : ℕ} {M : Fin R → ℕ}
    {V_main L_0 : QSpace ι → ℝ}
    {W_avg : Fin R → QSpace ι → ℝ}
    {W : (r : Fin R) → Fin (M r) → QSpace ι → ℝ}
    {a_bar : (r : Fin R) → Fin (M r) → ℝ}
    {κ b2 T N : Fin R → ℝ}
    {c c₀ E m_Ag F F_max : ℝ}
    (hc : 0 ≤ c) (hm : 0 < m_Ag) (hF : 0 < F) (hFmax_nn : 0 ≤ F_max)
    (hf_nn : ∀ q, 0 ≤ f q) (hf_le : ∀ q, f q ≤ F_max)
    (hγ_nn : ∀ q, 0 ≤ γ q) (hL0_nn : ∀ q, 0 ≤ L_0 q)
    (hκ_nn : ∀ r, 0 ≤ κ r) (hN_pos : ∀ r, 0 < N r)
    (habar_nn : ∀ r i, 0 ≤ a_bar r i) (hW_nn : ∀ r i q, 0 ≤ W r i q)
    (hf_m : Measurable f) (hd_m : ∀ j, Measurable (d j)) (hγ_m : Measurable γ)
    (hW_m : ∀ r i, Measurable (W r i))
    {ψ res : FockSpace ℌ} (hψ_norm : ‖ψ‖ = 1)
    (hψ_S : ψ ∈ (weightedAnnihilate S).domain) (hψ_V : ∀ j : Fin 3, ψ ∈ (V j).domain)
    (hH_res :
      let X_exp := fockMulOp J b hb (fun q => (Real.exp (f q) : ℂ))
        (memLp_top_comp_real hf Real.continuous_exp)
      let hX_exp := exp_mem_inClassC J b hb hf hX
      let h2_S := (hX_exp.malliavin.weightedAnnihilate_sq_apply J b hb ⟨ψ, hψ_S⟩).1
      let h1_V := fun j => (hV_comm j ⟨ψ, hψ_V j⟩).1
      let h2_V : ∀ j : Fin 3, (X_exp.comp X_exp) ψ ∈ (V j).domain :=
        fun j => (hV_comm j ⟨X_exp ψ, h1_V j⟩).1
      (c / 2) * ∑ j : Fin 3, (⟪V j ⟨(X_exp.comp X_exp) ψ, h2_V j⟩, V j ⟨ψ, hψ_V j⟩⟫_ℂ).re +
        (⟪weightedAnnihilate S ⟨(X_exp.comp X_exp) ψ, h2_S⟩,
          weightedAnnihilate S ⟨ψ, hψ_S⟩⟫_ℂ).re =
      (⟪(X_exp.comp X_exp) ψ, (E : ℂ) • ψ + res⟫_ℂ).re)
    (hInt_V : Integrable (fun q => Real.exp (2 * f q) *
        ((V_main q - ∑ r : Fin R, κ r * W_avg r q) - c₀)) (stateMeasure J b hb ψ))
    (hV_lower :
      let X_exp := fockMulOp J b hb (fun q => (Real.exp (f q) : ℂ))
        (memLp_top_comp_real hf Real.continuous_exp)
      let hX_exp := exp_mem_inClassC J b hb hf hX
      let h1_S := (hX_exp.malliavin.weightedAnnihilate_apply J b hb ⟨ψ, hψ_S⟩).1
      let h1_V := fun j => (hV_comm j ⟨ψ, hψ_V j⟩).1
      ∫ q, Real.exp (2 * f q) * ((V_main q - ∑ r : Fin R, κ r * W_avg r q) - c₀)
          ∂stateMeasure J b hb ψ ≤
        (c / 2) * ∑ j : Fin 3, ‖V j ⟨X_exp ψ, h1_V j⟩‖ ^ 2 +
          ‖weightedAnnihilate S ⟨X_exp ψ, h1_S⟩‖ ^ 2)
    (hWavg_maj : ∀ r q, W_avg r q ≤ ∑ i : Fin (M r), a_bar r i * W r i q)
    (hWavg_conv : ∀ r q, W_avg r q ≤
      b2 r + ∑ i : Fin (M r), a_bar r i * max (W r i q - b2 r) 0)
    (hW_int : ∀ r i, Integrable (W r i) (stateMeasure J b hb ψ))
    (hW_exp : ∀ r i, ∫ q, W r i q ∂stateMeasure J b hb ψ ≤ T r)
    (hW_tail : ∀ r i, ∀ t : ℝ, b2 r ≤ t →
      (stateMeasure J b hb ψ).real {q | t < W r i q} ≤ Real.exp (-(t - 2 * T r) / (4 * N r)))
    (hInt_Vmain_neg : Integrable (fun q => max (E + c₀ - V_main q) 0) (stateMeasure J b hb ψ))
    (hInt_L0 : Integrable L_0 (stateMeasure J b hb ψ))
    (hmargin : ∀ q, 0 < f q ∨ 0 < (c * (∑ j : Fin 3, (d j q) ^ 2) + γ q) →
      m_Ag + (∑ r : Fin R, κ r * b2 r) - L_0 q ≤
        V_main q - c₀ - E - (1 / 2) * (c * (∑ j : Fin 3, (d j q) ^ 2) + γ q)) :
    let μ := stateMeasure J b hb ψ
    let G_Ag : QSpace ι → ℝ := fun q => c * (∑ j : Fin 3, (d j q) ^ 2) + γ q
    let Z : Set (QSpace ι) := {q | 0 < f q ∨ 0 < G_Ag q}
    μ.real {q | F ≤ f q} ≤
      (Real.exp (-(2 * F)) / m_Ag) *
        ((∫ q, max (E + c₀ - V_main q) 0 ∂μ) +
          ∑ r : Fin R, κ r * (∑ i : Fin (M r), a_bar r i) * T r) +
      (Real.exp (2 * (F_max - F)) / m_Ag) *
        ((∫ q in Z, L_0 q ∂μ) +
          (∑ r : Fin R, κ r * (∑ i : Fin (M r), a_bar r i) *
            (4 * N r * Real.exp (-(b2 r - 2 * T r) / (4 * N r)))) +
          ‖res‖) := by
  intro μ G_Ag Z
  obtain ⟨hInt_lhs, hform⟩ :=
    agmon_exp_inClassC_form_bound J b hb hf hX hV_comm hd hD hγ hΓ hf_le hψ_norm hψ_S hψ_V
      hH_res hInt_V hV_lower
  have hexp2_mem : MemLp (fun q => (Real.exp (2 * f q) : ℂ)) ⊤ (qMeasure ι) := by
    refine (memLp_top_mul (memLp_top_comp_real hf Real.continuous_exp)
      (memLp_top_comp_real hf Real.continuous_exp)).ae_eq (Eventually.of_forall fun q => ?_)
    dsimp only; rw [← Complex.ofReal_mul, ← Real.exp_add, two_mul]
  have hInt_exp : Integrable (fun q => Real.exp (2 * f q)) μ :=
    integrable_stateMeasure_of_memLp_top J b hb ψ hexp2_mem
  have hG_nn : ∀ q, 0 ≤ G_Ag q := fun q =>
    add_nonneg (mul_nonneg hc (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (hγ_nn q)
  have hG_m : Measurable G_Ag :=
    (measurable_const.mul
      (Finset.measurable_sum Finset.univ fun j _ => (hd_m j).pow_const 2)).add hγ_m
  exact cor_agmonquad_approx hm hF hFmax_nn (norm_nonneg res) hf_nn hf_le hG_nn hL0_nn hκ_nn
    hN_pos habar_nn hW_nn hf_m hG_m hW_m hWavg_maj hWavg_conv hW_int hW_exp hW_tail hInt_lhs
    hInt_exp hInt_Vmain_neg hInt_L0 hform hmargin

end ConcreteAgmon

/-! ### 4. Concrete IMS / Softmax Partition-of-Unity Identity (Lemmas 7.6 & 7.7) -/

section ConcreteIMS

variable {ι ℌ : Type*}
variable [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
variable (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)

/-- **Paper II, Lemmas 7.6 & 7.7 (`lem:ims`, `lem:softmax`) concrete `InClassC` partition identity**:
for any finite family `χ_k : QSpace ι → ℝ` (`k ∈ s`) with `X_k = fockMulOp χ_k ∈ 𝒞` satisfying
`∑_{k ∈ s} χ_k(q)² = 1` a.e. and `ψ ∈ D(a_S) ∩ ⋂_j D(V_j)`,
`∑_{k ∈ s} q_0[X_k ψ] = q_0[ψ] + (1/2) ∑_{k ∈ s} (c ∑_j ‖D_{k,j} ψ‖² + Re ⟪ψ, Γ_{G_k} ψ⟫)`. -/
theorem ims_inClassC_partition_identity {κ : Type*} [DecidableEq κ] (s : Finset κ)
    {S : SelfAdjointOperator ℌ}
    {U : Fin 3 → ℝ → (FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ)}
    {V : Fin 3 → FockSpace ℌ →ₗ.[ℂ] FockSpace ℌ}
    {χ : κ → QSpace ι → ℝ} (hχ : ∀ k, MemLp (fun q => (χ k q : ℂ)) ⊤ (qMeasure ι))
    {G : κ → FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ)}
    {D : κ → Fin 3 → FockSpace ℌ →L[ℂ] FockSpace ℌ}
    (hX : ∀ k ∈ s, InClassC J b hb S U (fockMulOp J b hb (fun q => (χ k q : ℂ)) (hχ k)) (G k) (D k))
    (hV_comm : ∀ k ∈ s, ∀ (j : Fin 3) (φ : (V j).domain),
      let Xk := fockMulOp J b hb (fun q => (χ k q : ℂ)) (hχ k)
      ∃ hmem : Xk φ.1 ∈ (V j).domain,
        V j ⟨Xk φ.1, hmem⟩ = Xk (V j φ) - Complex.I • D k j φ.1)
    (hpart_ae : ∀ᵐ q ∂qMeasure ι, ∑ k ∈ s, (χ k q) ^ 2 = 1)
    (c : ℝ) {ψ : FockSpace ℌ}
    (hψ_S : ψ ∈ (weightedAnnihilate S).domain) (hψ_V : ∀ j : Fin 3, ψ ∈ (V j).domain) :
    let Xk : κ → FockSpace ℌ →L[ℂ] FockSpace ℌ :=
      fun k => fockMulOp J b hb (fun q => (χ k q : ℂ)) (hχ k)
    ∑ k ∈ s,
        (if hk : k ∈ s then
          (c / 2) * ∑ j : Fin 3, ‖V j ⟨Xk k ψ, (hV_comm k hk j ⟨ψ, hψ_V j⟩).1⟩‖ ^ 2 +
            ‖weightedAnnihilate S ⟨Xk k ψ, ((hX k hk).malliavin.weightedAnnihilate_apply J b hb ⟨ψ, hψ_S⟩).1⟩‖ ^ 2
        else 0) =
      ((c / 2) * ∑ j : Fin 3, ‖V j ⟨ψ, hψ_V j⟩‖ ^ 2 +
        ‖weightedAnnihilate S ⟨ψ, hψ_S⟩‖ ^ 2) +
      ∑ k ∈ s, (1 / 2 : ℝ) * (c * ∑ j : Fin 3, ‖D k j ψ‖ ^ 2 +
        (⟪ψ, carreDuChamp (G k) ψ⟫_ℂ).re) := by
  intro Xk
  -- Prove operator partition `∑_{k ∈ s} X_k² = 1`
  have hsum_X2 : ∑ k ∈ s, (Xk k).comp (Xk k) = ContinuousLinearMap.id ℂ (FockSpace ℌ) := by
    have hsq_mem : ∀ k : κ, MemLp (fun q => (((χ k q) ^ 2 : ℝ) : ℂ)) ⊤ (qMeasure ι) := fun k =>
      (memLp_top_mul (hχ k) (hχ k)).ae_eq (Eventually.of_forall fun q => by
        dsimp only; rw [← Complex.ofReal_mul, sq])
    have hX2_eq : ∀ k : κ, (Xk k).comp (Xk k) =
        fockMulOp J b hb (fun q => (((χ k q) ^ 2 : ℝ) : ℂ)) (hsq_mem k) := fun k => by
      rw [← fockMulOp_mul]
      exact fockMulOp_congr_ae J b hb _ _ (Eventually.of_forall fun q => by
        dsimp only; rw [← Complex.ofReal_mul, sq])
    have hsum_mem : ∀ t : Finset κ,
        ∃ ht : MemLp (fun q => ∑ k ∈ t, (((χ k q) ^ 2 : ℝ) : ℂ)) ⊤ (qMeasure ι),
          ∑ k ∈ t, (Xk k).comp (Xk k) = fockMulOp J b hb _ ht := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        refine ⟨MemLp.zero, ?_⟩
        simp only [Finset.sum_empty]
        exact (fockMulOp_zero J b hb).symm
      | @insert a t ha ih =>
        obtain ⟨ht, heq⟩ := ih
        have hadd_mem : MemLp (fun q => ∑ k ∈ insert a t, (((χ k q) ^ 2 : ℝ) : ℂ)) ⊤ (qMeasure ι) :=
          ((hsq_mem a).add ht).ae_eq (Eventually.of_forall fun q => by
            dsimp only
            change (((χ a q) ^ 2 : ℝ) : ℂ) + ∑ k ∈ t, (((χ k q) ^ 2 : ℝ) : ℂ) = _
            rw [Finset.sum_insert ha])
        refine ⟨hadd_mem, ?_⟩
        rw [Finset.sum_insert ha, heq, hX2_eq a, ← fockMulOp_add]
        exact fockMulOp_congr_ae J b hb _ _ (Eventually.of_forall fun q => by
          dsimp only
          rw [Finset.sum_insert ha])
    obtain ⟨hs_mem, hs_eq⟩ := hsum_mem s
    rw [hs_eq, ← fockMulOp_one J b hb]
    refine fockMulOp_congr_ae J b hb _ _ ?_
    filter_upwards [hpart_ae] with q hq
    rw [← Complex.ofReal_sum, hq, Complex.ofReal_one]
  have hsum_X2_ψ : ∑ k ∈ s, (Xk k).comp (Xk k) ψ = ψ := by
    have h1 := congrArg (fun L => L ψ) hsum_X2
    simpa [sum_apply] using h1
  -- Evaluate `∑_{k ∈ s} Re q_0(X_k² ψ, ψ) = q_0[ψ]` by linearity of `V j` and `weightedAnnihilate S`
  have hmem_S_k : ∀ k ∈ s, (Xk k).comp (Xk k) ψ ∈ (weightedAnnihilate S).domain := fun k hk =>
    ((hX k hk).malliavin.weightedAnnihilate_sq_apply J b hb ⟨ψ, hψ_S⟩).1
  have hmem_V_k : ∀ k ∈ s, ∀ j : Fin 3, (Xk k).comp (Xk k) ψ ∈ (V j).domain := fun k hk j =>
    (hV_comm k hk j ⟨Xk k ψ, (hV_comm k hk j ⟨ψ, hψ_V j⟩).1⟩).1
  have hsum_S : ∑ k ∈ s,
      (if hk : k ∈ s then
        (⟪weightedAnnihilate S ⟨(Xk k).comp (Xk k) ψ, hmem_S_k k hk⟩,
          weightedAnnihilate S ⟨ψ, hψ_S⟩⟫_ℂ).re
      else 0) = ‖weightedAnnihilate S ⟨ψ, hψ_S⟩‖ ^ 2 := by
    let u : κ → (weightedAnnihilate S).domain := fun k =>
      if hk : k ∈ s then ⟨(Xk k).comp (Xk k) ψ, hmem_S_k k hk⟩ else 0
    have hu_sum : ∑ k ∈ s, u k = ⟨ψ, hψ_S⟩ := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      calc ∑ k ∈ s, (u k : FockSpace ℌ)
          = ∑ k ∈ s, (Xk k).comp (Xk k) ψ := Finset.sum_congr rfl fun k hk => by simp [u, hk]
        _ = ψ := hsum_X2_ψ
    have hlin : ∑ k ∈ s, weightedAnnihilate S (u k) = weightedAnnihilate S ⟨ψ, hψ_S⟩ := by
      change ∑ k ∈ s, (weightedAnnihilate S).toFun (u k) = (weightedAnnihilate S).toFun ⟨ψ, hψ_S⟩
      rw [← map_sum, hu_sum]
    calc ∑ k ∈ s, (if hk : k ∈ s then
            (⟪weightedAnnihilate S ⟨(Xk k).comp (Xk k) ψ, hmem_S_k k hk⟩,
              weightedAnnihilate S ⟨ψ, hψ_S⟩⟫_ℂ).re
          else 0)
        = ∑ k ∈ s, (⟪weightedAnnihilate S (u k), weightedAnnihilate S ⟨ψ, hψ_S⟩⟫_ℂ).re :=
          Finset.sum_congr rfl fun k hk => by simp [u, hk]
      _ = (⟪∑ k ∈ s, weightedAnnihilate S (u k), weightedAnnihilate S ⟨ψ, hψ_S⟩⟫_ℂ).re := by
          rw [sum_inner, Complex.re_sum]
      _ = (⟪weightedAnnihilate S ⟨ψ, hψ_S⟩, weightedAnnihilate S ⟨ψ, hψ_S⟩⟫_ℂ).re := by rw [hlin]
      _ = ‖weightedAnnihilate S ⟨ψ, hψ_S⟩‖ ^ 2 := by
          rw [← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hsum_V : ∀ j : Fin 3,
      ∑ k ∈ s, (if hk : k ∈ s then
          (⟪V j ⟨(Xk k).comp (Xk k) ψ, hmem_V_k k hk j⟩, V j ⟨ψ, hψ_V j⟩⟫_ℂ).re
        else 0) = ‖V j ⟨ψ, hψ_V j⟩‖ ^ 2 := fun j => by
    let u : κ → (V j).domain := fun k =>
      if hk : k ∈ s then ⟨(Xk k).comp (Xk k) ψ, hmem_V_k k hk j⟩ else 0
    have hu_sum : ∑ k ∈ s, u k = ⟨ψ, hψ_V j⟩ := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      calc ∑ k ∈ s, (u k : FockSpace ℌ)
          = ∑ k ∈ s, (Xk k).comp (Xk k) ψ := Finset.sum_congr rfl fun k hk => by simp [u, hk]
        _ = ψ := hsum_X2_ψ
    have hlin : ∑ k ∈ s, V j (u k) = V j ⟨ψ, hψ_V j⟩ := by
      change ∑ k ∈ s, (V j).toFun (u k) = (V j).toFun ⟨ψ, hψ_V j⟩
      rw [← map_sum, hu_sum]
    calc ∑ k ∈ s, (if hk : k ∈ s then
            (⟪V j ⟨(Xk k).comp (Xk k) ψ, hmem_V_k k hk j⟩, V j ⟨ψ, hψ_V j⟩⟫_ℂ).re
          else 0)
        = ∑ k ∈ s, (⟪V j (u k), V j ⟨ψ, hψ_V j⟩⟫_ℂ).re :=
          Finset.sum_congr rfl fun k hk => by simp [u, hk]
      _ = (⟪∑ k ∈ s, V j (u k), V j ⟨ψ, hψ_V j⟩⟫_ℂ).re := by
          rw [sum_inner, Complex.re_sum]
      _ = (⟪V j ⟨ψ, hψ_V j⟩, V j ⟨ψ, hψ_V j⟩⟫_ℂ).re := by rw [hlin]
      _ = ‖V j ⟨ψ, hψ_V j⟩‖ ^ 2 := by
          rw [← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  -- Apply `ims_partition_form_identity` with `lem_multiplier_iii` per `k ∈ s`
  let re_k : κ → ℝ := fun k =>
    if hk : k ∈ s then
      (c / 2) * ∑ j : Fin 3, (⟪V j ⟨(Xk k).comp (Xk k) ψ, hmem_V_k k hk j⟩, V j ⟨ψ, hψ_V j⟩⟫_ℂ).re +
      (⟪weightedAnnihilate S ⟨(Xk k).comp (Xk k) ψ, hmem_S_k k hk⟩,
        weightedAnnihilate S ⟨ψ, hψ_S⟩⟫_ℂ).re
    else 0
  have hpart : ∑ k ∈ s, re_k k =
      (c / 2) * ∑ j : Fin 3, ‖V j ⟨ψ, hψ_V j⟩‖ ^ 2 + ‖weightedAnnihilate S ⟨ψ, hψ_S⟩‖ ^ 2 := by
    have hsplit : ∑ k ∈ s, re_k k =
        (c / 2) * ∑ j : Fin 3,
          (∑ k ∈ s, if hk : k ∈ s then
            (⟪V j ⟨(Xk k).comp (Xk k) ψ, hmem_V_k k hk j⟩, V j ⟨ψ, hψ_V j⟩⟫_ℂ).re else 0) +
        ∑ k ∈ s, (if hk : k ∈ s then
          (⟪weightedAnnihilate S ⟨(Xk k).comp (Xk k) ψ, hmem_S_k k hk⟩,
            weightedAnnihilate S ⟨ψ, hψ_S⟩⟫_ℂ).re else 0) := by
      have h1 : ∀ k ∈ s, re_k k =
          (c / 2) * ∑ j : Fin 3, (if hk : k ∈ s then
            (⟪V j ⟨(Xk k).comp (Xk k) ψ, hmem_V_k k hk j⟩, V j ⟨ψ, hψ_V j⟩⟫_ℂ).re else 0) +
          (if hk : k ∈ s then
            (⟪weightedAnnihilate S ⟨(Xk k).comp (Xk k) ψ, hmem_S_k k hk⟩,
              weightedAnnihilate S ⟨ψ, hψ_S⟩⟫_ℂ).re else 0) := fun k hk => by
        simp [re_k, hk]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    rw [hsplit, hsum_S]
    congr 1; congr 1
    exact Finset.sum_congr rfl fun j _ => hsum_V j
  refine ims_partition_form_identity s _ _ re_k _ hpart fun k hk => ?_
  have hXD_comm : ∀ j : Fin 3, (Xk k).comp (D k j) = (D k j).comp (Xk k) := fun j => by
    obtain ⟨g, hg, hEq⟩ :=
      ((hX k hk).trans_deriv j).mem_inFieldAlgebra J b hb (hX k hk).malliavin.mem_alg
        ((hX k hk).trans_alg j)
    rw [hEq]; exact fockMulOp_comm J b hb _ hg
  have hm := lem_multiplier_iii J b hb (hX k hk).malliavin hXD_comm (hV_comm k hk) c hψ_S hψ_V
  dsimp only at hm
  simp only [hk, ↓reduceDIte, re_k]
  change _ - _ = _
  dsimp only [Xk]
  linarith [hm]

end ConcreteIMS

end PauliFierzUV.PaperII
