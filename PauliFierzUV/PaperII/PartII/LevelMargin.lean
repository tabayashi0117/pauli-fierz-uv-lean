import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Paper II, Section 8: Saturation function and Lemma 8.6 (`lem:level`)

Paper II is arXiv:2610.34125. This module formalizes:

* The saturation function `sat τ u = τ (1 - exp (-u / τ))` (Section 7.1) and its inverse
  `satInv τ y = -τ log (1 - y / τ)`, together with monotonicity, linear/constant lower bounds,
  and scaling identities.
* **Lemma 8.6(a)** (`lem:level`), formulated faithfully in `ENNReal` via the Lebesgue integral
  `∫⁻ ω, (ENNReal.ofReal (u ω))⁻¹ ∂ν` so that configurations where `u` vanishes on a set of
  positive measure are handled without Bochner junk values, together with the Bochner-integral
  corollary (when `(u ·)⁻¹` is integrable) and the finite-sum discrete corollary.
* **Lemma 8.6(b)** (`lem:level`), establishing positivity of `q_g` under design condition `(D4)`,
  the deterministic Hardy margin lower bound `V ≥ μ_w(g)`, antitone monotonicity of `μ_w` in `g`,
  and the global lower bound `V ≥ -B_-`.
* The deterministic level-margin estimate used in Appendix F, Lemma F.3 (`lem:thetamargin`).
-/

open MeasureTheory Set Filter

namespace PauliFierzUV.PaperII

/-! ### The saturation function `sat` and its inverse `satInv` -/

/-- The saturation function `sat_τ(u) = τ (1 - exp(-u/τ))` (Paper II, Section 7.1). -/
noncomputable def sat (τ u : ℝ) : ℝ := τ * (1 - Real.exp (-u / τ))

/-- The inverse saturation function `sat_τ⁻¹(y) = -τ log(1 - y/τ)` on `(-∞, τ)`. -/
noncomputable def satInv (τ y : ℝ) : ℝ := -τ * Real.log (1 - y / τ)

lemma one_sub_exp_neg_one_pos : 0 < 1 - Real.exp (-1) := by
  have h : Real.exp (-1) < Real.exp 0 := Real.exp_lt_exp.2 (by norm_num)
  rw [Real.exp_zero] at h
  linarith

lemma sat_zero (τ : ℝ) : sat τ 0 = 0 := by
  simp [sat]

lemma sat_nonneg {τ u : ℝ} (hτ : 0 < τ) (hu : 0 ≤ u) : 0 ≤ sat τ u := by
  unfold sat
  have h : Real.exp (-u / τ) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hu) hτ.le
  exact mul_nonneg hτ.le (sub_nonneg.2 h)

lemma sat_pos {τ u : ℝ} (hτ : 0 < τ) (hu : 0 < u) : 0 < sat τ u := by
  unfold sat
  have h : Real.exp (-u / τ) < 1 := by
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (neg_lt_zero.2 hu) hτ
  exact mul_pos hτ (sub_pos.2 h)

lemma sat_eq_zero_iff {τ u : ℝ} (hτ : 0 < τ) : sat τ u = 0 ↔ u = 0 := by
  unfold sat
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h1 | h2
    · linarith
    · have he : Real.exp (-u / τ) = 1 := by linarith
      rw [Real.exp_eq_one_iff] at he
      have : -u = 0 := (div_eq_zero_iff.1 he).resolve_right hτ.ne'
      linarith
  · rintro rfl
    simp

lemma sat_le_self {τ u : ℝ} (hτ : 0 < τ) : sat τ u ≤ u := by
  unfold sat
  have h : -u / τ + 1 ≤ Real.exp (-u / τ) := Real.add_one_le_exp (-u / τ)
  have h2 : 1 - Real.exp (-u / τ) ≤ u / τ := by
    rw [neg_div] at h ⊢
    linarith
  calc
    τ * (1 - Real.exp (-u / τ)) ≤ τ * (u / τ) := mul_le_mul_of_nonneg_left h2 hτ.le
    _ = u := mul_div_cancel₀ u hτ.ne'

lemma sat_lt_tau {τ u : ℝ} (hτ : 0 < τ) : sat τ u < τ := by
  unfold sat
  have h : 0 < Real.exp (-u / τ) := Real.exp_pos _
  nlinarith

lemma sat_le_tau {τ u : ℝ} (hτ : 0 < τ) : sat τ u ≤ τ := (sat_lt_tau hτ).le

lemma sat_le_min {τ u : ℝ} (hτ : 0 < τ) : sat τ u ≤ min u τ :=
  le_min (sat_le_self hτ) (sat_le_tau hτ)

lemma sat_strictMono {τ : ℝ} (hτ : 0 < τ) : StrictMono (sat τ) := by
  intro a b hab
  unfold sat
  have h1 : -b / τ < -a / τ := div_lt_div_of_pos_right (neg_lt_neg hab) hτ
  have h2 : Real.exp (-b / τ) < Real.exp (-a / τ) := Real.exp_lt_exp.2 h1
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left h2 1) hτ

lemma sat_mono {τ : ℝ} (hτ : 0 < τ) : Monotone (sat τ) :=
  (sat_strictMono hτ).monotone

lemma sat_self {τ : ℝ} (hτ : 0 < τ) : sat τ τ = (1 - Real.exp (-1)) * τ := by
  unfold sat
  rw [neg_div, div_self hτ.ne']
  ring

/-- Concavity lower bound on `[0, τ]`: `sat_τ(u) ≥ (1 - e⁻¹) u`. -/
lemma sat_ge_linear_on_Icc {τ u : ℝ} (hτ : 0 < τ) (hu0 : 0 ≤ u) (huτ : u ≤ τ) :
    (1 - Real.exp (-1)) * u ≤ sat τ u := by
  set t : ℝ := u / τ
  have ht0 : 0 ≤ t := div_nonneg hu0 hτ.le
  have ht1 : t ≤ 1 := (div_le_one hτ).2 huτ
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (sub_nonneg.2 ht1) ht0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_neg, mul_one, Real.exp_zero] at hconv
  have hexp : Real.exp (-u / τ) ≤ 1 - (1 - Real.exp (-1)) * t := by
    have hneg : -u / τ = -t := by simp [t, neg_div]
    rw [hneg]
    linarith
  unfold sat
  have hmul : τ * ((1 - Real.exp (-1)) * t) ≤ τ * (1 - Real.exp (-u / τ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hτ.le
  have heq : τ * ((1 - Real.exp (-1)) * t) = (1 - Real.exp (-1)) * u := by
    simp only [t]
    field_simp [hτ.ne']
  linarith

/-- Lower bound on `[τ, ∞)`: `sat_τ(u) ≥ (1 - e⁻¹) τ`. -/
lemma sat_ge_tau_of_ge {τ u : ℝ} (hτ : 0 < τ) (huτ : τ ≤ u) :
    (1 - Real.exp (-1)) * τ ≤ sat τ u := by
  rw [← sat_self hτ]
  exact sat_mono hτ huτ

lemma sat_continuous (τ : ℝ) : Continuous (sat τ) := by
  unfold sat
  fun_prop

lemma sat_satInv {τ y : ℝ} (hτ : 0 < τ) (hy : y < τ) : sat τ (satInv τ y) = y := by
  unfold sat satInv
  have hpos : 0 < 1 - y / τ := by
    rw [sub_pos, div_lt_one hτ]
    exact hy
  have harg : -(-τ * Real.log (1 - y / τ)) / τ = Real.log (1 - y / τ) := by
    field_simp [hτ.ne']
  rw [harg, Real.exp_log hpos]
  field_simp [hτ.ne']
  ring

lemma satInv_sat {τ u : ℝ} (hτ : 0 < τ) : satInv τ (sat τ u) = u := by
  unfold satInv sat
  have h1 : 1 - τ * (1 - Real.exp (-u / τ)) / τ = Real.exp (-u / τ) := by
    field_simp [hτ.ne']
    ring
  rw [h1, Real.log_exp]
  field_simp [hτ.ne']

lemma satInv_scale {τ y : ℝ} : satInv τ y = τ * satInv 1 (y / τ) := by
  unfold satInv
  simp only [div_one, neg_mul, one_mul, mul_neg]

lemma le_satInv {τ y : ℝ} (hτ : 0 < τ) (hy : y < τ) : y ≤ satInv τ y := by
  have h := sat_le_self (u := satInv τ y) hτ
  rwa [sat_satInv hτ hy] at h

lemma satInv_nonneg {τ y : ℝ} (hτ : 0 < τ) (hy0 : 0 ≤ y) (hy : y < τ) : 0 ≤ satInv τ y :=
  hy0.trans (le_satInv hτ hy)

lemma satInv_pos {τ y : ℝ} (hτ : 0 < τ) (hy0 : 0 < y) (hy : y < τ) : 0 < satInv τ y :=
  lt_of_lt_of_le hy0 (le_satInv hτ hy)

lemma satInv_strictMonoOn {τ : ℝ} (hτ : 0 < τ) : StrictMonoOn (satInv τ) (Iio τ) := by
  intro a ha b hb hab
  unfold satInv
  have hpa : 0 < 1 - a / τ := by rw [sub_pos, div_lt_one hτ]; exact ha
  have hpb : 0 < 1 - b / τ := by rw [sub_pos, div_lt_one hτ]; exact hb
  have hlt : 1 - b / τ < 1 - a / τ := by
    have : a / τ < b / τ := div_lt_div_of_pos_right hab hτ
    linarith
  have hlog : Real.log (1 - b / τ) < Real.log (1 - a / τ) := Real.log_lt_log hpb hlt
  nlinarith

lemma sat_lt_iff_lt_satInv {τ u y : ℝ} (hτ : 0 < τ) (hy : y < τ) :
    sat τ u < y ↔ u < satInv τ y := by
  nth_rewrite 1 [← sat_satInv hτ hy]
  exact (sat_strictMono hτ).lt_iff_lt

lemma sat_le_iff_le_satInv {τ u y : ℝ} (hτ : 0 < τ) (hy : y < τ) :
    sat τ u ≤ y ↔ u ≤ satInv τ y := by
  nth_rewrite 1 [← sat_satInv hτ hy]
  exact (sat_strictMono hτ).le_iff_le

lemma lt_sat_iff_satInv_lt {τ u y : ℝ} (hτ : 0 < τ) (hy : y < τ) :
    y < sat τ u ↔ satInv τ y < u := by
  nth_rewrite 1 [← sat_satInv hτ hy]
  exact (sat_strictMono hτ).lt_iff_lt

lemma le_sat_iff_satInv_le {τ u y : ℝ} (hτ : 0 < τ) (hy : y < τ) :
    y ≤ sat τ u ↔ satInv τ y ≤ u := by
  nth_rewrite 1 [← sat_satInv hτ hy]
  exact (sat_strictMono hτ).le_iff_le

/-! ### Lemma 8.6(a) (`lem:level`): measure-theoretic Cauchy–Schwarz level margin -/

/-- The residual fraction `q_g = 1 - g / ((1 - e⁻¹) τ)` of Paper II, Lemma 8.6. -/
noncomputable def levelResidual (τ g : ℝ) : ℝ :=
  1 - g / ((1 - Real.exp (-1)) * τ)

lemma levelResidual_pos {τ g : ℝ} (hτ : 0 < τ) (hg : g < (1 - Real.exp (-1)) * τ) :
    0 < levelResidual τ g := by
  unfold levelResidual
  have hc : 0 < (1 - Real.exp (-1)) * τ := mul_pos one_sub_exp_neg_one_pos hτ
  rw [sub_pos, div_lt_one hc]
  exact hg

lemma levelResidual_anti {τ : ℝ} (hτ : 0 < τ) : Antitone (levelResidual τ) := by
  intro a b hab
  unfold levelResidual
  have hc : 0 < (1 - Real.exp (-1)) * τ := mul_pos one_sub_exp_neg_one_pos hτ
  have hdiv : a / ((1 - Real.exp (-1)) * τ) ≤ b / ((1 - Real.exp (-1)) * τ) :=
    div_le_div_of_nonneg_right hab hc.le
  linarith

lemma integrable_sat {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    {τ : ℝ} (hτ : 0 < τ) {u : Ω → ℝ} (hu : AEMeasurable u ν) (hu0 : ∀ᵐ ω ∂ν, 0 ≤ u ω) :
    Integrable (fun ω => sat τ (u ω)) ν := by
  refine Integrable.of_bound ((sat_continuous τ).measurable.comp_aemeasurable hu).aestronglyMeasurable
    τ ?_
  filter_upwards [hu0] with ω hω
  rw [Real.norm_of_nonneg (sat_nonneg hτ hω)]
  exact sat_le_tau hτ

/-- **Paper II, Lemma 8.6(a)** (`lem:level`), `ENNReal` Lebesgue-integral form.
Allows `u ω = 0` (where `(ENNReal.ofReal 0)⁻¹ = ⊤`) and `g = 0` without junk values. -/
theorem level_margin_lintegral {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    (hν : 0 < ν univ) {τ : ℝ} (hτ : 0 < τ) {u : Ω → ℝ}
    (hu : AEMeasurable u ν) (hu0 : ∀ᵐ ω ∂ν, 0 ≤ u ω)
    (hg_lt : (ν univ).toReal⁻¹ * ∫ ω, sat τ (u ω) ∂ν < (1 - Real.exp (-1)) * τ) :
    let ν_tot : ℝ := (ν univ).toReal
    let g : ℝ := ν_tot⁻¹ * ∫ ω, sat τ (u ω) ∂ν
    let q_g : ℝ := levelResidual τ g
    ENNReal.ofReal ((1 - Real.exp (-1)) * q_g ^ 2 * ν_tot) / ENNReal.ofReal g
      ≤ ∫⁻ ω, (ENNReal.ofReal (u ω))⁻¹ ∂ν := by
  intro ν_tot g q_g
  have hc1 : 0 < 1 - Real.exp (-1) := one_sub_exp_neg_one_pos
  have hν_ne : ν univ ≠ 0 := hν.ne'
  have hν_fin : ν univ ≠ ⊤ := measure_ne_top ν univ
  have hν_tot_pos : 0 < ν_tot := ENNReal.toReal_pos hν_ne hν_fin
  have hint_sat : Integrable (fun ω => sat τ (u ω)) ν := integrable_sat hτ hu hu0
  have hint_nonneg : 0 ≤ ∫ ω, sat τ (u ω) ∂ν :=
    integral_nonneg_of_ae (hu0.mono fun ω hω => sat_nonneg hτ hω)
  have hg_nonneg : 0 ≤ g := mul_nonneg (inv_nonneg.2 hν_tot_pos.le) hint_nonneg
  have hq_pos : 0 < q_g := levelResidual_pos hτ hg_lt
  -- Replace `u` by a measurable representative `u'` equal a.e. to `u` and everywhere `≥ 0`
  set u' : Ω → ℝ := fun ω => max (hu.mk u ω) 0
  have hu'_meas : Measurable u' := hu.measurable_mk.max measurable_const
  have hu'_nonneg : ∀ ω, 0 ≤ u' ω := fun ω => le_max_right _ _
  have hu'_ae : u =ᵐ[ν] u' := by
    filter_upwards [hu.ae_eq_mk, hu0] with ω hmk h0
    simp only [u', ← hmk, max_eq_left h0]
  have hlint_eq : ∫⁻ ω, (ENNReal.ofReal (u ω))⁻¹ ∂ν = ∫⁻ ω, (ENNReal.ofReal (u' ω))⁻¹ ∂ν :=
    lintegral_congr_ae (hu'_ae.mono fun ω hω => by simp [hω])
  have hint_eq : ∫ ω, sat τ (u ω) ∂ν = ∫ ω, sat τ (u' ω) ∂ν :=
    integral_congr_ae (hu'_ae.mono fun ω hω => by simp [hω])
  rw [hlint_eq]
  -- Case 1: if `u' = 0` on a set of positive measure, the RHS is `⊤`
  set Z : Set Ω := {ω | u' ω = 0}
  have hZ_meas : MeasurableSet Z := hu'_meas (measurableSet_singleton 0)
  by_cases hZ : ν Z ≠ 0
  · have htop : (⊤ : ENNReal) ≤ ∫⁻ ω, (ENNReal.ofReal (u' ω))⁻¹ ∂ν := by
      calc
        (⊤ : ENNReal) = ⊤ * ν Z := (ENNReal.top_mul hZ).symm
        _ = ∫⁻ _ in Z, (⊤ : ENNReal) ∂ν := by rw [setLIntegral_const]
        _ = ∫⁻ ω in Z, (ENNReal.ofReal (u' ω))⁻¹ ∂ν := by
            refine setLIntegral_congr_fun hZ_meas fun ω hω => ?_
            simp [Z] at hω
            simp [hω]
        _ ≤ ∫⁻ ω, (ENNReal.ofReal (u' ω))⁻¹ ∂ν := setLIntegral_le_lintegral Z _
    exact le_top.trans htop
  -- Now `ν Z = 0`, so `0 < u' ω` a.e.
  push Not at hZ
  have hu'_pos_ae : ∀ᵐ ω ∂ν, 0 < u' ω := by
    have hZ_ae : ∀ᵐ ω ∂ν, ω ∉ Z := (ae_iff.2 (by simpa [Z] using hZ))
    filter_upwards [hZ_ae] with ω hω
    exact lt_of_le_of_ne (hu'_nonneg ω) (Ne.symm hω)
  -- Consequently `0 < g`
  have hg_pos : 0 < g := by
    by_contra hle
    have hg0 : g = 0 := le_antisymm (not_lt.1 hle) hg_nonneg
    have hi0 : ∫ ω, sat τ (u' ω) ∂ν = 0 := by
      have : ν_tot⁻¹ * ∫ ω, sat τ (u' ω) ∂ν = 0 := by rw [← hint_eq]; exact hg0
      exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero hν_tot_pos.ne')
    have hint_sat' : Integrable (fun ω => sat τ (u' ω)) ν :=
      integrable_sat hτ hu'_meas.aemeasurable (Eventually.of_forall hu'_nonneg)
    have hsat0 : ∀ᵐ ω ∂ν, sat τ (u' ω) = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun ω => sat_nonneg hτ (hu'_nonneg ω)) hint_sat').1 hi0
    have hfalse : ∀ᵐ ω ∂ν, False := by
      filter_upwards [hu'_pos_ae, hsat0] with ω hp hz
      exact (sat_pos hτ hp).ne' hz
    have : ν univ = 0 := by
      rw [← ae_iff.1 hfalse]
      simp
    exact hν_ne this
  -- Split into large blocks `B = {u' ≥ τ}` and small blocks `S = {u' < τ}`
  set B : Set Ω := {ω | τ ≤ u' ω}
  set S : Set Ω := {ω | u' ω < τ}
  have hB_meas : MeasurableSet B := hu'_meas measurableSet_Ici
  have hS_meas : MeasurableSet S := hu'_meas measurableSet_Iio
  have hS_compl : S = Bᶜ := by ext ω; simp [S, B]
  have hint_sat' : Integrable (fun ω => sat τ (u' ω)) ν :=
    integrable_sat hτ hu'_meas.aemeasurable (Eventually.of_forall hu'_nonneg)
  have hIntEq : ∫ ω, sat τ (u' ω) ∂ν = g * ν_tot := by
    rw [← hint_eq]
    simp only [g]
    field_simp [hν_tot_pos.ne']
  -- Step 1: bound `ν B` via Markov on `sat τ (u') ≥ (1 - e⁻¹) τ`
  have hB_le : (ν B).toReal ≤ (1 - q_g) * ν_tot := by
    have h1 : (1 - Real.exp (-1)) * τ * (ν B).toReal ≤ ∫ ω in B, sat τ (u' ω) ∂ν := by
      have hconst : ∫ _ in B, ((1 - Real.exp (-1)) * τ) ∂ν = (1 - Real.exp (-1)) * τ * (ν B).toReal := by
        rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const (measure_ne_top ν B))
        hint_sat'.integrableOn hB_meas fun ω hω => sat_ge_tau_of_ge hτ hω
    have h2 : ∫ ω in B, sat τ (u' ω) ∂ν ≤ ∫ ω, sat τ (u' ω) ∂ν :=
      setIntegral_le_integral hint_sat' (Eventually.of_forall fun ω => sat_nonneg hτ (hu'_nonneg ω))
    have h3 : (1 - Real.exp (-1)) * τ * (ν B).toReal ≤ g * ν_tot := by linarith
    have hcτ : 0 < (1 - Real.exp (-1)) * τ := mul_pos hc1 hτ
    have h4 : (ν B).toReal ≤ g * ν_tot / ((1 - Real.exp (-1)) * τ) := by
      rwa [le_div_iff₀ hcτ, mul_comm]
    have h5 : g * ν_tot / ((1 - Real.exp (-1)) * τ) = (1 - q_g) * ν_tot := by
      simp only [q_g, levelResidual]
      ring
    linarith
  -- Step 2: lower bound `ν S`
  have hS_ge : q_g * ν_tot ≤ (ν S).toReal := by
    have hadd : ν B + ν S = ν univ := by
      rw [hS_compl, measure_add_measure_compl hB_meas]
    have hreal : (ν B).toReal + (ν S).toReal = ν_tot := by
      rw [← ENNReal.toReal_add (measure_ne_top ν B) (measure_ne_top ν S), hadd]
    linarith
  -- Step 3: upper bound `∫⁻ ω in S, ofReal (u' ω)`
  have hu'_int_S : IntegrableOn u' S ν := by
    refine Integrable.of_bound hu'_meas.aestronglyMeasurable.restrict τ ?_
    filter_upwards [ae_restrict_mem hS_meas] with ω hω
    rw [Real.norm_of_nonneg (hu'_nonneg ω)]
    exact le_of_lt hω
  have hS_int_le : ∫ ω in S, u' ω ∂ν ≤ g * ν_tot / (1 - Real.exp (-1)) := by
    have h1 : (1 - Real.exp (-1)) * ∫ ω in S, u' ω ∂ν ≤ ∫ ω in S, sat τ (u' ω) ∂ν := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hu'_int_S.const_mul _) hint_sat'.integrableOn hS_meas
        fun ω hω => sat_ge_linear_on_Icc hτ (hu'_nonneg ω) (le_of_lt hω)
    have h2 : ∫ ω in S, sat τ (u' ω) ∂ν ≤ g * ν_tot := by
      rw [← hIntEq]
      exact setIntegral_le_integral hint_sat'
        (Eventually.of_forall fun ω => sat_nonneg hτ (hu'_nonneg ω))
    rw [le_div_iff₀ hc1]
    linarith
  have hS_lint_le : ∫⁻ ω in S, ENNReal.ofReal (u' ω) ∂ν ≤
      ENNReal.ofReal (g * ν_tot / (1 - Real.exp (-1))) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hu'_int_S (Eventually.of_forall hu'_nonneg)]
    exact ENNReal.ofReal_le_ofReal hS_int_le
  -- Step 4: Cauchy–Schwarz in `ENNReal` on `ν.restrict S`
  set f : Ω → ENNReal := fun ω => (ENNReal.ofReal (u' ω)) ^ (1 / 2 : ℝ)
  set h : Ω → ENNReal := fun ω => ((ENNReal.ofReal (u' ω))⁻¹) ^ (1 / 2 : ℝ)
  have hf_meas : AEMeasurable f (ν.restrict S) :=
    ((ENNReal.measurable_ofReal.comp hu'_meas).pow_const _).aemeasurable
  have hh_meas : AEMeasurable h (ν.restrict S) :=
    (((ENNReal.measurable_ofReal.comp hu'_meas).inv).pow_const _).aemeasurable
  have hfh_one : ∀ᵐ ω ∂(ν.restrict S), (1 : ENNReal) = f ω * h ω := by
    filter_upwards [ae_restrict_of_ae hu'_pos_ae] with ω hω
    have hne0 : ENNReal.ofReal (u' ω) ≠ 0 := (ENNReal.ofReal_pos.2 hω).ne'
    have hnet : ENNReal.ofReal (u' ω) ≠ ⊤ := ENNReal.ofReal_ne_top
    simp only [f, h]
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.mul_inv_cancel hne0 hnet,
      ENNReal.one_rpow]
  have hpq : Real.HolderConjugate (2 : ℝ) 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (ν.restrict S) hpq hf_meas hh_meas
  have hLHS_cs : ν S ≤ ∫⁻ ω in S, f ω * h ω ∂ν := by
    rw [← setLIntegral_one, lintegral_congr_ae hfh_one]
  have hf2 : ∀ ω, f ω ^ (2 : ℝ) = ENNReal.ofReal (u' ω) := fun ω => by
    simp only [f, ← ENNReal.rpow_mul]; norm_num
  have hh2 : ∀ ω, h ω ^ (2 : ℝ) = (ENNReal.ofReal (u' ω))⁻¹ := fun ω => by
    simp only [h, ← ENNReal.rpow_mul]; norm_num
  simp only [hf2, hh2] at hcs
  have hcs' : ν S ≤
      (∫⁻ ω in S, ENNReal.ofReal (u' ω) ∂ν) ^ (1 / 2 : ℝ) *
      (∫⁻ ω in S, (ENNReal.ofReal (u' ω))⁻¹ ∂ν) ^ (1 / 2 : ℝ) := by
    simpa [one_div] using hLHS_cs.trans hcs
  -- Square both sides in `ENNReal`
  have hsq : (ν S) ^ (2 : ℝ) ≤
      (∫⁻ ω in S, ENNReal.ofReal (u' ω) ∂ν) * (∫⁻ ω in S, (ENNReal.ofReal (u' ω))⁻¹ ∂ν) := by
    have hpow := ENNReal.rpow_le_rpow hcs' (show (0 : ℝ) ≤ 2 by norm_num)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hpow
    simpa using hpow
  have hνS_ge_enn : ENNReal.ofReal (q_g * ν_tot) ≤ ν S := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν S)]
    exact ENNReal.ofReal_le_ofReal hS_ge
  have hsq_lhs : ENNReal.ofReal ((q_g * ν_tot) ^ 2) ≤ (ν S) ^ (2 : ℝ) := by
    have h1 := ENNReal.rpow_le_rpow hνS_ge_enn (show (0 : ℝ) ≤ 2 by norm_num)
    have hsq_eq : ENNReal.ofReal ((q_g * ν_tot) ^ 2) = ENNReal.ofReal (q_g * ν_tot) ^ (2 : ℝ) := by
      rw [← Real.rpow_two,
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hq_pos.le hν_tot_pos.le) (by norm_num)]
    rw [hsq_eq]
    exact h1
  have hprod : ENNReal.ofReal ((q_g * ν_tot) ^ 2) ≤
      ENNReal.ofReal (g * ν_tot / (1 - Real.exp (-1))) *
      ∫⁻ ω, (ENNReal.ofReal (u' ω))⁻¹ ∂ν := by
    calc
      ENNReal.ofReal ((q_g * ν_tot) ^ 2) ≤ (ν S) ^ (2 : ℝ) := hsq_lhs
      _ ≤ (∫⁻ ω in S, ENNReal.ofReal (u' ω) ∂ν) *
          (∫⁻ ω in S, (ENNReal.ofReal (u' ω))⁻¹ ∂ν) := hsq
      _ ≤ ENNReal.ofReal (g * ν_tot / (1 - Real.exp (-1))) *
          ∫⁻ ω, (ENNReal.ofReal (u' ω))⁻¹ ∂ν :=
        mul_le_mul' hS_lint_le (setLIntegral_le_lintegral S _)
  -- Divide by `ENNReal.ofReal (g * ν_tot / (1 - e⁻¹))`
  have hden_pos : 0 < g * ν_tot / (1 - Real.exp (-1)) := by positivity
  have hden_ne0 : ENNReal.ofReal (g * ν_tot / (1 - Real.exp (-1))) ≠ 0 :=
    (ENNReal.ofReal_pos.2 hden_pos).ne'
  have hdiv : ENNReal.ofReal ((q_g * ν_tot) ^ 2) /
      ENNReal.ofReal (g * ν_tot / (1 - Real.exp (-1))) ≤
      ∫⁻ ω, (ENNReal.ofReal (u' ω))⁻¹ ∂ν := by
    rw [ENNReal.div_le_iff hden_ne0 ENNReal.ofReal_ne_top]
    rw [mul_comm (∫⁻ ω, (ENNReal.ofReal (u' ω))⁻¹ ∂ν)]
    exact hprod
  have hsimp : ENNReal.ofReal ((1 - Real.exp (-1)) * q_g ^ 2 * ν_tot) / ENNReal.ofReal g =
      ENNReal.ofReal ((q_g * ν_tot) ^ 2) / ENNReal.ofReal (g * ν_tot / (1 - Real.exp (-1))) := by
    rw [← ENNReal.ofReal_div_of_pos hg_pos, ← ENNReal.ofReal_div_of_pos hden_pos]
    congr 1
    field_simp [hg_pos.ne', hν_tot_pos.ne', hc1.ne']
  rw [hsimp]
  exact hdiv

/-- **Paper II, Lemma 8.6(a)** (`lem:level`), Bochner-integral corollary when `u > 0` a.e.
and `(u ·)⁻¹` is integrable. -/
theorem level_margin_integral {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    (hν : 0 < ν univ) {τ : ℝ} (hτ : 0 < τ) {u : Ω → ℝ}
    (hu : AEMeasurable u ν) (hu_pos : ∀ᵐ ω ∂ν, 0 < u ω)
    (hinv : Integrable (fun ω => (u ω)⁻¹) ν)
    (hg_lt : (ν univ).toReal⁻¹ * ∫ ω, sat τ (u ω) ∂ν < (1 - Real.exp (-1)) * τ) :
    let ν_tot : ℝ := (ν univ).toReal
    let g : ℝ := ν_tot⁻¹ * ∫ ω, sat τ (u ω) ∂ν
    let q_g : ℝ := levelResidual τ g
    (1 - Real.exp (-1)) * q_g ^ 2 * ν_tot / g ≤ ∫ ω, (u ω)⁻¹ ∂ν := by
  intro ν_tot g q_g
  have hc1 : 0 < 1 - Real.exp (-1) := one_sub_exp_neg_one_pos
  have hν_tot_pos : 0 < ν_tot := ENNReal.toReal_pos hν.ne' (measure_ne_top ν univ)
  have hu0 : ∀ᵐ ω ∂ν, 0 ≤ u ω := hu_pos.mono fun _ h => h.le
  have hint_sat : Integrable (fun ω => sat τ (u ω)) ν := integrable_sat hτ hu hu0
  have hg_pos : 0 < g := by
    have hsat_pos : ∀ᵐ ω ∂ν, 0 < sat τ (u ω) := hu_pos.mono fun _ h => sat_pos hτ h
    have hi_pos : 0 < ∫ ω, sat τ (u ω) ∂ν := by
      by_contra hle
      have hi0 : ∫ ω, sat τ (u ω) ∂ν = 0 := le_antisymm (not_lt.1 hle)
        (integral_nonneg_of_ae (hsat_pos.mono fun _ h => h.le))
      have h0 : ∀ᵐ ω ∂ν, sat τ (u ω) = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (hsat_pos.mono fun _ h => h.le) hint_sat).1 hi0
      have hfalse : ∀ᵐ ω ∂ν, False := by
        filter_upwards [hsat_pos, h0] with _ hp hz
        exact hp.ne' hz
      exact hν.ne' (by rw [← ae_iff.1 hfalse]; simp)
    exact mul_pos (inv_pos.2 hν_tot_pos) hi_pos
  have hmain := level_margin_lintegral hν hτ hu hu0 hg_lt
  dsimp only at hmain
  have hRHS_eq : ∫⁻ ω, (ENNReal.ofReal (u ω))⁻¹ ∂ν =
      ENNReal.ofReal (∫ ω, (u ω)⁻¹ ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hinv (hu_pos.mono fun _ h => inv_nonneg.2 h.le)]
    refine lintegral_congr_ae (hu_pos.mono fun ω hω => ?_)
    exact (ENNReal.ofReal_inv_of_pos hω).symm
  rw [hRHS_eq, ← ENNReal.ofReal_div_of_pos hg_pos] at hmain
  have hI_nn : 0 ≤ ∫ ω, (u ω)⁻¹ ∂ν := integral_nonneg_of_ae (hu_pos.mono fun _ h => inv_nonneg.2 h.le)
  exact (ENNReal.ofReal_le_ofReal_iff hI_nn).1 hmain

/-! ### Finite-sum form of Lemma 8.6(a) and Lemma 8.6(b) (`lem:level`) -/

/-- Finite-sum form of **Paper II, Lemma 8.6(a)** (`lem:level`). -/
theorem level_margin_finset {ι : Type*} (s : Finset ι) {a u : ι → ℝ} {τ : ℝ}
    (hτ : 0 < τ)
    (ha : ∀ j ∈ s, 0 ≤ a j)
    (ha_pos : 0 < ∑ j ∈ s, a j)
    (hu : ∀ j ∈ s, 0 < u j)
    (hg_lt : (∑ j ∈ s, a j * sat τ (u j)) / (∑ j ∈ s, a j) < (1 - Real.exp (-1)) * τ) :
    let a_sum : ℝ := ∑ j ∈ s, a j
    let g : ℝ := (∑ j ∈ s, a j * sat τ (u j)) / a_sum
    let q_g : ℝ := levelResidual τ g
    (1 - Real.exp (-1)) * q_g ^ 2 * a_sum / g ≤ ∑ j ∈ s, a j / u j := by
  intro a_sum g q_g
  have hc1 : 0 < 1 - Real.exp (-1) := one_sub_exp_neg_one_pos
  have ha_sum_pos : 0 < a_sum := ha_pos
  have hq_pos : 0 < q_g := levelResidual_pos hτ hg_lt
  have hsum_sat_pos : 0 < ∑ j ∈ s, a j * sat τ (u j) := by
    obtain ⟨j₀, hj₀, haj₀⟩ : ∃ j ∈ s, 0 < a j := by
      by_contra hall
      push Not at hall
      have h0 : ∑ j ∈ s, a j ≤ 0 := Finset.sum_nonpos hall
      linarith
    have hterm_pos : 0 < a j₀ * sat τ (u j₀) := mul_pos haj₀ (sat_pos hτ (hu j₀ hj₀))
    exact Finset.sum_pos' (fun j hj => mul_nonneg (ha j hj) (sat_nonneg hτ (hu j hj).le))
      ⟨j₀, hj₀, hterm_pos⟩
  have hg_pos : 0 < g := div_pos hsum_sat_pos ha_sum_pos
  classical
  set sB : Finset ι := s.filter (fun j => τ ≤ u j)
  set sS : Finset ι := s.filter (fun j => ¬ τ ≤ u j)
  have hsplit_a : ∑ j ∈ sB, a j + ∑ j ∈ sS, a j = a_sum :=
    Finset.sum_filter_add_sum_filter_not s (fun j => τ ≤ u j) a
  have hB_le : ∑ j ∈ sB, a j ≤ (1 - q_g) * a_sum := by
    have h1 : (1 - Real.exp (-1)) * τ * ∑ j ∈ sB, a j ≤ ∑ j ∈ sB, a j * sat τ (u j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Finset.mem_filter.1 hj
      have hsat := sat_ge_tau_of_ge hτ hj'.2
      have haj := ha j hj'.1
      nlinarith
    have h2 : ∑ j ∈ sB, a j * sat τ (u j) ≤ ∑ j ∈ s, a j * sat τ (u j) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun j hj _ => mul_nonneg (ha j hj) (sat_nonneg hτ (hu j hj).le)
    have h3 : ∑ j ∈ s, a j * sat τ (u j) = g * a_sum := by
      simp only [g]
      exact (div_mul_cancel₀ _ ha_sum_pos.ne').symm
    have hcτ : 0 < (1 - Real.exp (-1)) * τ := mul_pos hc1 hτ
    have h4 : (1 - Real.exp (-1)) * τ * ∑ j ∈ sB, a j ≤ g * a_sum := by linarith
    have h5 : ∑ j ∈ sB, a j ≤ g * a_sum / ((1 - Real.exp (-1)) * τ) := by
      rw [le_div_iff₀ hcτ]; linarith
    have h6 : g * a_sum / ((1 - Real.exp (-1)) * τ) = (1 - q_g) * a_sum := by
      simp only [q_g, levelResidual]
      ring
    linarith
  have hS_ge : q_g * a_sum ≤ ∑ j ∈ sS, a j := by linarith
  have hS_pos : 0 < ∑ j ∈ sS, a j := lt_of_lt_of_le (mul_pos hq_pos ha_sum_pos) hS_ge
  have hS_u_le : ∑ j ∈ sS, a j * u j ≤ g * a_sum / (1 - Real.exp (-1)) := by
    have h1 : (1 - Real.exp (-1)) * ∑ j ∈ sS, a j * u j ≤ ∑ j ∈ sS, a j * sat τ (u j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Finset.mem_filter.1 hj
      have hlt : u j < τ := not_le.1 hj'.2
      have hsat := sat_ge_linear_on_Icc hτ (hu j hj'.1).le hlt.le
      have haj := ha j hj'.1
      nlinarith
    have h2 : ∑ j ∈ sS, a j * sat τ (u j) ≤ g * a_sum := by
      have h3 : ∑ j ∈ s, a j * sat τ (u j) = g * a_sum := by
        simp only [g]; exact (div_mul_cancel₀ _ ha_sum_pos.ne').symm
      rw [← h3]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun j hj _ => mul_nonneg (ha j hj) (sat_nonneg hτ (hu j hj).le)
    rw [le_div_iff₀ hc1]
    linarith
  have hS_u_pos : 0 < ∑ j ∈ sS, a j * u j := by
    obtain ⟨j₀, hj₀, haj₀⟩ : ∃ j ∈ sS, 0 < a j := by
      by_contra hall
      push Not at hall
      have h0 : ∑ j ∈ sS, a j ≤ 0 := Finset.sum_nonpos hall
      linarith
    have hj₀s : j₀ ∈ s := (Finset.mem_filter.1 hj₀).1
    exact Finset.sum_pos'
      (fun j hj => mul_nonneg (ha j (Finset.mem_filter.1 hj).1) (hu j (Finset.mem_filter.1 hj).1).le)
      ⟨j₀, hj₀, mul_pos haj₀ (hu j₀ hj₀s)⟩
  -- Cauchy–Schwarz on `sS`: `(∑ a_j)^2 ≤ (∑ a_j u_j) * (∑ a_j / u_j)`
  have hcs : (∑ j ∈ sS, a j) ^ 2 ≤ (∑ j ∈ sS, a j * u j) * (∑ j ∈ sS, a j / u j) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq sS
      (fun j => Real.sqrt (a j * u j)) (fun j => Real.sqrt (a j / u j))
    have hL : ∑ j ∈ sS, Real.sqrt (a j * u j) * Real.sqrt (a j / u j) = ∑ j ∈ sS, a j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := (Finset.mem_filter.1 hj).1
      have haj := ha j hj'
      have huj := hu j hj'
      rw [← Real.sqrt_mul (mul_nonneg haj huj.le)]
      have heq : a j * u j * (a j / u j) = a j ^ 2 := by field_simp [huj.ne']
      rw [heq, Real.sqrt_sq haj]
    have hR1 : ∑ j ∈ sS, Real.sqrt (a j * u j) ^ 2 = ∑ j ∈ sS, a j * u j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := (Finset.mem_filter.1 hj).1
      exact Real.sq_sqrt (mul_nonneg (ha j hj') (hu j hj').le)
    have hR2 : ∑ j ∈ sS, Real.sqrt (a j / u j) ^ 2 = ∑ j ∈ sS, a j / u j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := (Finset.mem_filter.1 hj).1
      exact Real.sq_sqrt (div_nonneg (ha j hj') (hu j hj').le)
    rw [hL, hR1, hR2] at h
    exact h
  have hS_inv_ge : (1 - Real.exp (-1)) * q_g ^ 2 * a_sum / g ≤ ∑ j ∈ sS, a j / u j := by
    have h1 : (q_g * a_sum) ^ 2 ≤ (∑ j ∈ sS, a j) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hq_pos.le ha_sum_pos.le) hS_ge 2
    have h2 : (q_g * a_sum) ^ 2 ≤ (g * a_sum / (1 - Real.exp (-1))) * (∑ j ∈ sS, a j / u j) := by
      calc
        (q_g * a_sum) ^ 2 ≤ (∑ j ∈ sS, a j) ^ 2 := h1
        _ ≤ (∑ j ∈ sS, a j * u j) * (∑ j ∈ sS, a j / u j) := hcs
        _ ≤ (g * a_sum / (1 - Real.exp (-1))) * (∑ j ∈ sS, a j / u j) := by
          refine mul_le_mul_of_nonneg_right hS_u_le ?_
          exact Finset.sum_nonneg fun j hj =>
            div_nonneg (ha j (Finset.mem_filter.1 hj).1) (hu j (Finset.mem_filter.1 hj).1).le
    have hden_pos : 0 < g * a_sum / (1 - Real.exp (-1)) := by positivity
    have h3 : (q_g * a_sum) ^ 2 / (g * a_sum / (1 - Real.exp (-1))) ≤ ∑ j ∈ sS, a j / u j := by
      rw [div_le_iff₀ hden_pos]
      linarith
    have hsimp : (q_g * a_sum) ^ 2 / (g * a_sum / (1 - Real.exp (-1))) =
        (1 - Real.exp (-1)) * q_g ^ 2 * a_sum / g := by
      field_simp [hg_pos.ne', ha_sum_pos.ne', hc1.ne']
    linarith
  exact hS_inv_ge.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun j hj _ => div_nonneg (ha j hj) (hu j hj).le)

/-- The Hardy margin function `μ_w(g)` of Paper II, Lemma 8.6(b). -/
noncomputable def hardyMarginMu (ε_H a_sum a_max volQ κ_e ρ_m e_star τ g : ℝ) : ℝ :=
  ε_H * (a_sum / a_max) * volQ *
    ((1 - Real.exp (-1)) * κ_e ^ 2 * ρ_m ^ 2 * (levelResidual τ g) ^ 2 / (8 * g) -
      (1 + ε_H) * e_star / 2)

/-- The global lower bound constant `B_-` of Paper II, Lemma 8.6(b). -/
noncomputable def hardyMarginBMinus (ε_H a_sum a_max volQ e_star : ℝ) : ℝ :=
  ε_H * (1 + ε_H) * (e_star / 2) * (a_sum / a_max) * volQ

/-- Under design condition `(D4)`: `c_τ > (1 + 3 θ_δ) / (1 - e⁻¹)` with `θ_δ ≥ 0`, `g_w > 0`,
for any `g ≤ (1 + 3 θ_δ) g_w` one has `τ = c_τ g_w > 0`, `g < (1 - e⁻¹) τ`, and `0 < q_g`. -/
lemma design_D4_pos {c_τ θ_δ g_w g : ℝ} (hθ : 0 ≤ θ_δ) (hg_w : 0 < g_w)
    (hD4 : (1 + 3 * θ_δ) / (1 - Real.exp (-1)) < c_τ)
    (hg_le : g ≤ (1 + 3 * θ_δ) * g_w) :
    0 < c_τ * g_w ∧ g < (1 - Real.exp (-1)) * (c_τ * g_w) ∧ 0 < levelResidual (c_τ * g_w) g := by
  have hc1 : 0 < 1 - Real.exp (-1) := one_sub_exp_neg_one_pos
  have h13 : 0 < 1 + 3 * θ_δ := by linarith
  have hcτ : 0 < c_τ := lt_trans (div_pos h13 hc1) hD4
  have hτ : 0 < c_τ * g_w := mul_pos hcτ hg_w
  have h1 : 1 + 3 * θ_δ < (1 - Real.exp (-1)) * c_τ := by
    rw [div_lt_iff₀ hc1] at hD4
    linarith
  have hlt : g < (1 - Real.exp (-1)) * (c_τ * g_w) := by
    have : (1 + 3 * θ_δ) * g_w < (1 - Real.exp (-1)) * c_τ * g_w :=
      mul_lt_mul_of_pos_right h1 hg_w
    linarith
  exact ⟨hτ, hlt, levelResidual_pos hτ hlt⟩

/-- **Paper II, Lemma 8.6(b)** (monotonicity): `μ_w(g)` is decreasing on `(0, (1 - e⁻¹) τ]`. -/
theorem hardyMarginMu_antitoneOn {ε_H a_sum a_max volQ κ_e ρ_m e_star τ : ℝ}
    (hε : 0 ≤ ε_H) (ha : 0 ≤ a_sum) (hmax : 0 < a_max) (hvol : 0 ≤ volQ) (hτ : 0 < τ) :
    AntitoneOn (hardyMarginMu ε_H a_sum a_max volQ κ_e ρ_m e_star τ)
      (Ioc 0 ((1 - Real.exp (-1)) * τ)) := by
  intro g1 hg1 g2 hg2 hle
  unfold hardyMarginMu
  have hpref : 0 ≤ ε_H * (a_sum / a_max) * volQ := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hpref
  refine sub_le_sub_right ?_ _
  have hc1 : 0 < 1 - Real.exp (-1) := one_sub_exp_neg_one_pos
  have hcτ : 0 < (1 - Real.exp (-1)) * τ := mul_pos hc1 hτ
  have hq2_nn : 0 ≤ levelResidual τ g2 := by
    unfold levelResidual
    rw [sub_nonneg, div_le_one hcτ]
    exact hg2.2
  have hq_le : levelResidual τ g2 ≤ levelResidual τ g1 := levelResidual_anti hτ hle
  have hq_sq : levelResidual τ g2 ^ 2 ≤ levelResidual τ g1 ^ 2 :=
    pow_le_pow_left₀ hq2_nn hq_le 2
  have hnum_le : (1 - Real.exp (-1)) * κ_e ^ 2 * ρ_m ^ 2 * levelResidual τ g2 ^ 2 ≤
      (1 - Real.exp (-1)) * κ_e ^ 2 * ρ_m ^ 2 * levelResidual τ g1 ^ 2 :=
    mul_le_mul_of_nonneg_left hq_sq (by positivity)
  calc
    (1 - Real.exp (-1)) * κ_e ^ 2 * ρ_m ^ 2 * levelResidual τ g2 ^ 2 / (8 * g2)
        ≤ (1 - Real.exp (-1)) * κ_e ^ 2 * ρ_m ^ 2 * levelResidual τ g1 ^ 2 / (8 * g2) :=
          div_le_div_of_nonneg_right hnum_le (by linarith [hg2.1])
    _ ≤ (1 - Real.exp (-1)) * κ_e ^ 2 * ρ_m ^ 2 * levelResidual τ g1 ^ 2 / (8 * g1) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith [hg1.1]) (by linarith)

/-- **Paper II, Lemma 8.6(b)** (`lem:level`, Hardy margin lower bound):
inserting Lemma 8.6(a) into the Hardy margin `V(A)` of Corollary 8.5 yields `V(A) ≥ μ_w(g)`. -/
theorem hardy_margin_ge_mu_w {ι : Type*} (s : Finset ι) {a u' : ι → ℝ}
    {ε_H a_max volQ κ_e ρ_m e_star T_M c_τ θ_δ g_w : ℝ}
    (hε : 0 ≤ ε_H) (hmax : 0 < a_max) (hvol : 0 < volQ)
    (hθ : 0 ≤ θ_δ) (hg_w : 0 < g_w)
    (hD4 : (1 + 3 * θ_δ) / (1 - Real.exp (-1)) < c_τ)
    (ha : ∀ j ∈ s, 0 ≤ a j)
    (ha_pos : 0 < ∑ j ∈ s, a j)
    (hu' : ∀ j ∈ s, 0 < u' j)
    (hTM : T_M ≤ e_star / 2 * (∑ j ∈ s, a j / a_max) * volQ)
    (hg_le : (∑ j ∈ s, a j * sat (c_τ * g_w) (u' j / volQ)) / (∑ j ∈ s, a j) ≤
      (1 + 3 * θ_δ) * g_w) :
    let a_sum : ℝ := ∑ j ∈ s, a j
    let τ : ℝ := c_τ * g_w
    let g : ℝ := (∑ j ∈ s, a j * sat τ (u' j / volQ)) / a_sum
    hardyMarginMu ε_H a_sum a_max volQ κ_e ρ_m e_star τ g ≤
      ε_H * (κ_e ^ 2 * ρ_m ^ 2 * volQ ^ 2 / 8 * (∑ j ∈ s, (a j / a_max) / u' j) -
        (1 + ε_H) * T_M) := by
  intro a_sum τ g
  obtain ⟨hτ, hglt, _⟩ := design_D4_pos hθ hg_w hD4 hg_le
  have hu : ∀ j ∈ s, 0 < u' j / volQ := fun j hj => div_pos (hu' j hj) hvol
  have hlev := level_margin_finset s hτ ha ha_pos hu hglt
  dsimp only at hlev
  have hsum_eq : ∑ j ∈ s, (a j / a_max) / u' j =
      (1 / (a_max * volQ)) * ∑ j ∈ s, a j / (u' j / volQ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp [hmax.ne', hvol.ne']
  have hTM' : T_M ≤ e_star / 2 * (a_sum / a_max) * volQ := by
    have : ∑ j ∈ s, a j / a_max = a_sum / a_max := by rw [← Finset.sum_div]
    rwa [this] at hTM
  unfold hardyMarginMu
  have hterm1 : (a_sum / a_max) * volQ *
      ((1 - Real.exp (-1)) * κ_e ^ 2 * ρ_m ^ 2 * levelResidual τ g ^ 2 / (8 * g)) ≤
      κ_e ^ 2 * ρ_m ^ 2 * volQ ^ 2 / 8 * ∑ j ∈ s, (a j / a_max) / u' j := by
    rw [hsum_eq, ← mul_assoc]
    have hmul : κ_e ^ 2 * ρ_m ^ 2 * volQ ^ 2 / 8 * (1 / (a_max * volQ)) *
        ((1 - Real.exp (-1)) * levelResidual τ g ^ 2 * a_sum / g) ≤
        κ_e ^ 2 * ρ_m ^ 2 * volQ ^ 2 / 8 * (1 / (a_max * volQ)) *
        ∑ j ∈ s, a j / (u' j / volQ) :=
      mul_le_mul_of_nonneg_left hlev
        (show 0 ≤ κ_e ^ 2 * ρ_m ^ 2 * volQ ^ 2 / 8 * (1 / (a_max * volQ)) by positivity)
    have hrew : κ_e ^ 2 * ρ_m ^ 2 * volQ ^ 2 / 8 * (1 / (a_max * volQ)) *
        ((1 - Real.exp (-1)) * levelResidual τ g ^ 2 * a_sum / g) =
        (a_sum / a_max) * volQ *
        ((1 - Real.exp (-1)) * κ_e ^ 2 * ρ_m ^ 2 * levelResidual τ g ^ 2 / (8 * g)) := by
      field_simp [hmax.ne', hvol.ne']
    linarith
  have hterm2 : (1 + ε_H) * T_M ≤ (a_sum / a_max) * volQ * ((1 + ε_H) * e_star / 2) := by
    have h1 : (1 + ε_H) * T_M ≤ (1 + ε_H) * (e_star / 2 * (a_sum / a_max) * volQ) :=
      mul_le_mul_of_nonneg_left hTM' (by linarith)
    linarith
  have hdiff : (a_sum / a_max) * volQ *
      ((1 - Real.exp (-1)) * κ_e ^ 2 * ρ_m ^ 2 * levelResidual τ g ^ 2 / (8 * g) -
        (1 + ε_H) * e_star / 2) ≤
      κ_e ^ 2 * ρ_m ^ 2 * volQ ^ 2 / 8 * ∑ j ∈ s, (a j / a_max) / u' j - (1 + ε_H) * T_M := by
    have : (a_sum / a_max) * volQ *
        ((1 - Real.exp (-1)) * κ_e ^ 2 * ρ_m ^ 2 * levelResidual τ g ^ 2 / (8 * g) -
          (1 + ε_H) * e_star / 2) =
        (a_sum / a_max) * volQ *
          ((1 - Real.exp (-1)) * κ_e ^ 2 * ρ_m ^ 2 * levelResidual τ g ^ 2 / (8 * g)) -
        (a_sum / a_max) * volQ * ((1 + ε_H) * e_star / 2) := by ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hdiff hε
  linarith

/-- **Paper II, Lemma 8.6(b)** (global lower bound): for all configurations, `V(A) ≥ -B_-`. -/
theorem hardy_margin_ge_neg_BMinus {ι : Type*} (s : Finset ι) {a u' : ι → ℝ}
    {ε_H a_max volQ κ_e ρ_m e_star T_M : ℝ}
    (hε : 0 ≤ ε_H) (hmax : 0 < a_max)
    (ha : ∀ j ∈ s, 0 ≤ a j) (hu' : ∀ j ∈ s, 0 ≤ u' j)
    (hTM : T_M ≤ e_star / 2 * (∑ j ∈ s, a j / a_max) * volQ) :
    -hardyMarginBMinus ε_H (∑ j ∈ s, a j) a_max volQ e_star ≤
      ε_H * (κ_e ^ 2 * ρ_m ^ 2 * volQ ^ 2 / 8 * (∑ j ∈ s, (a j / a_max) / u' j) -
        (1 + ε_H) * T_M) := by
  have hsum_nn : 0 ≤ ∑ j ∈ s, (a j / a_max) / u' j :=
    Finset.sum_nonneg fun j hj => div_nonneg (div_nonneg (ha j hj) hmax.le) (hu' j hj)
  have hfirst_nn : 0 ≤ κ_e ^ 2 * ρ_m ^ 2 * volQ ^ 2 / 8 * ∑ j ∈ s, (a j / a_max) / u' j := by
    positivity
  have hTM' : T_M ≤ e_star / 2 * ((∑ j ∈ s, a j) / a_max) * volQ := by
    have : ∑ j ∈ s, a j / a_max = (∑ j ∈ s, a j) / a_max := by rw [← Finset.sum_div]
    rwa [this] at hTM
  have hneg : -(1 + ε_H) * (e_star / 2 * ((∑ j ∈ s, a j) / a_max) * volQ) ≤
      κ_e ^ 2 * ρ_m ^ 2 * volQ ^ 2 / 8 * ∑ j ∈ s, (a j / a_max) / u' j - (1 + ε_H) * T_M := by
    have h1 : (1 + ε_H) * T_M ≤ (1 + ε_H) * (e_star / 2 * ((∑ j ∈ s, a j) / a_max) * volQ) :=
      mul_le_mul_of_nonneg_left hTM' (by linarith)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hneg hε
  unfold hardyMarginBMinus
  linarith

/-! ### Appendix F, Lemma F.3 (`lem:thetamargin`): deterministic level-margin estimate -/

/-- Deterministic core of **Paper II, Lemma F.3** (`lem:thetamargin`):
given a finite positive measure `ν` with total mass `V_b / |Q|` and level `ḡ ≤ (a + 2 θ_δ) g_s`
under `ρ_* (1 - e⁻¹) > a + 2 θ_δ`, the Lebesgue integral lower bound gives the `c_lev / ḡ` margin. -/
theorem theta_margin_lintegral {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    {V_b volQ ρ_star a θ_δ g_s ε_H κ_e ρ_m : ℝ}
    (hVb : 0 < V_b) (hvol : 0 < volQ) (hg_s : 0 < g_s) (hε : 0 ≤ ε_H)
    (haθ : 0 < a + 2 * θ_δ)
    (hρ : a + 2 * θ_δ < ρ_star * (1 - Real.exp (-1)))
    (hν_tot : (ν univ).toReal = V_b / volQ)
    {u : Ω → ℝ} (hu : AEMeasurable u ν) (hu0 : ∀ᵐ ω ∂ν, 0 ≤ u ω)
    (hg_le : (ν univ).toReal⁻¹ * ∫ ω, sat (ρ_star * g_s) (u ω) ∂ν ≤ (a + 2 * θ_δ) * g_s) :
    let q_min : ℝ := 1 - (a + 2 * θ_δ) / ((1 - Real.exp (-1)) * ρ_star)
    let c_lev : ℝ := ε_H * (1 - Real.exp (-1)) * κ_e ^ 2 * ρ_m ^ 2 * q_min ^ 2 / 8
    let g_bar : ℝ := (ν univ).toReal⁻¹ * ∫ ω, sat (ρ_star * g_s) (u ω) ∂ν
    0 < q_min ∧
      ENNReal.ofReal (V_b * c_lev) / ENNReal.ofReal g_bar ≤
        ENNReal.ofReal (ε_H * κ_e ^ 2 * ρ_m ^ 2 * volQ / 8) *
          ∫⁻ ω, (ENNReal.ofReal (u ω))⁻¹ ∂ν := by
  intro q_min c_lev g_bar
  have hc1 : 0 < 1 - Real.exp (-1) := one_sub_exp_neg_one_pos
  have hρ_pos : 0 < ρ_star := by
    have : 0 < ρ_star * (1 - Real.exp (-1)) := haθ.trans hρ
    exact pos_of_mul_pos_left this hc1.le
  have hτ : 0 < ρ_star * g_s := mul_pos hρ_pos hg_s
  have hq_min_pos : 0 < q_min := by
    dsimp only [q_min]
    rw [sub_pos, div_lt_one (mul_pos hc1 hρ_pos)]
    linarith
  have hν_pos : 0 < ν univ := by
    by_contra h
    have h0 : ν univ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h)
    rw [h0, ENNReal.toReal_zero] at hν_tot
    have : 0 < V_b / volQ := div_pos hVb hvol
    linarith
  have hg_lt : g_bar < (1 - Real.exp (-1)) * (ρ_star * g_s) := by
    have h1 : (a + 2 * θ_δ) * g_s < ρ_star * (1 - Real.exp (-1)) * g_s :=
      mul_lt_mul_of_pos_right hρ hg_s
    linarith
  have hlev := level_margin_lintegral hν_pos hτ hu hu0 hg_lt
  dsimp only at hlev
  have hq_ge : q_min ≤ levelResidual (ρ_star * g_s) g_bar := by
    dsimp only [q_min]
    unfold levelResidual
    have hdiv_le : g_bar / ((1 - Real.exp (-1)) * (ρ_star * g_s)) ≤
        (a + 2 * θ_δ) / ((1 - Real.exp (-1)) * ρ_star) := by
      have heq : (a + 2 * θ_δ) / ((1 - Real.exp (-1)) * ρ_star) =
          ((a + 2 * θ_δ) * g_s) / ((1 - Real.exp (-1)) * (ρ_star * g_s)) := by
        field_simp [hc1.ne', hρ_pos.ne', hg_s.ne']
      rw [heq]
      exact div_le_div_of_nonneg_right hg_le (by positivity)
    linarith
  refine ⟨hq_min_pos, ?_⟩
  have hq_sq : q_min ^ 2 ≤ levelResidual (ρ_star * g_s) g_bar ^ 2 :=
    pow_le_pow_left₀ hq_min_pos.le hq_ge 2
  have hmul : ENNReal.ofReal (ε_H * κ_e ^ 2 * ρ_m ^ 2 * volQ / 8) *
      (ENNReal.ofReal ((1 - Real.exp (-1)) * levelResidual (ρ_star * g_s) g_bar ^ 2 * (ν univ).toReal) /
        ENNReal.ofReal g_bar) ≤
      ENNReal.ofReal (ε_H * κ_e ^ 2 * ρ_m ^ 2 * volQ / 8) *
        ∫⁻ ω, (ENNReal.ofReal (u ω))⁻¹ ∂ν := by
    gcongr
  refine le_trans ?_ hmul
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_left_comm,
    ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) zero_le
  rw [hν_tot]
  have hfac : V_b * c_lev =
      ε_H * κ_e ^ 2 * ρ_m ^ 2 * volQ / 8 * ((1 - Real.exp (-1)) * q_min ^ 2 * (V_b / volQ)) := by
    simp only [c_lev]
    field_simp [hvol.ne']
  rw [hfac]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_sq hc1.le) (div_nonneg hVb.le hvol.le))
    (by positivity)

end PauliFierzUV.PaperII
