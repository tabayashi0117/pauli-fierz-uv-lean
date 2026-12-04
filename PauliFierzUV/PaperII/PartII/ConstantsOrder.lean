import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set
import PauliFierzUV.PaperII.ExponentBudget
import PauliFierzUV.PaperII.MassRenormalization
import PauliFierzUV.PaperII.TheoremBAssembly

/-!
# Paper II, Part II: Constants Order, Proposition 10.2 (`prop:expect`), and Theorem B Closure

This file formalizes the top-level analytical and probabilistic assembly of Part II of
Paper II (`arXiv:2610.34125`), Section 10 (Proposition 10.2, Proof of Theorem 2.5,
Remark 10.3, and Remark 10.4) together with the asymptotic verification of Design `(D5)`
and Lemma F.4 `(G)`, `(H)`, `(L)`:

1. Computational-unit scaling identities (`aBar α = 4π α`, `kinCoeff lam = lam / π`,
   `locLen α lam = (lam / (π ā))^{1/7}`, `ā ℓ⁷ = c`, `log λ = 7 log ℓ + log(π ā)`).
2. Algebraic evaluation of Lemma 10.1 (`lem:Mw`): exact cancellation of `b³` between
   `b³` and `M_* ≍ ℓ³/b³`, yielding `Γ_{X_w} ≲ ℓ^{κ - 1} (log λ)²`.
3. **Proposition 10.2 (`prop:expect`)**: probability-space expectation assembly from the
   good-set bound (`lem:Mw`), global polynomial bounds (`prop:global`), exact covariance
   on `G_θ` (`prop:Mprime(b)` + `rem:cov`), and rare bad sets (`prop:SM`, `prop:events`,
   `prop:shell`), yielding `⟨Γ_{X_w}⟩ ≲ ℓ^{κ-1} (log λ)²` and `c ⟨‖R_m‖²⟩ ≤ ℓ⁻¹`.
4. **End-to-end Theorem B (`thm:main`) and Corollary C (`cor:LL`)** from the non-circular
   constant-choice package (`rem:order`), wired directly into `TheoremBAssembly` and
   `MassRenormalization` in `ENNReal`.
5. Asymptotic verification of the `κ > 0` seam ratio (`(b + C log ℓ) / ℓ^κ → 0`),
   softmax selection ratio (`(log ℓ)² / b⁶ → 0`), and Lemma F.4 `(G)`, `(H)`, `(L)`.
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal

namespace PauliFierzUV.PaperII

/-! ### 1. Computational-unit scaling dictionary (Paper II, Section 2 & Section 7) -/

/-- Effective squared charge `ā = e² = 4πα`. -/
noncomputable def aBar (α : ℝ) : ℝ := 4 * π * α

/-- Kinetic coefficient `c = λ / π`. -/
noncomputable def kinCoeff (lam : ℝ) : ℝ := lam / π

/-- Localization length `ℓ = (λ / (π ā))^{1/7}`. -/
noncomputable def locLen (α lam : ℝ) : ℝ := (lam / (π * aBar α)) ^ ((1 : ℝ) / 7)

lemma aBar_pos {α : ℝ} (hα : 0 < α) : 0 < aBar α := by
  unfold aBar; positivity

lemma kinCoeff_pos {lam : ℝ} (hlam : 0 < lam) : 0 < kinCoeff lam := by
  unfold kinCoeff; positivity

lemma locLen_pos {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) : 0 < locLen α lam := by
  unfold locLen
  have h1 : 0 < lam / (π * aBar α) := div_pos hlam (mul_pos Real.pi_pos (aBar_pos hα))
  exact Real.rpow_pos_of_pos h1 _

/-- Exact scaling relation `ā ℓ⁷ = c = λ / π`. -/
lemma aBar_mul_locLen_pow_seven {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    aBar α * locLen α lam ^ (7 : ℝ) = kinCoeff lam := by
  unfold locLen kinCoeff
  have ha := aBar_pos hα
  have hbase : 0 ≤ lam / (π * aBar α) := (div_pos hlam (mul_pos Real.pi_pos ha)).le
  rw [← Real.rpow_mul hbase]
  norm_num
  field_simp [Real.pi_pos.ne', ha.ne']

/-- Exact scaling relation with natural power `7`: `ā ℓ⁷ = c`. -/
lemma aBar_mul_locLen_npow_seven {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    aBar α * locLen α lam ^ (7 : ℕ) = kinCoeff lam := by
  rw [← Real.rpow_natCast]
  exact aBar_mul_locLen_pow_seven hα hlam

/-- Logarithm relation `log λ = 7 log ℓ + log (π ā)`. -/
lemma log_lam_eq_seven_log_locLen {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    Real.log lam = 7 * Real.log (locLen α lam) + Real.log (π * aBar α) := by
  have ha := aBar_pos hα
  have hpa : 0 < π * aBar α := mul_pos Real.pi_pos ha
  have hbase : 0 < lam / (π * aBar α) := div_pos hlam hpa
  unfold locLen
  rw [Real.log_rpow hbase, Real.log_div hlam.ne' hpa.ne']
  ring

/-- `locLen α lam → ∞` as `lam → ∞`. -/
lemma tendsto_locLen_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun lam : ℝ => locLen α lam) atTop atTop := by
  unfold locLen
  have hpa : 0 < π * aBar α := mul_pos Real.pi_pos (aBar_pos hα)
  have hdiv : Tendsto (fun lam : ℝ => lam / (π * aBar α)) atTop atTop :=
    Tendsto.atTop_div_const hpa tendsto_id
  exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 7)).comp hdiv

/-! ### 2. Exact algebraic evaluation of Lemma 10.1 (`lem:Mw`, Section 10.1–10.2) -/

/-- Right-hand side of Equation (10.1) in Lemma 10.1 (`lem:Mw`). -/
noncomputable def fluctBoundMw (C c_tau K_S rho b g_w M_star : ℝ) : ℝ :=
  (2 * C * c_tau / Real.exp 1) * K_S * (2 * rho) ^ 2 / (b ^ 3 * g_w * M_star)

/-- **Paper II, Proposition 10.2 (`prop:expect`), good-set fluctuation evaluation**:
the cube volume `b³` cancels identically between the denominator `b³` and `M_* ≥ c_M ℓ³ / b³`,
producing `fluctBoundMw ≤ C_good ℓ^{κ - 1} (log λ)²`. -/
theorem fluctBoundMw_le_scaling {C c_tau K_S rho b g_w M_star ℓ lam κ c_g c_M C_rho : ℝ}
    (hC : 0 ≤ C) (hc_tau : 0 ≤ c_tau) (hKS : 0 ≤ K_S)
    (hb : 0 < b) (hℓ : 0 < ℓ) (_hlog : 0 ≤ Real.log lam)
    (hcg : 0 < c_g) (hcM : 0 < c_M) (_hCrho : 0 ≤ C_rho)
    (hrho_nn : 0 ≤ rho) (hrho : rho ≤ C_rho * ℓ * Real.log lam)
    (hgw : c_g * ℓ ^ (-κ) ≤ g_w)
    (hM : c_M * (ℓ ^ 3 / b ^ 3) ≤ M_star) :
    fluctBoundMw C c_tau K_S rho b g_w M_star ≤
      (8 * C * c_tau * K_S * C_rho ^ 2 / (Real.exp 1 * c_g * c_M)) *
        ℓ ^ (κ - 1) * Real.log lam ^ 2 := by
  have hgw_pos : 0 < g_w := lt_of_lt_of_le (mul_pos hcg (Real.rpow_pos_of_pos hℓ _)) hgw
  have hM_pos : 0 < M_star := lt_of_lt_of_le (by positivity) hM
  have hden_ge : c_g * c_M * ℓ ^ (3 - κ) ≤ b ^ 3 * g_w * M_star := by
    have hprod : (c_g * ℓ ^ (-κ)) * (c_M * (ℓ ^ 3 / b ^ 3)) ≤ g_w * M_star :=
      mul_le_mul hgw hM (by positivity) hgw_pos.le
    have hmul := mul_le_mul_of_nonneg_left hprod (show 0 ≤ b ^ 3 by positivity)
    have hlhs : b ^ 3 * ((c_g * ℓ ^ (-κ)) * (c_M * (ℓ ^ 3 / b ^ 3))) =
        c_g * c_M * ℓ ^ (3 - κ) := by
      have hb3 : b ^ 3 ≠ 0 := pow_ne_zero 3 hb.ne'
      have hrp : ℓ ^ (-κ) * ℓ ^ (3 : ℝ) = ℓ ^ (3 - κ) := by
        rw [← Real.rpow_add hℓ]
        congr 1; ring
      calc
        b ^ 3 * ((c_g * ℓ ^ (-κ)) * (c_M * (ℓ ^ 3 / b ^ 3)))
            = c_g * c_M * (ℓ ^ (-κ) * ℓ ^ (3 : ℕ)) * (b ^ 3 / b ^ 3) := by ring
        _ = c_g * c_M * (ℓ ^ (-κ) * ℓ ^ (3 : ℝ)) * 1 := by
              rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_self hb3]
        _ = c_g * c_M * ℓ ^ (3 - κ) := by rw [hrp, mul_one]
    linarith
  have hnum_le : (2 * C * c_tau / Real.exp 1) * K_S * (2 * rho) ^ 2 ≤
      (8 * C * c_tau * K_S * C_rho ^ 2 / Real.exp 1) * ℓ ^ 2 * Real.log lam ^ 2 := by
    have hrho2 : (2 * rho) ^ 2 ≤ 4 * C_rho ^ 2 * ℓ ^ 2 * Real.log lam ^ 2 := by
      have h1 : 0 ≤ 2 * rho := by linarith
      have h2 : 2 * rho ≤ 2 * (C_rho * ℓ * Real.log lam) := by linarith
      have hsq : (2 * rho) ^ 2 ≤ (2 * (C_rho * ℓ * Real.log lam)) ^ 2 :=
        pow_le_pow_left₀ h1 h2 2
      linarith [show (2 * (C_rho * ℓ * Real.log lam)) ^ 2 =
        4 * C_rho ^ 2 * ℓ ^ 2 * Real.log lam ^ 2 by ring]
    have hpre_nn : 0 ≤ (2 * C * c_tau / Real.exp 1) * K_S := by positivity
    have h3 := mul_le_mul_of_nonneg_left hrho2 hpre_nn
    linarith [show (2 * C * c_tau / Real.exp 1) * K_S *
        (4 * C_rho ^ 2 * ℓ ^ 2 * Real.log lam ^ 2) =
        (8 * C * c_tau * K_S * C_rho ^ 2 / Real.exp 1) * ℓ ^ 2 * Real.log lam ^ 2 by ring]
  have hden_pos : 0 < c_g * c_M * ℓ ^ (3 - κ) :=
    mul_pos (mul_pos hcg hcM) (Real.rpow_pos_of_pos hℓ _)
  have hstep : fluctBoundMw C c_tau K_S rho b g_w M_star ≤
      ((8 * C * c_tau * K_S * C_rho ^ 2 / Real.exp 1) * ℓ ^ 2 * Real.log lam ^ 2) /
        (c_g * c_M * ℓ ^ (3 - κ)) := by
    unfold fluctBoundMw
    calc
      (2 * C * c_tau / Real.exp 1) * K_S * (2 * rho) ^ 2 / (b ^ 3 * g_w * M_star)
          ≤ ((8 * C * c_tau * K_S * C_rho ^ 2 / Real.exp 1) * ℓ ^ 2 * Real.log lam ^ 2) /
              (b ^ 3 * g_w * M_star) :=
            div_le_div_of_nonneg_right hnum_le (by positivity)
      _ ≤ ((8 * C * c_tau * K_S * C_rho ^ 2 / Real.exp 1) * ℓ ^ 2 * Real.log lam ^ 2) /
              (c_g * c_M * ℓ ^ (3 - κ)) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
  have hrpow : ℓ ^ (2 : ℕ) / ℓ ^ (3 - κ) = ℓ ^ (κ - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub hℓ]
    congr 1; norm_num; ring
  have hrew : ((8 * C * c_tau * K_S * C_rho ^ 2 / Real.exp 1) * ℓ ^ 2 * Real.log lam ^ 2) /
      (c_g * c_M * ℓ ^ (3 - κ)) =
      (8 * C * c_tau * K_S * C_rho ^ 2 / (Real.exp 1 * c_g * c_M)) *
        ℓ ^ (κ - 1) * Real.log lam ^ 2 := by
    have h1 : ((8 * C * c_tau * K_S * C_rho ^ 2 / Real.exp 1) * ℓ ^ 2 * Real.log lam ^ 2) /
        (c_g * c_M * ℓ ^ (3 - κ)) =
        (8 * C * c_tau * K_S * C_rho ^ 2 / (Real.exp 1 * c_g * c_M)) *
          (ℓ ^ (2 : ℕ) / ℓ ^ (3 - κ)) * Real.log lam ^ 2 := by
      have hexp : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      have hℓp : ℓ ^ (3 - κ) ≠ 0 := (Real.rpow_pos_of_pos hℓ _).ne'
      field_simp [hexp, hcg.ne', hcM.ne', hℓp]
    rw [h1, hrpow]
  linarith

/-! ### 3. Proposition 10.2 (`prop:expect`): Probability-space expectation assembly -/

/-- **Paper II, Proposition 10.2 (`prop:expect`), fluctuation and covariance-defect bounds**:
combines the good-set bound (`lem:Mw`), global polynomial bounds (`prop:global`), exact
covariance on `G_θ` (`prop:Mprime(b)` + `rem:cov`), and rare bad sets (`prop:SM`, `prop:events`,
`prop:shell`) at `κ_p ≥ D + 9`. -/
theorem prop_expect_assembly {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {S_M B_theta Gamma_rho : Set Ω}
    (hSM_m : MeasurableSet S_M) (hB_m : MeasurableSet B_theta) (hGr_m : MeasurableSet Gamma_rho)
    {Gamma_Xw Rem_sq : Ω → ℝ}
    (hG_int : Integrable Gamma_Xw μ) (hR_int : Integrable Rem_sq μ)
    (_hG_nn : ∀ ω, 0 ≤ Gamma_Xw ω) (_hR_nn : ∀ ω, 0 ≤ Rem_sq ω)
    {α lam κ C_good K_G D κ_p : ℝ}
    (hα : 0 < α) (hlam : 0 < lam)
    (hκ0 : 0 ≤ κ)
    (hCgood : 0 ≤ C_good) (hKG : 0 < K_G)
    (hκp : D + 9 ≤ κ_p)
    (hlog1 : 1 ≤ Real.log lam)
    (hℓ_large : max 1 (max (3 * K_G) (2 * aBar α * K_G)) ≤ locLen α lam)
    -- Good-set fluctuation bound (Lemma 10.1 + Remark 8.3)
    (hG_good : ∀ ω, ω ∉ S_M → ω ∉ B_theta → ω ∉ Gamma_rho →
      Gamma_Xw ω ≤ C_good * locLen α lam ^ (κ - 1) * Real.log lam ^ 2)
    -- Global polynomial bounds (Proposition 8.5)
    (hG_glob : ∀ ω, Gamma_Xw ω ≤ K_G * locLen α lam ^ D)
    (hR_glob : ∀ ω, Rem_sq ω ≤ K_G * locLen α lam ^ D)
    -- Exact covariance on `G_θ = (S_M ∪ B_θ)ᶜ` (Proposition 8.1(b) + Remark 8.5)
    (hR_good : ∀ ω, ω ∉ S_M → ω ∉ B_theta → Rem_sq ω = 0)
    -- Rare bad sets (Propositions 8.2, 8.3, 9.1)
    (hP_SM : μ.real S_M ≤ locLen α lam ^ (-κ_p))
    (hP_B : μ.real B_theta ≤ locLen α lam ^ (-κ_p))
    (hP_Gr : μ.real Gamma_rho ≤ locLen α lam ^ (-κ_p)) :
    (∫ ω, Gamma_Xw ω ∂μ ≤ (C_good + 1) * locLen α lam ^ (κ - 1) * Real.log lam ^ 2) ∧
    (kinCoeff lam * ∫ ω, Rem_sq ω ∂μ ≤ locLen α lam ^ (-1 : ℝ)) ∧
    (kinCoeff lam * ∫ ω, Rem_sq ω ∂μ + ∫ ω, Gamma_Xw ω ∂μ ≤
      (C_good + 2) * locLen α lam ^ (κ - 1) * Real.log lam ^ 2) := by
  set ℓ : ℝ := locLen α lam
  have hℓ1 : 1 ≤ ℓ := (le_max_left _ _).trans hℓ_large
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le zero_lt_one hℓ1
  have hℓ3KG : 3 * K_G ≤ ℓ := (le_max_left _ _).trans ((le_max_right _ _).trans hℓ_large)
  have hℓ2aKG : 2 * aBar α * K_G ≤ ℓ := (le_max_right _ _).trans ((le_max_right _ _).trans hℓ_large)
  -- Measure union bounds
  set Bad_G : Set Ω := S_M ∪ B_theta ∪ Gamma_rho
  set Bad_R : Set Ω := S_M ∪ B_theta
  have hBadG_m : MeasurableSet Bad_G := (hSM_m.union hB_m).union hGr_m
  have hBadR_m : MeasurableSet Bad_R := hSM_m.union hB_m
  have hP_BadR : μ.real Bad_R ≤ 2 * ℓ ^ (-κ_p) := by
    have h1 : μ.real (S_M ∪ B_theta) ≤ μ.real S_M + μ.real B_theta := measureReal_union_le _ _
    linarith
  have hP_BadG : μ.real Bad_G ≤ 3 * ℓ ^ (-κ_p) := by
    have h1 : μ.real (Bad_R ∪ Gamma_rho) ≤ μ.real Bad_R + μ.real Gamma_rho := measureReal_union_le _ _
    linarith
  -- Part 1: `∫ Gamma_Xw`
  have hpart1 : ∫ ω, Gamma_Xw ω ∂μ ≤ (C_good + 1) * ℓ ^ (κ - 1) * Real.log lam ^ 2 := by
    rw [← integral_add_compl hBadG_m hG_int]
    have h_on_good : ∫ ω in Bad_Gᶜ, Gamma_Xw ω ∂μ ≤ C_good * ℓ ^ (κ - 1) * Real.log lam ^ 2 := by
      calc
        ∫ ω in Bad_Gᶜ, Gamma_Xw ω ∂μ
            ≤ ∫ _ω in Bad_Gᶜ, C_good * ℓ ^ (κ - 1) * Real.log lam ^ 2 ∂μ := by
              refine setIntegral_mono_on hG_int.integrableOn (integrableOn_const (measure_ne_top μ _))
                hBadG_m.compl fun ω hω => ?_
              have hnot : ω ∉ S_M ∧ ω ∉ B_theta ∧ ω ∉ Gamma_rho := by
                simp only [Bad_G, mem_compl_iff, mem_union, not_or] at hω
                exact ⟨hω.1.1, hω.1.2, hω.2⟩
              exact hG_good ω hnot.1 hnot.2.1 hnot.2.2
        _ = μ.real Bad_Gᶜ * (C_good * ℓ ^ (κ - 1) * Real.log lam ^ 2) := by
              rw [setIntegral_const, smul_eq_mul]
        _ ≤ 1 * (C_good * ℓ ^ (κ - 1) * Real.log lam ^ 2) := by
              have hprob1 : μ.real Bad_Gᶜ ≤ 1 := by
                have hle : μ Bad_Gᶜ ≤ 1 := prob_le_one
                simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top hle
              exact mul_le_mul_of_nonneg_right hprob1 (by positivity)
        _ = C_good * ℓ ^ (κ - 1) * Real.log lam ^ 2 := one_mul _
    have h_on_bad : ∫ ω in Bad_G, Gamma_Xw ω ∂μ ≤ ℓ ^ (-1 : ℝ) := by
      calc
        ∫ ω in Bad_G, Gamma_Xw ω ∂μ
            ≤ ∫ _ω in Bad_G, K_G * ℓ ^ D ∂μ :=
              setIntegral_mono_on hG_int.integrableOn (integrableOn_const (measure_ne_top μ _))
                hBadG_m fun ω _ => hG_glob ω
        _ = μ.real Bad_G * (K_G * ℓ ^ D) := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ (3 * ℓ ^ (-κ_p)) * (K_G * ℓ ^ D) :=
              mul_le_mul_of_nonneg_right hP_BadG (by positivity)
        _ = (3 * K_G) * ℓ ^ D * ℓ ^ (-κ_p) := by ring
        _ ≤ ℓ ^ (-1 : ℝ) :=
              Budget.absorb (by positivity) (max_le hℓ1 hℓ3KG) (by linarith)
    have hℓ_neg1 : ℓ ^ (-1 : ℝ) ≤ ℓ ^ (κ - 1) * Real.log lam ^ 2 := by
      have h1 : ℓ ^ (-1 : ℝ) ≤ ℓ ^ (κ - 1) :=
        Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith)
      have hlog2 : 1 ≤ Real.log lam ^ 2 := by nlinarith
      calc
        ℓ ^ (-1 : ℝ) ≤ ℓ ^ (κ - 1) := h1
        _ = ℓ ^ (κ - 1) * 1 := (mul_one _).symm
        _ ≤ ℓ ^ (κ - 1) * Real.log lam ^ 2 :=
            mul_le_mul_of_nonneg_left hlog2 (Real.rpow_nonneg hℓ0.le _)
    linarith
  -- Part 2: `c * ∫ Rem_sq`
  have hpart2 : kinCoeff lam * ∫ ω, Rem_sq ω ∂μ ≤ ℓ ^ (-1 : ℝ) := by
    rw [← integral_add_compl hBadR_m hR_int]
    have h_zero : ∫ ω in Bad_Rᶜ, Rem_sq ω ∂μ = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun ω hω => ?_
      simp only [Bad_R, mem_compl_iff, mem_union, not_or] at hω
      exact hR_good ω hω.1 hω.2
    rw [h_zero, add_zero]
    have h_bad : ∫ ω in Bad_R, Rem_sq ω ∂μ ≤ (2 * K_G) * ℓ ^ D * ℓ ^ (-κ_p) := by
      calc
        ∫ ω in Bad_R, Rem_sq ω ∂μ
            ≤ ∫ _ω in Bad_R, K_G * ℓ ^ D ∂μ :=
              setIntegral_mono_on hR_int.integrableOn (integrableOn_const (measure_ne_top μ _))
                hBadR_m fun ω _ => hR_glob ω
        _ = μ.real Bad_R * (K_G * ℓ ^ D) := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ (2 * ℓ ^ (-κ_p)) * (K_G * ℓ ^ D) :=
              mul_le_mul_of_nonneg_right hP_BadR (by positivity)
        _ = (2 * K_G) * ℓ ^ D * ℓ ^ (-κ_p) := by ring
    have hc_eq : kinCoeff lam = aBar α * ℓ ^ (7 : ℝ) :=
      (aBar_mul_locLen_pow_seven hα hlam).symm
    calc
      kinCoeff lam * ∫ ω in Bad_R, Rem_sq ω ∂μ
          ≤ kinCoeff lam * ((2 * K_G) * ℓ ^ D * ℓ ^ (-κ_p)) :=
            mul_le_mul_of_nonneg_left h_bad (kinCoeff_pos hlam).le
      _ = (2 * aBar α * K_G) * ℓ ^ (7 + D) * ℓ ^ (-κ_p) := by
            rw [hc_eq, Real.rpow_add hℓ0]; ring
      _ ≤ ℓ ^ (-1 : ℝ) :=
            Budget.absorb (mul_pos (mul_pos zero_lt_two (aBar_pos hα)) hKG)
              (max_le hℓ1 hℓ2aKG) (by linarith)
  -- Part 3: Combined boost bound
  have hpart3 : kinCoeff lam * ∫ ω, Rem_sq ω ∂μ + ∫ ω, Gamma_Xw ω ∂μ ≤
      (C_good + 2) * ℓ ^ (κ - 1) * Real.log lam ^ 2 := by
    have hℓ_neg1 : ℓ ^ (-1 : ℝ) ≤ ℓ ^ (κ - 1) * Real.log lam ^ 2 := by
      have h1 : ℓ ^ (-1 : ℝ) ≤ ℓ ^ (κ - 1) :=
        Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith)
      have hlog2 : 1 ≤ Real.log lam ^ 2 := by nlinarith
      calc
        ℓ ^ (-1 : ℝ) ≤ ℓ ^ (κ - 1) := h1
        _ = ℓ ^ (κ - 1) * 1 := (mul_one _).symm
        _ ≤ ℓ ^ (κ - 1) * Real.log lam ^ 2 :=
            mul_le_mul_of_nonneg_left hlog2 (Real.rpow_nonneg hℓ0.le _)
    linarith
  exact ⟨hpart1, hpart2, hpart3⟩

/-! ### 4. End-to-end Theorem B (`thm:main`) and Corollary C (`cor:LL`) from Part II inputs -/

/-- Exact non-circular Part II input interface (Paper II, Remark 10.3 `rem:order` and
Section 7 Guide): for a fixed `α > 0` and effective-mass ratio `hE : ℝ → ℝ≥0∞` satisfying
`hE ≥ 1`, for every `κ ∈ (0, 1)` the non-circular choice of design constants, `D`, and
window constants yields an estimator whose boost bound (`lem:consumer`) plus
Proposition 10.2 (`prop:expect`) holds for all sufficiently large `λ`. -/
structure PartIIBoostPackage (α : ℝ) (hE : ℝ → ENNReal) : Prop where
  h_ge_one : ∀ lam : ℝ, 0 < lam → (1 : ENNReal) ≤ hE lam
  expect_bound : ∀ κ : ℝ, 0 < κ → κ < 1 →
    ∃ C_κ > 0, ∃ lam₁ ≥ 1, ∀ lam : ℝ, lam₁ ≤ lam →
      ENNReal.ofReal (kinCoeff lam) / hE lam ≤
        ENNReal.ofReal (C_κ * locLen α lam ^ (κ - 1) * Real.log lam ^ 2)

/-- Conversion from `PartIIBoostPackage` to `CurvatureBoundENN` (`TheoremBAssembly.lean`). -/
theorem curvatureBoundENN_of_partIIBoostPackage {α : ℝ} {hE : ℝ → ENNReal}
    (pkg : PartIIBoostPackage α hE) : CurvatureBoundENN hE (aBar α) := by
  intro κ hκ0 hκ1
  obtain ⟨C_κ, hCpos, lam₁, _, hbd⟩ := pkg.expect_bound κ hκ0 hκ1
  exact ⟨C_κ, lam₁, hCpos, fun lam hlam => hbd lam hlam⟩

/-- **Paper II, Theorem B (`thm:main`) and Corollary C (`cor:LL`)** from `PartIIBoostPackage`:
every conclusion of Theorem 2.5 and Corollary 2.6 follows unconditionally in `ENNReal`. -/
theorem theorem_B_and_C_of_partIIBoostPackage {α : ℝ} (hα : 0 < α) {hE : ℝ → ENNReal}
    (pkg : PartIIBoostPackage α hE) :
    (Tendsto (fun lam : ℝ => hE lam / ENNReal.ofReal lam) atTop (𝓝 ⊤) ∧
      (∀ ε : ℝ, 0 < ε → ∃ lam_ε : ℝ, 1 ≤ lam_ε ∧ ∀ lam : ℝ, lam_ε ≤ lam →
        ENNReal.ofReal (lam ^ ((8 : ℝ) / 7 - ε)) ≤ hE lam) ∧
      0 < iota_gen hE ∧
      (∃ lam_star : ℝ, 1 ≤ lam_star ∧
        (∀ lam : ℝ, lam_star ≤ lam → ENNReal.ofReal lam ≤ hE lam) ∧
        (∀ lam : ℝ, 0 < lam → ENNReal.ofReal (lam_star⁻¹ * lam) ≤ hE lam))) ∧
    ((∀ Λ m_phys : ℝ, 0 < Λ → ENNReal.ofReal (m_phys / Λ) < iota_gen hE →
        ∀ m : ℝ, 0 < m → massMapENN hE Λ m ≠ ENNReal.ofReal m_phys) ∧
      (∀ Λ m_phys m : ℝ, 0 < Λ → 0 < m_phys → 0 < m →
        massMapENN hE Λ m = ENNReal.ofReal m_phys →
        ENNReal.ofReal Λ ≤ ENNReal.ofReal m_phys / iota_gen hE)) := by
  have hcb := curvatureBoundENN_of_partIIBoostPackage pkg
  have hB := theorem_B_of_curvatureBound_enn (aBar_pos hα) pkg.h_ge_one hcb
  exact ⟨hB, corollary_C_enn hB.2.2.1⟩

/-! ### 5. Asymptotic verification of Design (D1)–(D5) and Lemma F.4 `(G),(H),(L)` -/

/-- **Paper II, Proposition 9.1 Step 7 (`κ > 0` seam threshold ratio)**:
for every `κ > 0` and any constants `C_b, C_t ≥ 0`,
`(C_b * log ℓ + C_t * log ℓ) / ℓ^κ → 0` as `ℓ → ∞`. -/
theorem seam_threshold_ratio_tendsto_zero {κ C_b C_t : ℝ} (hκ : 0 < κ) :
    Tendsto (fun ℓ : ℝ => (C_b * Real.log ℓ + C_t * Real.log ℓ) / ℓ ^ κ) atTop (𝓝 0) := by
  have hlog := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  -- Use `isLittleO_log_rpow_atTop`: `log ℓ = o(ℓ^κ)`!
  have ho : (fun ℓ : ℝ => Real.log ℓ) =o[atTop] (fun ℓ : ℝ => ℓ ^ κ) :=
    isLittleO_log_rpow_atTop hκ
  have ht : Tendsto (fun ℓ : ℝ => Real.log ℓ / ℓ ^ κ) atTop (𝓝 0) :=
    ho.tendsto_div_nhds_zero
  have hsum : (fun ℓ : ℝ => (C_b * Real.log ℓ + C_t * Real.log ℓ) / ℓ ^ κ) =
      fun ℓ : ℝ => (C_b + C_t) * (Real.log ℓ / ℓ ^ κ) := by
    ext ℓ; ring
  rw [hsum]
  simpa using ht.const_mul (C_b + C_t)

/-- **Paper II, Proposition 9.1 Step 2 & Step 6 (`b = C_b ⌊log ℓ⌋` selection ratio)**:
for `b ≍ log ℓ`, `(log ℓ)² / (log ℓ)⁶ = (log ℓ)⁻⁴ → 0` as `ℓ → ∞`. -/
theorem softmax_selection_ratio_tendsto_zero (C : ℝ) :
    Tendsto (fun ℓ : ℝ => C * (Real.log ℓ) ^ 2 / (Real.log ℓ) ^ 6) atTop (𝓝 0) := by
  have hev : (fun ℓ : ℝ => C * (Real.log ℓ) ^ 2 / (Real.log ℓ) ^ 6) =ᶠ[atTop]
      fun ℓ : ℝ => C * ((Real.log ℓ) ^ 4)⁻¹ := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with ℓ hℓ
    have hlog : Real.log ℓ ≠ 0 := (Real.log_pos hℓ).ne'
    field_simp [hlog]
  refine Tendsto.congr' hev.symm ?_
  have hpow : Tendsto (fun ℓ : ℝ => (Real.log ℓ) ^ 4) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp Real.tendsto_log_atTop
  simpa using (tendsto_inv_atTop_zero.comp hpow).const_mul C

/-- **Paper II, Definition 8.4 (D5)**: for any `K_d ≥ K + 1` and any constant `C_r`
bounding `(r_in^eff + R_c) / ℓ`, eventually `r_rel = K_d ℓ log λ > r_near + R_c` where
`r_near = r_in^eff + K ℓ log λ`. -/
theorem design_D5_rrel_gt_rnear {α K K_d C_r : ℝ} (hα : 0 < α) (hKd : K + 1 ≤ K_d) :
    ∀ᶠ lam in atTop,
      C_r * locLen α lam + K * locLen α lam * Real.log lam <
        K_d * locLen α lam * Real.log lam := by
  filter_upwards [eventually_gt_atTop (max 1 (Real.exp (C_r + 1)))] with lam hlam
  have hlam1 : 1 < lam := lt_of_le_of_lt (le_max_left _ _) hlam
  have hlam_e : Real.exp (C_r + 1) < lam := lt_of_le_of_lt (le_max_right _ _) hlam
  have hlam0 : 0 < lam := by linarith
  have hℓ : 0 < locLen α lam := locLen_pos hα hlam0
  have hlog : C_r + 1 < Real.log lam := by
    rw [← Real.log_exp (C_r + 1)]
    exact Real.log_lt_log (Real.exp_pos _) hlam_e
  have h1 : (K + 1) * Real.log lam ≤ K_d * Real.log lam := by
    have hlog_pos : 0 < Real.log lam := Real.log_pos hlam1
    nlinarith
  nlinarith

/-- **Paper II, Appendix F Lemma F.4 (`lem:edge`), condition (L) asymptotic check**:
for `L_* = K ℓ log λ`, `a g_s ≍ ℓ⁻²`, `c = ā ℓ⁷`, and `C̄_g ≤ C_bar ℓ⁻⁵`, the right-hand side
`a g_s √(c / C̄_g) ≍ ℓ⁴` eventually exceeds `L_* = K ℓ log λ` for every fixed `K > 0`. -/
theorem lemma_edge_cond_L_eventually {α a c_g C_bar K : ℝ}
    (hα : 0 < α) (ha : 0 < a) (hcg : 0 < c_g) (hCbar : 0 < C_bar) :
    ∀ᶠ lam in atTop,
      K * locLen α lam * Real.log lam ≤
        a * (c_g * locLen α lam ^ (-2 : ℝ)) *
          Real.sqrt (kinCoeff lam / (C_bar * locLen α lam ^ (-5 : ℝ))) := by
  -- RHS equals `(a * c_g * √(ā / C_bar)) * ℓ⁴`!
  set coef : ℝ := a * c_g * Real.sqrt (aBar α / C_bar)
  have hcoef : 0 < coef := mul_pos (mul_pos ha hcg) (Real.sqrt_pos.2 (div_pos (aBar_pos hα) hCbar))
  -- Compare `K * (7 log ℓ + log(π ā))` against `coef * ℓ³`
  have ht_log : Tendsto (fun ℓ : ℝ => Real.log ℓ / ℓ ^ (3 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 3)).tendsto_div_nhds_zero
  have ht_inv : Tendsto (fun ℓ : ℝ => 1 / ℓ ^ (3 : ℝ)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3))).congr
      (fun ℓ => by simp [one_div])
  have ht_tot : Tendsto
      (fun ℓ : ℝ => (K * (7 * Real.log ℓ + Real.log (π * aBar α))) / ℓ ^ (3 : ℝ)) atTop (𝓝 0) := by
    have heq : (fun ℓ : ℝ => (K * (7 * Real.log ℓ + Real.log (π * aBar α))) / ℓ ^ (3 : ℝ)) =
        fun ℓ : ℝ => (7 * K) * (Real.log ℓ / ℓ ^ (3 : ℝ)) +
          (K * Real.log (π * aBar α)) * (1 / ℓ ^ (3 : ℝ)) := by
      ext ℓ; ring
    rw [heq]
    simpa using (ht_log.const_mul (7 * K)).add (ht_inv.const_mul (K * Real.log (π * aBar α)))
  have hev_ℓ : ∀ᶠ ℓ in atTop,
      (K * (7 * Real.log ℓ + Real.log (π * aBar α))) / ℓ ^ (3 : ℝ) ≤ coef :=
    ht_tot.eventually (Iic_mem_nhds hcoef)
  have hev_lam := (tendsto_locLen_atTop hα).eventually hev_ℓ
  filter_upwards [hev_lam, eventually_gt_atTop (0 : ℝ)] with lam hrat hlam
  set ℓ : ℝ := locLen α lam
  have hℓ : 0 < ℓ := locLen_pos hα hlam
  have hℓ3 : 0 < ℓ ^ (3 : ℝ) := Real.rpow_pos_of_pos hℓ 3
  have hrhs : a * (c_g * ℓ ^ (-2 : ℝ)) * Real.sqrt (kinCoeff lam / (C_bar * ℓ ^ (-5 : ℝ))) =
      coef * ℓ ^ (4 : ℝ) := by
    have hc : kinCoeff lam = aBar α * ℓ ^ (7 : ℝ) := (aBar_mul_locLen_pow_seven hα hlam).symm
    have harg : kinCoeff lam / (C_bar * ℓ ^ (-5 : ℝ)) = (aBar α / C_bar) * ℓ ^ (12 : ℝ) := by
      rw [hc]
      have hdiv : ℓ ^ (7 : ℝ) / ℓ ^ (-5 : ℝ) = ℓ ^ (12 : ℝ) := by
        rw [← Real.rpow_sub hℓ]; norm_num
      calc
        aBar α * ℓ ^ (7 : ℝ) / (C_bar * ℓ ^ (-5 : ℝ))
            = (aBar α / C_bar) * (ℓ ^ (7 : ℝ) / ℓ ^ (-5 : ℝ)) := by ring
        _ = (aBar α / C_bar) * ℓ ^ (12 : ℝ) := by rw [hdiv]
    have hsqrt : Real.sqrt ((aBar α / C_bar) * ℓ ^ (12 : ℝ)) =
        Real.sqrt (aBar α / C_bar) * ℓ ^ (6 : ℝ) := by
      rw [Real.sqrt_mul (div_pos (aBar_pos hα) hCbar).le]
      congr 1
      have h12 : ℓ ^ (12 : ℝ) = (ℓ ^ (6 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ.le]; norm_num
      rw [h12, Real.sqrt_sq (Real.rpow_nonneg hℓ.le _)]
    rw [harg, hsqrt]
    have hadd : ℓ ^ (-2 : ℝ) * ℓ ^ (6 : ℝ) = ℓ ^ (4 : ℝ) := by
      rw [← Real.rpow_add hℓ]; norm_num
    dsimp only [coef]
    calc
      a * (c_g * ℓ ^ (-2 : ℝ)) * (Real.sqrt (aBar α / C_bar) * ℓ ^ (6 : ℝ))
          = (a * c_g * Real.sqrt (aBar α / C_bar)) * (ℓ ^ (-2 : ℝ) * ℓ ^ (6 : ℝ)) := by ring
      _ = (a * c_g * Real.sqrt (aBar α / C_bar)) * ℓ ^ (4 : ℝ) := by rw [hadd]
  rw [hrhs, log_lam_eq_seven_log_locLen hα hlam]
  change K * ℓ * (7 * Real.log ℓ + Real.log (π * aBar α)) ≤ coef * ℓ ^ (4 : ℝ)
  have h1 : K * (7 * Real.log ℓ + Real.log (π * aBar α)) ≤ coef * ℓ ^ (3 : ℝ) :=
    (div_le_iff₀ hℓ3).1 hrat
  have h2 := mul_le_mul_of_nonneg_left h1 hℓ.le
  have hℓ4 : ℓ * (coef * ℓ ^ (3 : ℝ)) = coef * ℓ ^ (4 : ℝ) := by
    have hpow : ℓ * ℓ ^ (3 : ℝ) = ℓ ^ (4 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one ℓ]
      rw [← Real.rpow_add hℓ]; norm_num
    calc
      ℓ * (coef * ℓ ^ (3 : ℝ)) = coef * (ℓ * ℓ ^ (3 : ℝ)) := by ring
      _ = coef * ℓ ^ (4 : ℝ) := by rw [hpow]
  calc
    K * ℓ * (7 * Real.log ℓ + Real.log (π * aBar α))
        = ℓ * (K * (7 * Real.log ℓ + Real.log (π * aBar α))) := by ring
    _ ≤ ℓ * (coef * ℓ ^ (3 : ℝ)) := h2
    _ = coef * ℓ ^ (4 : ℝ) := hℓ4

/-- **Paper II, Remark 10.4 (`rem:budget`), rate constant `c_ev` and window constant `K`**:
for `μ'_1 ≥ c₁ ℓ⁵` with `c₁ > 0`, `a > 1`, `η > 0`, the exponent in Lemma F.4 with
`L_* = K ℓ log λ` satisfies
`exp(-2 ((a - 1) / a) √(2 η μ'_1 / c) L_*) ≤ λ^(-c_ev K)`
where `c_ev = 2 ((a - 1) / a) √(2 η c₁ / ā) > 0` does NOT depend on `K` or `λ`! -/
theorem lemma_edge_rate_bound {α lam a η c₁ μ₁' K : ℝ}
    (hα : 0 < α) (hlam1 : 1 ≤ lam) (ha : 1 < a) (hη : 0 < η)
    (hc₁ : 0 < c₁) (hK : 0 ≤ K)
    (hμ : c₁ * locLen α lam ^ (5 : ℝ) ≤ μ₁') :
    let c_ev : ℝ := 2 * ((a - 1) / a) * Real.sqrt (2 * η * c₁ / aBar α)
    Real.exp (-2 * ((a - 1) / a) * Real.sqrt (2 * η * μ₁' / kinCoeff lam) *
      (K * locLen α lam * Real.log lam)) ≤ lam ^ (-c_ev * K) := by
  intro c_ev
  have hlam0 : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
  have haBar : 0 < aBar α := aBar_pos hα
  have hℓ : 0 < locLen α lam := locLen_pos hα hlam0
  have hlog : 0 ≤ Real.log lam := Real.log_nonneg hlam1
  have ha0 : 0 < a := by linarith
  have hratio : c₁ / (aBar α * locLen α lam ^ (2 : ℝ)) ≤ μ₁' / kinCoeff lam := by
    have hc : kinCoeff lam = aBar α * locLen α lam ^ (7 : ℝ) :=
      (aBar_mul_locLen_pow_seven hα hlam0).symm
    rw [hc]
    have h1 : c₁ * locLen α lam ^ (5 : ℝ) / (aBar α * locLen α lam ^ (7 : ℝ)) =
        c₁ / (aBar α * locLen α lam ^ (2 : ℝ)) := by
      have h7 : locLen α lam ^ (7 : ℝ) = locLen α lam ^ (5 : ℝ) * locLen α lam ^ (2 : ℝ) := by
        rw [← Real.rpow_add hℓ]; norm_num
      have h5ne : locLen α lam ^ (5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hℓ 5).ne'
      rw [h7]; field_simp [h5ne, haBar.ne', (Real.rpow_pos_of_pos hℓ 2).ne']
    rw [← h1]
    exact div_le_div_of_nonneg_right hμ (by positivity)
  have hsqrt_ge : Real.sqrt (2 * η * c₁ / aBar α) / locLen α lam ≤
      Real.sqrt (2 * η * μ₁' / kinCoeff lam) := by
    have hmul : (2 * η * c₁ / aBar α) / locLen α lam ^ (2 : ℝ) ≤ 2 * η * μ₁' / kinCoeff lam := by
      have heq : (2 * η * c₁ / aBar α) / locLen α lam ^ (2 : ℝ) =
          2 * η * (c₁ / (aBar α * locLen α lam ^ (2 : ℝ))) := by ring
      have heq2 : 2 * η * μ₁' / kinCoeff lam = 2 * η * (μ₁' / kinCoeff lam) := by ring
      rw [heq, heq2]
      exact mul_le_mul_of_nonneg_left hratio (by positivity)
    have hsq_eq : Real.sqrt ((2 * η * c₁ / aBar α) / locLen α lam ^ (2 : ℝ)) =
        Real.sqrt (2 * η * c₁ / aBar α) / locLen α lam := by
      rw [Real.sqrt_div (by positivity)]
      congr 1
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.sqrt_sq hℓ.le]
    rw [← hsq_eq]
    exact Real.sqrt_le_sqrt hmul
  have hexp_le : -2 * ((a - 1) / a) * Real.sqrt (2 * η * μ₁' / kinCoeff lam) *
      (K * locLen α lam * Real.log lam) ≤ (-c_ev * K) * Real.log lam := by
    have hpre_nn : 0 ≤ 2 * ((a - 1) / a) := by positivity
    have hfac_nn : 0 ≤ K * locLen α lam * Real.log lam := by positivity
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsqrt_ge hpre_nn) hfac_nn
    have hcancel : 2 * ((a - 1) / a) * (Real.sqrt (2 * η * c₁ / aBar α) / locLen α lam) *
        (K * locLen α lam * Real.log lam) = (c_ev * K) * Real.log lam := by
      dsimp only [c_ev]
      field_simp [hℓ.ne']
    linarith
  rw [Real.rpow_def_of_pos hlam0, mul_comm (Real.log lam)]
  exact Real.exp_le_exp.2 hexp_le

end PauliFierzUV.PaperII
