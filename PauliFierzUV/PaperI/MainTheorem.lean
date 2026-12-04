import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PauliFierzUV.PaperI.RelativeError

/-!
# Paper I, Main Theorems (`thm:main`, `cor:limit`, `cor:virial`, `rem:window`)

Paper I is arXiv:2610.34122. Combining the upper bound (`UpperBound.paperI_theorem_1_1_a`),
the unconditional discharge of Proposition 8.3 (`RelativeError.paperI_relErr`) via
`FinalAssembly.main_lower_from_relerr`, and the physical-to-working unit conversions and virial
discharge in `ModelAndScaling`, this module proves all main theorems of Paper I unconditionally
in physical units on the concrete spinless Pauli–Fierz Hamiltonian:

1. **Theorem 1.1(b) (`thm:main(b)`)** (`paperI_theorem_1_1_b_working`, `paperI_theorem_1_1_b`,
   `paperI_theorem_1_1_b_mul`, `fiberGroundEnergy_zero_lower`), and the combined **Theorem 1.1**
   (`paperI_theorem_1_1`, `paperI_theorem_1_1_asymp`).
2. **Corollary 1.2 (`cor:limit`)** (`paperI_corollary_1_2`) and all three uniform specializations:
   - Case (i): fixed `α > 0` as `Λ → ∞` (`paperI_corollary_1_2_i`),
   - Case (ii): uniform in `Λ^{-2/5 + δ} ≤ α ≤ Λ^{1 - δ}` for fixed `δ ∈ (0, 2/5)` as `Λ → ∞`
     (`paperI_corollary_1_2_ii`),
   - Case (iii): uniform in `0 < α ≤ α₂` for fixed `α₂ > 0` as `α^{5/2} Λ → ∞`
     (`paperI_corollary_1_2_iii`).
3. **Corollary 8.4 (`cor:virial`)** (`paperI_corollary_8_4`): unconditional virial-type energy
   partition `⟨𝒯⟩ / E_0 → 5 / 7` and `⟨H_f⟩ / E_0 → 2 / 7` in all approximate ground states in
   the regime of Corollary 1.2.
4. **Remark 3.6 (`rem:window`)** (`paperI_remark_3_6_window`): in the sub-crossover regime
   `α^{5/2} Λ → 0`, `E_0(α, Λ) / (c_α α^{2/7} Λ^{12/7}) → 0`.
-/

noncomputable section

open Real Filter Topology Set

namespace PauliFierzUV.PaperI

open PauliFierzUV.Foundations.MinimalCoupling
open PauliFierzUV.Statements

/-! ### Section 1: Theorem 1.1(b) and Combined Theorem 1.1 -/

section Theorem11

/-- **Paper I, Theorem 1.1(b) in working units (`Λ = π`, `λ = e² ℓ⁷`)**:
for every `ε ∈ (0, 1)`, there exist `ℓ₀, Ξ₀, κ₀ > 0` such that for all `e2 > 0` and `ℓ ≥ ℓ₀`
with `e2 * ℓ² ≥ Ξ₀` and `log(2 + e2) ≤ κ₀ ℓ^{1/3}`,
`1 - ε ≤ E_0(H^{(λ)}) / F_λ[β]`. -/
theorem paperI_theorem_1_1_b_working {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ ℓ₀ Ξ₀ κ₀ : ℝ, 0 < ℓ₀ ∧ 0 < Ξ₀ ∧ 0 < κ₀ ∧
      ∀ {e2 ℓ : ℝ}, 0 < e2 → ℓ₀ ≤ ℓ → Ξ₀ ≤ e2 * ℓ ^ 2 →
        Real.log (2 + e2) ≤ κ₀ * ℓ ^ (1 / 3 : ℝ) →
        1 - ε ≤ E0_working (e2 * ℓ ^ 7) (Real.sqrt e2) /
          F_inf (e2 * ℓ ^ 7) ((Real.pi / 6) * Real.sqrt e2 * Real.sqrt (e2 * ℓ ^ 7)) := by
  obtain ⟨ℓ₀, Ξ₀, κ₀, hℓ₀, hΞ₀, hκ₀, hmain⟩ :=
    main_lower_from_relerr paperIWorkingRel paperI_s0 paperI_C paperI_C_pos paperI_relErr ε hε hε1
  refine ⟨ℓ₀, Ξ₀, κ₀, hℓ₀, hΞ₀, hκ₀, fun he2 hℓ hΞ hκ => ?_⟩
  have hrel := hmain _ _ he2 hℓ hΞ hκ
  unfold paperIWorkingRel at hrel
  linarith

/-- **Paper I, Theorem 1.1(b) (`thm:main(b)`) in physical units**:
for every `ε ∈ (0, 1)`, there exist `ℓ₀, Ξ₀, κ₀ > 0` such that for all `α > 0` and `Λ > 0`
with `ell_I α Λ ≥ ℓ₀`, `Xi_I α Λ ≥ Ξ₀`, and `log(2 + 4π α) ≤ κ₀ (ell_I α Λ)^{1/3}`,
`1 - ε ≤ E_0(α, Λ) / (c_α α^{2/7} Λ^{12/7}) ≤ E_LL(α, Λ) / (c_α α^{2/7} Λ^{12/7})`. -/
theorem paperI_theorem_1_1_b {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ ℓ₀ Ξ₀ κ₀ : ℝ, 0 < ℓ₀ ∧ 0 < Ξ₀ ∧ 0 < κ₀ ∧
      ∀ {α Λ : ℝ}, 0 < α → 0 < Λ →
        ℓ₀ ≤ ell_I α Λ →
        Ξ₀ ≤ Xi_I α Λ →
        Real.log (2 + 4 * Real.pi * α) ≤ κ₀ * (ell_I α Λ) ^ (1 / 3 : ℝ) →
        1 - ε ≤ E0 α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) ∧
        E0 α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) ≤
          E_LL α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) := by
  obtain ⟨ℓ₀, Ξ₀, κ₀, hℓ₀, hΞ₀, hκ₀, hw⟩ := paperI_theorem_1_1_b_working hε hε1
  refine ⟨ℓ₀, Ξ₀, κ₀, hℓ₀, hΞ₀, hκ₀, fun {α Λ} hα hΛ hℓ hΞ hκ => ?_⟩
  have hpi := Real.pi_pos
  have he2_pos : 0 < 4 * Real.pi * α := by positivity
  have hbundle := paperI_unit_conversions_bundle hα hΛ
  set e : ℝ := Real.sqrt (4 * Real.pi * α)
  set lam : ℝ := workingLambda Λ
  have he_sq : e ^ 2 = 4 * Real.pi * α := hbundle.1
  have hlam_eq : lam = (4 * Real.pi * α) * (ell_I α Λ) ^ 7 := by
    have h1 := hbundle.2.2.1
    have h2 := hbundle.2.2.2.1
    dsimp only [e, lam] at h1 h2 ⊢
    rw [he_sq, h2] at h1
    exact h1
  have hXi_eq : Xi_I α Λ = (4 * Real.pi * α) * (ell_I α Λ) ^ 2 := rfl
  have hlow := hw he2_pos hℓ (hXi_eq ▸ hΞ) hκ
  have hbeta_eq : (Real.pi / 6) * Real.sqrt (4 * Real.pi * α) * Real.sqrt lam =
      workingBeta e Λ := rfl
  rw [← hlam_eq, hbeta_eq] at hlow
  have hrat := E0_ratio_physical_eq_working hα hΛ
  dsimp only at hrat
  have hE0_ge : 1 - ε ≤ E0 α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) := by
    rw [hrat]; exact hlow
  have hden_pos : 0 < c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ) := by
    have hc := c_alpha_pos; positivity
  exact ⟨hE0_ge, div_le_div_of_nonneg_right (E0_le_E_LL hΛ) hden_pos.le⟩

/-- **Paper I, Theorem 1.1(b) — Multiplicative Physical-Unit Form**:
`(1 - ε) (c_α α^{2/7} Λ^{12/7}) ≤ E_0(α, Λ) ≤ E_LL(α, Λ)`. -/
theorem paperI_theorem_1_1_b_mul {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ ℓ₀ Ξ₀ κ₀ : ℝ, 0 < ℓ₀ ∧ 0 < Ξ₀ ∧ 0 < κ₀ ∧
      ∀ {α Λ : ℝ}, 0 < α → 0 < Λ →
        ℓ₀ ≤ ell_I α Λ →
        Ξ₀ ≤ Xi_I α Λ →
        Real.log (2 + 4 * Real.pi * α) ≤ κ₀ * (ell_I α Λ) ^ (1 / 3 : ℝ) →
        (1 - ε) * (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) ≤ E0 α Λ ∧
        E0 α Λ ≤ E_LL α Λ := by
  obtain ⟨ℓ₀, Ξ₀, κ₀, hℓ₀, hΞ₀, hκ₀, hb⟩ := paperI_theorem_1_1_b hε hε1
  refine ⟨ℓ₀, Ξ₀, κ₀, hℓ₀, hΞ₀, hκ₀, fun {α Λ} hα hΛ hℓ hΞ hκ => ?_⟩
  have hden_pos : 0 < c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ) := by
    have hc := c_alpha_pos; positivity
  have h := hb hα hΛ hℓ hΞ hκ
  exact ⟨(le_div_iff₀ hden_pos).mp h.1, E0_le_E_LL hΛ⟩

/-- **Zero-momentum fiber ground-state energy lower bound (physical units, `m = 1`)**:
under the hypotheses of Theorem 1.1(b),
`(1 - ε) (c_α α^{2/7} Λ^{12/7}) ≤ fiberGroundEnergy 1 Λ (√(4π α)) 0`. -/
theorem fiberGroundEnergy_zero_lower {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ ℓ₀ Ξ₀ κ₀ : ℝ, 0 < ℓ₀ ∧ 0 < Ξ₀ ∧ 0 < κ₀ ∧
      ∀ {α Λ : ℝ}, 0 < α → 0 < Λ →
        ℓ₀ ≤ ell_I α Λ →
        Ξ₀ ≤ Xi_I α Λ →
        Real.log (2 + 4 * Real.pi * α) ≤ κ₀ * (ell_I α Λ) ^ (1 / 3 : ℝ) →
        (1 - ε) * (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) ≤
          fiberGroundEnergy 1 Λ (Real.sqrt (4 * Real.pi * α)) 0 := by
  obtain ⟨ℓ₀, Ξ₀, κ₀, hℓ₀, hΞ₀, hκ₀, hb⟩ := paperI_theorem_1_1_b_mul hε hε1
  refine ⟨ℓ₀, Ξ₀, κ₀, hℓ₀, hΞ₀, hκ₀, fun {α Λ} hα hΛ hℓ hΞ hκ => ?_⟩
  have heq : fiberGroundEnergy 1 Λ (Real.sqrt (4 * Real.pi * α)) 0 = E0 α Λ := by
    rw [← E0_full_eq_fiberGroundEnergy_zero one_pos hΛ, div_one, E0_full_charge_sign]
    rfl
  rw [heq]
  exact (hb hα hΛ hℓ hΞ hκ).1

/-- **Paper I, Theorem 1.1 (`thm:main`) — Full Combined Upper and Lower Bounds**:
(a) explicit upper bound `E_0 / D ≤ E_LL / D ≤ 1 + ε_+(ℓ)` with `ε_+(ℓ) ≤ C ℓ^{-1/2} → 0` for
`ℓ ≥ 1`;
(b) sharp lower bound `1 - ε ≤ E_0 / D ≤ E_LL / D` for every `ε ∈ (0, 1)` once `ℓ ≥ ℓ₀`,
`Ξ ≥ Ξ₀`, and `log(2 + 4π α) ≤ κ₀ ℓ^{1/3}`. -/
theorem paperI_theorem_1_1 :
    (∃ ε_plus : ℝ → ℝ,
      Tendsto ε_plus atTop (𝓝 0) ∧
      (∃ C > 0, ∀ ell : ℝ, 1 ≤ ell → ε_plus ell ≤ C * ell ^ (-(1 / 2 : ℝ))) ∧
      ∀ {α Λ : ℝ}, 0 < α → 0 < Λ → 1 ≤ ell_I α Λ →
        E0 α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) ≤
          E_LL α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) ∧
        E_LL α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) ≤
          1 + ε_plus (ell_I α Λ)) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ ℓ₀ Ξ₀ κ₀ : ℝ, 0 < ℓ₀ ∧ 0 < Ξ₀ ∧ 0 < κ₀ ∧
        ∀ {α Λ : ℝ}, 0 < α → 0 < Λ →
          ℓ₀ ≤ ell_I α Λ →
          Ξ₀ ≤ Xi_I α Λ →
          Real.log (2 + 4 * Real.pi * α) ≤ κ₀ * (ell_I α Λ) ^ (1 / 3 : ℝ) →
          1 - ε ≤ E0 α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) ∧
          E0 α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) ≤
            E_LL α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ))) :=
  ⟨paperI_theorem_1_1_a, fun _ hε hε1 => paperI_theorem_1_1_b hε hε1⟩

/-- **Asymptotic form of Theorem 1.1 (`thm:main`)**:
along any filter `l` with `α > 0`, `Λ > 0`, `ell_I α Λ → ∞`, `Xi_I α Λ → ∞`, and
`log(2 + 4π α) / (ell_I α Λ)^{1/3} → 0`,
`E_0 / (c_α α^{2/7} Λ^{12/7}) → 1`, `E_LL / (c_α α^{2/7} Λ^{12/7}) → 1`, and `E_0 / E_LL → 1`. -/
theorem paperI_theorem_1_1_asymp {ι : Type*} {l : Filter ι} {α Λ : ι → ℝ}
    (hpos : ∀ᶠ i in l, 0 < α i ∧ 0 < Λ i)
    (hℓ : Tendsto (fun i => ell_I (α i) (Λ i)) l atTop)
    (hΞ : Tendsto (fun i => Xi_I (α i) (Λ i)) l atTop)
    (hlog : Tendsto (fun i => Real.log (2 + 4 * Real.pi * α i) /
      (ell_I (α i) (Λ i)) ^ (1 / 3 : ℝ)) l (𝓝 0)) :
    Tendsto (fun i => E0 (α i) (Λ i) /
      (c_alpha * (α i) ^ (2 / 7 : ℝ) * (Λ i) ^ (12 / 7 : ℝ))) l (𝓝 1) ∧
    Tendsto (fun i => E_LL (α i) (Λ i) /
      (c_alpha * (α i) ^ (2 / 7 : ℝ) * (Λ i) ^ (12 / 7 : ℝ))) l (𝓝 1) ∧
    Tendsto (fun i => E0 (α i) (Λ i) / E_LL (α i) (Λ i)) l (𝓝 1) := by
  obtain ⟨ε_plus, hε_lim, _, hup⟩ := paperI_theorem_1_1_a
  have hboth : ∀ δ : ℝ, 0 < δ →
      ∀ᶠ i in l,
        1 - δ ≤ E0 (α i) (Λ i) /
          (c_alpha * (α i) ^ (2 / 7 : ℝ) * (Λ i) ^ (12 / 7 : ℝ)) ∧
        E0 (α i) (Λ i) /
          (c_alpha * (α i) ^ (2 / 7 : ℝ) * (Λ i) ^ (12 / 7 : ℝ)) ≤
          E_LL (α i) (Λ i) /
            (c_alpha * (α i) ^ (2 / 7 : ℝ) * (Λ i) ^ (12 / 7 : ℝ)) ∧
        E_LL (α i) (Λ i) /
          (c_alpha * (α i) ^ (2 / 7 : ℝ) * (Λ i) ^ (12 / 7 : ℝ)) ≤ 1 + δ := by
    intro δ hδ
    set ε : ℝ := min (δ / 2) (1 / 2)
    have hε0 : 0 < ε := lt_min (by positivity) (by norm_num)
    have hε1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hεδ : ε ≤ δ := (min_le_left _ _).trans (by linarith)
    obtain ⟨ℓ₀, Ξ₀, κ₀, hℓ₀, _, hκ₀, hlow⟩ := paperI_theorem_1_1_b hε0 hε1
    have hεp_ev : ∀ᶠ i in l, ε_plus (ell_I (α i) (Λ i)) < δ :=
      (hε_lim.comp hℓ).eventually (gt_mem_nhds hδ)
    have hℓ_ev : ∀ᶠ i in l, max ℓ₀ 1 ≤ ell_I (α i) (Λ i) := hℓ.eventually_ge_atTop (max ℓ₀ 1)
    have hΞ_ev : ∀ᶠ i in l, Ξ₀ ≤ Xi_I (α i) (Λ i) := hΞ.eventually_ge_atTop Ξ₀
    have hlog_ev : ∀ᶠ i in l,
        Real.log (2 + 4 * Real.pi * α i) / (ell_I (α i) (Λ i)) ^ (1 / 3 : ℝ) < κ₀ :=
      hlog.eventually (gt_mem_nhds hκ₀)
    filter_upwards [hpos, hℓ_ev, hΞ_ev, hlog_ev, hεp_ev] with i ⟨hαi, hΛi⟩ hℓi hΞi hlogi hεpi
    have hℓ1 : 1 ≤ ell_I (α i) (Λ i) := (le_max_right ℓ₀ 1).trans hℓi
    have hℓ_pos : 0 < ell_I (α i) (Λ i) := lt_of_lt_of_le one_pos hℓ1
    have hκi : Real.log (2 + 4 * Real.pi * α i) ≤ κ₀ * (ell_I (α i) (Λ i)) ^ (1 / 3 : ℝ) :=
      ((div_lt_iff₀ (Real.rpow_pos_of_pos hℓ_pos _)).mp hlogi).le
    have hL := hlow hαi hΛi ((le_max_left ℓ₀ 1).trans hℓi) hΞi hκi
    have hU := hup hαi hΛi hℓ1
    exact ⟨by linarith, hL.2, by linarith⟩
  have hE0_lim : Tendsto (fun i => E0 (α i) (Λ i) /
      (c_alpha * (α i) ^ (2 / 7 : ℝ) * (Λ i) ^ (12 / 7 : ℝ))) l (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [hboth (δ / 2) (by positivity)] with i ⟨h1, h2, h3⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hELL_lim : Tendsto (fun i => E_LL (α i) (Λ i) /
      (c_alpha * (α i) ^ (2 / 7 : ℝ) * (Λ i) ^ (12 / 7 : ℝ))) l (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [hboth (δ / 2) (by positivity)] with i ⟨h1, h2, h3⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hratio_lim : Tendsto (fun i => E0 (α i) (Λ i) / E_LL (α i) (Λ i)) l (𝓝 1) := by
    have hq := hE0_lim.div hELL_lim one_ne_zero
    rw [div_one] at hq
    refine hq.congr' ?_
    filter_upwards [hpos] with i ⟨hαi, hΛi⟩
    have hc := c_alpha_pos
    have hden_ne : c_alpha * (α i) ^ (2 / 7 : ℝ) * (Λ i) ^ (12 / 7 : ℝ) ≠ 0 := by positivity
    dsimp only [Pi.div_apply]
    exact div_div_div_cancel_right₀ hden_ne _ _
  exact ⟨hE0_lim, hELL_lim, hratio_lim⟩

end Theorem11

/-! ### Section 2: Corollary 1.2 (`cor:limit`) and Uniform Regimes (i), (ii), (iii) -/

section Corollary12

private lemma ell_I_eq_const_mul_rpow {α Λ : ℝ} (hα : 0 < α) (hΛ : 0 < Λ) :
    ell_I α Λ = (4 * Real.pi ^ 2) ^ (-(1 / 7 : ℝ)) * (Λ / α) ^ (1 / 7 : ℝ) := by
  have hpi := Real.pi_pos
  unfold ell_I
  have hfrac : Λ / (4 * Real.pi ^ 2 * α) = (4 * Real.pi ^ 2)⁻¹ * (Λ / α) := by
    field_simp [hpi.ne', hα.ne']
  rw [hfrac, Real.mul_rpow (by positivity) (by positivity),
    Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]

private lemma ell_I_rpow_one_third {α Λ : ℝ} (hα : 0 < α) (hΛ : 0 < Λ) :
    (ell_I α Λ) ^ (1 / 3 : ℝ) = (4 * Real.pi ^ 2) ^ (-(1 / 21 : ℝ)) * (Λ / α) ^ (1 / 21 : ℝ) := by
  have h := workingEll_rpow_one_third hα hΛ
  have heq : workingEll (Real.sqrt (4 * Real.pi * α)) Λ = ell_I α Λ :=
    workingEll_eq_div_alpha hα hΛ
  rw [heq] at h
  simpa only [show (-1 / 21 : ℝ) = -(1 / 21 : ℝ) by norm_num] using h

private lemma Xi_I_eq_const_mul_rpow {α Λ : ℝ} (hα : 0 < α) (hΛ : 0 < Λ) :
    Xi_I α Λ = (4 * Real.pi / (4 * Real.pi ^ 2) ^ (2 / 7 : ℝ)) *
      (α ^ (5 / 2 : ℝ) * Λ) ^ (2 / 7 : ℝ) := by
  have h := workingXi_eq_const_mul_rpow hα hΛ
  have heq : workingXi (Real.sqrt (4 * Real.pi * α)) Λ = Xi_I α Λ :=
    (paperI_unit_conversions_bundle hα hΛ).2.2.2.2.2.1
  rwa [heq] at h

/-- **Paper I, Corollary 1.2 (`cor:limit`) — General Filter Form**:
whenever `α > 0`, `Λ > 0`, `Λ / α → ∞`, `α^{5/2} Λ → ∞`, and
`log(2 + α) / (Λ / α)^{1/21} → 0`,
`E_0(α, Λ) / (c_α α^{2/7} Λ^{12/7}) → 1`, `E_LL(α, Λ) / (c_α α^{2/7} Λ^{12/7}) → 1`, and
`E_0(α, Λ) / E_LL(α, Λ) → 1`. -/
theorem paperI_corollary_1_2 {ι : Type*} {l : Filter ι} {α Λ : ι → ℝ}
    (hpos : ∀ᶠ i in l, 0 < α i ∧ 0 < Λ i)
    (hdiv : Tendsto (fun i => Λ i / α i) l atTop)
    (hcross : Tendsto (fun i => (α i) ^ (5 / 2 : ℝ) * Λ i) l atTop)
    (hlog : Tendsto (fun i => Real.log (2 + α i) / (Λ i / α i) ^ (1 / 21 : ℝ)) l (𝓝 0)) :
    Tendsto (fun i => E0 (α i) (Λ i) /
      (c_alpha * (α i) ^ (2 / 7 : ℝ) * (Λ i) ^ (12 / 7 : ℝ))) l (𝓝 1) ∧
    Tendsto (fun i => E_LL (α i) (Λ i) /
      (c_alpha * (α i) ^ (2 / 7 : ℝ) * (Λ i) ^ (12 / 7 : ℝ))) l (𝓝 1) ∧
    Tendsto (fun i => E0 (α i) (Λ i) / E_LL (α i) (Λ i)) l (𝓝 1) := by
  have hpi := Real.pi_pos
  have hℓ : Tendsto (fun i => ell_I (α i) (Λ i)) l atTop := by
    have h1 : Tendsto (fun i => (4 * Real.pi ^ 2) ^ (-(1 / 7 : ℝ)) * (Λ i / α i) ^ (1 / 7 : ℝ))
        l atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 7)).comp hdiv).const_mul_atTop
        (by positivity)
    refine h1.congr' ?_
    filter_upwards [hpos] with i ⟨hαi, hΛi⟩
    exact (ell_I_eq_const_mul_rpow hαi hΛi).symm
  have hΞ : Tendsto (fun i => Xi_I (α i) (Λ i)) l atTop := by
    have h1 : Tendsto (fun i => (4 * Real.pi / (4 * Real.pi ^ 2) ^ (2 / 7 : ℝ)) *
        ((α i) ^ (5 / 2 : ℝ) * Λ i) ^ (2 / 7 : ℝ)) l atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 7)).comp hcross).const_mul_atTop
        (by positivity)
    refine h1.congr' ?_
    filter_upwards [hpos] with i ⟨hαi, hΛi⟩
    exact (Xi_I_eq_const_mul_rpow hαi hΛi).symm
  have hlog_ell : Tendsto (fun i => Real.log (2 + 4 * Real.pi * α i) /
      (ell_I (α i) (Λ i)) ^ (1 / 3 : ℝ)) l (𝓝 0) := by
    have hpow21 : Tendsto (fun i => (Λ i / α i) ^ (1 / 21 : ℝ)) l atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 21)).comp hdiv
    have hconst_div : Tendsto (fun i => Real.log (4 * Real.pi) / (Λ i / α i) ^ (1 / 21 : ℝ))
        l (𝓝 0) :=
      tendsto_const_nhds.div_atTop hpow21
    have hupper : Tendsto (fun i => (4 * Real.pi ^ 2) ^ (1 / 21 : ℝ) *
        (Real.log (4 * Real.pi) / (Λ i / α i) ^ (1 / 21 : ℝ) +
          Real.log (2 + α i) / (Λ i / α i) ^ (1 / 21 : ℝ))) l (𝓝 0) := by
      have h := (hconst_div.add hlog).const_mul ((4 * Real.pi ^ 2) ^ (1 / 21 : ℝ))
      simpa using h
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [hpos] with i ⟨hαi, hΛi⟩
      have hlog_nn : 0 ≤ Real.log (2 + 4 * Real.pi * α i) :=
        Real.log_nonneg (by nlinarith)
      have hℓ_pos : 0 < ell_I (α i) (Λ i) := by unfold ell_I; positivity
      positivity
    · filter_upwards [hpos] with i ⟨hαi, hΛi⟩
      rw [ell_I_rpow_one_third hαi hΛi]
      have hlb := (log_two_add_e2_bounds hαi).2
      have hpos_r : 0 < (Λ i / α i) ^ (1 / 21 : ℝ) := by positivity
      have hneg : ((4 * Real.pi ^ 2) ^ (-(1 / 21 : ℝ)))⁻¹ = (4 * Real.pi ^ 2) ^ (1 / 21 : ℝ) := by
        rw [Real.rpow_neg (by positivity), inv_inv]
      calc Real.log (2 + 4 * Real.pi * α i) /
            ((4 * Real.pi ^ 2) ^ (-(1 / 21 : ℝ)) * (Λ i / α i) ^ (1 / 21 : ℝ))
          = (4 * Real.pi ^ 2) ^ (1 / 21 : ℝ) *
              (Real.log (2 + 4 * Real.pi * α i) / (Λ i / α i) ^ (1 / 21 : ℝ)) := by
            rw [div_mul_eq_div_div_swap, div_eq_mul_inv (Real.log _ / _), hneg, mul_comm]
        _ ≤ (4 * Real.pi ^ 2) ^ (1 / 21 : ℝ) *
              ((Real.log (4 * Real.pi) + Real.log (2 + α i)) / (Λ i / α i) ^ (1 / 21 : ℝ)) := by
            exact mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hlb hpos_r.le) (by positivity)
        _ = (4 * Real.pi ^ 2) ^ (1 / 21 : ℝ) *
              (Real.log (4 * Real.pi) / (Λ i / α i) ^ (1 / 21 : ℝ) +
                Real.log (2 + α i) / (Λ i / α i) ^ (1 / 21 : ℝ)) := by
            rw [add_div]
  exact paperI_theorem_1_1_asymp hpos hℓ hΞ hlog_ell

/-- **Paper I, Corollary 1.2(i) (`cor:limit(i)`)**:
for every fixed `α > 0`, as `Λ → ∞`,
`E_0(α, Λ) / (c_α α^{2/7} Λ^{12/7}) → 1`, `E_LL(α, Λ) / (c_α α^{2/7} Λ^{12/7}) → 1`, and
`E_0(α, Λ) / E_LL(α, Λ) → 1`. -/
theorem paperI_corollary_1_2_i {α : ℝ} (hα : 0 < α) :
    Tendsto (fun Λ : ℝ => E0 α Λ /
      (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ))) atTop (𝓝 1) ∧
    Tendsto (fun Λ : ℝ => E_LL α Λ /
      (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ))) atTop (𝓝 1) ∧
    Tendsto (fun Λ : ℝ => E0 α Λ / E_LL α Λ) atTop (𝓝 1) := by
  have hpos : ∀ᶠ Λ : ℝ in atTop, 0 < α ∧ 0 < Λ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ
    exact ⟨hα, hΛ⟩
  have hdiv : Tendsto (fun Λ : ℝ => Λ / α) atTop atTop :=
    tendsto_id.atTop_div_const hα
  have hcross : Tendsto (fun Λ : ℝ => α ^ (5 / 2 : ℝ) * Λ) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have hlog : Tendsto (fun Λ : ℝ => Real.log (2 + α) / (Λ / α) ^ (1 / 21 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 21)).comp hdiv)
  exact paperI_corollary_1_2 hpos hdiv hcross hlog

/-- **Paper I, Corollary 1.2(ii) (`cor:limit(ii)`)**:
for each fixed `δ ∈ (0, 2/5)`, the leading asymptotics hold uniformly in
`Λ^{-2/5 + δ} ≤ α ≤ Λ^{1 - δ}` as `Λ → ∞`. -/
theorem paperI_corollary_1_2_ii {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 2 / 5) :
    ∀ ε : ℝ, 0 < ε → ∃ Λ₀ : ℝ, 0 < Λ₀ ∧
      ∀ {Λ α : ℝ}, Λ₀ ≤ Λ →
        Λ ^ (-2 / 5 + δ : ℝ) ≤ α → α ≤ Λ ^ (1 - δ : ℝ) →
        |E0 α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) - 1| ≤ ε ∧
        |E_LL α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) - 1| ≤ ε ∧
        |E0 α Λ / E_LL α Λ - 1| ≤ ε := by
  intro ε hε
  have hpi := Real.pi_pos
  set η : ℝ := min (ε / 4) (1 / 4)
  have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
  have hη1 : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hηε : η ≤ ε / 4 := min_le_left _ _
  obtain ⟨ε_plus, hεp_lim, _, hup⟩ := paperI_theorem_1_1_a
  obtain ⟨ℓ₀, Ξ₀, κ₀, hℓ₀, hΞ₀, hκ₀, hlow⟩ := paperI_theorem_1_1_b hη0 hη1
  -- Choose `ℓ₁ ≥ max ℓ₀ 1` so `ε_plus ℓ ≤ η` for all `ℓ ≥ ℓ₁`.
  obtain ⟨ℓ₁_raw, hℓ₁_raw⟩ := eventually_atTop.1 (hεp_lim.eventually (gt_mem_nhds hη0))
  set ℓ₁ : ℝ := max (max ℓ₀ 1) ℓ₁_raw
  have hℓ₁_pos : 0 < ℓ₁ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_left _ _))
  -- Lower bound functions of `Λ`:
  -- `ell_I α Λ ≥ (4π²)^{-1/7} Λ^{δ/7}`, `Xi_I α Λ ≥ c_Xi Λ^{5δ/7}`,
  -- `log(2 + 4π α) ≤ log(2 + 4π) + log Λ = o(Λ^{δ/21})`.
  have hΛ_ell : ∀ᶠ Λ : ℝ in atTop, ℓ₁ ≤ (Λ ^ δ / (4 * Real.pi ^ 2)) ^ (1 / 7 : ℝ) := by
    have ht : Tendsto (fun Λ : ℝ => (Λ ^ δ / (4 * Real.pi ^ 2)) ^ (1 / 7 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 7)).comp
        ((tendsto_rpow_atTop hδ0).atTop_div_const (by positivity))
    exact ht.eventually_ge_atTop ℓ₁
  have hΛ_Xi : ∀ᶠ Λ : ℝ in atTop,
      Ξ₀ ≤ (4 * Real.pi / (4 * Real.pi ^ 2) ^ (2 / 7 : ℝ)) * Λ ^ (5 * δ / 7 : ℝ) := by
    have ht : Tendsto (fun Λ : ℝ => (4 * Real.pi / (4 * Real.pi ^ 2) ^ (2 / 7 : ℝ)) *
        Λ ^ (5 * δ / 7 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 5 * δ / 7)).const_mul_atTop (by positivity)
    exact ht.eventually_ge_atTop Ξ₀
  have hΛ_log : ∀ᶠ Λ : ℝ in atTop,
      Real.log (2 + 4 * Real.pi) + Real.log Λ ≤
        κ₀ * ((Λ ^ δ / (4 * Real.pi ^ 2)) ^ (1 / 7 : ℝ)) ^ (1 / 3 : ℝ) := by
    have hrew : ∀ᶠ Λ : ℝ in atTop,
        ((Λ ^ δ / (4 * Real.pi ^ 2)) ^ (1 / 7 : ℝ)) ^ (1 / 3 : ℝ) =
          (4 * Real.pi ^ 2) ^ (-(1 / 21 : ℝ)) * Λ ^ (δ / 21 : ℝ) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ
      rw [← Real.rpow_mul (by positivity),
        show (1 / 7 : ℝ) * (1 / 3 : ℝ) = 1 / 21 by norm_num,
        Real.div_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hΛ.le, show δ * (1 / 21 : ℝ) = δ / 21 by ring,
        div_eq_mul_inv, mul_comm, ← Real.rpow_neg (by positivity)]
    have hc : 0 < κ₀ * (4 * Real.pi ^ 2) ^ (-(1 / 21 : ℝ)) := by positivity
    have hsmall_log := (isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < δ / 21)).def
      (by positivity : 0 < κ₀ * (4 * Real.pi ^ 2) ^ (-(1 / 21 : ℝ)) / 2)
    have hpow_top : Tendsto (fun Λ : ℝ => Λ ^ (δ / 21 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by positivity)
    have hsmall_c := hpow_top.eventually_ge_atTop
      (2 * Real.log (2 + 4 * Real.pi) / (κ₀ * (4 * Real.pi ^ 2) ^ (-(1 / 21 : ℝ))))
    filter_upwards [hrew, hsmall_log, hsmall_c, eventually_ge_atTop (1 : ℝ)] with Λ hr hl hsc hΛ1
    have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ1
    have hlog_nn : 0 ≤ Real.log Λ := Real.log_nonneg hΛ1
    have hpow_pos : 0 < Λ ^ (δ / 21 : ℝ) := Real.rpow_pos_of_pos hΛ0 _
    rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hpow_pos.le] at hl
    rw [div_le_iff₀ hc] at hsc
    rw [hr, ← mul_assoc]
    linarith
  obtain ⟨Λ₁, hΛ₁⟩ := eventually_atTop.1 (hΛ_ell.and (hΛ_Xi.and (hΛ_log.and (eventually_ge_atTop (1 : ℝ)))))
  refine ⟨max Λ₁ 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun {Λ α} hΛ hα_lo hα_hi => ?_⟩
  obtain ⟨hE, hX, hL, hΛ1⟩ := hΛ₁ Λ ((le_max_left _ _).trans hΛ)
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ1
  have hα0 : 0 < α := lt_of_lt_of_le (Real.rpow_pos_of_pos hΛ0 _) hα_lo
  obtain ⟨hcb_ell, hcb_Xi, hcb_log⟩ := cor_limit_case_ii_bounds hδ0 hδ1 hΛ1 hα_lo hα_hi
  have hbundle := paperI_unit_conversions_bundle hα0 hΛ0
  have hell_same : workingEll (Real.sqrt (4 * Real.pi * α)) Λ = ell_I α Λ := hbundle.2.2.2.1
  have hXi_same : workingXi (Real.sqrt (4 * Real.pi * α)) Λ = Xi_I α Λ := hbundle.2.2.2.2.2.1
  rw [hell_same] at hcb_ell
  rw [hXi_same] at hcb_Xi
  have hell_nn : 0 ≤ ell_I α Λ := by unfold ell_I; positivity
  have hell_ge_pow : (Λ ^ δ / (4 * Real.pi ^ 2)) ^ (1 / 7 : ℝ) ≤ ell_I α Λ := by
    have h := Real.rpow_le_rpow (by positivity) hcb_ell (by norm_num : (0 : ℝ) ≤ 1 / 7)
    rwa [← Real.rpow_natCast (ell_I α Λ) 7, ← Real.rpow_mul hell_nn,
      show ((7 : ℕ) : ℝ) * (1 / 7 : ℝ) = 1 by norm_num, Real.rpow_one] at h
  have hℓ_ge_ℓ₁ : ℓ₁ ≤ ell_I α Λ := hE.trans hell_ge_pow
  have hℓ_ge_ℓ₀ : ℓ₀ ≤ ell_I α Λ := ((le_max_left _ _).trans (le_max_left _ _)).trans hℓ_ge_ℓ₁
  have hℓ_ge_1 : 1 ≤ ell_I α Λ := ((le_max_right _ _).trans (le_max_left _ _)).trans hℓ_ge_ℓ₁
  have hℓ_ge_raw : ℓ₁_raw ≤ ell_I α Λ := (le_max_right _ _).trans hℓ_ge_ℓ₁
  have hΞ_ge : Ξ₀ ≤ Xi_I α Λ := hX.trans hcb_Xi
  have hlog_le : Real.log (2 + 4 * Real.pi * α) ≤ κ₀ * (ell_I α Λ) ^ (1 / 3 : ℝ) := by
    have hrp := Real.rpow_le_rpow (by positivity) hell_ge_pow (by norm_num : (0 : ℝ) ≤ 1 / 3)
    exact hcb_log.trans (hL.trans (mul_le_mul_of_nonneg_left hrp hκ₀.le))
  have hL_bd := hlow hα0 hΛ0 hℓ_ge_ℓ₀ hΞ_ge hlog_le
  have hU_bd := hup hα0 hΛ0 hℓ_ge_1
  have hεp_le : ε_plus (ell_I α Λ) ≤ η := (hℓ₁_raw (ell_I α Λ) hℓ_ge_raw).le
  have hE0_abs : |E0 α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) - 1| ≤ ε := by
    rw [abs_le]; constructor <;> linarith
  have hELL_abs : |E_LL α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) - 1| ≤ ε := by
    rw [abs_le]; constructor <;> linarith
  have hrat_abs : |E0 α Λ / E_LL α Λ - 1| ≤ ε := by
    have hden_pos : 0 < c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ) := by
      have hc := c_alpha_pos; positivity
    set r0 := E0 α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ))
    set rL := E_LL α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ))
    have hrat_eq : E0 α Λ / E_LL α Λ = r0 / rL := (div_div_div_cancel_right₀ hden_pos.ne' _ _).symm
    have hrL_pos : 0 < rL := by linarith [hL_bd.1, hL_bd.2, min_le_right (ε / 4) (1 / 4)]
    have hrL_ge : (3 / 4 : ℝ) ≤ rL := by linarith [hL_bd.1, hL_bd.2, min_le_right (ε / 4) (1 / 4)]
    have hdiff_le : |r0 / rL - 1| ≤ 2 * η / rL := by
      rw [div_sub_one hrL_pos.ne', abs_div, abs_of_pos hrL_pos]
      refine div_le_div_of_nonneg_right ?_ hrL_pos.le
      rw [abs_le]; constructor <;> linarith [hL_bd.1, hL_bd.2, hU_bd.2, hεp_le]
    have hbound : 2 * η / rL ≤ ε := by
      rw [div_le_iff₀ hrL_pos]
      nlinarith
    rw [hrat_eq]
    exact hdiff_le.trans hbound
  exact ⟨hE0_abs, hELL_abs, hrat_abs⟩

/-- **Paper I, Corollary 1.2(iii) (`cor:limit(iii)`)**:
for each fixed `α₂ > 0`, the leading asymptotics hold uniformly in `0 < α ≤ α₂` as
`α^{5/2} Λ → ∞`. -/
theorem paperI_corollary_1_2_iii {α₂ : ℝ} (hα₂ : 0 < α₂) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 0 < X₀ ∧
      ∀ {α Λ : ℝ}, 0 < α → α ≤ α₂ → 0 < Λ → X₀ ≤ α ^ (5 / 2 : ℝ) * Λ →
        |E0 α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) - 1| ≤ ε ∧
        |E_LL α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) - 1| ≤ ε ∧
        |E0 α Λ / E_LL α Λ - 1| ≤ ε := by
  intro ε hε
  have hpi := Real.pi_pos
  set η : ℝ := min (ε / 4) (1 / 4)
  have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
  have hη1 : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hηε : η ≤ ε / 4 := min_le_left _ _
  obtain ⟨ε_plus, hεp_lim, _, hup⟩ := paperI_theorem_1_1_a
  obtain ⟨ℓ₀, Ξ₀, κ₀, hℓ₀, hΞ₀, hκ₀, hlow⟩ := paperI_theorem_1_1_b hη0 hη1
  obtain ⟨ℓ₁_raw, hℓ₁_raw⟩ := eventually_atTop.1 (hεp_lim.eventually (gt_mem_nhds hη0))
  set L_log : ℝ := Real.log (2 + 4 * Real.pi * α₂)
  have hL_log_nn : 0 ≤ L_log := Real.log_nonneg (by nlinarith)
  set ℓ₁ : ℝ := max (max (max ℓ₀ 1) ℓ₁_raw) ((L_log / κ₀) ^ 3)
  have hℓ₁_pos : 0 < ℓ₁ :=
    lt_of_lt_of_le one_pos (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  -- Choose `X₀` large enough that `(X / (4π² α₂^{7/2}))^{1/7} ≥ ℓ₁` and
  -- `(4π / (4π²)^{2/7}) X^{2/7} ≥ Ξ₀`.
  set X₁ : ℝ := 4 * Real.pi ^ 2 * α₂ ^ (7 / 2 : ℝ) * ℓ₁ ^ 7
  set X₂ : ℝ := (Ξ₀ * (4 * Real.pi ^ 2) ^ (2 / 7 : ℝ) / (4 * Real.pi)) ^ (7 / 2 : ℝ)
  set X₀ : ℝ := max X₁ (max X₂ 1)
  have hX₀_pos : 0 < X₀ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨X₀, hX₀_pos, fun {α Λ} hα hα_le hΛ hX => ?_⟩
  have hX_ge1 : X₁ ≤ α ^ (5 / 2 : ℝ) * Λ := (le_max_left _ _).trans hX
  have hX_ge2 : X₂ ≤ α ^ (5 / 2 : ℝ) * Λ := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  -- Show `ell_I α Λ ≥ ℓ₁` using `Λ / α = (α^{5/2} Λ) / α^{7/2} ≥ X₁ / α₂^{7/2} = 4π² ℓ₁⁷`.
  have hdiv_ge : 4 * Real.pi ^ 2 * ℓ₁ ^ 7 ≤ Λ / α := by
    have hα72 : α ^ (7 / 2 : ℝ) ≤ α₂ ^ (7 / 2 : ℝ) :=
      Real.rpow_le_rpow hα.le hα_le (by norm_num : (0 : ℝ) ≤ 7 / 2)
    have hident : Λ / α = (α ^ (5 / 2 : ℝ) * Λ) / α ^ (7 / 2 : ℝ) := by
      have hα_split : α ^ (7 / 2 : ℝ) = α ^ (5 / 2 : ℝ) * α := by
        conv_rhs => rhs; rw [← Real.rpow_one α]
        rw [← Real.rpow_add hα]; norm_num
      rw [hα_split, mul_div_mul_left _ _ (Real.rpow_pos_of_pos hα _).ne']
    rw [hident, le_div_iff₀ (Real.rpow_pos_of_pos hα _)]
    calc 4 * Real.pi ^ 2 * ℓ₁ ^ 7 * α ^ (7 / 2 : ℝ)
        ≤ 4 * Real.pi ^ 2 * ℓ₁ ^ 7 * α₂ ^ (7 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hα72 (by positivity)
      _ = X₁ := by dsimp only [X₁]; ring
      _ ≤ α ^ (5 / 2 : ℝ) * Λ := hX_ge1
  have hℓ_ge_ℓ₁ : ℓ₁ ≤ ell_I α Λ := by
    unfold ell_I
    have hinner : ℓ₁ ^ 7 ≤ Λ / (4 * Real.pi ^ 2 * α) := by
      rw [show Λ / (4 * Real.pi ^ 2 * α) = (Λ / α) / (4 * Real.pi ^ 2) by
        field_simp [hpi.ne', hα.ne'], le_div_iff₀ (by positivity)]
      linarith
    have hr := Real.rpow_le_rpow (by positivity) hinner (by norm_num : (0 : ℝ) ≤ 1 / 7)
    rwa [← Real.rpow_natCast ℓ₁ 7, ← Real.rpow_mul hℓ₁_pos.le,
      show ((7 : ℕ) : ℝ) * (1 / 7 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
  have hℓ_ge_ℓ₀ : ℓ₀ ≤ ell_I α Λ :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hℓ_ge_ℓ₁
  have hℓ_ge_1 : 1 ≤ ell_I α Λ :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hℓ_ge_ℓ₁
  have hℓ_ge_raw : ℓ₁_raw ≤ ell_I α Λ := ((le_max_right _ _).trans (le_max_left _ _)).trans hℓ_ge_ℓ₁
  have hℓ_ge_log : (L_log / κ₀) ^ 3 ≤ ell_I α Λ := (le_max_right _ _).trans hℓ_ge_ℓ₁
  -- Show `Xi_I α Λ ≥ Ξ₀`.
  have hΞ_ge : Ξ₀ ≤ Xi_I α Λ := by
    rw [Xi_I_eq_const_mul_rpow hα hΛ]
    have hr := Real.rpow_le_rpow (by positivity) hX_ge2 (by norm_num : (0 : ℝ) ≤ 2 / 7)
    have hX2_rpow : X₂ ^ (2 / 7 : ℝ) = Ξ₀ * (4 * Real.pi ^ 2) ^ (2 / 7 : ℝ) / (4 * Real.pi) := by
      dsimp only [X₂]
      rw [← Real.rpow_mul (by positivity), show (7 / 2 : ℝ) * (2 / 7 : ℝ) = 1 by norm_num,
        Real.rpow_one]
    rw [hX2_rpow] at hr
    have hmul := mul_le_mul_of_nonneg_left hr
      (by positivity : 0 ≤ 4 * Real.pi / (4 * Real.pi ^ 2) ^ (2 / 7 : ℝ))
    have hcancel : (4 * Real.pi / (4 * Real.pi ^ 2) ^ (2 / 7 : ℝ)) *
        (Ξ₀ * (4 * Real.pi ^ 2) ^ (2 / 7 : ℝ) / (4 * Real.pi)) = Ξ₀ := by
      field_simp [hpi.ne', (Real.rpow_pos_of_pos (by positivity : 0 < 4 * Real.pi ^ 2) _).ne']
    rwa [hcancel] at hmul
  -- Show `log(2 + 4π α) ≤ κ₀ (ell_I α Λ)^{1/3}`.
  have hlog_le : Real.log (2 + 4 * Real.pi * α) ≤ κ₀ * (ell_I α Λ) ^ (1 / 3 : ℝ) := by
    have h1 : Real.log (2 + 4 * Real.pi * α) ≤ L_log :=
      Real.log_le_log (by positivity) (by nlinarith)
    have h2 : L_log / κ₀ ≤ (ell_I α Λ) ^ (1 / 3 : ℝ) := by
      have hr := Real.rpow_le_rpow (by positivity) hℓ_ge_log (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rwa [← Real.rpow_natCast (L_log / κ₀) 3, ← Real.rpow_mul (by positivity),
        show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
    have h3 : L_log ≤ κ₀ * (ell_I α Λ) ^ (1 / 3 : ℝ) := by
      rwa [div_le_iff₀ hκ₀, mul_comm] at h2
    exact h1.trans h3
  have hL_bd := hlow hα hΛ hℓ_ge_ℓ₀ hΞ_ge hlog_le
  have hU_bd := hup hα hΛ hℓ_ge_1
  have hεp_le : ε_plus (ell_I α Λ) ≤ η := (hℓ₁_raw (ell_I α Λ) hℓ_ge_raw).le
  have hE0_abs : |E0 α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) - 1| ≤ ε := by
    rw [abs_le]; constructor <;> linarith
  have hELL_abs : |E_LL α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) - 1| ≤ ε := by
    rw [abs_le]; constructor <;> linarith
  have hrat_abs : |E0 α Λ / E_LL α Λ - 1| ≤ ε := by
    have hden_pos : 0 < c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ) := by
      have hc := c_alpha_pos; positivity
    set r0 := E0 α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ))
    set rL := E_LL α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ))
    have hrat_eq : E0 α Λ / E_LL α Λ = r0 / rL := (div_div_div_cancel_right₀ hden_pos.ne' _ _).symm
    have hrL_pos : 0 < rL := by linarith [hL_bd.1, hL_bd.2, min_le_right (ε / 4) (1 / 4)]
    have hrL_ge : (3 / 4 : ℝ) ≤ rL := by linarith [hL_bd.1, hL_bd.2, min_le_right (ε / 4) (1 / 4)]
    have hdiff_le : |r0 / rL - 1| ≤ 2 * η / rL := by
      rw [div_sub_one hrL_pos.ne', abs_div, abs_of_pos hrL_pos]
      refine div_le_div_of_nonneg_right ?_ hrL_pos.le
      rw [abs_le]; constructor <;> linarith [hL_bd.1, hL_bd.2, hU_bd.2, hεp_le]
    have hbound : 2 * η / rL ≤ ε := by
      rw [div_le_iff₀ hrL_pos]
      nlinarith
    rw [hrat_eq]
    exact hdiff_le.trans hbound
  exact ⟨hE0_abs, hELL_abs, hrat_abs⟩

end Corollary12

/-! ### Section 3: Unconditional Corollary 8.4 (`cor:virial`) and Remark 3.6 (`rem:window`) -/

section VirialAndWindow

/-- **Paper I, Corollary 8.4 (`cor:virial`) — Unconditional Virial-Type Energy Partition**:
in the limit of Corollary 1.2 (`Λ / α → ∞`, `α^{5/2} Λ → ∞`, `log(2 + α) / (Λ / α)^{1/21} → 0`),
for every family of normalized approximate ground states `Ψ i ∈ fullFormDomain 3` with
`⟨Ψ i, H Ψ i⟩ ≤ (1 + ε' i) E_0(α i, Λ i)` and `ε' → 0`,
`⟨Ψ i, 𝒯 Ψ i⟩ / E_0(α i, Λ i) → 5 / 7` and `⟨Ψ i, H_f Ψ i⟩ / E_0(α i, Λ i) → 2 / 7`. -/
theorem paperI_corollary_8_4 {ι : Type*} {l : Filter ι}
    {α Λ ε' e : ι → ℝ} {Ψ : ι → PFFullHilbert}
    (hpos : ∀ᶠ i in l, 0 < α i ∧ 0 < Λ i)
    (he : ∀ᶠ i in l, (e i) ^ 2 = 4 * Real.pi * α i)
    (hdiv : Tendsto (fun i => Λ i / α i) l atTop)
    (hcross : Tendsto (fun i => (α i) ^ (5 / 2 : ℝ) * Λ i) l atTop)
    (hlog : Tendsto (fun i => Real.log (2 + α i) / (Λ i / α i) ^ (1 / 21 : ℝ)) l (𝓝 0))
    (hε' : Tendsto ε' l (𝓝 0))
    (hΨ : ∀ᶠ i in l,
      Ψ i ∈ fullFormDomain 3 ∧
      ‖Ψ i‖ = 1 ∧
      pfFullEnergyI 1 (e i) (Λ i) (Ψ i) ≤ (1 + ε' i) * E0 (α i) (Λ i)) :
    Tendsto (fun i => pfKineticEnergyI 1 (e i) (Λ i) (Ψ i) / E0 (α i) (Λ i)) l (𝓝 (5 / 7)) ∧
    Tendsto (fun i => pfFieldEnergyI (Ψ i) / E0 (α i) (Λ i)) l (𝓝 (2 / 7)) := by
  refine paperI_cor_virial_of_leading_asymp hpos he ?_ hε' hΨ
  intro c hcI
  have hc : 0 < c := by linarith [hcI.1]
  have hpos_c : ∀ᶠ i in l, 0 < α i ∧ 0 < c * Λ i := by
    filter_upwards [hpos] with i ⟨hαi, hΛi⟩
    exact ⟨hαi, mul_pos hc hΛi⟩
  have hdiv_c : Tendsto (fun i => (c * Λ i) / α i) l atTop := by
    have h1 := hdiv.const_mul_atTop hc
    refine h1.congr fun i => by rw [mul_div_assoc]
  have hcross_c : Tendsto (fun i => (α i) ^ (5 / 2 : ℝ) * (c * Λ i)) l atTop := by
    have h1 := hcross.const_mul_atTop hc
    refine h1.congr fun i => by ring
  have hlog_c : Tendsto (fun i => Real.log (2 + α i) / ((c * Λ i) / α i) ^ (1 / 21 : ℝ))
      l (𝓝 0) := by
    have h1 := hlog.const_mul (c ^ (-(1 / 21 : ℝ)))
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hpos] with i ⟨hαi, hΛi⟩
    rw [mul_div_assoc, Real.mul_rpow hc.le (div_nonneg hΛi.le hαi.le),
      div_mul_eq_div_div_swap, div_eq_mul_inv (Real.log _ / _), ← Real.rpow_neg hc.le, mul_comm]
  exact (paperI_corollary_1_2 hpos_c hdiv_c hcross_c hlog_c).1

/-- **Paper I, Remark 3.6 (`rem:window`) — Sub-Crossover Vanishing of `E_0` and `E_LL`**:
whenever `α_k > 0`, `Λ_k > 0`, and `α_k^{5/2} Λ_k → 0`,
`E_0(α_k, Λ_k) / (c_α α_k^{2/7} Λ_k^{12/7}) → 0` and
`E_LL(α_k, Λ_k) / (c_α α_k^{2/7} Λ_k^{12/7}) → 0`. -/
theorem paperI_remark_3_6_window {α Λ : ℕ → ℝ}
    (hα : ∀ k, 0 < α k) (hΛ : ∀ k, 0 < Λ k)
    (hcross : Tendsto (fun k => (α k) ^ (5 / 2 : ℝ) * Λ k) atTop (𝓝 0)) :
    Tendsto (fun k => E0 (α k) (Λ k) /
      (c_alpha * (α k) ^ (2 / 7 : ℝ) * (Λ k) ^ (12 / 7 : ℝ))) atTop (𝓝 0) ∧
    Tendsto (fun k => E_LL (α k) (Λ k) /
      (c_alpha * (α k) ^ (2 / 7 : ℝ) * (Λ k) ^ (12 / 7 : ℝ))) atTop (𝓝 0) := by
  have hcA_eq : cAlphaClosed F1 = c_alpha := by
    rw [c_alpha_eq]; unfold cAlphaClosed cEClosed; ring
  have hvac_lim : Tendsto (fun k => (α k * (Λ k) ^ 2 / (2 * Real.pi)) /
      (c_alpha * (α k) ^ (2 / 7 : ℝ) * (Λ k) ^ (12 / 7 : ℝ))) atTop (𝓝 0) := by
    simpa only [hcA_eq] using rem_window_tendsto_zero F1_pos hα hΛ hcross
  have hden_pos : ∀ k, 0 < c_alpha * (α k) ^ (2 / 7 : ℝ) * (Λ k) ^ (12 / 7 : ℝ) := fun k => by
    have hc := c_alpha_pos; have := hα k; have := hΛ k; positivity
  have hE0_nn : ∀ k, 0 ≤ E0 (α k) (Λ k) := fun k => E0_full_nonneg one_pos (hΛ k)
  have hELL_lim : Tendsto (fun k => E_LL (α k) (Λ k) /
      (c_alpha * (α k) ^ (2 / 7 : ℝ) * (Λ k) ^ (12 / 7 : ℝ))) atTop (𝓝 0) :=
    squeeze_zero
      (fun k => div_nonneg ((hE0_nn k).trans (E0_le_E_LL (hΛ k))) (hden_pos k).le)
      (fun k => div_le_div_of_nonneg_right (E0_le_vacuum_energy (hα k) (hΛ k)).2 (hden_pos k).le)
      hvac_lim
  have hE0_lim : Tendsto (fun k => E0 (α k) (Λ k) /
      (c_alpha * (α k) ^ (2 / 7 : ℝ) * (Λ k) ^ (12 / 7 : ℝ))) atTop (𝓝 0) :=
    squeeze_zero
      (fun k => div_nonneg (hE0_nn k) (hden_pos k).le)
      (fun k => div_le_div_of_nonneg_right (E0_le_E_LL (hΛ k)) (hden_pos k).le)
      hELL_lim
  exact ⟨hE0_lim, hELL_lim⟩

end VirialAndWindow

end PauliFierzUV.PaperI
