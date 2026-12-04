import PauliFierzUV.Statements.Model
import PauliFierzUV.PaperI.UpperBound
import PauliFierzUV.PaperI.MainTheorem
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Paper I (`arXiv:2610.34122`): Main Theorem Statements

This module states all main theorems of Paper I verbatim in physical units using the concrete,
self-contained Pauli–Fierz model of `PauliFierzUV.Statements.Model`:

- **Theorem 1.1(a) (`thm:main` (a))**: `paperI_theorem_1_1_a` (and polarization-frame version
  `paperI_theorem_1_1_a_pol`).
- **Theorem 1.1(b) (`thm:main` (b))**: `paperI_theorem_1_1_b` (and polarization-frame version
  `paperI_theorem_1_1_b_pol`).
- **Working-unit ↔ physical-unit bridge** (Section 3.2 & Section 3.3):
  `paperI_working_to_physical_E0` and `paperI_working_to_physical_ELL`.
- **Corollary 1.2 (`cor:limit`)**: general filter form `paperI_corollary_1_2` together with
  explicit specializations `paperI_corollary_1_2_i` (fixed `α > 0`), `paperI_corollary_1_2_ii`
  (uniform in `Λ^{-2/5 + δ} ≤ α ≤ Λ^{1 - δ}`), and `paperI_corollary_1_2_iii` (uniform in
  `α ∈ (0, α₂]` as `α^{5/2} Λ → ∞`).
- **Corollary 8.4 (`cor:virial`)**: `paperI_corollary_8_4`, formulated on the closed quadratic
  form domain `fullFormDomain 3` with kinetic/field energy split `pfFullForm_closure_eval_eq_add`.
-/

noncomputable section

open MeasureTheory Filter Topology Real Set
open scoped InnerProductSpace

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Operators
open PauliFierzUV.Foundations.Fock
open PauliFierzUV.Foundations.MinimalCoupling

namespace PauliFierzUV.Statements

/-! ### 1. Theorem 1.1 (`thm:main`) (a) & (b) in Physical Units -/

/-- **Paper I, Theorem 1.1 (a)** (`thm:main`, upper bound, physical units):
there exists `ε_+ : ℝ → ℝ` with `ε_+(ℓ) → 0` as `ℓ → ∞` such that for all `α > 0` and `Λ > 0`
with `ℓ = (Λ / (4 π² α))^{1/7} ≥ 1`,
`E₀(α, Λ) / (c_α α^{2/7} Λ^{12/7}) ≤ E_LL(α, Λ) / (c_α α^{2/7} Λ^{12/7}) ≤ 1 + ε_+(ℓ)`. -/
theorem paperI_theorem_1_1_a :
    ∃ ε_plus : ℝ → ℝ,
      Filter.Tendsto ε_plus Filter.atTop (nhds 0) ∧
      ∀ α Λ : ℝ, 0 < α → 0 < Λ → 1 ≤ ell_I α Λ →
        E0 α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ))
          ≤ E_LL α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) ∧
        E_LL α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ))
          ≤ 1 + ε_plus (ell_I α Λ) := by
  obtain ⟨ε_plus, hlim, hbound⟩ := PauliFierzUV.PaperI.paperI_theorem_1_1_a_bare
  exact ⟨ε_plus, hlim, fun _ _ hα hΛ hℓ => hbound hα hΛ hℓ⟩

/-- Polarization-frame independence of Paper I Theorem 1.1 (a): holds identically for every
measurable polarization frame `pol : PolarizationFrame 3`. -/
theorem paperI_theorem_1_1_a_pol (pol : PolarizationFrame 3) :
    ∃ ε_plus : ℝ → ℝ,
      Filter.Tendsto ε_plus Filter.atTop (nhds 0) ∧
      ∀ α Λ : ℝ, 0 < α → 0 < Λ → 1 ≤ ell_I α Λ →
        E0_pol pol α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ))
          ≤ E_LL α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) ∧
        E_LL α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ))
          ≤ 1 + ε_plus (ell_I α Λ) := by
  simpa only [E0_pol_eq pol] using paperI_theorem_1_1_a

/-- **Paper I, Theorem 1.1 (b)** (`thm:main`, lower bound, physical units):
for every `ε ∈ (0, 1)` there exist `ℓ₀, Ξ₀, κ₀ > 0` such that for all `α > 0` and `Λ > 0` with
`ℓ ≥ ℓ₀`, `Ξ ≥ Ξ₀`, and `log(2 + 4 π α) ≤ κ₀ ℓ^{1/3}`,
`1 - ε ≤ E₀(α, Λ) / (c_α α^{2/7} Λ^{12/7}) ≤ E_LL(α, Λ) / (c_α α^{2/7} Λ^{12/7})`. -/
theorem paperI_theorem_1_1_b :
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ ℓ₀ Ξ₀ κ₀ : ℝ, 0 < ℓ₀ ∧ 0 < Ξ₀ ∧ 0 < κ₀ ∧
        ∀ α Λ : ℝ, 0 < α → 0 < Λ →
          ℓ₀ ≤ ell_I α Λ → Ξ₀ ≤ Xi_I α Λ →
          Real.log (2 + 4 * Real.pi * α) ≤ κ₀ * (ell_I α Λ) ^ (1 / 3 : ℝ) →
          1 - ε ≤ E0 α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) ∧
          E0 α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ))
            ≤ E_LL α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) := by
  intro ε hε0 hε1
  obtain ⟨ℓ₀, Ξ₀, κ₀, hℓ₀, hΞ₀, hκ₀, hbound⟩ := PauliFierzUV.PaperI.paperI_theorem_1_1_b hε0 hε1
  exact ⟨ℓ₀, Ξ₀, κ₀, hℓ₀, hΞ₀, hκ₀, fun _ _ hα hΛ hℓ hΞ hlog => hbound hα hΛ hℓ hΞ hlog⟩

/-- Polarization-frame independence of Paper I Theorem 1.1 (b). -/
theorem paperI_theorem_1_1_b_pol (pol : PolarizationFrame 3) :
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ ℓ₀ Ξ₀ κ₀ : ℝ, 0 < ℓ₀ ∧ 0 < Ξ₀ ∧ 0 < κ₀ ∧
        ∀ α Λ : ℝ, 0 < α → 0 < Λ →
          ℓ₀ ≤ ell_I α Λ → Ξ₀ ≤ Xi_I α Λ →
          Real.log (2 + 4 * Real.pi * α) ≤ κ₀ * (ell_I α Λ) ^ (1 / 3 : ℝ) →
          1 - ε ≤ E0_pol pol α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) ∧
          E0_pol pol α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ))
            ≤ E_LL α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) := by
  simpa only [E0_pol_eq pol] using paperI_theorem_1_1_b

/-! ### 2. Working-Unit ↔ Physical-Unit Conversion (Section 3.2 & Section 3.3) -/

private lemma paperI_leading_coeff_identity {α Λ : ℝ} (hα : 0 < α) (hΛ : 0 < Λ) :
    let e := Real.sqrt (4 * Real.pi * α)
    let lam_w := Λ / Real.pi
    let β := Real.pi / 6 * e * Real.sqrt lam_w
    lam_w * F_inf lam_w β = c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ) := by
  intro e lam_w β
  have hpi : 0 < Real.pi := Real.pi_pos
  have hF1 : 0 < F1 := F1_pos
  have hlam : 0 < lam_w := div_pos hΛ hpi
  have he : 0 < e := Real.sqrt_pos.mpr (by positivity)
  have hβ : 0 < β := by positivity
  have hsc : F_inf lam_w β = lam_w ^ (3 / 7 : ℝ) * β ^ (4 / 7 : ℝ) * F1 :=
    PauliFierzUV.PaperI.pfFinfH1_lambda_scaling_dim3 hlam hβ
  rw [hsc, c_alpha_eq]
  apply Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity))
  dsimp only [β, e, lam_w]
  simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_rpow, Real.log_pow,
    Real.log_sqrt]
  push_cast
  ring

/-- **Paper I, Section 3.2–3.3 working-to-physical conversion for `E₀`**:
with `e = √(4π α)`, `λ = Λ / π`, and `β = (π / 6) e √λ`,
`E₀(α, Λ) / (c_α α^{2/7} Λ^{12/7}) = E₀^{(λ)}(e) / F_λ[β]`. -/
theorem paperI_working_to_physical_E0 {α Λ : ℝ} (hα : 0 < α) (hΛ : 0 < Λ) :
    let e := Real.sqrt (4 * Real.pi * α)
    let lam_w := Λ / Real.pi
    let β := Real.pi / 6 * e * Real.sqrt lam_w
    E0 α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) =
      E0_full lam_w e Real.pi / F_inf lam_w β := by
  intro e lam_w β
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlam : 0 < lam_w := div_pos hΛ hpi
  have hnum : E0 α Λ = lam_w * E0_full lam_w e Real.pi := by
    have hsc := E0_full_scaling (c := lam_w) (e := e) (Λ := Real.pi) (a := lam_w) hlam hpi hlam
    have h1 : lam_w / lam_w = 1 := div_self hlam.ne'
    have h2 : lam_w * Real.pi = Λ := div_mul_cancel₀ Λ hpi.ne'
    rw [h1, h2] at hsc
    calc E0 α Λ = E0_full 1 e Λ := rfl
      _ = lam_w * (lam_w⁻¹ * E0_full 1 e Λ) := by field_simp [hlam.ne']
      _ = lam_w * E0_full lam_w e Real.pi := by rw [← hsc]
  rw [hnum, ← paperI_leading_coeff_identity hα hΛ]
  exact mul_div_mul_left _ _ hlam.ne'

/-- **Paper I, Section 3.2–3.3 working-to-physical conversion for `E_LL`**:
`E_LL(α, Λ) / (c_α α^{2/7} Λ^{12/7}) = E_LL^{(λ)}(e) / F_λ[β]`. -/
theorem paperI_working_to_physical_ELL {α Λ : ℝ} (hα : 0 < α) (hΛ : 0 < Λ) :
    let e := Real.sqrt (4 * Real.pi * α)
    let lam_w := Λ / Real.pi
    let β := Real.pi / 6 * e * Real.sqrt lam_w
    E_LL α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) =
      E_LL_full lam_w e Real.pi / F_inf lam_w β := by
  intro e lam_w β
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlam : 0 < lam_w := div_pos hΛ hpi
  have hnum : E_LL α Λ = lam_w * E_LL_full lam_w e Real.pi := by
    have hsc := E_LL_full_scaling (c := lam_w) (e := e) (Λ := Real.pi) (a := lam_w) hlam hpi hlam
    have h1 : lam_w / lam_w = 1 := div_self hlam.ne'
    have h2 : lam_w * Real.pi = Λ := div_mul_cancel₀ Λ hpi.ne'
    rw [h1, h2] at hsc
    calc E_LL α Λ = E_LL_full 1 e Λ := rfl
      _ = lam_w * (lam_w⁻¹ * E_LL_full 1 e Λ) := by field_simp [hlam.ne']
      _ = lam_w * E_LL_full lam_w e Real.pi := by rw [← hsc]
  rw [hnum, ← paperI_leading_coeff_identity hα hΛ]
  exact mul_div_mul_left _ _ hlam.ne'

/-! ### 3. Corollary 1.2 (`cor:limit`) and Uniform Regimes (i)–(iii) -/

private lemma ell_I_eq_const_mul {α Λ : ℝ} (hα : 0 < α) (hΛ : 0 < Λ) :
    ell_I α Λ = (4 * Real.pi ^ 2) ^ (-(1 / 7) : ℝ) * (Λ / α) ^ (1 / 7 : ℝ) := by
  have hpi := Real.pi_pos
  unfold ell_I
  apply Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity))
  simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_rpow, Real.log_pow]
  push_cast; ring

private lemma Xi_I_eq_const_mul {α Λ : ℝ} (hα : 0 < α) (hΛ : 0 < Λ) :
    Xi_I α Λ = 4 * Real.pi * (4 * Real.pi ^ 2) ^ (-(2 / 7) : ℝ) *
      (α ^ (5 / 2 : ℝ) * Λ) ^ (2 / 7 : ℝ) := by
  have hpi := Real.pi_pos
  unfold Xi_I ell_I
  apply Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity))
  simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_rpow, Real.log_pow]
  push_cast; ring

private lemma ell_I_rpow_one_third {α Λ : ℝ} (hα : 0 < α) (hΛ : 0 < Λ) :
    (ell_I α Λ) ^ (1 / 3 : ℝ) =
      (4 * Real.pi ^ 2) ^ (-(1 / 21) : ℝ) * (Λ / α) ^ (1 / 21 : ℝ) := by
  have hpi := Real.pi_pos
  unfold ell_I
  apply Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity))
  simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_rpow, Real.log_pow]
  push_cast; ring

private lemma log_two_add_four_pi_mul_le {α : ℝ} (hα : 0 < α) :
    Real.log (2 + 4 * Real.pi * α) ≤ Real.log (4 * Real.pi) + Real.log (2 + α) := by
  have hpi : 1 < 4 * Real.pi := by linarith [Real.pi_gt_three]
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  nlinarith

/-- **Paper I, Corollary 1.2 (`cor:limit`, general filter form)**:
if `Λ / α → ∞`, `α^{5/2} Λ → ∞`, and `log(2 + α) / (Λ / α)^{1/21} → 0` along a filter `l`,
then `E₀(α, Λ) / (c_α α^{2/7} Λ^{12/7}) → 1` and `E₀(α, Λ) / E_LL(α, Λ) → 1`. -/
theorem paperI_corollary_1_2 {ι : Type*} {l : Filter ι} {α Λ : ι → ℝ}
    (hpos : ∀ᶠ i in l, 0 < α i ∧ 0 < Λ i)
    (h1 : Filter.Tendsto (fun i => Λ i / α i) l Filter.atTop)
    (h2 : Filter.Tendsto (fun i => (α i) ^ (5 / 2 : ℝ) * Λ i) l Filter.atTop)
    (h3 : Filter.Tendsto (fun i => Real.log (2 + α i) / (Λ i / α i) ^ (1 / 21 : ℝ)) l (nhds 0)) :
    Filter.Tendsto
      (fun i => E0 (α i) (Λ i) / (c_alpha * (α i) ^ (2 / 7 : ℝ) * (Λ i) ^ (12 / 7 : ℝ)))
      l (nhds 1) ∧
    Filter.Tendsto (fun i => E0 (α i) (Λ i) / E_LL (α i) (Λ i)) l (nhds 1) := by
  have hpi := Real.pi_pos
  have hell_top : Filter.Tendsto (fun i => ell_I (α i) (Λ i)) l Filter.atTop := by
    have ht : Filter.Tendsto
        (fun i => (4 * Real.pi ^ 2) ^ (-(1 / 7) : ℝ) * (Λ i / α i) ^ (1 / 7 : ℝ)) l Filter.atTop :=
      ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 7 by norm_num)).comp h1).const_mul_atTop
        (by positivity)
    refine ht.congr' ?_
    filter_upwards [hpos] with i ⟨hα, hΛ⟩
    exact (ell_I_eq_const_mul hα hΛ).symm
  have hXi_top : Filter.Tendsto (fun i => Xi_I (α i) (Λ i)) l Filter.atTop := by
    have ht : Filter.Tendsto
        (fun i => (4 * Real.pi * (4 * Real.pi ^ 2) ^ (-(2 / 7) : ℝ)) *
          ((α i) ^ (5 / 2 : ℝ) * Λ i) ^ (2 / 7 : ℝ)) l Filter.atTop :=
      ((tendsto_rpow_atTop (show (0 : ℝ) < 2 / 7 by norm_num)).comp h2).const_mul_atTop
        (by positivity)
    refine ht.congr' ?_
    filter_upwards [hpos] with i ⟨hα, hΛ⟩
    exact (Xi_I_eq_const_mul hα hΛ).symm
  have hpow21_top : Filter.Tendsto (fun i => (Λ i / α i) ^ (1 / 21 : ℝ)) l Filter.atTop :=
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 21 by norm_num)).comp h1
  have hlog_ratio : Filter.Tendsto
      (fun i => Real.log (2 + 4 * Real.pi * α i) / (ell_I (α i) (Λ i)) ^ (1 / 3 : ℝ))
      l (nhds 0) := by
    have hupper : Filter.Tendsto
        (fun i => (4 * Real.pi ^ 2) ^ (1 / 21 : ℝ) *
          (Real.log (4 * Real.pi) / (Λ i / α i) ^ (1 / 21 : ℝ) +
            Real.log (2 + α i) / (Λ i / α i) ^ (1 / 21 : ℝ))) l (nhds 0) := by
      have hc0 : Filter.Tendsto (fun i => Real.log (4 * Real.pi) / (Λ i / α i) ^ (1 / 21 : ℝ))
          l (nhds 0) :=
        tendsto_const_nhds.div_atTop hpow21_top
      simpa using (hc0.add h3).const_mul ((4 * Real.pi ^ 2) ^ (1 / 21 : ℝ))
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [hpos] with i ⟨hα, hΛ⟩
      have hlog_nn : 0 ≤ Real.log (2 + 4 * Real.pi * α i) :=
        Real.log_nonneg (by linarith [mul_pos (show (0 : ℝ) < 4 * Real.pi by positivity) hα])
      have hell_nn : 0 ≤ (ell_I (α i) (Λ i)) ^ (1 / 3 : ℝ) := by
        unfold ell_I; positivity
      exact div_nonneg hlog_nn hell_nn
    · filter_upwards [hpos] with i ⟨hα, hΛ⟩
      rw [ell_I_rpow_one_third hα hΛ]
      have hpos21 : 0 < (Λ i / α i) ^ (1 / 21 : ℝ) := by positivity
      have hposc : 0 < (4 * Real.pi ^ 2) ^ (-(1 / 21) : ℝ) := by positivity
      have hinv : ((4 * Real.pi ^ 2) ^ (-(1 / 21) : ℝ))⁻¹ = (4 * Real.pi ^ 2) ^ (1 / 21 : ℝ) := by
        rw [Real.rpow_neg (by positivity), inv_inv]
      calc Real.log (2 + 4 * Real.pi * α i) /
              ((4 * Real.pi ^ 2) ^ (-(1 / 21) : ℝ) * (Λ i / α i) ^ (1 / 21 : ℝ))
          ≤ (Real.log (4 * Real.pi) + Real.log (2 + α i)) /
              ((4 * Real.pi ^ 2) ^ (-(1 / 21) : ℝ) * (Λ i / α i) ^ (1 / 21 : ℝ)) :=
            div_le_div_of_nonneg_right (log_two_add_four_pi_mul_le hα) (by positivity)
        _ = ((4 * Real.pi ^ 2) ^ (-(1 / 21) : ℝ))⁻¹ *
              (Real.log (4 * Real.pi) / (Λ i / α i) ^ (1 / 21 : ℝ) +
                Real.log (2 + α i) / (Λ i / α i) ^ (1 / 21 : ℝ)) := by
            field_simp [hposc.ne', hpos21.ne']
        _ = (4 * Real.pi ^ 2) ^ (1 / 21 : ℝ) *
              (Real.log (4 * Real.pi) / (Λ i / α i) ^ (1 / 21 : ℝ) +
                Real.log (2 + α i) / (Λ i / α i) ^ (1 / 21 : ℝ)) := by rw [hinv]
  obtain ⟨ε_plus, hεp_lim, hupper_thm⟩ := paperI_theorem_1_1_a
  have hcore : ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∀ᶠ i in l,
        1 - δ ≤ E0 (α i) (Λ i) / (c_alpha * (α i) ^ (2 / 7 : ℝ) * (Λ i) ^ (12 / 7 : ℝ)) ∧
        E0 (α i) (Λ i) / (c_alpha * (α i) ^ (2 / 7 : ℝ) * (Λ i) ^ (12 / 7 : ℝ))
          ≤ E_LL (α i) (Λ i) / (c_alpha * (α i) ^ (2 / 7 : ℝ) * (Λ i) ^ (12 / 7 : ℝ)) ∧
        E_LL (α i) (Λ i) / (c_alpha * (α i) ^ (2 / 7 : ℝ) * (Λ i) ^ (12 / 7 : ℝ)) ≤ 1 + δ := by
    intro δ hδ0 hδ1
    obtain ⟨ℓ₀, Ξ₀, κ₀, hℓ₀, hΞ₀, hκ₀, hlower_thm⟩ := paperI_theorem_1_1_b δ hδ0 hδ1
    have hev_ep : ∀ᶠ i in l, ε_plus (ell_I (α i) (Λ i)) < δ :=
      (hεp_lim.comp hell_top).eventually (gt_mem_nhds hδ0)
    have hev_log : ∀ᶠ i in l,
        Real.log (2 + 4 * Real.pi * α i) / (ell_I (α i) (Λ i)) ^ (1 / 3 : ℝ) < κ₀ :=
      hlog_ratio.eventually (gt_mem_nhds hκ₀)
    filter_upwards [hpos, hell_top.eventually_ge_atTop (max ℓ₀ 1),
      hXi_top.eventually_ge_atTop Ξ₀, hev_ep, hev_log] with i ⟨hα, hΛ⟩ hℓ hΞ hep hlg
    have hℓ1 : 1 ≤ ell_I (α i) (Λ i) := (le_max_right _ _).trans hℓ
    have hℓ_ge : ℓ₀ ≤ ell_I (α i) (Λ i) := (le_max_left _ _).trans hℓ
    have hpow_pos : 0 < (ell_I (α i) (Λ i)) ^ (1 / 3 : ℝ) := by unfold ell_I; positivity
    have hlg' : Real.log (2 + 4 * Real.pi * α i) ≤ κ₀ * (ell_I (α i) (Λ i)) ^ (1 / 3 : ℝ) :=
      (div_le_iff₀ hpow_pos).mp hlg.le
    obtain ⟨hlo, hle⟩ := hlower_thm (α i) (Λ i) hα hΛ hℓ_ge hΞ hlg'
    obtain ⟨_, hhi⟩ := hupper_thm (α i) (Λ i) hα hΛ hℓ1
    exact ⟨hlo, hle, hhi.trans (by linarith)⟩
  constructor
  · rw [Metric.tendsto_nhds]
    intro ε hε
    set δ : ℝ := min (ε / 2) (1 / 2)
    have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    filter_upwards [hcore δ hδ0 hδ1] with i ⟨hlo, hle, hhi⟩
    rw [Real.dist_eq, abs_lt]
    have hδ_lt : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    constructor <;> linarith
  · rw [Metric.tendsto_nhds]
    intro ε hε
    set δ : ℝ := min (ε / 3) (1 / 2)
    have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    filter_upwards [hpos, hcore δ hδ0 hδ1] with i ⟨hα, hΛ⟩ ⟨hlo, hle, hhi⟩
    have hD_pos : 0 < c_alpha * (α i) ^ (2 / 7 : ℝ) * (Λ i) ^ (12 / 7 : ℝ) :=
      mul_pos (mul_pos c_alpha_pos (by positivity)) (by positivity)
    set r0 := E0 (α i) (Λ i) / (c_alpha * (α i) ^ (2 / 7 : ℝ) * (Λ i) ^ (12 / 7 : ℝ))
    set rL := E_LL (α i) (Λ i) / (c_alpha * (α i) ^ (2 / 7 : ℝ) * (Λ i) ^ (12 / 7 : ℝ))
    have hrL_pos : 0 < rL := lt_of_lt_of_le (by linarith) (hlo.trans hle)
    have hratio_eq : E0 (α i) (Λ i) / E_LL (α i) (Λ i) = r0 / rL := by
      dsimp only [r0, rL]
      rw [div_div_div_cancel_right₀ hD_pos.ne']
    rw [hratio_eq, Real.dist_eq, abs_lt]
    have hle1 : r0 / rL ≤ 1 := (div_le_one hrL_pos).mpr hle
    have hge : (1 - δ) / (1 + δ) ≤ r0 / rL := by
      calc (1 - δ) / (1 + δ) ≤ r0 / (1 + δ) := div_le_div_of_nonneg_right hlo (by linarith)
        _ ≤ r0 / rL := div_le_div_of_nonneg_left (by linarith) hrL_pos hhi
    have hgap : 1 - (1 - δ) / (1 + δ) < ε := by
      have heq : 1 - (1 - δ) / (1 + δ) = 2 * δ / (1 + δ) := by field_simp [show (1 : ℝ) + δ ≠ 0 by linarith]; ring
      rw [heq]
      have h1 : 2 * δ / (1 + δ) ≤ 2 * δ := div_le_self (by positivity) (by linarith)
      have h2 : δ ≤ ε / 3 := min_le_left _ _
      linarith
    constructor <;> linarith

/-- **Paper I, Corollary 1.2 (i)**: fixed `α > 0`, `Λ → ∞`. -/
theorem paperI_corollary_1_2_i {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto
      (fun Λ => E0 α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)))
      Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun Λ => E0 α Λ / E_LL α Λ) Filter.atTop (nhds 1) := by
  refine paperI_corollary_1_2 (l := Filter.atTop) (α := fun _ => α) (Λ := id) ?_ ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ; exact ⟨hα, hΛ⟩
  · exact tendsto_id.atTop_div_const hα
  · exact tendsto_id.const_mul_atTop (by positivity)
  · have hpow : Filter.Tendsto (fun Λ : ℝ => (Λ / α) ^ (1 / 21 : ℝ)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 21 by norm_num)).comp (tendsto_id.atTop_div_const hα)
    exact tendsto_const_nhds.div_atTop hpow

/-- **Paper I, Corollary 1.2 (ii)**: uniform convergence on `Λ^{-2/5 + δ} ≤ α ≤ Λ^{1 - δ}`
for each fixed `δ ∈ (0, 2 / 5)`. -/
theorem paperI_corollary_1_2_ii {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 2 / 5) :
    ∀ ε : ℝ, 0 < ε → ∃ Λ₀ : ℝ, 0 < Λ₀ ∧
      ∀ Λ : ℝ, Λ₀ ≤ Λ → ∀ α : ℝ,
        Λ ^ (-(2 / 5 : ℝ) + δ) ≤ α → α ≤ Λ ^ (1 - δ) →
        |E0 α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) - 1| < ε ∧
        |E0 α Λ / E_LL α Λ - 1| < ε := by
  intro ε hε
  have hpi := Real.pi_pos
  set η : ℝ := min (ε / 3) (1 / 2)
  have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
  have hη1 : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨ε_plus, hεp_lim, hupper⟩ := paperI_theorem_1_1_a
  obtain ⟨ℓ₀, Ξ₀, κ₀, hℓ₀, hΞ₀, hκ₀, hlower⟩ := paperI_theorem_1_1_b η hη0 hη1
  obtain ⟨L_ep, hL_ep⟩ := eventually_atTop.mp (hεp_lim.eventually (gt_mem_nhds hη0))
  let L_ell : ℝ := max (max ℓ₀ 1) L_ep
  have h1_top : Filter.Tendsto
      (fun Λ : ℝ => (4 * Real.pi ^ 2) ^ (-(1 / 7) : ℝ) * (Λ ^ δ) ^ (1 / 7 : ℝ))
      Filter.atTop Filter.atTop :=
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 7 by norm_num)).comp (tendsto_rpow_atTop hδ0)).const_mul_atTop
      (by positivity)
  have h2_top : Filter.Tendsto
      (fun Λ : ℝ => 4 * Real.pi * (4 * Real.pi ^ 2) ^ (-(2 / 7) : ℝ) *
        (Λ ^ (5 / 2 * δ)) ^ (2 / 7 : ℝ))
      Filter.atTop Filter.atTop :=
    ((tendsto_rpow_atTop (show (0 : ℝ) < 2 / 7 by norm_num)).comp
      (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 5 / 2 * δ))).const_mul_atTop (by positivity)
  have h3_zero : Filter.Tendsto
      (fun Λ : ℝ => (Real.log (2 + 4 * Real.pi) + Real.log Λ) /
        ((4 * Real.pi ^ 2) ^ (-(1 / 21) : ℝ) * Λ ^ (δ / 21)))
      Filter.atTop (nhds 0) := by
    have hlog_o : Filter.Tendsto (fun Λ : ℝ => Real.log Λ / Λ ^ (δ / 21)) Filter.atTop (nhds 0) := by
      simpa using (isLittleO_log_rpow_atTop (show (0 : ℝ) < δ / 21 by positivity)).tendsto_div_nhds_zero
    have hc_o : Filter.Tendsto (fun Λ : ℝ => Real.log (2 + 4 * Real.pi) / Λ ^ (δ / 21))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by positivity))
    have hsum := (hc_o.add hlog_o).div_const ((4 * Real.pi ^ 2) ^ (-(1 / 21) : ℝ))
    simp only [zero_add, zero_div] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ
    have h1 : (4 * Real.pi ^ 2) ^ (-(1 / 21) : ℝ) ≠ 0 := by positivity
    have h2 : Λ ^ (δ / 21) ≠ 0 := by positivity
    field_simp [h1, h2]
  have hev := (eventually_ge_atTop (2 : ℝ)).and
    ((h1_top.eventually_ge_atTop L_ell).and
      ((h2_top.eventually_ge_atTop Ξ₀).and (h3_zero.eventually (gt_mem_nhds hκ₀))))
  obtain ⟨Λ₀, hΛ₀⟩ := eventually_atTop.mp hev
  refine ⟨max Λ₀ 2, by positivity, fun Λ hΛ α hα_lo hα_hi => ?_⟩
  have hΛ_ge : Λ₀ ≤ Λ := (le_max_left _ _).trans hΛ
  obtain ⟨hΛ2, hΛ_ell, hΛ_Xi, hΛ_log⟩ := hΛ₀ Λ hΛ_ge
  have hΛ_pos : 0 < Λ := by linarith
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα_lo
  have hdiv_ge : Λ ^ δ ≤ Λ / α := by
    rw [le_div_iff₀ hα_pos]
    calc Λ ^ δ * α ≤ Λ ^ δ * Λ ^ (1 - δ) := mul_le_mul_of_nonneg_left hα_hi (by positivity)
      _ = Λ ^ (δ + (1 - δ)) := (Real.rpow_add hΛ_pos _ _).symm
      _ = Λ := by norm_num
  have hprod_ge : Λ ^ (5 / 2 * δ) ≤ α ^ (5 / 2 : ℝ) * Λ := by
    have hpow : (Λ ^ (-(2 / 5 : ℝ) + δ)) ^ (5 / 2 : ℝ) ≤ α ^ (5 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hα_lo (by norm_num)
    calc Λ ^ (5 / 2 * δ)
        = Λ ^ (((-(2 / 5 : ℝ) + δ) * (5 / 2 : ℝ)) + 1) := by congr 1; ring
      _ = Λ ^ ((-(2 / 5 : ℝ) + δ) * (5 / 2 : ℝ)) * Λ := by rw [Real.rpow_add hΛ_pos, Real.rpow_one]
      _ = (Λ ^ (-(2 / 5 : ℝ) + δ)) ^ (5 / 2 : ℝ) * Λ := by rw [Real.rpow_mul hΛ_pos.le]
      _ ≤ α ^ (5 / 2 : ℝ) * Λ := mul_le_mul_of_nonneg_right hpow hΛ_pos.le
  have hell_ge : L_ell ≤ ell_I α Λ := by
    rw [ell_I_eq_const_mul hα_pos hΛ_pos]
    exact hΛ_ell.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hdiv_ge (by norm_num)) (by positivity))
  have hXi_ge : Ξ₀ ≤ Xi_I α Λ := by
    rw [Xi_I_eq_const_mul hα_pos hΛ_pos]
    exact hΛ_Xi.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hprod_ge (by norm_num)) (by positivity))
  have hα_le_Λ : α ≤ Λ := by
    refine hα_hi.trans ?_
    calc Λ ^ (1 - δ) ≤ Λ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = Λ := Real.rpow_one Λ
  have hlog_le : Real.log (2 + 4 * Real.pi * α) ≤ κ₀ * (ell_I α Λ) ^ (1 / 3 : ℝ) := by
    have hlog_num : Real.log (2 + 4 * Real.pi * α) ≤ Real.log (2 + 4 * Real.pi) + Real.log Λ := by
      rw [← Real.log_mul (by positivity) hΛ_pos.ne']
      refine Real.log_le_log (by positivity) ?_
      nlinarith
    have hpow_ge : (4 * Real.pi ^ 2) ^ (-(1 / 21) : ℝ) * Λ ^ (δ / 21) ≤ (ell_I α Λ) ^ (1 / 3 : ℝ) := by
      rw [ell_I_rpow_one_third hα_pos hΛ_pos]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc Λ ^ (δ / 21) = Λ ^ (δ * (1 / 21 : ℝ)) := by congr 1; ring
        _ = (Λ ^ δ) ^ (1 / 21 : ℝ) := Real.rpow_mul hΛ_pos.le _ _
        _ ≤ (Λ / α) ^ (1 / 21 : ℝ) := Real.rpow_le_rpow (by positivity) hdiv_ge (by norm_num)
    have hden_pos : 0 < (4 * Real.pi ^ 2) ^ (-(1 / 21) : ℝ) * Λ ^ (δ / 21) := by positivity
    have hstep := (div_lt_iff₀ hden_pos).mp hΛ_log
    calc Real.log (2 + 4 * Real.pi * α)
        ≤ Real.log (2 + 4 * Real.pi) + Real.log Λ := hlog_num
      _ ≤ κ₀ * ((4 * Real.pi ^ 2) ^ (-(1 / 21) : ℝ) * Λ ^ (δ / 21)) := hstep.le
      _ ≤ κ₀ * (ell_I α Λ) ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_left hpow_ge hκ₀.le
  have hℓ_ge : ℓ₀ ≤ ell_I α Λ := ((le_max_left _ _).trans (le_max_left _ _)).trans hell_ge
  have hℓ1 : 1 ≤ ell_I α Λ := ((le_max_right _ _).trans (le_max_left _ _)).trans hell_ge
  have hℓ_ep : L_ep ≤ ell_I α Λ := (le_max_right _ _).trans hell_ge
  obtain ⟨hlo, hle⟩ := hlower α Λ hα_pos hΛ_pos hℓ_ge hXi_ge hlog_le
  obtain ⟨_, hhi⟩ := hupper α Λ hα_pos hΛ_pos hℓ1
  have hep : ε_plus (ell_I α Λ) < η := hL_ep (ell_I α Λ) hℓ_ep
  have hD_pos : 0 < c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ) :=
    mul_pos (mul_pos c_alpha_pos (by positivity)) (by positivity)
  set r0 := E0 α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ))
  set rL := E_LL α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ))
  have hrL_pos : 0 < rL := lt_of_lt_of_le (by linarith) (hlo.trans hle)
  have hη_lt : η < ε := (min_le_left _ _).trans_lt (by linarith)
  constructor
  · rw [abs_lt]; constructor <;> linarith
  · have hratio : E0 α Λ / E_LL α Λ = r0 / rL := by
      dsimp only [r0, rL]; rw [div_div_div_cancel_right₀ hD_pos.ne']
    rw [hratio, abs_lt]
    have hle1 : r0 / rL ≤ 1 := (div_le_one hrL_pos).mpr hle
    have hge : (1 - η) / (1 + η) ≤ r0 / rL := by
      calc (1 - η) / (1 + η) ≤ r0 / (1 + η) := div_le_div_of_nonneg_right hlo (by linarith)
        _ ≤ r0 / rL := div_le_div_of_nonneg_left (by linarith) hrL_pos (by linarith)
    have hgap : 1 - (1 - η) / (1 + η) < ε := by
      have heq : 1 - (1 - η) / (1 + η) = 2 * η / (1 + η) := by
        field_simp [show (1 : ℝ) + η ≠ 0 by linarith]; ring
      rw [heq]
      have h1 : 2 * η / (1 + η) ≤ 2 * η := div_le_self (by positivity) (by linarith)
      have h2 : η ≤ ε / 3 := min_le_left _ _
      linarith
    constructor <;> linarith

/-- **Paper I, Corollary 1.2 (iii)**: uniform convergence on `α ∈ (0, α₂]` as `α^{5/2} Λ → ∞`
for each fixed `α₂ > 0`. -/
theorem paperI_corollary_1_2_iii {α₂ : ℝ} (hα₂ : 0 < α₂) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 0 < X₀ ∧
      ∀ α Λ : ℝ, 0 < α → α ≤ α₂ → 0 < Λ → X₀ ≤ α ^ (5 / 2 : ℝ) * Λ →
        |E0 α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) - 1| < ε ∧
        |E0 α Λ / E_LL α Λ - 1| < ε := by
  intro ε hε
  have hpi := Real.pi_pos
  set η : ℝ := min (ε / 3) (1 / 2)
  have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
  have hη1 : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨ε_plus, hεp_lim, hupper⟩ := paperI_theorem_1_1_a
  obtain ⟨ℓ₀, Ξ₀, κ₀, hℓ₀, hΞ₀, hκ₀, hlower⟩ := paperI_theorem_1_1_b η hη0 hη1
  obtain ⟨L_ep, hL_ep⟩ := eventually_atTop.mp (hεp_lim.eventually (gt_mem_nhds hη0))
  let L_ell : ℝ := max (max ℓ₀ 1) (max L_ep ((Real.log (2 + 4 * Real.pi * α₂) / κ₀) ^ (3 : ℕ) + 1))
  have hL_ell_pos : 0 < L_ell := lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_left _ _))
  have h1_top : Filter.Tendsto
      (fun X : ℝ => (4 * Real.pi ^ 2) ^ (-(1 / 7) : ℝ) * (X / α₂ ^ (7 / 2 : ℝ)) ^ (1 / 7 : ℝ))
      Filter.atTop Filter.atTop :=
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 7 by norm_num)).comp
      (tendsto_id.atTop_div_const (by positivity))).const_mul_atTop (by positivity)
  have h2_top : Filter.Tendsto
      (fun X : ℝ => 4 * Real.pi * (4 * Real.pi ^ 2) ^ (-(2 / 7) : ℝ) * X ^ (2 / 7 : ℝ))
      Filter.atTop Filter.atTop :=
    ((tendsto_rpow_atTop (show (0 : ℝ) < 2 / 7 by norm_num)).comp tendsto_id).const_mul_atTop
      (by positivity)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (1 : ℝ)).and
      ((h1_top.eventually_ge_atTop L_ell).and (h2_top.eventually_ge_atTop Ξ₀)))
  refine ⟨max X₀ 1, by positivity, fun α Λ hα hα_le hΛ hX => ?_⟩
  set X : ℝ := α ^ (5 / 2 : ℝ) * Λ
  have hX_ge : X₀ ≤ X := (le_max_left _ _).trans hX
  obtain ⟨hX1, hX_ell, hX_Xi⟩ := hX₀ X hX_ge
  have hdiv_ge : X / α₂ ^ (7 / 2 : ℝ) ≤ Λ / α := by
    have hpow : α ^ (7 / 2 : ℝ) ≤ α₂ ^ (7 / 2 : ℝ) :=
      Real.rpow_le_rpow hα.le hα_le (by norm_num)
    have hX_eq : X / α ^ (7 / 2 : ℝ) = Λ / α := by
      dsimp only [X]
      have h72 : α ^ (7 / 2 : ℝ) = α ^ (5 / 2 : ℝ) * α := by
        rw [show (7 / 2 : ℝ) = (5 / 2 : ℝ) + 1 by norm_num, Real.rpow_add hα, Real.rpow_one]
      rw [h72]
      field_simp [hα.ne', (show α ^ (5 / 2 : ℝ) ≠ 0 by positivity)]
    rw [← hX_eq]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
  have hell_ge : L_ell ≤ ell_I α Λ := by
    rw [ell_I_eq_const_mul hα hΛ]
    exact hX_ell.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hdiv_ge (by norm_num)) (by positivity))
  have hXi_ge : Ξ₀ ≤ Xi_I α Λ := by
    rw [Xi_I_eq_const_mul hα hΛ]
    exact hX_Xi
  have hℓ_ge : ℓ₀ ≤ ell_I α Λ := ((le_max_left _ _).trans (le_max_left _ _)).trans hell_ge
  have hℓ1 : 1 ≤ ell_I α Λ := ((le_max_right _ _).trans (le_max_left _ _)).trans hell_ge
  have hℓ_ep : L_ep ≤ ell_I α Λ := ((le_max_left _ _).trans (le_max_right _ _)).trans hell_ge
  have hℓ_log : (Real.log (2 + 4 * Real.pi * α₂) / κ₀) ^ (3 : ℕ) ≤ ell_I α Λ := by
    have h1 : (Real.log (2 + 4 * Real.pi * α₂) / κ₀) ^ (3 : ℕ) + 1 ≤ L_ell :=
      (le_max_right _ _).trans (le_max_right _ _)
    linarith
  have hlog_le : Real.log (2 + 4 * Real.pi * α) ≤ κ₀ * (ell_I α Λ) ^ (1 / 3 : ℝ) := by
    have hlog_nn : 0 ≤ Real.log (2 + 4 * Real.pi * α₂) :=
      Real.log_nonneg (by linarith [mul_pos (show (0 : ℝ) < 4 * Real.pi by positivity) hα₂])
    have hq_nn : 0 ≤ Real.log (2 + 4 * Real.pi * α₂) / κ₀ := div_nonneg hlog_nn hκ₀.le
    have hpow := Real.rpow_le_rpow (pow_nonneg hq_nn 3) hℓ_log (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hq_nn] at hpow
    norm_num at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow hκ₀.le
    rw [mul_div_cancel₀ _ hκ₀.ne'] at hmul
    exact (Real.log_le_log (by positivity) (by nlinarith)).trans hmul
  obtain ⟨hlo, hle⟩ := hlower α Λ hα hΛ hℓ_ge hXi_ge hlog_le
  obtain ⟨_, hhi⟩ := hupper α Λ hα hΛ hℓ1
  have hep : ε_plus (ell_I α Λ) < η := hL_ep (ell_I α Λ) hℓ_ep
  have hD_pos : 0 < c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ) :=
    mul_pos (mul_pos c_alpha_pos (by positivity)) (by positivity)
  set r0 := E0 α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ))
  set rL := E_LL α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ))
  have hrL_pos : 0 < rL := lt_of_lt_of_le (by linarith) (hlo.trans hle)
  have hη_lt : η < ε := (min_le_left _ _).trans_lt (by linarith)
  constructor
  · rw [abs_lt]; constructor <;> linarith
  · have hratio : E0 α Λ / E_LL α Λ = r0 / rL := by
      dsimp only [r0, rL]; rw [div_div_div_cancel_right₀ hD_pos.ne']
    rw [hratio, abs_lt]
    have hle1 : r0 / rL ≤ 1 := (div_le_one hrL_pos).mpr hle
    have hge : (1 - η) / (1 + η) ≤ r0 / rL := by
      calc (1 - η) / (1 + η) ≤ r0 / (1 + η) := div_le_div_of_nonneg_right hlo (by linarith)
        _ ≤ r0 / rL := div_le_div_of_nonneg_left (by linarith) hrL_pos (by linarith)
    have hgap : 1 - (1 - η) / (1 + η) < ε := by
      have heq : 1 - (1 - η) / (1 + η) = 2 * η / (1 + η) := by
        field_simp [show (1 : ℝ) + η ≠ 0 by linarith]; ring
      rw [heq]
      have h1 : 2 * η / (1 + η) ≤ 2 * η := div_le_self (by positivity) (by linarith)
      have h2 : η ≤ ε / 3 := min_le_left _ _
      linarith
    constructor <;> linarith

/-! ### 4. Corollary 8.4 (`cor:virial`): Virial Energy Partition on the Form Domain -/

open Classical in
/-- Closed kinetic quadratic-form value `(c / 2) ∑_μ ‖(p_μ + e A_{Λ,μ}) Ψ‖²` on `fullFormDomain 3`. -/
def pfKineticEnergy (c e Λ : ℝ) (Ψ : PFFullHilbert) : ℝ :=
  if h : 0 < c ∧ 0 < Λ ∧ Ψ ∈ fullFormDomain 3 then
    (pfFullKineticForm c e Λ h.1 h.2.1).eval ⟨Ψ, h.2.2⟩
  else 0

open Classical in
/-- Closed field quadratic-form value `q_{I ⊗ H_f}[Ψ]` on `Q(I ⊗ H_f)`. -/
def pfFieldEnergy (Ψ : PFFullHilbert) : ℝ :=
  if h : Ψ ∈ pfFullFieldForm.domain then pfFullFieldForm.eval ⟨Ψ, h⟩ else 0

open Classical in
/-- Closed total quadratic-form value `q_{c,e,Λ}[Ψ]` on `fullFormDomain 3`. -/
def pfFullEnergy (c e Λ : ℝ) (Ψ : PFFullHilbert) : ℝ :=
  if h : 0 < c ∧ 0 < Λ ∧ Ψ ∈ fullFormDomain 3 then
    (pfFullForm c e Λ h.1 h.2.1).eval
      ⟨Ψ, (fullForm_domain_eq (sharpCutoffData Λ h.2.1) c (-e) 1 h.1 one_pos).symm ▸ h.2.2⟩
  else 0

lemma pfFullEnergy_eq_add {c e Λ : ℝ} (hc : 0 < c) (hΛ : 0 < Λ)
    {Ψ : PFFullHilbert} (hΨ : Ψ ∈ fullFormDomain 3) :
    pfFullEnergy c e Λ Ψ = pfKineticEnergy c e Λ Ψ + pfFieldEnergy Ψ := by
  have hcl_eq : (pfFullForm c e Λ hc hΛ).closure = pfFullForm c e Λ hc hΛ :=
    SemiboundedForm.closure_eq_self (fullForm_isClosed (sharpCutoffData Λ hΛ) c (-e) 1 hc one_pos)
  have hcl_dom : Ψ ∈ (pfFullForm c e Λ hc hΛ).closure.domain := by
    rw [hcl_eq, pfFullForm, fullForm_domain_eq]
    exact hΨ
  obtain ⟨hkin, hfld, hsplit⟩ := pfFullForm_closure_eval_eq_add c e Λ hc hΛ ⟨Ψ, hcl_dom⟩
  have hev : (pfFullForm c e Λ hc hΛ).closure.eval ⟨Ψ, hcl_dom⟩ =
      (pfFullForm c e Λ hc hΛ).eval
        ⟨Ψ, (fullForm_domain_eq (sharpCutoffData Λ hΛ) c (-e) 1 hc one_pos).symm ▸ hΨ⟩ := by
    have aux : ∀ {q₁ q₂ : SemiboundedForm PFFullHilbert} (hq : q₁ = q₂)
        (h1 : Ψ ∈ q₁.domain) (h2 : Ψ ∈ q₂.domain), q₁.eval ⟨Ψ, h1⟩ = q₂.eval ⟨Ψ, h2⟩ := by
      rintro q₁ _ rfl _ _; rfl
    exact aux hcl_eq hcl_dom _
  rw [pfFullEnergy, dite_eq_left ⟨hc, hΛ, hΨ⟩, pfKineticEnergy, dite_eq_left ⟨hc, hΛ, hΨ⟩,
    pfFieldEnergy, dite_eq_left hfld, ← hev, hsplit]

lemma pfKineticEnergy_scale {c e Λ : ℝ} (hc : 0 < c) (hΛ : 0 < Λ)
    {Ψ : PFFullHilbert} (hΨ : Ψ ∈ fullFormDomain 3) :
    pfKineticEnergy c e Λ Ψ = c * pfKineticEnergy 1 e Λ Ψ := by
  rw [pfKineticEnergy, dite_eq_left ⟨hc, hΛ, hΨ⟩, pfKineticEnergy, dite_eq_left ⟨one_pos, hΛ, hΨ⟩]
  dsimp only [pfFullKineticForm]
  rw [fullKineticForm_eval, fullKineticForm_eval, ← mul_assoc]
  congr 1
  ring

lemma E0_full_le_pfFullEnergy {c e Λ : ℝ} (hc : 0 < c) (hΛ : 0 < Λ)
    {Ψ : PFFullHilbert} (hΨ : Ψ ∈ fullFormDomain 3) (hnorm : ‖Ψ‖ = 1) :
    E0_full c e Λ ≤ pfFullEnergy c e Λ Ψ := by
  rw [E0_full, dite_eq_left ⟨hc, hΛ⟩, infSpectrum_pfFullHamiltonian_eq_formInf,
    pfFullEnergy, dite_eq_left ⟨hc, hΛ, hΨ⟩]
  have hbdd : BddBelow { r : ℝ | ∃ x : (pfFullForm c e Λ hc hΛ).domain,
      ‖(x : PFFullHilbert)‖ = 1 ∧ r = (pfFullForm c e Λ hc hΛ).eval x } :=
    ⟨0, by rintro r ⟨x, _, rfl⟩; exact fullForm_eval_nonneg _ c (-e) 1 hc one_pos x⟩
  exact csInf_le hbdd ⟨⟨Ψ, (fullForm_domain_eq _ c (-e) 1 hc one_pos).symm ▸ hΨ⟩, hnorm, rfl⟩

/-- **Paper I, Corollary 8.4 (`cor:virial`, virial energy partition on the closed form domain)**:
in the asymptotic limit of Corollary 1.2, for normalized states `Ψ ∈ Q(H)` with
`q_H[Ψ] ≤ (1 + ε') E₀(α, Λ)` and `ε' → 0`, the kinetic and field fractions converge to
`5 / 7` and `2 / 7` respectively. (`E₀ > 0` holds eventually by Theorem 1.1(b) / Corollary 1.2.) -/
theorem paperI_corollary_8_4 {ι : Type*} {l : Filter ι}
    {α Λ ε' : ι → ℝ} {e : ι → ℝ} {Ψ : ι → PFFullHilbert}
    (hpos : ∀ᶠ i in l, 0 < α i ∧ 0 < Λ i)
    (he : ∀ᶠ i in l, (e i) ^ 2 = 4 * Real.pi * α i)
    (h1 : Filter.Tendsto (fun i => Λ i / α i) l Filter.atTop)
    (h2 : Filter.Tendsto (fun i => (α i) ^ (5 / 2 : ℝ) * Λ i) l Filter.atTop)
    (h3 : Filter.Tendsto (fun i => Real.log (2 + α i) / (Λ i / α i) ^ (1 / 21 : ℝ)) l (nhds 0))
    (hε' : Filter.Tendsto ε' l (nhds 0))
    (hΨ : ∀ᶠ i in l,
      Ψ i ∈ fullFormDomain 3 ∧
      ‖Ψ i‖ = 1 ∧
      pfFullEnergy 1 (e i) (Λ i) (Ψ i) ≤ (1 + ε' i) * E0 (α i) (Λ i)) :
    Filter.Tendsto (fun i => pfKineticEnergy 1 (e i) (Λ i) (Ψ i) / E0 (α i) (Λ i)) l (nhds (5 / 7)) ∧
    Filter.Tendsto (fun i => pfFieldEnergy (Ψ i) / E0 (α i) (Λ i)) l (nhds (2 / 7)) := by
  have hcor1 := (paperI_corollary_1_2 hpos h1 h2 h3).1
  -- Eventually `E₀(α i, Λ i) > 0` (deduced from Corollary 1.2 / Theorem 1.1(b)).
  have hE_pos : ∀ᶠ i in l, 0 < E0 (α i) (Λ i) := by
    filter_upwards [hpos, hcor1.eventually (lt_mem_nhds zero_lt_one)] with i ⟨hα, hΛ⟩ hr
    have hD : 0 < c_alpha * (α i) ^ (2 / 7 : ℝ) * (Λ i) ^ (12 / 7 : ℝ) :=
      mul_pos (mul_pos c_alpha_pos (by positivity)) (by positivity)
    exact (div_pos_iff_of_pos_right hD).mp hr
  -- For every fixed `c ∈ [1/2, 3/2]`, `E0_full c (e i) (Λ i) / E0 (α i) (Λ i) → c^(5/7)`.
  have hlim_c : ∀ c ∈ Set.Icc (1 / 2 : ℝ) (3 / 2),
      Filter.Tendsto (fun i => E0_full c (e i) (Λ i) / E0 (α i) (Λ i)) l (nhds (c ^ (5 / 7 : ℝ))) := by
    intro c hcI
    have hc : 0 < c := by linarith [hcI.1]
    have hpos_c : ∀ᶠ i in l, 0 < α i ∧ 0 < c * Λ i :=
      hpos.mono fun i ⟨hα, hΛ⟩ => ⟨hα, mul_pos hc hΛ⟩
    have h1_c : Filter.Tendsto (fun i => c * Λ i / α i) l Filter.atTop := by
      simpa [mul_div_assoc] using h1.const_mul_atTop hc
    have h2_c : Filter.Tendsto (fun i => (α i) ^ (5 / 2 : ℝ) * (c * Λ i)) l Filter.atTop := by
      have ht := h2.const_mul_atTop hc
      exact ht.congr fun i => by ring
    have h3_c : Filter.Tendsto
        (fun i => Real.log (2 + α i) / (c * Λ i / α i) ^ (1 / 21 : ℝ)) l (nhds 0) := by
      have ht := h3.div_const (c ^ (1 / 21 : ℝ))
      simp only [zero_div] at ht
      refine ht.congr' ?_
      filter_upwards [hpos] with i ⟨hα, hΛ⟩
      rw [mul_div_assoc, Real.mul_rpow hc.le (div_nonneg hΛ.le hα.le), div_div, mul_comm (c ^ _)]
    have hcor_c := (paperI_corollary_1_2 hpos_c h1_c h2_c h3_c).1
    have hquot : Filter.Tendsto
        (fun i =>
          c ^ (5 / 7 : ℝ) *
            ((E0 (α i) (c * Λ i) / (c_alpha * (α i) ^ (2 / 7 : ℝ) * (c * Λ i) ^ (12 / 7 : ℝ))) /
              (E0 (α i) (Λ i) / (c_alpha * (α i) ^ (2 / 7 : ℝ) * (Λ i) ^ (12 / 7 : ℝ)))))
        l (nhds (c ^ (5 / 7 : ℝ))) := by
      simpa using (hcor_c.div hcor1 one_ne_zero).const_mul (c ^ (5 / 7 : ℝ))
    refine hquot.congr' ?_
    filter_upwards [hpos, he, hE_pos] with i ⟨hα, hΛ⟩ hei hEi
    have hsc := E0_full_scaling (c := c) (e := e i) (Λ := Λ i) (a := c) hc hΛ hc
    rw [div_self hc.ne', E0_full_eq_E0 hei] at hsc
    rw [hsc]
    have hD1 : c_alpha * (α i) ^ (2 / 7 : ℝ) * (Λ i) ^ (12 / 7 : ℝ) ≠ 0 :=
      (mul_pos (mul_pos c_alpha_pos (by positivity)) (by positivity)).ne'
    have hpow : c⁻¹ * (c * Λ i) ^ (12 / 7 : ℝ) = c ^ (5 / 7 : ℝ) * (Λ i) ^ (12 / 7 : ℝ) := by
      rw [Real.mul_rpow hc.le hΛ.le, ← mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hc]
      norm_num
    have hD2 : c_alpha * (α i) ^ (2 / 7 : ℝ) * (c * Λ i) ^ (12 / 7 : ℝ) ≠ 0 :=
      (mul_pos (mul_pos c_alpha_pos (by positivity)) (by positivity)).ne'
    calc c ^ (5 / 7 : ℝ) *
            ((E0 (α i) (c * Λ i) / (c_alpha * (α i) ^ (2 / 7 : ℝ) * (c * Λ i) ^ (12 / 7 : ℝ))) /
              (E0 (α i) (Λ i) / (c_alpha * (α i) ^ (2 / 7 : ℝ) * (Λ i) ^ (12 / 7 : ℝ))))
        = (c ^ (5 / 7 : ℝ) * (Λ i) ^ (12 / 7 : ℝ)) / (c * Λ i) ^ (12 / 7 : ℝ) *
            (E0 (α i) (c * Λ i) / E0 (α i) (Λ i)) := by
          field_simp [hD1, hD2, hEi.ne', (show c_alpha ≠ 0 from c_alpha_pos.ne'),
            (show (α i) ^ (2 / 7 : ℝ) ≠ 0 by positivity),
            (show (Λ i) ^ (12 / 7 : ℝ) ≠ 0 by positivity),
            (show (c * Λ i) ^ (12 / 7 : ℝ) ≠ 0 by positivity)]
      _ = (c⁻¹ * (c * Λ i) ^ (12 / 7 : ℝ)) / (c * Λ i) ^ (12 / 7 : ℝ) *
            (E0 (α i) (c * Λ i) / E0 (α i) (Λ i)) := by rw [← hpow]
      _ = c⁻¹ * E0 (α i) (c * Λ i) / E0 (α i) (Λ i) := by
          have hne : (c * Λ i) ^ (12 / 7 : ℝ) ≠ 0 := by positivity
          field_simp [hne, hEi.ne']
  -- Variational inequality `E0_full c ≤ (1 + ε') E₀ + (c - 1) T` eventually for each `c > 0`.
  have hvar : ∀ c : ℝ, 0 < c → ∀ᶠ i in l,
      E0_full c (e i) (Λ i) ≤
        (1 + ε' i) * E0 (α i) (Λ i) + (c - 1) * pfKineticEnergy 1 (e i) (Λ i) (Ψ i) := by
    intro c hc
    filter_upwards [hpos, hΨ] with i ⟨_, hΛ⟩ ⟨hdom, hnorm, hup⟩
    have hle := E0_full_le_pfFullEnergy (e := e i) hc hΛ hdom hnorm
    rw [pfFullEnergy_eq_add hc hΛ hdom, pfKineticEnergy_scale hc hΛ hdom] at hle
    have h1eq := pfFullEnergy_eq_add (e := e i) one_pos hΛ hdom
    linarith
  -- Derivative of `c ↦ c^(5/7)` at `1` yields `T / E₀ → 5 / 7`.
  have hT_lim : Filter.Tendsto
      (fun i => pfKineticEnergy 1 (e i) (Λ i) (Ψ i) / E0 (α i) (Λ i)) l (nhds (5 / 7)) := by
    have hder : HasDerivAt (fun c : ℝ => c ^ (5 / 7 : ℝ)) (5 / 7) 1 := by
      simpa using Real.hasDerivAt_rpow_const (x := 1) (p := 5 / 7) (Or.inl one_ne_zero)
    have hR := hder.tendsto_slope_zero_right
    have hL := hder.tendsto_slope_zero_left
    simp only [Real.one_rpow, smul_eq_mul] at hR hL
    rw [tendsto_order]
    constructor
    · intro a ha
      obtain ⟨δ, hδa, hδ0, hδ1⟩ :=
        ((hR.eventually (lt_mem_nhds ha)).and
          (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
      have hc : 1 + δ ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := ⟨by linarith, by linarith⟩
      have ht : Filter.Tendsto
          (fun i => (E0_full (1 + δ) (e i) (Λ i) / E0 (α i) (Λ i) - 1 - ε' i) / δ) l
          (nhds (((1 + δ) ^ (5 / 7 : ℝ) - 1 - 0) / δ)) :=
        (((hlim_c _ hc).sub tendsto_const_nhds).sub hε').div_const δ
      have hgt : a < ((1 + δ) ^ (5 / 7 : ℝ) - 1 - 0) / δ := by
        rw [sub_zero, div_eq_inv_mul]; exact hδa
      filter_upwards [ht.eventually (lt_mem_nhds hgt), hE_pos, hvar (1 + δ) (by linarith)] with
        i hi hEi hv
      have hdiv : (E0_full (1 + δ) (e i) (Λ i) / E0 (α i) (Λ i) - 1 - ε' i) / δ ≤
          pfKineticEnergy 1 (e i) (Λ i) (Ψ i) / E0 (α i) (Λ i) := by
        rw [div_le_iff₀ hδ0, div_sub' hEi.ne', div_sub' hEi.ne', div_mul_eq_mul_div,
          div_le_div_iff_of_pos_right hEi]
        nlinarith
      linarith
    · intro b hb
      obtain ⟨t, htb, ht0, ht1⟩ :=
        ((hL.eventually (gt_mem_nhds hb)).and
          (Ioo_mem_nhdsLT (show (-1 / 2 : ℝ) < 0 by norm_num))).exists
      set δ := -t
      have hδ0 : 0 < δ := by linarith
      have hc : 1 - δ ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := ⟨by linarith, by linarith⟩
      have ht' : Filter.Tendsto
          (fun i => (1 + ε' i - E0_full (1 - δ) (e i) (Λ i) / E0 (α i) (Λ i)) / δ) l
          (nhds ((1 + 0 - (1 - δ) ^ (5 / 7 : ℝ)) / δ)) :=
        ((tendsto_const_nhds.add hε').sub (hlim_c _ hc)).div_const δ
      have hlt : (1 + 0 - (1 - δ) ^ (5 / 7 : ℝ)) / δ < b := by
        have heq : (1 + 0 - (1 - δ) ^ (5 / 7 : ℝ)) / δ = t⁻¹ * ((1 + t) ^ (5 / 7 : ℝ) - 1) := by
          dsimp only [δ]
          rw [show (1 : ℝ) - -t = 1 + t by ring]
          field_simp [ht1.ne]
          ring
        rw [heq]; exact htb
      filter_upwards [ht'.eventually (gt_mem_nhds hlt), hE_pos, hvar (1 - δ) (by linarith)] with
        i hi hEi hv
      have hdiv : pfKineticEnergy 1 (e i) (Λ i) (Ψ i) / E0 (α i) (Λ i) ≤
          (1 + ε' i - E0_full (1 - δ) (e i) (Λ i) / E0 (α i) (Λ i)) / δ := by
        rw [le_div_iff₀ hδ0, sub_div' hEi.ne', div_mul_eq_mul_div,
          div_le_div_iff_of_pos_right hEi]
        nlinarith
      linarith
  -- Field fraction `q_{H_f}[Ψ] / E₀ = (q_H[Ψ] - T) / E₀ → 1 - 5/7 = 2/7`.
  have hH_lim : Filter.Tendsto
      (fun i => pfFullEnergy 1 (e i) (Λ i) (Ψ i) / E0 (α i) (Λ i)) l (nhds 1) := by
    have hup : Filter.Tendsto (fun i => 1 + ε' i) l (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hε'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [hpos, he, hE_pos, hΨ] with i ⟨_, hΛ⟩ hei hEi ⟨hdom, hnorm, _⟩
      rw [le_div_iff₀ hEi, one_mul, ← E0_full_eq_E0 hei]
      exact E0_full_le_pfFullEnergy one_pos hΛ hdom hnorm
    · filter_upwards [hE_pos, hΨ] with i hEi ⟨_, _, hupΨ⟩
      exact (div_le_iff₀ hEi).mpr hupΨ
  have hF_lim : Filter.Tendsto (fun i => pfFieldEnergy (Ψ i) / E0 (α i) (Λ i)) l (nhds (2 / 7)) := by
    have hsub := hH_lim.sub hT_lim
    norm_num at hsub
    refine hsub.congr' ?_
    filter_upwards [hpos, hΨ] with i ⟨_, hΛ⟩ ⟨hdom, _, _⟩
    rw [pfFullEnergy_eq_add one_pos hΛ hdom, add_div, add_sub_cancel_left]
  exact ⟨hT_lim, hF_lim⟩

end PauliFierzUV.Statements
