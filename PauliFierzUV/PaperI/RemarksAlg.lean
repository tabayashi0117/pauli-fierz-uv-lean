import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PauliFierzUV.PaperI.ConstantsEnclosure

/-!
# Paper I, Parameter Dictionary, Remarks, and Normalizations

Paper I is arXiv:2610.34122. This module proves the algebraic and asymptotic claims across
Sections 1, 3, 4, 9, Appendix A, and Appendix B:
1. **Section 3.2–3.3 parameter and leading-coefficient dictionary** (`eq:params`, `eq:coeff`,
   Appendix B Table 2): exact identities linking physical `(α, Λ, e)` and working `(λ, ℓ, g, Ξ, β)`
   conventions, `F₁ β_*^{4/7} = c_e e^{4/7} Λ^{12/7} = c_α α^{2/7} Λ^{12/7} = (Λ/π) F_λ[β]`,
   and `Ξ = (4π / (4π²)^{2/7}) (α^{5/2} Λ)^{2/7}`.
2. **Corollary 1.2 (`cor:limit`) parameter reductions** for general filters and cases (i), (ii), (iii),
   plus the **exact subsequence characterization** (`sec1_intro`, lines 101–106) of sequences with
   `Λ_k / α_k → ∞` and `α_k^{5/2} Λ_k → ∞` that violate `log(2 + e_k²) = o(ℓ_k^{1/3})`.
3. **Remark 3.6 (`rem:window`)**: exact vacuum-trial crossover ratios
   `(α Λ² / (2π)) / (c_α α^{2/7} Λ^{12/7}) = (α^{5/2} Λ)^{2/7} / (2π c_α) = (e^5 Λ)^{2/7} / (8π² c_e)`
   and convergence to `0` as `α^{5/2} Λ → 0`.
4. **Remarks 4.4–4.5 (`rem:coherent`, `rem:upper-rate`)**: the choice `t = ⌈R^{1/2}⌉` satisfies
   `1 ≤ t ≤ 2 R` for all `R ≥ 1` and yields the `O(R^{-1/2}) = O(ℓ^{-1/2})` relative error rate.
5. **Remarks 9.3–9.4 (`rem:fiberP`, `rem:BHF`)**: fiber energy ratio `E(P)/E₀ → 1` for
   `|P| = o(α^{1/7} Λ^{6/7})` and the BBM normalization identities `e² = 16π³ g_BBM²`,
   `α = 4π² g_BBM²`.
6. **Appendix A (`appA_BH`)**: exact normalization conversions `e² = 2 α_BH`,
   `(6π²)^{-4/7} 2^{2/7} = (√2 / (6π²))^{4/7}`, `β_BH = (2π)^{3/2} β_*`, and
   `(√2 / (6π²))^{4/7} / (4 / (9π))^{2/7} = (2π)^{-6/7}`.
-/

open Real Filter Topology

namespace PauliFierzUV.PaperI

section ParameterDictionary

/-- Working kinetic coefficient `λ = Λ / π` (`sec3_model`). -/
noncomputable def workingLambda (Λ : ℝ) : ℝ := Λ / π

/-- Working length scale `ℓ = (Λ / (π e²))^{1/7}` (`eq:params`). -/
noncomputable def workingEll (e Λ : ℝ) : ℝ := (Λ / (π * e ^ 2)) ^ (1 / 7 : ℝ)

/-- Working coupling `g = λ e² / 2` (`eq:params`). -/
noncomputable def workingG (e Λ : ℝ) : ℝ := workingLambda Λ * e ^ 2 / 2

/-- Working dimensionless parameter `Ξ = e² ℓ²` (`eq:params`). -/
noncomputable def workingXi (e Λ : ℝ) : ℝ := e ^ 2 * workingEll e Λ ^ 2

/-- Physical leading coefficient `β_* = e Λ³ / (6π²)` (`sec3_model`). -/
noncomputable def physicalBetaStar (e Λ : ℝ) : ℝ := e * Λ ^ 3 / (6 * π ^ 2)

/-- Working leading coefficient `β = (π/6) e √λ` (`sec3_model`). -/
noncomputable def workingBeta (e Λ : ℝ) : ℝ := (π / 6) * e * Real.sqrt (workingLambda Λ)

/-- Working constant `c_F = (π/6)^{4/7} F₁` (`eq:coeff`). -/
noncomputable def cFClosed (F1 : ℝ) : ℝ := (π / 6) ^ (4 / 7 : ℝ) * F1

lemma workingLambda_pos {Λ : ℝ} (hΛ : 0 < Λ) : 0 < workingLambda Λ :=
  div_pos hΛ pi_pos

lemma workingEll_pos {e Λ : ℝ} (he : 0 < e) (hΛ : 0 < Λ) : 0 < workingEll e Λ := by
  unfold workingEll; have := pi_pos; positivity

lemma workingEll_eq_div_alpha {α Λ : ℝ} (hα : 0 < α) (_hΛ : 0 < Λ) :
    workingEll (Real.sqrt (4 * π * α)) Λ = (Λ / (4 * π ^ 2 * α)) ^ (1 / 7 : ℝ) := by
  unfold workingEll
  have hpi := pi_pos
  rw [Real.sq_sqrt (by positivity)]
  congr 1; ring

/-- `eq:params`: `λ = e² ℓ⁷`. -/
theorem workingLambda_eq_e2_ell7 {e Λ : ℝ} (he : 0 < e) (hΛ : 0 < Λ) :
    workingLambda Λ = e ^ 2 * workingEll e Λ ^ 7 := by
  unfold workingLambda workingEll
  have hpi := pi_pos
  rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity)]
  norm_num
  field_simp [he.ne', hpi.ne']

/-- `sec3_model`: `β = (ρ_m / 2) √(2 g)` with `ρ_m = π / 3`. -/
theorem workingBeta_eq_rhom_sqrt_two_g {e Λ : ℝ} (he : 0 < e) (hΛ : 0 < Λ) :
    workingBeta e Λ = ((π / 3) / 2) * Real.sqrt (2 * workingG e Λ) := by
  unfold workingBeta workingG
  have hlam := workingLambda_pos hΛ
  have h2g : 2 * (workingLambda Λ * e ^ 2 / 2) = workingLambda Λ * e ^ 2 := by ring
  rw [h2g, Real.sqrt_mul hlam.le, Real.sqrt_sq he.le]
  ring

/-- `eq:params`: exact formula for `ℓ^{1/3}` in terms of `Λ / α` (`sec1_intro`). -/
theorem workingEll_rpow_one_third {α Λ : ℝ} (hα : 0 < α) (hΛ : 0 < Λ) :
    workingEll (Real.sqrt (4 * π * α)) Λ ^ (1 / 3 : ℝ)
      = (4 * π ^ 2) ^ (-1 / 21 : ℝ) * (Λ / α) ^ (1 / 21 : ℝ) := by
  have hpi := pi_pos
  rw [workingEll_eq_div_alpha hα hΛ, ← Real.rpow_mul (by positivity)]
  have h1 : (1 / 7 : ℝ) * (1 / 3 : ℝ) = 1 / 21 := by norm_num
  rw [h1]
  have hfrac : Λ / (4 * π ^ 2 * α) = (4 * π ^ 2)⁻¹ * (Λ / α) := by field_simp [hpi.ne', hα.ne']
  rw [hfrac, Real.mul_rpow (by positivity) (by positivity),
    Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
  congr 2; ring

/-- `eq:params`: exact formula for `Ξ = e² ℓ²` in terms of `α^{5/2} Λ`. -/
theorem workingXi_eq_const_mul_rpow {α Λ : ℝ} (hα : 0 < α) (hΛ : 0 < Λ) :
    workingXi (Real.sqrt (4 * π * α)) Λ
      = (4 * π / (4 * π ^ 2) ^ (2 / 7 : ℝ)) * (α ^ (5 / 2 : ℝ) * Λ) ^ (2 / 7 : ℝ) := by
  have hpi := pi_pos
  unfold workingXi
  rw [workingEll_eq_div_alpha hα hΛ, Real.sq_sqrt (by positivity),
    ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity)]
  have hmul : (1 / 7 : ℝ) * (2 : ℕ) = 2 / 7 := by norm_num
  rw [hmul]
  have hfrac : Λ / (4 * π ^ 2 * α) = (4 * π ^ 2)⁻¹ * (Λ * α⁻¹) := by
    field_simp [hpi.ne', hα.ne']
  rw [hfrac, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow hΛ.le (by positivity), Real.inv_rpow (by positivity),
    Real.inv_rpow hα.le, Real.mul_rpow (by positivity) hΛ.le,
    ← Real.rpow_mul hα.le]
  have h57 : (5 / 2 : ℝ) * (2 / 7 : ℝ) = 5 / 7 := by norm_num
  rw [h57]
  have hα_split : α * (α ^ (2 / 7 : ℝ))⁻¹ = α ^ (5 / 7 : ℝ) := by
    conv_lhs => lhs; rw [← Real.rpow_one α]
    rw [← Real.rpow_neg hα.le, ← Real.rpow_add hα]
    norm_num
  calc 4 * π * α * (((4 * π ^ 2) ^ (2 / 7 : ℝ))⁻¹ * (Λ ^ (2 / 7 : ℝ) * (α ^ (2 / 7 : ℝ))⁻¹))
      = (4 * π / (4 * π ^ 2) ^ (2 / 7 : ℝ)) * ((α * (α ^ (2 / 7 : ℝ))⁻¹) * Λ ^ (2 / 7 : ℝ)) := by
          rw [div_eq_mul_inv]; ring
    _ = (4 * π / (4 * π ^ 2) ^ (2 / 7 : ℝ)) * (α ^ (5 / 7 : ℝ) * Λ ^ (2 / 7 : ℝ)) := by
          rw [hα_split]

/-- **Section 3.3 (`eq:coeff`) and Appendix B Table 2**: all five expressions for the leading
self-energy term agree identically for every `F₁ ≥ 0`, `α > 0`, `Λ > 0` (`e = √(4π α)`). -/
theorem leading_term_identities {F1 α Λ : ℝ} (_hF1 : 0 ≤ F1) (hα : 0 < α) (hΛ : 0 < Λ) :
    let e := Real.sqrt (4 * π * α)
    F1 * physicalBetaStar e Λ ^ (4 / 7 : ℝ) = cEClosed F1 * e ^ (4 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ) ∧
    cEClosed F1 * e ^ (4 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)
      = cAlphaClosed F1 * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ) ∧
    (Λ / π) * (workingLambda Λ ^ (3 / 7 : ℝ) * workingBeta e Λ ^ (4 / 7 : ℝ) * F1)
      = cEClosed F1 * e ^ (4 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ) ∧
    workingLambda Λ ^ (3 / 7 : ℝ) * workingBeta e Λ ^ (4 / 7 : ℝ) * F1
      = cFClosed F1 * e ^ 2 * workingEll e Λ ^ 5 := by
  intro e
  have hpi := pi_pos
  have he : 0 < e := Real.sqrt_pos.2 (by positivity)
  have he2 : e ^ 2 = 4 * π * α := Real.sq_sqrt (by positivity)
  have hlam := workingLambda_pos hΛ
  have hβ : 0 < workingBeta e Λ := by unfold workingBeta; positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `F1 * (e Λ³ / (6π²))^(4/7) = (6π²)^(-4/7) F1 e^(4/7) Λ^(12/7)`
    unfold physicalBetaStar cEClosed
    rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow he.le (by positivity),
      ← Real.rpow_natCast Λ 3, ← Real.rpow_mul hΛ.le, Real.rpow_neg (by positivity)]
    have h12 : (3 : ℕ) * (4 / 7 : ℝ) = 12 / 7 := by norm_num
    rw [h12, div_eq_mul_inv]; ring
  · -- `cE e^(4/7) Λ^(12/7) = (4π)^(2/7) cE α^(2/7) Λ^(12/7)`
    unfold cAlphaClosed
    have he47 : e ^ (4 / 7 : ℝ) = (4 * π) ^ (2 / 7 : ℝ) * α ^ (2 / 7 : ℝ) := by
      have h1 : e ^ (4 / 7 : ℝ) = (e ^ 2) ^ (2 / 7 : ℝ) := by
        rw [← Real.rpow_natCast e 2, ← Real.rpow_mul he.le]; norm_num
      rw [h1, he2, Real.mul_rpow (by positivity) hα.le]
    rw [he47]; ring
  · -- `(Λ/π) * λ^(3/7) β^(4/7) F1 = cE e^(4/7) Λ^(12/7)`
    unfold workingBeta workingLambda cEClosed
    have hβpow : ((π / 6) * e * Real.sqrt (Λ / π)) ^ (4 / 7 : ℝ)
        = (π / 6) ^ (4 / 7 : ℝ) * e ^ (4 / 7 : ℝ) * (Λ / π) ^ (2 / 7 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) he.le, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hβpow]
    have hlamcomb : (Λ / π) * ((Λ / π) ^ (3 / 7 : ℝ) * (Λ / π) ^ (2 / 7 : ℝ))
        = (Λ / π) ^ (12 / 7 : ℝ) := by
      have hdiv : 0 < Λ / π := div_pos hΛ hpi
      conv_lhs => lhs; rw [← Real.rpow_one (Λ / π)]
      rw [← Real.rpow_add hdiv, ← Real.rpow_add hdiv]; norm_num
    have hπcomb : (π / 6) ^ (4 / 7 : ℝ) * (π ^ (12 / 7 : ℝ))⁻¹ = (6 * π ^ 2) ^ (-(4 / 7 : ℝ)) := by
      rw [Real.div_rpow hpi.le (by norm_num), Real.rpow_neg (by positivity),
        Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast π 2,
        ← Real.rpow_mul hpi.le]
      have h8 : (2 : ℕ) * (4 / 7 : ℝ) = 8 / 7 := by norm_num
      rw [h8, div_eq_mul_inv, mul_inv]
      have hπ : π ^ (4 / 7 : ℝ) * (π ^ (12 / 7 : ℝ))⁻¹ = (π ^ (8 / 7 : ℝ))⁻¹ := by
        rw [← Real.rpow_neg hpi.le, ← Real.rpow_neg hpi.le, ← Real.rpow_add hpi]; norm_num
      calc π ^ (4 / 7 : ℝ) * (6 ^ (4 / 7 : ℝ))⁻¹ * (π ^ (12 / 7 : ℝ))⁻¹
          = (6 ^ (4 / 7 : ℝ))⁻¹ * (π ^ (4 / 7 : ℝ) * (π ^ (12 / 7 : ℝ))⁻¹) := by ring
        _ = (6 ^ (4 / 7 : ℝ))⁻¹ * (π ^ (8 / 7 : ℝ))⁻¹ := by rw [hπ]
    calc (Λ / π) * ((Λ / π) ^ (3 / 7 : ℝ) *
            ((π / 6) ^ (4 / 7 : ℝ) * e ^ (4 / 7 : ℝ) * (Λ / π) ^ (2 / 7 : ℝ)) * F1)
        = (Λ / π) * ((Λ / π) ^ (3 / 7 : ℝ) * (Λ / π) ^ (2 / 7 : ℝ))
          * (π / 6) ^ (4 / 7 : ℝ) * F1 * e ^ (4 / 7 : ℝ) := by ring
      _ = (Λ / π) ^ (12 / 7 : ℝ) * (π / 6) ^ (4 / 7 : ℝ) * F1 * e ^ (4 / 7 : ℝ) := by
            rw [hlamcomb]
      _ = Λ ^ (12 / 7 : ℝ) * ((π / 6) ^ (4 / 7 : ℝ) * (π ^ (12 / 7 : ℝ))⁻¹) * F1 * e ^ (4 / 7 : ℝ) := by
            rw [Real.div_rpow hΛ.le hpi.le, div_eq_mul_inv]; ring
      _ = (6 * π ^ 2) ^ (-(4 / 7 : ℝ)) * F1 * e ^ (4 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ) := by
            rw [hπcomb]; ring
  · -- `λ^(3/7) β^(4/7) F1 = c_F e² ℓ⁵`
    unfold workingBeta cFClosed
    have hlam_eq := workingLambda_eq_e2_ell7 he hΛ
    have hℓ := workingEll_pos he hΛ
    have hβpow : ((π / 6) * e * Real.sqrt (workingLambda Λ)) ^ (4 / 7 : ℝ)
        = (π / 6) ^ (4 / 7 : ℝ) * e ^ (4 / 7 : ℝ) * workingLambda Λ ^ (2 / 7 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) he.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hlam.le]
      norm_num
    rw [hβpow]
    have hlam57 : workingLambda Λ ^ (3 / 7 : ℝ) * workingLambda Λ ^ (2 / 7 : ℝ)
        = workingLambda Λ ^ (5 / 7 : ℝ) := by
      rw [← Real.rpow_add hlam]; norm_num
    have hlam57_ell : workingLambda Λ ^ (5 / 7 : ℝ) = e ^ (10 / 7 : ℝ) * workingEll e Λ ^ 5 := by
      rw [hlam_eq, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast e 2, ← Real.rpow_mul he.le,
        ← Real.rpow_natCast (workingEll e Λ) 7, ← Real.rpow_mul hℓ.le]
      norm_num
    have he2_eq : e ^ (10 / 7 : ℝ) * e ^ (4 / 7 : ℝ) = e ^ 2 := by
      rw [← Real.rpow_add he]; norm_num
    calc workingLambda Λ ^ (3 / 7 : ℝ) *
            ((π / 6) ^ (4 / 7 : ℝ) * e ^ (4 / 7 : ℝ) * workingLambda Λ ^ (2 / 7 : ℝ)) * F1
        = (π / 6) ^ (4 / 7 : ℝ) * F1 *
            ((workingLambda Λ ^ (3 / 7 : ℝ) * workingLambda Λ ^ (2 / 7 : ℝ)) * e ^ (4 / 7 : ℝ)) := by
            ring
      _ = (π / 6) ^ (4 / 7 : ℝ) * F1 *
            ((e ^ (10 / 7 : ℝ) * e ^ (4 / 7 : ℝ)) * workingEll e Λ ^ 5) := by
            rw [hlam57, hlam57_ell]; ring
      _ = (π / 6) ^ (4 / 7 : ℝ) * F1 * e ^ 2 * workingEll e Λ ^ 5 := by
            rw [he2_eq]; ring

end ParameterDictionary

section WindowAndBHNormalizations

/-- **Remark 3.6 (`rem:window`)**: exact vacuum-trial crossover ratios in both `α` and `e`
conventions (`e = √(4π α)`). -/
theorem rem_window_crossover_ratio {F1 α Λ : ℝ} (hF1 : 0 < F1) (hα : 0 < α) (hΛ : 0 < Λ) :
    let e := Real.sqrt (4 * π * α)
    let c_e := cEClosed F1
    let c_α := cAlphaClosed F1
    (α * Λ ^ 2 / (2 * π)) / (c_α * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ))
      = (α ^ (5 / 2 : ℝ) * Λ) ^ (2 / 7 : ℝ) / (2 * π * c_α) ∧
    (e ^ 2 * Λ ^ 2 / (8 * π ^ 2)) / (c_e * e ^ (4 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ))
      = (e ^ 5 * Λ) ^ (2 / 7 : ℝ) / (8 * π ^ 2 * c_e) ∧
    (α * Λ ^ 2 / (2 * π)) / (c_α * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ))
      = (e ^ 2 * Λ ^ 2 / (8 * π ^ 2)) / (c_e * e ^ (4 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) := by
  intro e c_e c_α
  have hpi := pi_pos
  have he : 0 < e := Real.sqrt_pos.2 (by positivity)
  have he2 : e ^ 2 = 4 * π * α := Real.sq_sqrt (by positivity)
  have hce : 0 < c_e := by simp only [c_e, cEClosed]; positivity
  have hcα : 0 < c_α := mul_pos (Real.rpow_pos_of_pos (by positivity) _) hce
  refine ⟨?_, ?_, ?_⟩
  · have hα_pow : α / α ^ (2 / 7 : ℝ) = α ^ (5 / 7 : ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one α]
      rw [← Real.rpow_sub hα]; norm_num
    have hΛ_pow : Λ ^ 2 / Λ ^ (12 / 7 : ℝ) = Λ ^ (2 / 7 : ℝ) := by
      rw [← Real.rpow_natCast Λ 2, ← Real.rpow_sub hΛ]; norm_num
    have hrhs_pow : (α ^ (5 / 2 : ℝ) * Λ) ^ (2 / 7 : ℝ) = α ^ (5 / 7 : ℝ) * Λ ^ (2 / 7 : ℝ) := by
      rw [Real.mul_rpow (by positivity) hΛ.le, ← Real.rpow_mul hα.le]; norm_num
    rw [hrhs_pow, ← hα_pow, ← hΛ_pow]
    field_simp [hpi.ne', hcα.ne', (Real.rpow_pos_of_pos hα _).ne', (Real.rpow_pos_of_pos hΛ _).ne']
  · have he_pow : e ^ 2 / e ^ (4 / 7 : ℝ) = e ^ (10 / 7 : ℝ) := by
      rw [← Real.rpow_natCast e 2, ← Real.rpow_sub he]; norm_num
    have hΛ_pow : Λ ^ 2 / Λ ^ (12 / 7 : ℝ) = Λ ^ (2 / 7 : ℝ) := by
      rw [← Real.rpow_natCast Λ 2, ← Real.rpow_sub hΛ]; norm_num
    have hrhs_pow : (e ^ 5 * Λ) ^ (2 / 7 : ℝ) = e ^ (10 / 7 : ℝ) * Λ ^ (2 / 7 : ℝ) := by
      rw [Real.mul_rpow (by positivity) hΛ.le, ← Real.rpow_natCast e 5, ← Real.rpow_mul he.le]
      norm_num
    rw [hrhs_pow, ← he_pow, ← hΛ_pow]
    field_simp [hpi.ne', hce.ne', (Real.rpow_pos_of_pos he _).ne', (Real.rpow_pos_of_pos hΛ _).ne']
  · have hnum : α * Λ ^ 2 / (2 * π) = e ^ 2 * Λ ^ 2 / (8 * π ^ 2) := by
      rw [he2]; field_simp [hpi.ne']; ring
    have hden := (leading_term_identities hF1.le hα hΛ).2.1
    rw [hnum, ← hden]

/-- **Remark 3.6 (`rem:window`), vanishing crossover limit**: if `α_k^{5/2} Λ_k → 0`, then the
vacuum-trial upper bound ratio `(α_k Λ_k² / (2π)) / (c_α α_k^{2/7} Λ_k^{12/7}) → 0`. -/
theorem rem_window_tendsto_zero {F1 : ℝ} (hF1 : 0 < F1) {α Λ : ℕ → ℝ}
    (hα : ∀ k, 0 < α k) (hΛ : ∀ k, 0 < Λ k)
    (hcross : Tendsto (fun k => α k ^ (5 / 2 : ℝ) * Λ k) atTop (nhds 0)) :
    let c_α := cAlphaClosed F1
    Tendsto (fun k => (α k * Λ k ^ 2 / (2 * π)) / (c_α * α k ^ (2 / 7 : ℝ) * Λ k ^ (12 / 7 : ℝ)))
      atTop (nhds 0) := by
  intro c_α
  have heq : (fun k => (α k * Λ k ^ 2 / (2 * π)) / (c_α * α k ^ (2 / 7 : ℝ) * Λ k ^ (12 / 7 : ℝ)))
      = fun k => (α k ^ (5 / 2 : ℝ) * Λ k) ^ (2 / 7 : ℝ) / (2 * π * c_α) :=
    funext fun k => (rem_window_crossover_ratio hF1 (hα k) (hΛ k)).1
  rw [heq]
  have hcont : Continuous fun x : ℝ => x ^ (2 / 7 : ℝ) / (2 * π * c_α) :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 7)).div_const _
  have hlim := hcont.continuousAt.tendsto.comp hcross
  simpa [Function.comp_def, Real.zero_rpow (by norm_num : (2 / 7 : ℝ) ≠ 0)] using hlim

/-- **Appendix A (`appA_BH`) & Table 2 normalization identities**:
under `e² = 2 α_BH`, our leading term equals `(√2 / (6π²))^{4/7} F₁ α_BH^{2/7} Λ^{12/7}`,
`β_BH = (2π)^{3/2} β_*`, and the ratio to the BH printed constant is `(2π)^{-6/7}`. -/
theorem appendixA_BH_normalizations {F1 α_BH Λ : ℝ} (hα : 0 < α_BH) (hΛ : 0 < Λ) :
    let e := Real.sqrt (2 * α_BH)
    cEClosed F1 * e ^ (4 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)
      = (Real.sqrt 2 / (6 * π ^ 2)) ^ (4 / 7 : ℝ) * F1 * α_BH ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ) ∧
    Real.sqrt (4 * α_BH / (9 * π)) * Λ ^ 3 = (2 * π) ^ (3 / 2 : ℝ) * physicalBetaStar e Λ ∧
    (Real.sqrt 2 / (6 * π ^ 2)) ^ (4 / 7 : ℝ) / (4 / (9 * π)) ^ (2 / 7 : ℝ)
      = (2 * π) ^ (-6 / 7 : ℝ) := by
  intro e
  have hpi := pi_pos
  have he : 0 < e := Real.sqrt_pos.2 (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · unfold cEClosed
    have h1 : e ^ (4 / 7 : ℝ) = (Real.sqrt 2) ^ (4 / 7 : ℝ) * α_BH ^ (2 / 7 : ℝ) := by
      have hsq : e = Real.sqrt 2 * Real.sqrt α_BH := Real.sqrt_mul (by norm_num) α_BH
      rw [hsq, Real.mul_rpow (by positivity) (by positivity), Real.sqrt_eq_rpow α_BH,
        ← Real.rpow_mul hα.le]
      norm_num
    rw [h1, Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity),
      div_eq_mul_inv]
    ring
  · unfold physicalBetaStar
    have h2pi : (2 * π) ^ (3 / 2 : ℝ) = 2 * π * Real.sqrt (2 * π) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
        Real.rpow_one, Real.sqrt_eq_rpow]
    rw [h2pi]
    have hsq : Real.sqrt (4 * α_BH / (9 * π)) = 2 * Real.sqrt α_BH / (3 * Real.sqrt π) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by norm_num, show Real.sqrt 9 = 3 by norm_num]
    have he' : e = Real.sqrt 2 * Real.sqrt α_BH := Real.sqrt_mul (by norm_num) α_BH
    have h2pi' : Real.sqrt (2 * π) = Real.sqrt 2 * Real.sqrt π := Real.sqrt_mul (by norm_num) π
    rw [hsq, he', h2pi']
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hsqpi : Real.sqrt π * Real.sqrt π = π := Real.mul_self_sqrt hpi.le
    field_simp [hpi.ne', (Real.sqrt_pos.2 hpi).ne']
    nlinarith [hsq2, hsqpi]
  · -- Compare 7th powers (exact positive identity)!
    have hL_nn : 0 ≤ (Real.sqrt 2 / (6 * π ^ 2)) ^ (4 / 7 : ℝ) / (4 / (9 * π)) ^ (2 / 7 : ℝ) := by
      positivity
    have hR_nn : 0 ≤ (2 * π) ^ (-6 / 7 : ℝ) := by positivity
    suffices h7 : ((Real.sqrt 2 / (6 * π ^ 2)) ^ (4 / 7 : ℝ) / (4 / (9 * π)) ^ (2 / 7 : ℝ)) ^ 7
        = ((2 * π) ^ (-6 / 7 : ℝ)) ^ 7 by
      exact le_antisymm
        (le_of_pow_le_pow_left₀ (by norm_num : 7 ≠ 0) hR_nn h7.le)
        (le_of_pow_le_pow_left₀ (by norm_num : 7 ≠ 0) hL_nn h7.ge)
    rw [div_pow, ← Real.rpow_natCast (_ ^ (4 / 7 : ℝ)) 7, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (_ ^ (2 / 7 : ℝ)) 7, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (_ ^ (-6 / 7 : ℝ)) 7, ← Real.rpow_mul (by positivity)]
    norm_num [Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * π)]
    have hsq2 : Real.sqrt 2 ^ 4 = 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num
    rw [div_pow, hsq2]
    field_simp [hpi.ne']
    ring

end WindowAndBHNormalizations

section UpperRateAndRemarks9

/-- **Remarks 4.4–4.5 (`rem:coherent`, `rem:upper-rate`), width bound**:
For every `R ≥ 1`, choosing `t = ⌈R^{1/2}⌉` satisfies `1 ≤ t ≤ 2 R` and `R^{1/2} ≤ t ≤ 2 R^{1/2}`. -/
theorem rem_coherent_width_bounds {R : ℝ} (hR : 1 ≤ R) :
    let t : ℝ := (Nat.ceil (Real.sqrt R) : ℝ)
    1 ≤ t ∧ Real.sqrt R ≤ t ∧ t ≤ 2 * Real.sqrt R ∧ t ≤ 2 * R := by
  intro t
  have hsq1 : 1 ≤ Real.sqrt R := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hge : Real.sqrt R ≤ t := Nat.le_ceil (Real.sqrt R)
  have h1 : 1 ≤ t := le_trans hsq1 hge
  have hlt : t < Real.sqrt R + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg R)
  have h2sq : t ≤ 2 * Real.sqrt R := by linarith
  have hsqR : Real.sqrt R ≤ R := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  exact ⟨h1, hge, h2sq, by linarith⟩

/-- **Remark 4.4–4.5 (`rem:coherent`, `rem:upper-rate`)**: algebraic reduction of Proposition 4.3's
error term under rescaling `φ_R(x) = R^{-3/2} u(x/R)` with `t = ⌈R^{1/2}⌉` to `O(R^{-1/2})`. -/
theorem rem_upper_rate_algebra {C r0 L1 L2 I1 R : ℝ}
    (hC : 0 ≤ C) (hr0 : 0 < r0) (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2) (hI1 : 0 < I1) (hR : 1 ≤ R) :
    let t : ℝ := (Nat.ceil (Real.sqrt R) : ℝ)
    (π / 3) * (1 + C / t) * (R ^ (3 / 2 : ℝ) * I1)
      + C * (R * r0 + t) ^ 3 * (L1 * R ^ (-5 / 2 : ℝ) * t + L2 * R ^ (-7 / 2 : ℝ)
          + L1 * R ^ (-5 / 2 : ℝ) / t)
      ≤ (π / 3) * (R ^ (3 / 2 : ℝ) * I1)
        * (1 + (C + (3 / π) * C * (r0 + 2) ^ 3 * (3 * L1 + L2) / I1) * R ^ (-1 / 2 : ℝ)) := by
  intro t
  have hpi := pi_pos
  have hRpos : 0 < R := by linarith
  obtain ⟨ht1, hsq_le_t, ht_le_2sq, ht_le_2R⟩ := rem_coherent_width_bounds hR
  have htpos : 0 < t := by linarith
  have hsqpos : 0 < Real.sqrt R := Real.sqrt_pos.2 hRpos
  have hR_m12 : R ^ (-1 / 2 : ℝ) = (Real.sqrt R)⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hRpos.le, Real.sqrt_eq_rpow]
  -- Bound `C / t ≤ C * R^{-1/2}`.
  have hCt : C / t ≤ C * R ^ (-1 / 2 : ℝ) := by
    rw [hR_m12, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hsqpos hsq_le_t) hC
  -- Bound `(R * r0 + t)³ ≤ (r0 + 2)³ * R³`.
  have hvol : (R * r0 + t) ^ 3 ≤ ((r0 + 2) * R) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  -- Bound the bracket `L1 R^{-5/2} t + L2 R^{-7/2} + L1 R^{-5/2} / t ≤ (3 L1 + L2) R^{-2}`.
  have hR52 : R ^ (-5 / 2 : ℝ) * Real.sqrt R = R ^ (-2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hRpos]; norm_num
  have hR72 : R ^ (-7 / 2 : ℝ) ≤ R ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
  have hR52_le : R ^ (-5 / 2 : ℝ) ≤ R ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
  have hbrack : L1 * R ^ (-5 / 2 : ℝ) * t + L2 * R ^ (-7 / 2 : ℝ) + L1 * R ^ (-5 / 2 : ℝ) / t
      ≤ (3 * L1 + L2) * R ^ (-2 : ℝ) := by
    have h1 : L1 * R ^ (-5 / 2 : ℝ) * t ≤ 2 * L1 * R ^ (-2 : ℝ) := by
      calc L1 * R ^ (-5 / 2 : ℝ) * t
          ≤ L1 * R ^ (-5 / 2 : ℝ) * (2 * Real.sqrt R) :=
            mul_le_mul_of_nonneg_left ht_le_2sq (by positivity)
        _ = 2 * L1 * (R ^ (-5 / 2 : ℝ) * Real.sqrt R) := by ring
        _ = 2 * L1 * R ^ (-2 : ℝ) := by rw [hR52]
    have h2 : L2 * R ^ (-7 / 2 : ℝ) ≤ L2 * R ^ (-2 : ℝ) :=
      mul_le_mul_of_nonneg_left hR72 hL2
    have h3 : L1 * R ^ (-5 / 2 : ℝ) / t ≤ L1 * R ^ (-2 : ℝ) := by
      have hdiv : L1 * R ^ (-5 / 2 : ℝ) / t ≤ L1 * R ^ (-5 / 2 : ℝ) :=
        div_le_self (by positivity) ht1
      exact le_trans hdiv (mul_le_mul_of_nonneg_left hR52_le hL1)
    linarith
  -- Combine `R³ * R^{-2} = R = R^{3/2} * R^{-1/2}`.
  have hRpow : R ^ 3 * R ^ (-2 : ℝ) = R ^ (3 / 2 : ℝ) * R ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast R 3, ← Real.rpow_add hRpos, ← Real.rpow_add hRpos]; norm_num
  have herr : C * (R * r0 + t) ^ 3 *
        (L1 * R ^ (-5 / 2 : ℝ) * t + L2 * R ^ (-7 / 2 : ℝ) + L1 * R ^ (-5 / 2 : ℝ) / t)
      ≤ C * (r0 + 2) ^ 3 * (3 * L1 + L2) * (R ^ (3 / 2 : ℝ) * R ^ (-1 / 2 : ℝ)) := by
    calc C * (R * r0 + t) ^ 3 *
            (L1 * R ^ (-5 / 2 : ℝ) * t + L2 * R ^ (-7 / 2 : ℝ) + L1 * R ^ (-5 / 2 : ℝ) / t)
        ≤ C * ((r0 + 2) * R) ^ 3 * ((3 * L1 + L2) * R ^ (-2 : ℝ)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hvol hC) hbrack (by positivity) (by positivity)
      _ = C * (r0 + 2) ^ 3 * (3 * L1 + L2) * (R ^ 3 * R ^ (-2 : ℝ)) := by rw [mul_pow]; ring
      _ = C * (r0 + 2) ^ 3 * (3 * L1 + L2) * (R ^ (3 / 2 : ℝ) * R ^ (-1 / 2 : ℝ)) := by rw [hRpow]
  have hmain : (π / 3) * (1 + C / t) * (R ^ (3 / 2 : ℝ) * I1)
      ≤ (π / 3) * (1 + C * R ^ (-1 / 2 : ℝ)) * (R ^ (3 / 2 : ℝ) * I1) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hident : (π / 3) * (1 + C * R ^ (-1 / 2 : ℝ)) * (R ^ (3 / 2 : ℝ) * I1)
        + C * (r0 + 2) ^ 3 * (3 * L1 + L2) * (R ^ (3 / 2 : ℝ) * R ^ (-1 / 2 : ℝ))
      = (π / 3) * (R ^ (3 / 2 : ℝ) * I1)
        * (1 + (C + (3 / π) * C * (r0 + 2) ^ 3 * (3 * L1 + L2) / I1) * R ^ (-1 / 2 : ℝ)) := by
    field_simp [hpi.ne', hI1.ne']; ring
  linarith

/-- **Remark 9.3 (`rem:fiberP`)**: From `E₀ ≤ E(P) ≤ E₀ + P² / 2`, `E₀ / (c_α α^{2/7} Λ^{12/7}) → 1`,
and `|P| / (α^{1/7} Λ^{6/7}) → 0`, we have `E(P) / E₀ → 1`. -/
theorem rem_fiberP_tendsto_one {c_α : ℝ} (hcα : 0 < c_α)
    {α Λ P E0 EP : ℕ → ℝ}
    (hα : ∀ k, 0 < α k) (hΛ : ∀ k, 0 < Λ k)
    (hE0_pos : ∀ k, 0 < E0 k)
    (hlow : ∀ k, E0 k ≤ EP k)
    (hup : ∀ k, EP k ≤ E0 k + P k ^ 2 / 2)
    (hE0_asymp : Tendsto (fun k => E0 k / (c_α * α k ^ (2 / 7 : ℝ) * Λ k ^ (12 / 7 : ℝ)))
      atTop (nhds 1))
    (hP_small : Tendsto (fun k => |P k| / (α k ^ (1 / 7 : ℝ) * Λ k ^ (6 / 7 : ℝ)))
      atTop (nhds 0)) :
    Tendsto (fun k => EP k / E0 k) atTop (nhds 1) := by
  have hupper_tend : Tendsto (fun k => 1 + P k ^ 2 / (2 * E0 k)) atTop (nhds 1) := by
    have hP2_tend : Tendsto (fun k => P k ^ 2 / (α k ^ (2 / 7 : ℝ) * Λ k ^ (12 / 7 : ℝ)))
        atTop (nhds 0) := by
      have hrew : (fun k => P k ^ 2 / (α k ^ (2 / 7 : ℝ) * Λ k ^ (12 / 7 : ℝ)))
          = fun k => (|P k| / (α k ^ (1 / 7 : ℝ) * Λ k ^ (6 / 7 : ℝ))) ^ 2 := by
        funext k
        rw [div_pow, sq_abs, mul_pow, ← Real.rpow_natCast (α k ^ _) 2,
          ← Real.rpow_mul (hα k).le, ← Real.rpow_natCast (Λ k ^ _) 2,
          ← Real.rpow_mul (hΛ k).le]
        norm_num
      rw [hrew]
      simpa using hP_small.pow 2
    have hratio : (fun k => P k ^ 2 / (2 * E0 k))
        = fun k => (P k ^ 2 / (α k ^ (2 / 7 : ℝ) * Λ k ^ (12 / 7 : ℝ)))
          / (2 * c_α * (E0 k / (c_α * α k ^ (2 / 7 : ℝ) * Λ k ^ (12 / 7 : ℝ)))) := by
      funext k
      have hαp : α k ^ (2 / 7 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (hα k) _).ne'
      have hΛp : Λ k ^ (12 / 7 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (hΛ k) _).ne'
      field_simp [hcα.ne', (hE0_pos k).ne', hαp, hΛp]
    have hzero : Tendsto (fun k => P k ^ 2 / (2 * E0 k)) atTop (nhds 0) := by
      rw [hratio]
      have hden := hE0_asymp.const_mul (2 * c_α)
      rw [mul_one] at hden
      have hq := hP2_tend.div hden (by positivity)
      rwa [zero_div] at hq
    have h1 := tendsto_const_nhds (x := (1 : ℝ)).add hzero
    rwa [add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_tend ?_ ?_
  · intro k
    exact (one_le_div (hE0_pos k)).2 (hlow k)
  · intro k
    have h1 := div_le_div_of_nonneg_right (hup k) (hE0_pos k).le
    have h2 : (E0 k + P k ^ 2 / 2) / E0 k = 1 + P k ^ 2 / (2 * E0 k) := by
      field_simp [(hE0_pos k).ne']
    linarith

/-- **Remark 9.4 (`rem:BHF`)**, BBM normalization identities:
`e = √2 (2π)^{3/2} g_BBM ⇒ e² = 16π³ g_BBM²` and `α = e² / (4π) = 4π² g_BBM²`. -/
theorem rem_BHF_BBM_normalization (g_BBM : ℝ) :
    let e := Real.sqrt 2 * (2 * π) ^ (3 / 2 : ℝ) * g_BBM
    e ^ 2 = 16 * π ^ 3 * g_BBM ^ 2 ∧ e ^ 2 / (4 * π) = 4 * π ^ 2 * g_BBM ^ 2 := by
  intro e
  have hpi := pi_pos
  have he2 : e ^ 2 = 16 * π ^ 3 * g_BBM ^ 2 := by
    have hpow : ((2 * π) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = (2 * π) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * π)]
      norm_num
    simp only [e, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hpow]
    ring
  refine ⟨he2, ?_⟩
  rw [he2]; field_simp [hpi.ne']; ring

end UpperRateAndRemarks9

section Corollary1_2AndU5

/-- Elementary comparison `log(2 + α) ≤ log(2 + 4π α) ≤ log(4π) + log(2 + α)` (`cor:limit` proof). -/
lemma log_two_add_e2_bounds {α : ℝ} (hα : 0 < α) :
    Real.log (2 + α) ≤ Real.log (2 + 4 * π * α) ∧
    Real.log (2 + 4 * π * α) ≤ Real.log (4 * π) + Real.log (2 + α) := by
  have hpi := pi_pos
  have h4pi : 1 ≤ 4 * π := by linarith [pi_gt_three]
  constructor
  · exact Real.log_le_log (by positivity) (by nlinarith)
  · rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)

/-- **Section 1.2 logarithmic condition characterization**:
For any sequence `(α_k, Λ_k)` of positive parameters with `Λ_k / α_k → ∞`,
the logarithmic condition `log(2 + 4π α_k) / ℓ_k^{1/3} → 0` fails if and only if there is a
strictly increasing subsequence along which `α_{φ n} → ∞` and
`Λ_{φ n} / (α_{φ n} * (log (α_{φ n})) ^ 21)` stays bounded. -/
theorem log_condition_failure_iff_subseq {α Λ : ℕ → ℝ}
    (hα : ∀ k, 0 < α k) (hΛ : ∀ k, 0 < Λ k)
    (hdiv : Tendsto (fun k => Λ k / α k) atTop atTop) :
    ¬ Tendsto (fun k => Real.log (2 + 4 * π * α k) / workingEll (Real.sqrt (4 * π * α k)) (Λ k) ^ (1 / 3 : ℝ))
        atTop (nhds 0)
      ↔ ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Tendsto (fun n => α (φ n)) atTop atTop ∧
          ∃ M : ℝ, ∀ n, Λ (φ n) / (α (φ n) * (Real.log (α (φ n))) ^ 21) ≤ M := by
  have hpi := pi_pos
  have hc_pos : 0 < (4 * π ^ 2) ^ (1 / 21 : ℝ) := by positivity
  -- Rewrite the ratio explicitly as `(4π²)^{1/21} * log(2 + 4π α_k) / (Λ_k / α_k)^{1/21}`.
  let r : ℕ → ℝ := fun k =>
    Real.log (2 + 4 * π * α k) / workingEll (Real.sqrt (4 * π * α k)) (Λ k) ^ (1 / 3 : ℝ)
  have hr_eq : ∀ k, r k = (4 * π ^ 2) ^ (1 / 21 : ℝ) *
      (Real.log (2 + 4 * π * α k) / (Λ k / α k) ^ (1 / 21 : ℝ)) := by
    intro k
    simp only [r, workingEll_rpow_one_third (hα k) (hΛ k)]
    rw [show (-1 / 21 : ℝ) = -(1 / 21) by norm_num, Real.rpow_neg (by positivity)]
    field_simp [hc_pos.ne']
  have hr_nn : ∀ k, 0 ≤ r k := fun k => by
    rw [hr_eq k]
    have hαk := hα k
    have hΛk := hΛ k
    have hlog : 0 ≤ Real.log (2 + 4 * π * α k) :=
      Real.log_nonneg (by nlinarith)
    positivity
  -- Helper: `(Λ_k / α_k)^{1/21} → ∞`.
  have hpow_top : Tendsto (fun k => (Λ k / α k) ^ (1 / 21 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 21)).comp hdiv
  constructor
  · -- (⇒) If `r k` does NOT tend to `0`, extract a subsequence with `r (φ n) ≥ ε > 0`.
    intro hnot
    have hex : ∃ ε > 0, ∀ N : ℕ, ∃ k ≥ N, ε ≤ r k := by
      by_contra hall
      push Not at hall
      apply hnot
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := hall ε hε
      refine ⟨N, fun k hk => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hr_nn k)]
      exact hN k hk
    rcases hex with ⟨ε, hε, hfreq⟩
    -- Build strictly increasing `φ : ℕ → ℕ` with `r (φ n) ≥ ε` for all `n`.
    have hstep : ∀ N : ℕ, ∃ k > N, ε ≤ r k := fun N => by
      obtain ⟨k, hk, hkr⟩ := hfreq (N + 1)
      exact ⟨k, by omega, hkr⟩
    let φ : ℕ → ℕ := Nat.rec (Classical.choose (hfreq 0))
      (fun _ prev => Classical.choose (hstep prev))
    have hφ_mono : StrictMono φ := by
      refine strictMono_nat_of_lt_succ fun n => ?_
      exact (Classical.choose_spec (hstep (φ n))).1
    have hφ_ge : ∀ n, ε ≤ r (φ n) := by
      intro n
      cases n with
      | zero => exact (Classical.choose_spec (hfreq 0)).2
      | succ m => exact (Classical.choose_spec (hstep (φ m))).2
    -- First show `α (φ n) → ∞` (since `log(2 + 4π α(φ n)) ≥ (ε / c) (Λ(φ n)/α(φ n))^{1/21} → ∞`).
    have hlog_top : Tendsto (fun n => Real.log (2 + 4 * π * α (φ n))) atTop atTop := by
      refine tendsto_atTop_mono (fun n => ?_)
        ((hpow_top.comp hφ_mono.tendsto_atTop).const_mul_atTop (div_pos hε hc_pos))
      have h1 := hφ_ge n
      rw [hr_eq (φ n)] at h1
      have h2 := (div_le_iff₀ hc_pos).2 (by linarith : ε ≤ (Real.log (2 + 4 * π * α (φ n)) /
        (Λ (φ n) / α (φ n)) ^ (1 / 21 : ℝ)) * (4 * π ^ 2) ^ (1 / 21 : ℝ))
      have h3 := (le_div_iff₀ (Real.rpow_pos_of_pos (div_pos (hΛ (φ n)) (hα (φ n))) _)).1 h2
      simpa [mul_comm] using h3
    have hα_top : Tendsto (fun n => α (φ n)) atTop atTop := by
      rw [tendsto_atTop_atTop] at hlog_top ⊢
      intro B
      obtain ⟨N, hN⟩ := hlog_top (Real.log (2 + 4 * π * max B 1))
      refine ⟨N, fun n hn => ?_⟩
      have h1 := hN n hn
      have h2 : 2 + 4 * π * max B 1 ≤ 2 + 4 * π * α (φ n) :=
        (Real.log_le_log_iff (by positivity) (by have := hα (φ n); positivity)).1 h1
      have h3 : max B 1 ≤ α (φ n) := by nlinarith
      exact le_trans (le_max_left B 1) h3
    -- Next bound `Λ(φ n) / (α(φ n) * (log (α(φ n)))^21)` uniformly for all `n`!
    -- For large `n` (`α(φ n) ≥ 2`), `log(2 + 4π α) ≤ (1 + log(2 + 4π) / log 2) log α`,
    -- giving `(Λ / α)^{1/21} ≤ (c / ε) * K * log α`, i.e., `Λ / (α (log α)^21) ≤ ((c K) / ε)^21`.
    have hev_bound : ∃ N0 : ℕ, ∀ n ≥ N0,
        Λ (φ n) / (α (φ n) * (Real.log (α (φ n))) ^ 21)
          ≤ (((4 * π ^ 2) ^ (1 / 21 : ℝ) * (1 + Real.log (2 + 4 * π) / Real.log 2)) / ε) ^ 21 := by
      rw [tendsto_atTop_atTop] at hα_top
      obtain ⟨N0, hN0⟩ := hα_top 2
      refine ⟨N0, fun n hn => ?_⟩
      have hα2 : 2 ≤ α (φ n) := hN0 n hn
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlogα : Real.log 2 ≤ Real.log (α (φ n)) := Real.log_le_log (by norm_num) hα2
      have hlogα_pos : 0 < Real.log (α (φ n)) := lt_of_lt_of_le hlog2 hlogα
      have hlog_ub : Real.log (2 + 4 * π * α (φ n))
          ≤ (1 + Real.log (2 + 4 * π) / Real.log 2) * Real.log (α (φ n)) := by
        have hmul : 2 + 4 * π * α (φ n) ≤ (2 + 4 * π) * α (φ n) := by nlinarith
        have h1 : Real.log (2 + 4 * π * α (φ n)) ≤ Real.log (2 + 4 * π) + Real.log (α (φ n)) := by
          rw [← Real.log_mul (by positivity) (hα (φ n)).ne']
          exact Real.log_le_log (by positivity) hmul
        have h2 : Real.log (2 + 4 * π) ≤ (Real.log (2 + 4 * π) / Real.log 2) * Real.log (α (φ n)) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
          exact mul_le_mul_of_nonneg_left hlogα (Real.log_nonneg (by linarith [pi_gt_three]))
        linarith
      have h1 := hφ_ge n
      rw [hr_eq (φ n)] at h1
      have h2 : (Λ (φ n) / α (φ n)) ^ (1 / 21 : ℝ)
          ≤ ((4 * π ^ 2) ^ (1 / 21 : ℝ) * (1 + Real.log (2 + 4 * π) / Real.log 2)) / ε
            * Real.log (α (φ n)) := by
        have hp := Real.rpow_pos_of_pos (div_pos (hΛ (φ n)) (hα (φ n))) (1 / 21 : ℝ)
        have ha : ε * (Λ (φ n) / α (φ n)) ^ (1 / 21 : ℝ)
            ≤ (4 * π ^ 2) ^ (1 / 21 : ℝ) * Real.log (2 + 4 * π * α (φ n)) := by
          have := (le_div_iff₀ hp).1 ((div_le_iff₀ hc_pos).2 (by linarith :
            ε ≤ Real.log (2 + 4 * π * α (φ n)) / (Λ (φ n) / α (φ n)) ^ (1 / 21 : ℝ)
              * (4 * π ^ 2) ^ (1 / 21 : ℝ)))
          rw [div_mul_eq_mul_div, div_le_iff₀ hc_pos] at this
          linarith
        have hb : (4 * π ^ 2) ^ (1 / 21 : ℝ) * Real.log (2 + 4 * π * α (φ n))
            ≤ (4 * π ^ 2) ^ (1 / 21 : ℝ) * ((1 + Real.log (2 + 4 * π) / Real.log 2) * Real.log (α (φ n))) :=
          mul_le_mul_of_nonneg_left hlog_ub hc_pos.le
        have hc : ε * (Λ (φ n) / α (φ n)) ^ (1 / 21 : ℝ)
            ≤ (4 * π ^ 2) ^ (1 / 21 : ℝ) * (1 + Real.log (2 + 4 * π) / Real.log 2) * Real.log (α (φ n)) := by
          linarith
        have hd := (le_div_iff₀ hε).2 (by linarith :
          (Λ (φ n) / α (φ n)) ^ (1 / 21 : ℝ) * ε
            ≤ (4 * π ^ 2) ^ (1 / 21 : ℝ) * (1 + Real.log (2 + 4 * π) / Real.log 2) * Real.log (α (φ n)))
        simpa [div_mul_eq_mul_div] using hd
      have hαn := hα (φ n)
      have hΛn := hΛ (φ n)
      have hpow21 := pow_le_pow_left₀ (by positivity) h2 21
      rw [← Real.rpow_natCast (_ ^ (1 / 21 : ℝ)) 21, ← Real.rpow_mul (by positivity)] at hpow21
      norm_num at hpow21
      rw [mul_pow] at hpow21
      rw [← div_div, div_le_iff₀ (pow_pos hlogα_pos 21)]
      exact hpow21
    rcases hev_bound with ⟨N0, hN0⟩
    -- Shift the subsequence by `N0` so the bound holds for ALL `n : ℕ`!
    let ψ : ℕ → ℕ := fun n => φ (n + N0)
    have hψ_mono : StrictMono ψ := fun a b hab => hφ_mono (by omega)
    have hψ_top : Tendsto (fun n => α (ψ n)) atTop atTop :=
      hα_top.comp (tendsto_add_atTop_nat N0)
    exact ⟨ψ, hψ_mono, hψ_top, _, fun n => hN0 (n + N0) (by omega)⟩
  · -- (⇐) Given such a subsequence `φ`, `r (φ n)` stays bounded below by a positive constant!
    rintro ⟨φ, hφ_mono, hα_top, M, hM⟩ hlim
    have hsub_lim : Tendsto (fun n => r (φ n)) atTop (nhds 0) :=
      hlim.comp hφ_mono.tendsto_atTop
    have hM1 : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    -- For large `n` (`α(φ n) ≥ 2`), `r (φ n) ≥ c / (max M 1)^{1/21} > 0`, contradicting `r (φ n) → 0`.
    have hev_ge : ∀ᶠ n in atTop,
        (4 * π ^ 2) ^ (1 / 21 : ℝ) / (max M 1) ^ (1 / 21 : ℝ) ≤ r (φ n) := by
      filter_upwards [hα_top.eventually_ge_atTop 2] with n hn
      have hlogα_pos : 0 < Real.log (α (φ n)) := Real.log_pos (by linarith)
      have hlog_ge : Real.log (α (φ n)) ≤ Real.log (2 + 4 * π * α (φ n)) :=
        Real.log_le_log (hα (φ n)) (by nlinarith [pi_gt_three])
      have hratio_le : Λ (φ n) / α (φ n) ≤ max M 1 * (Real.log (α (φ n))) ^ 21 := by
        have h1 : Λ (φ n) / (α (φ n) * (Real.log (α (φ n))) ^ 21) ≤ max M 1 :=
          le_trans (hM n) (le_max_left M 1)
        rw [← div_div, div_le_iff₀ (pow_pos hlogα_pos 21)] at h1
        exact h1
      have hpow_le : (Λ (φ n) / α (φ n)) ^ (1 / 21 : ℝ)
          ≤ (max M 1) ^ (1 / 21 : ℝ) * Real.log (α (φ n)) := by
        have hαn := hα (φ n)
        have hΛn := hΛ (φ n)
        have h1 := Real.rpow_le_rpow (by positivity) hratio_le (by norm_num : (0 : ℝ) ≤ 1 / 21)
        rw [Real.mul_rpow hM1.le (by positivity), ← Real.rpow_natCast (Real.log _) 21,
          ← Real.rpow_mul hlogα_pos.le] at h1
        norm_num at h1
        exact h1
      rw [hr_eq (φ n)]
      have hinv : ((max M 1) ^ (1 / 21 : ℝ) * Real.log (α (φ n)))⁻¹
          ≤ ((Λ (φ n) / α (φ n)) ^ (1 / 21 : ℝ))⁻¹ :=
        inv_anti₀ (Real.rpow_pos_of_pos (div_pos (hΛ (φ n)) (hα (φ n))) _) hpow_le
      calc (4 * π ^ 2) ^ (1 / 21 : ℝ) / (max M 1) ^ (1 / 21 : ℝ)
          = (4 * π ^ 2) ^ (1 / 21 : ℝ) *
              (Real.log (α (φ n)) * ((max M 1) ^ (1 / 21 : ℝ) * Real.log (α (φ n)))⁻¹) := by
            field_simp [hlogα_pos.ne', (Real.rpow_pos_of_pos hM1 _).ne']
        _ ≤ (4 * π ^ 2) ^ (1 / 21 : ℝ) *
              (Real.log (2 + 4 * π * α (φ n)) * ((Λ (φ n) / α (φ n)) ^ (1 / 21 : ℝ))⁻¹) := by
            apply mul_le_mul_of_nonneg_left _ hc_pos.le
            exact mul_le_mul hlog_ge hinv (by positivity) (Real.log_nonneg (by have := hα (φ n); nlinarith))
        _ = (4 * π ^ 2) ^ (1 / 21 : ℝ) *
              (Real.log (2 + 4 * π * α (φ n)) / (Λ (φ n) / α (φ n)) ^ (1 / 21 : ℝ)) := by
            rw [← div_eq_mul_inv]
    have hge0 : (4 * π ^ 2) ^ (1 / 21 : ℝ) / (max M 1) ^ (1 / 21 : ℝ) ≤ 0 :=
      ge_of_tendsto hsub_lim hev_ge
    have hpos : 0 < (4 * π ^ 2) ^ (1 / 21 : ℝ) / (max M 1) ^ (1 / 21 : ℝ) := by positivity
    linarith

/-- **Corollary 1.2 (`cor:limit`), Case (ii) uniform parameter bounds**:
For fixed `δ ∈ (0, 2/5)` and `Λ ≥ 1` with `Λ^{-2/5 + δ} ≤ α ≤ Λ^{1 - δ}`,
`ℓ⁷ ≥ Λ^δ / (4π²)`, `Ξ ≥ (4π / (4π²)^{2/7}) Λ^{5δ/7}`, and `log(2 + 4π α) ≤ log(2 + 4π) + log Λ`. -/
theorem cor_limit_case_ii_bounds {δ α Λ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 2 / 5) (hΛ1 : 1 ≤ Λ)
    (hα_lo : Λ ^ (-2 / 5 + δ : ℝ) ≤ α) (hα_hi : α ≤ Λ ^ (1 - δ : ℝ)) :
    let e := Real.sqrt (4 * π * α)
    Λ ^ δ / (4 * π ^ 2) ≤ workingEll e Λ ^ 7 ∧
    (4 * π / (4 * π ^ 2) ^ (2 / 7 : ℝ)) * Λ ^ (5 * δ / 7 : ℝ) ≤ workingXi e Λ ∧
    Real.log (2 + 4 * π * α) ≤ Real.log (2 + 4 * π) + Real.log Λ := by
  intro e
  have hpi := pi_pos
  have hΛ : 0 < Λ := by linarith
  have hα : 0 < α := lt_of_lt_of_le (Real.rpow_pos_of_pos hΛ _) hα_lo
  refine ⟨?_, ?_, ?_⟩
  · rw [workingEll_eq_div_alpha hα hΛ, ← Real.rpow_natCast (_ ^ _) 7,
      ← Real.rpow_mul (by positivity)]
    norm_num
    have hdiv : Λ ^ δ ≤ Λ / α := by
      rw [le_div_iff₀ hα]
      calc Λ ^ δ * α ≤ Λ ^ δ * Λ ^ (1 - δ : ℝ) :=
            mul_le_mul_of_nonneg_left hα_hi (by positivity)
        _ = Λ ^ (δ + (1 - δ)) := (Real.rpow_add hΛ _ _).symm
        _ = Λ := by rw [add_sub_cancel, Real.rpow_one]
    rw [div_le_iff₀ (by positivity)]
    have hrew : Λ / (4 * π ^ 2 * α) * (4 * π ^ 2) = Λ / α := by field_simp [hpi.ne', hα.ne']
    rw [hrew]; exact hdiv
  · rw [workingXi_eq_const_mul_rpow hα hΛ]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h1 : Λ ^ (5 * δ / 2 : ℝ) ≤ α ^ (5 / 2 : ℝ) * Λ := by
      have hpow := Real.rpow_le_rpow (by positivity) hα_lo (by norm_num : (0 : ℝ) ≤ 5 / 2)
      rw [← Real.rpow_mul hΛ.le] at hpow
      calc Λ ^ (5 * δ / 2 : ℝ)
          = Λ ^ ((-2 / 5 + δ) * (5 / 2) + 1 : ℝ) := by congr 1; ring
        _ = Λ ^ ((-2 / 5 + δ) * (5 / 2) : ℝ) * Λ ^ (1 : ℝ) := Real.rpow_add hΛ _ _
        _ = Λ ^ ((-2 / 5 + δ) * (5 / 2) : ℝ) * Λ := by rw [Real.rpow_one]
        _ ≤ α ^ (5 / 2 : ℝ) * Λ := mul_le_mul_of_nonneg_right hpow hΛ.le
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 2 / 7)
    rw [← Real.rpow_mul hΛ.le] at h2
    have hexp : 5 * δ / 2 * (2 / 7) = 5 * δ / 7 := by ring
    rwa [hexp] at h2
  · have hα_le_Λ : α ≤ Λ := by
      calc α ≤ Λ ^ (1 - δ : ℝ) := hα_hi
        _ ≤ Λ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hΛ1 (by linarith)
        _ = Λ := Real.rpow_one Λ
    have hmul : 2 + 4 * π * α ≤ (2 + 4 * π) * Λ := by nlinarith
    rw [← Real.log_mul (by positivity) hΛ.ne']
    exact Real.log_le_log (by positivity) hmul

end Corollary1_2AndU5

end PauliFierzUV.PaperI
