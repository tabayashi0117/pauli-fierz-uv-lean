import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PauliFierzUV.Foundations.Analysis.Fourier.PhysicsFourier
import PauliFierzUV.PaperI.MatrixTraceBounds

/-!
# Paper I, Appendix A (`app:BH`): Comparison with Bach–Hach (`prop:A1` & `prop:A2`)

Paper I is arXiv:2610.34122. This module formalizes Appendix A in full:
1. **Conventions & exact leading-coefficient identities**:
   - Paper I coefficient `β_* = e Λ³ / (6 π²)` with `e² = 2 α_BH`,
     `betaStarBH α Λ = √(2 α) Λ³ / (6 π²)`.
   - Printed [BH22] coefficient `betaBH α Λ = √(4 α / (9 π)) Λ³ = (2 π)^(3/2) betaStarBH α Λ`.
   - Exact ratio `bhPaperICoeff / bhPrintedCoeff = (2 π)^(-6/7)`.
2. **Rigorous rational interval enclosures**:
   - `0.11835 < (√2 / (6 π²))^(4/7) < 0.11836`,
   - `0.57191 < (4 / (9 π))^(2/7) < 0.57192`,
   - `0.20694 < (2 π)^(-6/7) < 0.20695`,
   proving `(√2 / (6 π²))^(4/7) < 0.20695 * (4 / (9 π))^(2/7)`.
3. **Proposition A.1 (`prop:A1`)**: from the Paper I upper bound with `e² = 2 α_BH`,
   `limsup_{Λ → ∞} E_LL^{BH}(α, Λ) / (F[1] α^(2/7) Λ^(12/7)) ≤ (√2 / (6 π²))^(4/7) < (4 / (9 π))^(2/7)`.
4. **Proposition A.2 (`prop:A2`)**:
   - Part (1): `X(A) := Tr(√(K + A) - √K) ≤ Tr(√A)` (`bh_X_le_trace_sqrt`);
   - Part (2): failure of [BH22, (7.8)] for fixed large `Λ` and `α → ∞`
     (`paperI_proposition_A_2_failure`);
   - Part (3): exact spherical-shell trace density `(Λ³ - σ³) / (3 π²)` and non-commuting
     operator lower bound
     `½ Tr(√(K + 2 Θ) - √K) ≥ (√(2 α) / 2) Tr(M_φ) - Λ^(1/2) (2 α)^(1/4) Tr(M_φ^(1/2))`
     (`bh_shell_trace_density`, `paperI_proposition_A_2_lower_matrix`).
-/

open Filter Topology Real Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder
open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Analysis.Fourier

namespace PauliFierzUV.PaperI

/-! ### Part 1: Normalization dictionary and exact coefficient ratios -/

section BHNormalization

/-- Paper I leading coefficient `β_*(e, Λ) = e Λ³ / (6 π²)`. -/
noncomputable def betaStar (e Λ : ℝ) : ℝ :=
  e * Λ ^ 3 / (6 * Real.pi ^ 2)

/-- Paper I leading coefficient in the Bach–Hach normalization `e² = 2 α_BH`:
`β_* = √(2 α) Λ³ / (6 π²)`. -/
noncomputable def betaStarBH (α Λ : ℝ) : ℝ :=
  Real.sqrt (2 * α) * Λ ^ 3 / (6 * Real.pi ^ 2)

/-- Leading coefficient printed in [BH22, (5.6)]: `β(α, Λ) = √(4 α / (9 π)) Λ³`. -/
noncomputable def betaBH (α Λ : ℝ) : ℝ :=
  Real.sqrt (4 * α / (9 * Real.pi)) * Λ ^ 3

/-- Paper I leading prefactor `(√2 / (6 π²))^(4/7) ≈ 0.118353`. -/
noncomputable def bhPaperICoeff : ℝ :=
  (Real.sqrt 2 / (6 * Real.pi ^ 2)) ^ (4 / 7 : ℝ)

/-- Printed [BH22] leading prefactor `(4 / (9 π))^(2/7) ≈ 0.571918`. -/
noncomputable def bhPrintedCoeff : ℝ :=
  (4 / (9 * Real.pi)) ^ (2 / 7 : ℝ)

lemma betaStarBH_eq_betaStar {α : ℝ} (Λ : ℝ) :
    betaStarBH α Λ = betaStar (Real.sqrt (2 * α)) Λ := rfl

lemma bhPaperICoeff_pos : 0 < bhPaperICoeff := by
  unfold bhPaperICoeff
  have hpi := Real.pi_pos
  exact Real.rpow_pos_of_pos (by positivity) _

lemma bhPrintedCoeff_pos : 0 < bhPrintedCoeff := by
  unfold bhPrintedCoeff
  have hpi := Real.pi_pos
  exact Real.rpow_pos_of_pos (by positivity) _

/-- Exact `(2 π)^(3/2)` discrepancy between the printed [BH22] coefficient and `β_*`:
`β_BH(α, Λ) = (2 π)^(3/2) β_*(√(2 α), Λ)` for all `α ≥ 0`. -/
theorem betaBH_eq_two_pi_pow_mul_betaStarBH {α : ℝ} (hα : 0 ≤ α) (Λ : ℝ) :
    betaBH α Λ = (2 * Real.pi) ^ (3 / 2 : ℝ) * betaStarBH α Λ := by
  have hpi := Real.pi_pos
  unfold betaBH betaStarBH
  have hpow : (2 * Real.pi) ^ (3 / 2 : ℝ) = (2 * Real.pi) * Real.sqrt (2 * Real.pi) := by
    have hsplit : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [hsplit, Real.rpow_add (by positivity), Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hpow]
  have hsqrt : Real.sqrt (4 * α / (9 * Real.pi))
      = (2 * Real.pi * Real.sqrt (2 * Real.pi)) * (Real.sqrt (2 * α) / (6 * Real.pi ^ 2)) := by
    have hL : 0 ≤ Real.sqrt (4 * α / (9 * Real.pi)) := Real.sqrt_nonneg _
    have hR : 0 ≤ (2 * Real.pi * Real.sqrt (2 * Real.pi)) * (Real.sqrt (2 * α) / (6 * Real.pi ^ 2)) := by
      positivity
    rw [← sq_eq_sq₀ hL hR, Real.sq_sqrt (by positivity), mul_pow, mul_pow, div_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [hpi.ne']
    ring
  rw [hsqrt]; ring

/-- Exact prefactor ratio: `bhPaperICoeff / bhPrintedCoeff = (2 π)^(-6/7)`. -/
theorem bhPaperICoeff_div_bhPrintedCoeff :
    bhPaperICoeff / bhPrintedCoeff = (2 * Real.pi) ^ (-6 / 7 : ℝ) := by
  have hpi := Real.pi_pos
  unfold bhPaperICoeff bhPrintedCoeff
  have hbase : Real.sqrt 2 / (6 * Real.pi ^ 2)
      = (2 * Real.pi) ^ (-3 / 2 : ℝ) * Real.sqrt (4 / (9 * Real.pi)) := by
    have h := betaBH_eq_two_pi_pow_mul_betaStarBH (α := 1) zero_le_one 1
    simp only [betaBH, betaStarBH, mul_one, one_pow] at h
    have hpos : 0 < (2 * Real.pi) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    have hneg : (2 * Real.pi) ^ (-3 / 2 : ℝ) = ((2 * Real.pi) ^ (3 / 2 : ℝ))⁻¹ := by
      rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by ring, Real.rpow_neg (by positivity)]
    rw [hneg, h, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  have hprint : (4 / (9 * Real.pi)) ^ (2 / 7 : ℝ)
      = (Real.sqrt (4 / (9 * Real.pi))) ^ (4 / 7 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    congr 1; norm_num
  rw [hbase, hprint, Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Real.sqrt_nonneg _),
    ← Real.rpow_mul (by positivity)]
  have hne : (Real.sqrt (4 / (9 * Real.pi))) ^ (4 / 7 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos (Real.sqrt_pos.2 (by positivity)) _).ne'
  rw [mul_div_cancel_right₀ _ hne]
  congr 1; norm_num

/-- Exact `(4/7)` power of `betaStarBH`:
`(betaStarBH α Λ)^(4/7) = bhPaperICoeff * α^(2/7) * Λ^(12/7)` for `α, Λ > 0`. -/
theorem betaStarBH_rpow_four_sevenths {α Λ : ℝ} (hα : 0 < α) (hΛ : 0 < Λ) :
    (betaStarBH α Λ) ^ (4 / 7 : ℝ)
      = bhPaperICoeff * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ) := by
  have hpi := Real.pi_pos
  unfold betaStarBH bhPaperICoeff
  have hsplit : Real.sqrt (2 * α) * Λ ^ 3 / (6 * Real.pi ^ 2)
      = (Real.sqrt 2 / (6 * Real.pi ^ 2)) * Real.sqrt α * Λ ^ 3 := by
    rw [Real.sqrt_mul (by norm_num)]; ring
  rw [hsplit, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    Real.sqrt_eq_rpow α, ← Real.rpow_mul hα.le,
    ← Real.rpow_natCast Λ 3, ← Real.rpow_mul hΛ.le]
  have h1 : (1 / 2 : ℝ) * (4 / 7 : ℝ) = 2 / 7 := by norm_num
  have h2 : ((3 : ℕ) : ℝ) * (4 / 7 : ℝ) = 12 / 7 := by norm_num
  rw [h1, h2]

/-- Exact `(4/7)` power of `betaBH`:
`(betaBH α Λ)^(4/7) = bhPrintedCoeff * α^(2/7) * Λ^(12/7)` for `α, Λ > 0`. -/
theorem betaBH_rpow_four_sevenths {α Λ : ℝ} (hα : 0 < α) (hΛ : 0 < Λ) :
    (betaBH α Λ) ^ (4 / 7 : ℝ)
      = bhPrintedCoeff * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ) := by
  have hpi := Real.pi_pos
  unfold betaBH bhPrintedCoeff
  have hsplit : Real.sqrt (4 * α / (9 * Real.pi)) * Λ ^ 3
      = (Real.sqrt (4 / (9 * Real.pi)) * Real.sqrt α) * Λ ^ 3 := by
    have heq : 4 * α / (9 * Real.pi) = (4 / (9 * Real.pi)) * α := by ring
    rw [heq, Real.sqrt_mul (by positivity)]
  rw [hsplit, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul hα.le, ← Real.rpow_natCast Λ 3, ← Real.rpow_mul hΛ.le]
  have h1 : (1 / 2 : ℝ) * (4 / 7 : ℝ) = 2 / 7 := by norm_num
  have h2 : ((3 : ℕ) : ℝ) * (4 / 7 : ℝ) = 12 / 7 := by norm_num
  rw [h1, h2]

end BHNormalization

/-! ### Part 2: Rigorous rational interval enclosures for Appendix A constants -/

section BHEnclosures

/-- Helper: strict inequality `a < x^(p/7)` from `a^7 < x^p` (`a ≥ 0, x > 0`). -/
private lemma lt_rpow_div_seven {a x : ℝ} (ha : 0 ≤ a) (hx : 0 < x) (p : ℕ)
    (h : a ^ 7 < x ^ p) : a < x ^ ((p : ℝ) / 7) := by
  have hr : (a ^ 7) ^ (1 / 7 : ℝ) < (x ^ p) ^ (1 / 7 : ℝ) :=
    Real.rpow_lt_rpow (pow_nonneg ha 7) h (by norm_num)
  rw [← Real.rpow_natCast a 7, ← Real.rpow_mul ha, ← Real.rpow_natCast x p, ← Real.rpow_mul hx.le] at hr
  have h1 : ((7 : ℕ) : ℝ) * (1 / 7 : ℝ) = 1 := by norm_num
  have h2 : ((p : ℕ) : ℝ) * (1 / 7 : ℝ) = (p : ℝ) / 7 := by ring
  rw [h1, h2, Real.rpow_one] at hr
  exact hr

/-- Helper: strict inequality `x^(p/7) < b` from `x^p < b^7` (`x > 0, b ≥ 0`). -/
private lemma rpow_div_seven_lt {b x : ℝ} (hb : 0 ≤ b) (hx : 0 < x) (p : ℕ)
    (h : x ^ p < b ^ 7) : x ^ ((p : ℝ) / 7) < b := by
  have hr : (x ^ p) ^ (1 / 7 : ℝ) < (b ^ 7) ^ (1 / 7 : ℝ) :=
    Real.rpow_lt_rpow (pow_nonneg hx.le p) h (by norm_num)
  rw [← Real.rpow_natCast b 7, ← Real.rpow_mul hb, ← Real.rpow_natCast x p, ← Real.rpow_mul hx.le] at hr
  have h1 : ((7 : ℕ) : ℝ) * (1 / 7 : ℝ) = 1 := by norm_num
  have h2 : ((p : ℕ) : ℝ) * (1 / 7 : ℝ) = (p : ℝ) / 7 := by ring
  rw [h1, h2, Real.rpow_one] at hr
  exact hr

/-- Rigorous enclosure `0.11835 < (√2 / (6 π²))^(4/7) < 0.11836`. -/
theorem bhPaperICoeff_bounds :
    (11835 / 100000 : ℝ) < bhPaperICoeff ∧ bhPaperICoeff < (11836 / 100000 : ℝ) := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hpi := Real.pi_pos
  have hx_pos : 0 < Real.sqrt 2 / (6 * Real.pi ^ 2) := by positivity
  have hpow4 : (Real.sqrt 2 / (6 * Real.pi ^ 2)) ^ 4 = 4 / (6 * Real.pi ^ 2) ^ 4 := by
    rw [div_pow, show (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (by norm_num)]
    norm_num
  unfold bhPaperICoeff
  have h47 : (4 / 7 : ℝ) = ((4 : ℕ) : ℝ) / 7 := by norm_num
  rw [h47]
  constructor
  · refine lt_rpow_div_seven (by norm_num) hx_pos 4 ?_
    rw [hpow4, lt_div_iff₀ (by positivity)]
    have hpi8 : (6 * Real.pi ^ 2) ^ 4 < (6 * (3.141593 : ℝ) ^ 2) ^ 4 := by
      gcongr
    have hnum : (11835 / 100000 : ℝ) ^ 7 * (6 * (3.141593 : ℝ) ^ 2) ^ 4 < 4 := by norm_num
    nlinarith [show (0 : ℝ) < (11835 / 100000 : ℝ) ^ 7 by norm_num]
  · refine rpow_div_seven_lt (by norm_num) hx_pos 4 ?_
    rw [hpow4, div_lt_iff₀ (by positivity)]
    have hpi8 : (6 * (3.141592 : ℝ) ^ 2) ^ 4 < (6 * Real.pi ^ 2) ^ 4 := by
      gcongr
    have hnum : (4 : ℝ) < (11836 / 100000 : ℝ) ^ 7 * (6 * (3.141592 : ℝ) ^ 2) ^ 4 := by norm_num
    nlinarith [show (0 : ℝ) < (11836 / 100000 : ℝ) ^ 7 by norm_num]

/-- Rigorous enclosure `0.57191 < (4 / (9 π))^(2/7) < 0.57192`. -/
theorem bhPrintedCoeff_bounds :
    (57191 / 100000 : ℝ) < bhPrintedCoeff ∧ bhPrintedCoeff < (57192 / 100000 : ℝ) := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hpi := Real.pi_pos
  have hx_pos : 0 < 4 / (9 * Real.pi) := by positivity
  unfold bhPrintedCoeff
  have h27 : (2 / 7 : ℝ) = ((2 : ℕ) : ℝ) / 7 := by norm_num
  rw [h27]
  constructor
  · refine lt_rpow_div_seven (by norm_num) hx_pos 2 ?_
    rw [div_pow 4 (9 * Real.pi) 2, lt_div_iff₀ (by positivity)]
    have hpi2 : (9 * Real.pi) ^ 2 < (9 * (3.141593 : ℝ)) ^ 2 := by gcongr
    have hnum : (57191 / 100000 : ℝ) ^ 7 * (9 * (3.141593 : ℝ)) ^ 2 < 4 ^ 2 := by norm_num
    nlinarith [show (0 : ℝ) < (57191 / 100000 : ℝ) ^ 7 by norm_num]
  · refine rpow_div_seven_lt (by norm_num) hx_pos 2 ?_
    rw [div_pow 4 (9 * Real.pi) 2, div_lt_iff₀ (by positivity)]
    have hpi2 : (9 * (3.141592 : ℝ)) ^ 2 < (9 * Real.pi) ^ 2 := by gcongr
    have hnum : (4 : ℝ) ^ 2 < (57192 / 100000 : ℝ) ^ 7 * (9 * (3.141592 : ℝ)) ^ 2 := by norm_num
    nlinarith [show (0 : ℝ) < (57192 / 100000 : ℝ) ^ 7 by norm_num]

/-- Rigorous enclosure `0.20694 < (2 π)^(-6/7) < 0.20695` (`(2 π)^(-6/7) ≈ 0.20694066`). -/
theorem bhRatio_bounds :
    (20694 / 100000 : ℝ) < (2 * Real.pi) ^ (-6 / 7 : ℝ) ∧
    (2 * Real.pi) ^ (-6 / 7 : ℝ) < (20695 / 100000 : ℝ) := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hpi := Real.pi_pos
  have hrew : (2 * Real.pi) ^ (-6 / 7 : ℝ) = ((2 * Real.pi)⁻¹) ^ (((6 : ℕ) : ℝ) / 7) := by
    rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
    congr 1; norm_num
  rw [hrew]
  have hx_pos : 0 < (2 * Real.pi)⁻¹ := by positivity
  constructor
  · refine lt_rpow_div_seven (by norm_num) hx_pos 6 ?_
    rw [inv_pow, ← one_div, lt_div_iff₀ (by positivity)]
    have hpi6 : (2 * Real.pi) ^ 6 < (2 * (3.141593 : ℝ)) ^ 6 := by gcongr
    have hnum : (20694 / 100000 : ℝ) ^ 7 * (2 * (3.141593 : ℝ)) ^ 6 < 1 := by norm_num
    nlinarith [show (0 : ℝ) < (20694 / 100000 : ℝ) ^ 7 by norm_num]
  · refine rpow_div_seven_lt (by norm_num) hx_pos 6 ?_
    rw [inv_pow, inv_lt_iff_one_lt_mul₀' (by positivity)]
    have hpi6 : (2 * (3.141592 : ℝ)) ^ 6 < (2 * Real.pi) ^ 6 := by gcongr
    have hnum : (1 : ℝ) < (2 * (3.141592 : ℝ)) ^ 6 * (20695 / 100000 : ℝ) ^ 7 := by norm_num
    nlinarith [show (0 : ℝ) < (20695 / 100000 : ℝ) ^ 7 by norm_num]

lemma bhPaperICoeff_lt_bhPrintedCoeff : bhPaperICoeff < bhPrintedCoeff :=
  lt_trans bhPaperICoeff_bounds.2 (lt_trans (by norm_num) bhPrintedCoeff_bounds.1)

lemma bhPaperICoeff_lt_ratio_mul_bhPrintedCoeff :
    bhPaperICoeff < (20695 / 100000 : ℝ) * bhPrintedCoeff := by
  have hdiv := bhPaperICoeff_div_bhPrintedCoeff
  have hlt := bhRatio_bounds.2
  rw [← hdiv, div_lt_iff₀ bhPrintedCoeff_pos] at hlt
  exact hlt

end BHEnclosures

/-! ### Part 3: Proposition A.1 (`prop:A1`) -/

section PropositionA1

/-- **Paper I, Proposition A.1 (`prop:A1`)**:
Fix `α > 0` and `F1 > 0`. Suppose `E_LL : ℝ → ℝ` (representing `E_LL^{BH}(α, Λ)`) satisfies the
asymptotic upper bound of Theorem 1.1(a) with `e² = 2 α`:
`∀ ε > 0, ∀ᶠ Λ in atTop, E_LL Λ ≤ (1 + ε) * F1 * (betaStarBH α Λ)^(4/7)`.
Then:
1. For every `δ > 0`, eventually `E_LL Λ / (F1 α^(2/7) Λ^(12/7)) ≤ bhPaperICoeff + δ`;
2. Eventually `E_LL Λ / (F1 α^(2/7) Λ^(12/7)) < 0.20695 * bhPrintedCoeff < bhPrintedCoeff`;
3. If in addition `E_LL Λ ≥ 0` eventually, then
   `limsup_{Λ → ∞} E_LL Λ / (F1 α^(2/7) Λ^(12/7)) ≤ bhPaperICoeff < 0.20695 * bhPrintedCoeff`. -/
theorem paperI_proposition_A_1 {α F1 : ℝ} (hα : 0 < α) (hF1 : 0 < F1)
    (E_LL : ℝ → ℝ)
    (hupper : ∀ ε : ℝ, 0 < ε → ∀ᶠ Λ in atTop,
      E_LL Λ ≤ (1 + ε) * F1 * (betaStarBH α Λ) ^ (4 / 7 : ℝ))
    (hnonneg : ∀ᶠ Λ in atTop, 0 ≤ E_LL Λ) :
    let q : ℝ → ℝ := fun Λ => E_LL Λ / (F1 * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ))
    (∀ δ : ℝ, 0 < δ → ∀ᶠ Λ in atTop, q Λ ≤ bhPaperICoeff + δ) ∧
    (∀ᶠ Λ in atTop, q Λ < (20695 / 100000 : ℝ) * bhPrintedCoeff) ∧
    Filter.limsup q atTop ≤ bhPaperICoeff ∧
    bhPaperICoeff < (20695 / 100000 : ℝ) * bhPrintedCoeff ∧
    bhPaperICoeff < bhPrintedCoeff := by
  intro q
  have hstep : ∀ δ : ℝ, 0 < δ → ∀ᶠ Λ in atTop, q Λ ≤ bhPaperICoeff + δ := by
    intro δ hδ
    have hε : 0 < δ / bhPaperICoeff := div_pos hδ bhPaperICoeff_pos
    filter_upwards [hupper (δ / bhPaperICoeff) hε, eventually_gt_atTop (0 : ℝ)] with Λ hΛ hΛpos
    have hden_pos : 0 < F1 * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ) := by positivity
    rw [betaStarBH_rpow_four_sevenths hα hΛpos] at hΛ
    have hrew : (1 + δ / bhPaperICoeff) * F1 *
          (bhPaperICoeff * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ))
        = (bhPaperICoeff + δ) * (F1 * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) := by
      field_simp [bhPaperICoeff_pos.ne']
    rw [hrew] at hΛ
    exact (div_le_iff₀ hden_pos).2 hΛ
  have hev_lt : ∀ᶠ Λ in atTop, q Λ < (20695 / 100000 : ℝ) * bhPrintedCoeff := by
    set gap : ℝ := (20695 / 100000 : ℝ) * bhPrintedCoeff - bhPaperICoeff
    have hgap : 0 < gap := sub_pos.2 bhPaperICoeff_lt_ratio_mul_bhPrintedCoeff
    filter_upwards [hstep (gap / 2) (by positivity)] with Λ hΛ
    simp only [gap] at hΛ hgap
    linarith
  have hlimsup : Filter.limsup q atTop ≤ bhPaperICoeff := by
    have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) atTop q := by
      refine ⟨0, ?_⟩
      intro b hb
      have hev : ∀ᶠ Λ in atTop, (0 : ℝ) ≤ q Λ := by
        filter_upwards [hnonneg, eventually_gt_atTop (0 : ℝ)] with Λ hE hΛpos
        have hden_pos : 0 < F1 * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ) := by positivity
        exact div_nonneg hE hden_pos.le
      obtain ⟨Λ, hΛ1, hΛ2⟩ := (hev.and hb).exists
      exact hΛ1.trans hΛ2
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    exact Filter.limsup_le_of_le hcobdd (hstep δ hδ)
  exact ⟨hstep, hev_lt, hlimsup, bhPaperICoeff_lt_ratio_mul_bhPrintedCoeff,
    bhPaperICoeff_lt_bhPrintedCoeff⟩

end PropositionA1

/-! ### Part 4: Proposition A.2 (`prop:A2`) — Operator trace bounds & failure of [BH22, (7.8)] -/

section PropositionA2

/-- **Proposition A.2, Step (1)**: `X(A) := Re Tr(√(K + A) - √K) ≤ Re Tr(√A)` for all positive
semidefinite complex matrices `K, A`. -/
theorem bh_X_le_trace_sqrt {n : Type*} [Fintype n] [DecidableEq n]
    {K A : Matrix n n ℂ} (hK : K.PosSemidef) (hA : A.PosSemidef) :
    ((CFC.sqrt (K + A) - CFC.sqrt K).trace).re ≤ ((CFC.sqrt A).trace).re := by
  have h := hansen_trace_sqrt_sub_antitone PosSemidef.zero hK hA hK.nonneg
  simpa only [zero_add, CFC.sqrt_zero, sub_zero, RCLike.re_to_complex] using h

/-- **Proposition A.2, Step (2) — Failure of [BH22, (7.8)] as `α → ∞`**:
Fix `Λ > 0`, `M1 > 0` (`‖φ‖₁`), `C_err : ℝ`, `L_supp > 0`.
Any function `halfX : ℝ → ℝ` bounded above by `(2 √2 / (6 π²)) √α Λ³ M1` (obtained from Step (1)
and the coherent-state trace bound `Tr(P M_{φ²} P)^(1/2) ≤ 2 (Λ³ / (3 π²)) ‖φ‖₁` for large `Λ`)
strictly violates the [BH22, (7.8)] lower bound for all sufficiently large `α`. -/
theorem paperI_proposition_A_2_failure {Λ M1 L_supp : ℝ}
    (hΛ : 0 < Λ) (hM1 : 0 < M1) (hL : 0 < L_supp) (C_err : ℝ)
    (halfX : ℝ → ℝ)
    (hupper : ∀ α : ℝ, 0 < α →
      halfX α ≤ (2 * Real.sqrt 2 / (6 * Real.pi ^ 2)) * Real.sqrt α * Λ ^ 3 * M1) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, α₀ ≤ α →
      halfX α <
        Real.sqrt (4 * α / (9 * Real.pi)) * Λ ^ 3 * M1 -
        C_err * α ^ (1 / 4 : ℝ) * Λ ^ (1 / 2 : ℝ) * (L_supp * Λ + 1) ^ 3 /
          L_supp ^ (3 / 2 : ℝ) * Real.sqrt M1 := by
  have hpi := Real.pi_pos
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  -- Compare leading `√α` coefficients: `2 √2 / (6 π²) < √(4 / (9 π))`.
  set c_lo : ℝ := 2 * Real.sqrt 2 / (6 * Real.pi ^ 2)
  set c_hi : ℝ := Real.sqrt (4 / (9 * Real.pi))
  have hc_lt : c_lo < c_hi := by
    have hlo_nn : 0 ≤ c_lo := by positivity
    have hhi_nn : 0 ≤ c_hi := Real.sqrt_nonneg _
    rw [← sq_lt_sq₀ hlo_nn hhi_nn]
    simp only [c_lo, c_hi, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 4 / (9 * Real.pi)),
      div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    -- `8 * (9 π) < 4 * (36 π⁴) ↔ 72 π < 144 π⁴ ↔ 1 < 2 π³`, true since `π > 3`.
    have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
    have hpi3 : (27 : ℝ) < Real.pi ^ 3 := by rw [pow_succ]; nlinarith
    have hpi4 : (27 : ℝ) * Real.pi < Real.pi ^ 4 := by
      have : Real.pi ^ 4 = Real.pi ^ 3 * Real.pi := by ring
      rw [this]; nlinarith
    nlinarith
  set Δ : ℝ := (c_hi - c_lo) * Λ ^ 3 * M1
  have hΔ : 0 < Δ := by
    have : 0 < c_hi - c_lo := sub_pos.2 hc_lt
    positivity
  set B : ℝ := |C_err| * Λ ^ (1 / 2 : ℝ) * (L_supp * Λ + 1) ^ 3 /
    L_supp ^ (3 / 2 : ℝ) * Real.sqrt M1
  have hB : 0 ≤ B := by positivity
  -- Choose `α₀ := ((B + 1) / Δ)^4 > 0`, so for `α ≥ α₀`, `Δ α^(1/4) ≥ B + 1 > B`.
  set α₀ : ℝ := ((B + 1) / Δ) ^ 4
  have hα₀ : 0 < α₀ := by positivity
  refine ⟨α₀, hα₀, fun α hα => ?_⟩
  have hα_pos : 0 < α := lt_of_lt_of_le hα₀ hα
  have hα14 : (B + 1) / Δ ≤ α ^ (1 / 4 : ℝ) := by
    have h1 := Real.rpow_le_rpow hα₀.le hα (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    have h2 : α₀ ^ (1 / 4 : ℝ) = (B + 1) / Δ := by
      rw [show α₀ = ((B + 1) / Δ) ^ 4 from rfl, ← Real.rpow_natCast ((B + 1) / Δ) 4,
        ← Real.rpow_mul (by positivity)]
      norm_num
    rwa [h2] at h1
  have hα_sqrt : Real.sqrt α = α ^ (1 / 4 : ℝ) * α ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hα_pos]
    congr 1; norm_num
  have hsqrt4 : Real.sqrt (4 * α / (9 * Real.pi)) = c_hi * Real.sqrt α := by
    simp only [c_hi]
    rw [show 4 * α / (9 * Real.pi) = (4 / (9 * Real.pi)) * α by ring,
      Real.sqrt_mul (by positivity)]
  have herr_le :
      C_err * α ^ (1 / 4 : ℝ) * Λ ^ (1 / 2 : ℝ) * (L_supp * Λ + 1) ^ 3 /
          L_supp ^ (3 / 2 : ℝ) * Real.sqrt M1
        ≤ B * α ^ (1 / 4 : ℝ) := by
    have hrew : C_err * α ^ (1 / 4 : ℝ) * Λ ^ (1 / 2 : ℝ) * (L_supp * Λ + 1) ^ 3 /
          L_supp ^ (3 / 2 : ℝ) * Real.sqrt M1
        = C_err * (α ^ (1 / 4 : ℝ) * Λ ^ (1 / 2 : ℝ) * (L_supp * Λ + 1) ^ 3 /
            L_supp ^ (3 / 2 : ℝ) * Real.sqrt M1) := by ring
    have hrewB : B * α ^ (1 / 4 : ℝ)
        = |C_err| * (α ^ (1 / 4 : ℝ) * Λ ^ (1 / 2 : ℝ) * (L_supp * Λ + 1) ^ 3 /
            L_supp ^ (3 / 2 : ℝ) * Real.sqrt M1) := by simp only [B]; ring
    rw [hrew, hrewB]
    exact mul_le_mul_of_nonneg_right (le_abs_self C_err) (by positivity)
  have hgap_gt : B * α ^ (1 / 4 : ℝ) < Δ * Real.sqrt α := by
    have hΔmul : B + 1 ≤ Δ * α ^ (1 / 4 : ℝ) := by linarith [(div_le_iff₀ hΔ).1 hα14]
    have hα14_pos : 0 < α ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hα_pos _
    rw [hα_sqrt, ← mul_assoc]
    nlinarith
  have hub := hupper α hα_pos
  have hdiff : Real.sqrt (4 * α / (9 * Real.pi)) * Λ ^ 3 * M1 -
        c_lo * Real.sqrt α * Λ ^ 3 * M1 = Δ * Real.sqrt α := by
    rw [hsqrt4]; simp only [Δ]; ring
  linarith

/-- **Proposition A.2, Step (3) — Exact spherical-shell trace density**:
For `0 ≤ σ ≤ Λ`, the 2-polarization phase-space volume of `{σ < ‖k‖ < Λ}` divided by `(2 π)³`
equals `(Λ³ - σ³) / (3 π²)`. -/
theorem bh_shell_trace_density {σ Λ : ℝ} (hσ : 0 ≤ σ) (hσΛ : σ ≤ Λ) :
    2 * (volume (Metric.ball (0 : Vec3) Λ \ Metric.ball (0 : Vec3) σ)).toReal / (2 * Real.pi) ^ 3
      = (Λ ^ 3 - σ ^ 3) / (3 * Real.pi ^ 2) := by
  have hpi := Real.pi_pos
  have hΛ : 0 ≤ Λ := hσ.trans hσΛ
  have hvol_ball : ∀ R : ℝ, 0 ≤ R → (volume (Metric.ball (0 : Vec3) R)).toReal = (4 / 3) * Real.pi * R ^ 3 := by
    intro R hR
    rcases hR.eq_or_lt with rfl | hRpos
    · simp
    · have hrad := radialFourier3D_ball_zero hRpos (g := fun _ => (1 : ℂ)) continuousOn_const
      simp only [mul_one] at hrad
      have hint_R : ∫ ρ in (0 : ℝ)..R, ((ρ ^ 2 : ℝ) : ℂ) = ((R ^ 3 / 3 : ℝ) : ℂ) := by
        have hcomp := Complex.ofRealCLM.intervalIntegral_comp_comm
          ((continuous_pow 2).intervalIntegrable (μ := volume) (0 : ℝ) R)
        simp only [Complex.ofRealCLM_apply] at hcomp
        rw [hcomp, integral_pow]
        push_cast; ring
      rw [hint_R] at hrad
      have hL : ∫ _k in Metric.ball (0 : Vec3) R, (1 : ℂ)
          = ((volume (Metric.ball (0 : Vec3) R)).toReal : ℂ) := by
        rw [setIntegral_const, Measure.real_def, Complex.real_smul, mul_one]
      rw [hL] at hrad
      have hre := Complex.ofReal_injective (by simpa only [← Complex.ofReal_mul] using hrad)
      linarith
  have hsub : Metric.ball (0 : Vec3) σ ⊆ Metric.ball (0 : Vec3) Λ :=
    Metric.ball_subset_ball hσΛ
  have hfin : volume (Metric.ball (0 : Vec3) σ) ≠ ⊤ := measure_ball_lt_top.ne
  rw [measure_sdiff hsub measurableSet_ball.nullMeasurableSet hfin,
    ENNReal.toReal_sub_of_le (measure_mono hsub) measure_ball_lt_top.ne,
    hvol_ball Λ hΛ, hvol_ball σ hσ]
  field_simp [hpi.ne']
  ring

/-- Elementary scalar inequality behind [BH22, Lemma 7.1] (for `u, Λ ≥ 0`):
`max 0 (u - Λ) ≥ u - √(Λ u)`. -/
private lemma sub_sqrt_mul_le_max_zero_sub {Λ u : ℝ} (hΛ : 0 ≤ Λ) (hu : 0 ≤ u) :
    u - Real.sqrt (Λ * u) ≤ max 0 (u - Λ) := by
  rcases le_or_gt u Λ with hle | hgt
  · rw [max_eq_left (sub_nonpos.2 hle)]
    have hsq : u ^ 2 ≤ Λ * u := by nlinarith
    have hrt : u ≤ Real.sqrt (Λ * u) := Real.le_sqrt_of_sq_le hsq
    linarith
  · rw [max_eq_right (sub_nonneg.2 hgt.le)]
    have hsq : Λ ^ 2 ≤ Λ * u := by nlinarith
    have hrt : Λ ≤ Real.sqrt (Λ * u) := Real.le_sqrt_of_sq_le hsq
    linarith

/-- **Proposition A.2, Step (3) — Non-commuting matrix lower bound**:
Let `K, M_φ, Θ : Matrix n n ℂ` be positive semidefinite with `K ≤ Λ² · 1` (`Λ ≥ 0`), `α ≥ 0`,
and `(2 α) M_φ² ≤ 2 Θ` (representing `k² ≤ Λ²` on `Ran P` and `2 Θ = 2 α P M_{φ²} P ≥ 2 α (P M_φ P)²`).
Then
`(1/2) Re Tr(√(K + 2 Θ) - √K) ≥ (√(2 α) / 2) Re Tr(M_φ) - Λ^(1/2) (2 α)^(1/4) Re Tr(√M_φ)`. -/
theorem paperI_proposition_A_2_lower_matrix {n : Type*} [Fintype n] [DecidableEq n]
    {K Mφ Θ : Matrix n n ℂ} {Λ α : ℝ} (hΛ : 0 ≤ Λ) (hα : 0 ≤ α)
    (hK : K.PosSemidef) (hK_le : K ≤ ((Λ ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ))
    (hM : Mφ.PosSemidef) (hΘ : Θ.PosSemidef)
    (hΘ_ge : ((2 * α : ℝ) : ℂ) • (Mφ * Mφ) ≤ (2 : ℂ) • Θ) :
    (Real.sqrt (2 * α) / 2) * (Mφ.trace).re
      - Real.sqrt Λ * (2 * α) ^ (1 / 4 : ℝ) * ((CFC.sqrt Mφ).trace).re
    ≤ (1 / 2 : ℝ) * ((CFC.sqrt (K + (2 : ℂ) • Θ) - CFC.sqrt K).trace).re := by
  have h2Θ : ((2 : ℂ) • Θ).PosSemidef := hΘ.smul (by norm_num : (0 : ℂ) ≤ 2)
  have hK2Θ : (K + (2 : ℂ) • Θ).PosSemidef := hK.add h2Θ
  -- Operator monotonicity bounds: `0 ≤ √(K + 2Θ) - √K` and `√(2α) Mφ - Λ·1 ≤ √(K + 2Θ) - √K`.
  have hdiff_psd : (CFC.sqrt (K + (2 : ℂ) • Θ) - CFC.sqrt K).PosSemidef := by
    have hle : K ≤ K + (2 : ℂ) • Θ := by
      change ((K + (2 : ℂ) • Θ) - K).PosSemidef
      simpa [add_sub_cancel_left] using h2Θ
    exact sqrt_le_sqrt_of_le hle
  have hsqrtK_le : CFC.sqrt K ≤ (Λ : ℂ) • (1 : Matrix n n ℂ) := by
    have hsqrt_Λ : CFC.sqrt (((Λ ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ)) = (Λ : ℂ) • (1 : Matrix n n ℂ) := by
      apply CFC.sqrt_unique
      · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Complex.ofReal_mul, sq]
      · exact (PosSemidef.one.smul ((RCLike.ofReal_nonneg (K := ℂ)).2 hΛ)).nonneg
    rw [← hsqrt_Λ]
    exact sqrt_le_sqrt_of_le hK_le
  have hsqrtM_le : ((Real.sqrt (2 * α) : ℝ) : ℂ) • Mφ ≤ CFC.sqrt (K + (2 : ℂ) • Θ) := by
    have hM2_le : ((2 * α : ℝ) : ℂ) • (Mφ * Mφ) ≤ K + (2 : ℂ) • Θ := by
      have h1 : (2 : ℂ) • Θ ≤ K + (2 : ℂ) • Θ := by
        change ((K + (2 : ℂ) • Θ) - (2 : ℂ) • Θ).PosSemidef
        simpa [add_sub_cancel_right] using hK
      exact hΘ_ge.trans h1
    have hsqrt_2αM : CFC.sqrt (((2 * α : ℝ) : ℂ) • (Mφ * Mφ))
        = ((Real.sqrt (2 * α) : ℝ) : ℂ) • Mφ := by
      apply CFC.sqrt_unique
      · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (by positivity)]
      · exact (hM.smul ((RCLike.ofReal_nonneg (K := ℂ)).2 (Real.sqrt_nonneg _))).nonneg
    rw [← hsqrt_2αM]
    exact sqrt_le_sqrt_of_le hM2_le
  have hdiff_ge : ((Real.sqrt (2 * α) : ℝ) : ℂ) • Mφ - (Λ : ℂ) • (1 : Matrix n n ℂ)
      ≤ CFC.sqrt (K + (2 : ℂ) • Θ) - CFC.sqrt K := by
    change ((CFC.sqrt (K + (2 : ℂ) • Θ) - CFC.sqrt K) -
      (((Real.sqrt (2 * α) : ℝ) : ℂ) • Mφ - (Λ : ℂ) • (1 : Matrix n n ℂ))).PosSemidef
    have heq : (CFC.sqrt (K + (2 : ℂ) • Θ) - CFC.sqrt K) -
          (((Real.sqrt (2 * α) : ℝ) : ℂ) • Mφ - (Λ : ℂ) • (1 : Matrix n n ℂ))
        = (CFC.sqrt (K + (2 : ℂ) • Θ) - ((Real.sqrt (2 * α) : ℝ) : ℂ) • Mφ)
          + ((Λ : ℂ) • (1 : Matrix n n ℂ) - CFC.sqrt K) := by abel
    rw [heq]
    exact hsqrtM_le.add hsqrtK_le
  -- Compute the trace in the eigenbasis `U := Mφ.eigenvectorUnitary`.
  set D : Matrix n n ℂ := CFC.sqrt (K + (2 : ℂ) • Θ) - CFC.sqrt K
  set U : Matrix n n ℂ := (hM.1.eigenvectorUnitary : Matrix n n ℂ)
  have hU_mul : star U * U = 1 := Unitary.coe_star_mul_self hM.1.eigenvectorUnitary
  have hU_r : U * star U = 1 := Unitary.coe_mul_star_self hM.1.eigenvectorUnitary
  have htr_D : (D.trace).re = ∑ i : n, ((star U * D * U) i i).re := by
    have htr : (star U * D * U).trace = D.trace := by
      rw [Matrix.trace_mul_comm (star U * D) U, ← Matrix.mul_assoc, hU_r, Matrix.one_mul]
    rw [← htr]
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  have htr_M : (Mφ.trace).re = ∑ i : n, hM.1.eigenvalues i := by
    have h := re_trace_cfc_eq_sum_eigenvalues hM.1 id
    rw [cfc_id_eq hM.1] at h
    simpa only [RCLike.re_to_complex, id_eq] using h
  have htr_sqrtM : ((CFC.sqrt Mφ).trace).re = ∑ i : n, Real.sqrt (hM.1.eigenvalues i) := by
    simpa only [RCLike.re_to_complex] using re_trace_sqrt_eq_sum_sqrt_eigenvalues hM
  -- Diagonalize `Mφ` under `star U * · * U`.
  have hUMU : star U * Mφ * U = diagonal (fun i => (hM.1.eigenvalues i : ℂ)) := by
    have hspec := hM.1.spectral_theorem
    have h1 : Mφ = U * diagonal (RCLike.ofReal ∘ hM.1.eigenvalues) * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply] using hspec
    calc star U * Mφ * U
        = (star U * U) * diagonal (RCLike.ofReal ∘ hM.1.eigenvalues) * (star U * U) := by
          conv_lhs => rw [h1]
          simp only [Matrix.mul_assoc]
      _ = diagonal (RCLike.ofReal ∘ hM.1.eigenvalues) := by rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
      _ = diagonal (fun i => (hM.1.eigenvalues i : ℂ)) := rfl
  -- Per-eigenvalue lower bound: `((star U * D * U) i i).re ≥ max 0 (√(2α) λ_i - Λ)`.
  have hdiag_ge : ∀ i : n,
      (Real.sqrt (2 * α) / 2) * hM.1.eigenvalues i
        - Real.sqrt Λ * (2 * α) ^ (1 / 4 : ℝ) * Real.sqrt (hM.1.eigenvalues i)
      ≤ (1 / 2 : ℝ) * ((star U * D * U) i i).re := by
    intro i
    have hlam_nn : 0 ≤ hM.1.eigenvalues i := hM.eigenvalues_nonneg i
    have hnn_diag : 0 ≤ ((star U * D * U) i i).re := by
      have hpsd' : (star U * D * U).PosSemidef := by
        simpa [star_eq_conjTranspose] using hdiff_psd.conjTranspose_mul_mul_same U
      have h0 := hpsd'.diag_nonneg (i := i)
      exact (RCLike.nonneg_iff.1 h0).1
    have hsub_diag : Real.sqrt (2 * α) * hM.1.eigenvalues i - Λ ≤ ((star U * D * U) i i).re := by
      have hpsd' : (star U * (D - (((Real.sqrt (2 * α) : ℝ) : ℂ) • Mφ - (Λ : ℂ) • 1)) * U).PosSemidef := by
        simpa [star_eq_conjTranspose] using hdiff_ge.conjTranspose_mul_mul_same U
      have h0 := (RCLike.nonneg_iff.1 (hpsd'.diag_nonneg (i := i))).1
      have hlin : star U * (D - (((Real.sqrt (2 * α) : ℝ) : ℂ) • Mφ - (Λ : ℂ) • 1)) * U
          = star U * D * U - (((Real.sqrt (2 * α) : ℝ) : ℂ) • (star U * Mφ * U)
              - (Λ : ℂ) • (1 : Matrix n n ℂ)) := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          hU_mul]
      rw [hlin, hUMU] at h0
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
        smul_eq_mul, mul_one, RCLike.re_to_complex, Complex.sub_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h0
      linarith
    have hmax : max 0 (Real.sqrt (2 * α) * hM.1.eigenvalues i - Λ) ≤ ((star U * D * U) i i).re :=
      max_le hnn_diag hsub_diag
    have hsc := sub_sqrt_mul_le_max_zero_sub hΛ (mul_nonneg (Real.sqrt_nonneg (2 * α)) hlam_nn)
    have hsqrt_eq : Real.sqrt (Λ * (Real.sqrt (2 * α) * hM.1.eigenvalues i))
        = Real.sqrt Λ * (2 * α) ^ (1 / 4 : ℝ) * Real.sqrt (hM.1.eigenvalues i) := by
      rw [Real.sqrt_mul hΛ, Real.sqrt_mul (Real.sqrt_nonneg _),
        Real.sqrt_eq_rpow (Real.sqrt (2 * α)), Real.sqrt_eq_rpow (2 * α),
        ← Real.rpow_mul (by positivity)]
      have hq : (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 := by norm_num
      rw [hq, mul_assoc]
    rw [hsqrt_eq] at hsc
    have hterm_nn : 0 ≤ Real.sqrt Λ * (2 * α) ^ (1 / 4 : ℝ) * Real.sqrt (hM.1.eigenvalues i) := by
      positivity
    linarith
  rw [htr_D, htr_M, htr_sqrtM, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => hdiag_ge i

end PropositionA2

end PauliFierzUV.PaperI
