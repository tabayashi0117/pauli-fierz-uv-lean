import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PauliFierzUV.PaperI.TorusWeights

/-!
# Paper I, Sections 6 & 8 (`prop:configBO`, `thm:blockBO`, `prop:relerr`): Algebraic cores

Paper I is arXiv:2610.34122. This file proves the self-contained algebraic and inequality steps of
Proposition 6.9 (`prop:configBO`), Corollary 6.10 (`thm:blockBO`), and Proposition 8.3
(`prop:relerr`):

1. **Proposition 6.9 (`prop:configBO`) (iii)**:
   - Pointwise capped completion-of-square bound: for `h ≥ 0`, `x ≥ 0`, `u > 0`, `u_b > 0`,
     `h √(x / 2) - 1_{x > 0} h² / (2 u_b) ≤ h² / (8 u) + x min(u, u_b)` (plus the `u = 0`
     extended-real version).
   - Block-sum lower bound: summing `h_Q √(γ m_Q / (2 |Q|))` over a partition yields
     `√(1 - η) κ₀ β ∑_Q √(m_Q |Q|)`.
2. **Corollary 6.10 (`thm:blockBO`)**:
   - Weighted geometric mean bound `min(a, b) ≤ a^(3/7) b^(4/7)` for `a, b ∈ [0, 1]`.
   - Error-sum bound `∑_Q h_Q² / (2 u_b) ≤ (π²/2) ν² e² n_e³ s³ / N_b`.
3. **Proposition 8.3 (`prop:relerr`)**:
   - `K_V` polynomial-logarithmic bound `17 ⌈C₁ (1 + s + log(1 + Υ))⌉⁶ ≤ C_KV (1 + s + log(1 + λ e²))⁶`
     for `Υ = 2 C_w (1 - η) λ e² / s³`.
   - Box side bounds `M ℓ ≤ n_e ≤ 3 M ℓ` for `n_e = 2 s ⌈M ℓ / (2 s)⌉`.
   - Step 3 relative-error assembly converting the `thm:blockBO` + `lem:IMS` lower bound directly
     into the `prop:relerr` relative error inequality.
-/

open Finset Real

namespace PauliFierzUV.PaperI

/-! ### Part 1: Proposition 6.9 (`prop:configBO`) (iii) pointwise and block-sum bounds -/

/-- **Proposition 6.9 (`prop:configBO`) (iii)**, pointwise inequality for `u > 0`:
`h √(x / 2) - 1_{x > 0} h² / (2 u_b) ≤ h² / (8 u) + x min(u, u_b)`. -/
theorem prop_configBO_iii_pointwise {h x u u_b : ℝ}
    (_hh : 0 ≤ h) (hx : 0 ≤ x) (hu : 0 < u) (hub : 0 < u_b) :
    h * √(x / 2) - (if 0 < x then h ^ 2 / (2 * u_b) else 0)
      ≤ h ^ 2 / (8 * u) + x * min u u_b := by
  by_cases hx0 : 0 < x
  · simp only [hx0, ↓reduceIte]
    by_cases hle : u ≤ u_b
    · rw [min_eq_left hle]
      -- Standard AM-GM: `h √(x / 2) ≤ h² / (8 u) + x u`
      set w : ℝ := √(x / 2)
      have hw2 : w ^ 2 = x / 2 := Real.sq_sqrt (by positivity)
      have hx_eq : x = 2 * w ^ 2 := by linarith
      have hsq : 0 ≤ (h - 4 * w * u) ^ 2 / (8 * u) := by positivity
      have hident : (h - 4 * w * u) ^ 2 / (8 * u) = h ^ 2 / (8 * u) + 2 * w ^ 2 * u - h * w := by
        field_simp; ring
      have hpen : 0 ≤ h ^ 2 / (2 * u_b) := by positivity
      rw [hx_eq]
      linarith
    · push Not at hle
      rw [min_eq_right hle.le]
      -- Saturated regime: `h √(x / 2) ≤ x u_b + h² / (2 u_b)` (even with `h² / (8 u_b)`)
      set w : ℝ := √(x / 2)
      have hw2 : w ^ 2 = x / 2 := Real.sq_sqrt (by positivity)
      have hx_eq : x = 2 * w ^ 2 := by linarith
      have hsq : 0 ≤ (h - 4 * w * u_b) ^ 2 / (8 * u_b) := by positivity
      have hident : (h - 4 * w * u_b) ^ 2 / (8 * u_b)
          = h ^ 2 / (8 * u_b) + 2 * w ^ 2 * u_b - h * w := by
        field_simp; ring
      have h1 : h ^ 2 / (8 * u_b) ≤ h ^ 2 / (2 * u_b) :=
        div_le_div_of_nonneg_left (sq_nonneg h) (by positivity) (by linarith)
      have h2 : 0 ≤ h ^ 2 / (8 * u) := by positivity
      rw [hx_eq]
      linarith
  · have hx_eq : x = 0 := le_antisymm (not_lt.1 hx0) hx
    simp only [hx_eq, lt_self_iff_false, ↓reduceIte, zero_div, Real.sqrt_zero, mul_zero,
      sub_zero, zero_mul, add_zero]
    positivity

/-- Extended-real (`EReal`) version of **Proposition 6.9 (`prop:configBO`) (iii)** handling
`u = 0` with the paper's convention `h² / (8 · 0) = +∞` if `h > 0` and `0` if `h = 0`. -/
noncomputable def hardyBlockTermEReal (h u : ℝ) : EReal :=
  if u = 0 then (if h = 0 then (0 : EReal) else ⊤) else ((h ^ 2 / (8 * u) : ℝ) : EReal)

theorem prop_configBO_iii_pointwise_ereal {h x u u_b : ℝ}
    (hh : 0 ≤ h) (hx : 0 ≤ x) (hu : 0 ≤ u) (hub : 0 < u_b) :
    ((h * √(x / 2) - (if 0 < x then h ^ 2 / (2 * u_b) else 0) : ℝ) : EReal)
      ≤ hardyBlockTermEReal h u + ((x * min u u_b : ℝ) : EReal) := by
  unfold hardyBlockTermEReal
  by_cases hu0 : u = 0
  · simp only [hu0, ↓reduceIte]
    by_cases hh0 : h = 0
    · simp only [hh0, ↓reduceIte, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_div, ite_self, sub_zero, zero_add]
      exact EReal.coe_le_coe_iff.mpr (mul_nonneg hx (le_min le_rfl hub.le))
    · simp only [hh0, ↓reduceIte]
      rw [EReal.top_add_coe]
      exact le_top
  · simp only [hu0, ↓reduceIte]
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    exact prop_configBO_iii_pointwise hh hx (lt_of_le_of_ne hu (Ne.symm hu0)) hub

/-- **Proposition 6.9 (`prop:configBO`) (iii)**, block-sum step:
If `h_Q ≥ κ₀ (π / 3) |Q|` for each block `Q ∈ P`, `γ = (1 - η) λ e² / 2`, and
`β = (π / 6) e √λ`, then
`∑_{Q ∈ P} h_Q √(γ (m_Q / |Q|) / 2) ≥ √(1 - η) κ₀ β ∑_{Q ∈ P} √(m_Q |Q|)`. -/
theorem prop_configBO_iii_sum {ι : Type*} (P : Finset ι)
    (h vol m : ι → ℝ) {κ₀ η lam e : ℝ}
    (_hκ : 0 ≤ κ₀) (hη : η ≤ 1) (hlam : 0 ≤ lam) (he : 0 ≤ e)
    (hvol : ∀ Q ∈ P, 0 < vol Q)
    (hm : ∀ Q ∈ P, 0 ≤ m Q)
    (hh : ∀ Q ∈ P, κ₀ * (π / 3) * vol Q ≤ h Q) :
    let γ : ℝ := (1 - η) * lam * e ^ 2 / 2
    let β : ℝ := π / 6 * e * √lam
    √(1 - η) * κ₀ * β * (∑ Q ∈ P, √(m Q * vol Q))
      ≤ ∑ Q ∈ P, h Q * √(γ * (m Q / vol Q) / 2) := by
  intro γ β
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun Q hQ => ?_
  have hvolQ : 0 < vol Q := hvol Q hQ
  have hmQ : 0 ≤ m Q := hm Q hQ
  have h1η : 0 ≤ 1 - η := by linarith
  have hpi := pi_pos
  have hterm : κ₀ * (π / 3) * vol Q * √(γ * (m Q / vol Q) / 2)
      = √(1 - η) * κ₀ * β * √(m Q * vol Q) := by
    have hrad : γ * (m Q / vol Q) / 2
        = ((1 - η) * lam * (e / 2) ^ 2) * (m Q / vol Q) := by
      simp only [γ]; ring
    rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul h1η, Real.sqrt_sq (by positivity)]
    have hvol_rt : vol Q * √(m Q / vol Q) = √(m Q * vol Q) := by
      rw [Real.sqrt_div hmQ, Real.sqrt_mul hmQ]
      have hsq : √(vol Q) ^ 2 = vol Q := Real.sq_sqrt hvolQ.le
      have hne : √(vol Q) ≠ 0 := (Real.sqrt_pos.2 hvolQ).ne'
      field_simp
      rw [hsq]
      ring
    calc κ₀ * (π / 3) * vol Q * (√(1 - η) * √lam * (e / 2) * √(m Q / vol Q))
        = √(1 - η) * κ₀ * (π / 6 * e * √lam) * (vol Q * √(m Q / vol Q)) := by ring
      _ = √(1 - η) * κ₀ * β * √(m Q * vol Q) := by rw [hvol_rt]
  rw [← hterm]
  exact mul_le_mul_of_nonneg_right (hh Q hQ) (Real.sqrt_nonneg _)

/-! ### Part 2: Corollary 6.10 (`thm:blockBO`) scaling and error sum -/

/-- Weighted geometric mean inequality `min a b ≤ a^(3/7) b^(4/7)` for `a, b ≥ 0`
(Corollary `thm:blockBO`). -/
theorem min_le_rpow_three_four_sevenths {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b ≤ a ^ (3 / 7 : ℝ) * b ^ (4 / 7 : ℝ) := by
  set m : ℝ := min a b
  have hm : 0 ≤ m := le_min ha hb
  have hma : m ≤ a := min_le_left a b
  have hmb : m ≤ b := min_le_right a b
  have h1 : m ^ (3 / 7 : ℝ) ≤ a ^ (3 / 7 : ℝ) := Real.rpow_le_rpow hm hma (by norm_num)
  have h2 : m ^ (4 / 7 : ℝ) ≤ b ^ (4 / 7 : ℝ) := Real.rpow_le_rpow hm hmb (by norm_num)
  by_cases hm0 : m = 0
  · rw [hm0]; positivity
  · have hm_pos : 0 < m := lt_of_le_of_ne hm (Ne.symm hm0)
    have hprod : m = m ^ (3 / 7 : ℝ) * m ^ (4 / 7 : ℝ) := by
      rw [← Real.rpow_add hm_pos]; norm_num
    rw [hprod]
    exact mul_le_mul h1 h2 (Real.rpow_nonneg hm _) (Real.rpow_nonneg ha _)

/-- Corollary 6.10 (`thm:blockBO`) scaling bound: for `a, b ∈ [0, 1]` and `F0 ≥ 0`,
`min a b * F0 ≤ a^(3/7) * b^(4/7) * F0`. -/
theorem blockBO_scaling_ge_min {a b F0 : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hF : 0 ≤ F0) :
    min a b * F0 ≤ a ^ (3 / 7 : ℝ) * b ^ (4 / 7 : ℝ) * F0 :=
  mul_le_mul_of_nonneg_right (min_le_rpow_three_four_sevenths ha hb) hF

/-- Corollary 6.10 (`thm:blockBO`) block error sum bound:
if `#P ≤ (n_e / s)³`, `0 ≤ h_Q ≤ π s³`, and `u_b = N_b / (ν² e²)`, then
`∑_{Q ∈ P} h_Q² / (2 u_b) ≤ (π² / 2) (ν² e² n_e³ s³ / N_b)`. -/
theorem blockBO_error_sum_le {ι : Type*} (P : Finset ι) (h : ι → ℝ)
    {n_e s ν e N_b : ℝ}
    (hs : 0 < s) (hν : 0 < ν) (he : 0 < e) (hNb : 0 < N_b)
    (hcard : (P.card : ℝ) ≤ (n_e / s) ^ 3)
    (hh_nn : ∀ Q ∈ P, 0 ≤ h Q)
    (hh_le : ∀ Q ∈ P, h Q ≤ π * s ^ 3) :
    let u_b : ℝ := N_b / (ν ^ 2 * e ^ 2)
    ∑ Q ∈ P, h Q ^ 2 / (2 * u_b) ≤ π ^ 2 / 2 * (ν ^ 2 * e ^ 2 * n_e ^ 3 * s ^ 3 / N_b) := by
  intro u_b
  have hub_pos : 0 < u_b := by simp only [u_b]; positivity
  have hterm : ∀ Q ∈ P, h Q ^ 2 / (2 * u_b) ≤ (π * s ^ 3) ^ 2 / (2 * u_b) := fun Q hQ =>
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (hh_nn Q hQ) (hh_le Q hQ) 2) (by positivity)
  calc ∑ Q ∈ P, h Q ^ 2 / (2 * u_b)
      ≤ ∑ _Q ∈ P, ((π * s ^ 3) ^ 2 / (2 * u_b)) := Finset.sum_le_sum hterm
    _ = (P.card : ℝ) * ((π * s ^ 3) ^ 2 / (2 * u_b)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n_e / s) ^ 3 * ((π * s ^ 3) ^ 2 / (2 * u_b)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = π ^ 2 / 2 * (ν ^ 2 * e ^ 2 * n_e ^ 3 * s ^ 3 / N_b) := by
        simp only [u_b]; field_simp

/-! ### Part 3: Proposition 8.3 (`prop:relerr`) parameter & relative-error algebra -/

/-- Uniform bound on `K_V := 17 ⌈C₁ (1 + s + log(1 + Υ))⌉₊⁶` in terms of
`(1 + s + log(1 + λ e²))⁶` when `Υ = 2 C_w (1 - η) λ e² / s³` (`prop:configBO`, `prop:relerr`). -/
theorem prop_configBO_KV_bound {C1 : ℝ} (hC1 : 2 ≤ C1) :
    let C_KV : ℝ := 17 * (C1 * (1 + Real.log (1 + 2 * Cw)) + 1) ^ 6
    0 < C_KV ∧ ∀ (s η lam e : ℝ), 1 ≤ s → 0 < η → η < 1 → 0 < lam → 0 < e →
      let Υ : ℝ := 2 * Cw * (1 - η) * lam * e ^ 2 / s ^ 3
      let D : ℕ := Nat.ceil (C1 * (1 + s + Real.log (1 + Υ)))
      17 * (D : ℝ) ^ 6 ≤ C_KV * (1 + s + Real.log (1 + lam * e ^ 2)) ^ 6 := by
  intro C_KV
  have hCw : (0 : ℝ) < Cw := by norm_num [Cw]
  have hlogCw : 0 ≤ Real.log (1 + 2 * Cw) := Real.log_nonneg (by linarith)
  refine ⟨by positivity, ?_⟩
  intro s η lam e hs hη0 hη1 hlam he Υ D
  have h1η : 0 ≤ 1 - η := by linarith
  have hle2 : lam * e ^ 2 > 0 := by positivity
  have hΥ_nn : 0 ≤ Υ := by simp only [Υ]; positivity
  have hΥ_le : 1 + Υ ≤ (1 + 2 * Cw) * (1 + lam * e ^ 2) := by
    have hs3 : (1 : ℝ) ≤ s ^ 3 := one_le_pow₀ hs
    have h1 : Υ ≤ 2 * Cw * lam * e ^ 2 := by
      simp only [Υ]
      have hnum : 2 * Cw * (1 - η) * lam * e ^ 2 ≤ 2 * Cw * lam * e ^ 2 := by
        have hpos : 0 ≤ 2 * Cw * lam * e ^ 2 := by positivity
        nlinarith
      exact le_trans (div_le_self (by positivity) hs3) hnum
    nlinarith
  have hlogΥ : Real.log (1 + Υ) ≤ Real.log (1 + 2 * Cw) + Real.log (1 + lam * e ^ 2) := by
    calc Real.log (1 + Υ)
        ≤ Real.log ((1 + 2 * Cw) * (1 + lam * e ^ 2)) :=
          Real.log_le_log (by linarith) hΥ_le
      _ = Real.log (1 + 2 * Cw) + Real.log (1 + lam * e ^ 2) :=
          Real.log_mul (by linarith) (by linarith)
  have harg_nn : 0 ≤ C1 * (1 + s + Real.log (1 + Υ)) := by
    have : 0 ≤ Real.log (1 + Υ) := Real.log_nonneg (by linarith)
    positivity
  have hD_le : (D : ℝ) ≤ (C1 * (1 + Real.log (1 + 2 * Cw)) + 1)
      * (1 + s + Real.log (1 + lam * e ^ 2)) := by
    have hceil : (D : ℝ) < C1 * (1 + s + Real.log (1 + Υ)) + 1 := Nat.ceil_lt_add_one harg_nn
    have hlog_nn : 0 ≤ Real.log (1 + lam * e ^ 2) := Real.log_nonneg (by linarith)
    have hge1 : (1 : ℝ) ≤ 1 + s + Real.log (1 + lam * e ^ 2) := by linarith
    have hstep1 : C1 * (1 + s + Real.log (1 + Υ))
        ≤ C1 * (1 + Real.log (1 + 2 * Cw)) * (1 + s + Real.log (1 + lam * e ^ 2)) := by
      have hsum : 1 + s + Real.log (1 + Υ)
          ≤ (1 + Real.log (1 + 2 * Cw)) * (1 + s + Real.log (1 + lam * e ^ 2)) := by
        nlinarith
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum (by linarith)
    nlinarith
  have hpow6 : (D : ℝ) ^ 6
      ≤ (C1 * (1 + Real.log (1 + 2 * Cw)) + 1) ^ 6 * (1 + s + Real.log (1 + lam * e ^ 2)) ^ 6 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg D) hD_le 6
  calc 17 * (D : ℝ) ^ 6
      ≤ 17 * ((C1 * (1 + Real.log (1 + 2 * Cw)) + 1) ^ 6
          * (1 + s + Real.log (1 + lam * e ^ 2)) ^ 6) :=
        mul_le_mul_of_nonneg_left hpow6 (by norm_num)
    _ = C_KV * (1 + s + Real.log (1 + lam * e ^ 2)) ^ 6 := by simp only [C_KV]; ring

/-- **Proposition 8.3 (`prop:relerr`) box side bounds**:
for `M ≥ 1`, `ℓ > 0`, `s ≥ 1` with `s ≤ M ℓ`, `n_e := 2 s ⌈M ℓ / (2 s)⌉₊` satisfies
`M ℓ ≤ n_e ≤ 3 M ℓ`. -/
theorem prop_relerr_ne_bounds {M ell : ℝ} {s : ℕ}
    (hs : 1 ≤ s) (hM : 1 ≤ M) (hell : 0 < ell) (hsM : (s : ℝ) ≤ M * ell) :
    let n_e : ℕ := 2 * s * Nat.ceil (M * ell / (2 * (s : ℝ)))
    M * ell ≤ (n_e : ℝ) ∧ (n_e : ℝ) ≤ 3 * M * ell := by
  intro n_e
  have hspos : (0 : ℝ) < (s : ℝ) := by positivity
  have harg_nn : 0 ≤ M * ell / (2 * (s : ℝ)) := by positivity
  have hcast : (n_e : ℝ) = 2 * (s : ℝ) * (Nat.ceil (M * ell / (2 * (s : ℝ))) : ℝ) := by
    simp only [n_e, Nat.cast_mul, Nat.cast_ofNat]
  rw [hcast]
  constructor
  · have hle := Nat.le_ceil (M * ell / (2 * (s : ℝ)))
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * (s : ℝ))
    rwa [mul_div_cancel₀ _ (by positivity)] at hmul
  · have hlt := Nat.ceil_lt_add_one harg_nn
    have hmul := mul_le_mul_of_nonneg_left hlt.le (by positivity : (0 : ℝ) ≤ 2 * (s : ℝ))
    have hEq : 2 * (s : ℝ) * (M * ell / (2 * (s : ℝ)) + 1) = M * ell + 2 * (s : ℝ) := by
      field_simp
    rw [hEq] at hmul
    linarith

/-- **Proposition 8.3 (`prop:relerr`) Step 3 relative-error assembly**:
Converts the combined `lem:IMS` + `thm:periodization(a)` + `thm:blockBO` lower bound directly into
the relative error inequality of Proposition 8.3 (`sec8_proof.tex:69`). -/
theorem prop_relerr_step3_algebra
    {E0 e ell M n_e C_h C_D c_F c' η K_V : ℝ} {s ν : ℕ}
    (he : 0 < e) (hell : 0 < ell) (hM : 1 ≤ M)
    (hs : 1 ≤ s) (hν : 1 ≤ ν)
    (hη0 : 0 < η) (hη1 : η < 1)
    (hCh : 0 ≤ C_h) (hCD : 0 ≤ C_D) (hcF : 0 < c_F) (hc' : 0 < c') (hKV : 0 < K_V)
    (hne_lo : M * ell ≤ n_e) (hne_hi : n_e ≤ 3 * M * ell)
    (hsmall : ((ν : ℝ) ^ 2)⁻¹ + η + C_h * Real.log (2 + (s : ℝ)) / (s : ℝ) ≤ 1)
    (hbound :
      let lam : ℝ := e ^ 2 * ell ^ 7
      let F_lam : ℝ := c_F * e ^ 2 * ell ^ 5
      let N_b : ℝ := c' * η * (s : ℝ) / K_V
      let κ_s : ℝ := √(1 - η) * max 0 (1 - C_h * Real.log (2 + (s : ℝ)) / (s : ℝ))
      min (1 - ((ν : ℝ) ^ 2)⁻¹) κ_s * F_lam
        - (3 * √3 * π / 2 + C_D) * n_e ^ 3
        - π ^ 2 / 2 * ((ν : ℝ) ^ 2 * e ^ 2 * n_e ^ 3 * (s : ℝ) ^ 3 / N_b)
        - 3 * π ^ 2 * lam / n_e ^ 2 ≤ E0) :
    let F_lam : ℝ := c_F * e ^ 2 * ell ^ 5
    let Ξ : ℝ := e ^ 2 * ell ^ 2
    let C_err : ℝ := max (3 * π ^ 2 / c_F)
      (max (27 * (3 * √3 * π / 2 + C_D) / c_F) (27 * π ^ 2 / (2 * c_F * c')))
    1 - E0 / F_lam
      ≤ ((ν : ℝ) ^ 2)⁻¹ + η + C_h * Real.log (2 + (s : ℝ)) / (s : ℝ)
        + C_err * (M ^ 3 / Ξ + 1 / M ^ 2
            + (ν : ℝ) ^ 2 * M ^ 3 * (s : ℝ) ^ 2 * K_V / (η * ell ^ 2)) := by
  intro F_lam Ξ C_err
  set lam : ℝ := e ^ 2 * ell ^ 7
  set N_b : ℝ := c' * η * (s : ℝ) / K_V
  set err_s : ℝ := C_h * Real.log (2 + (s : ℝ)) / (s : ℝ)
  set κ_s : ℝ := √(1 - η) * max 0 (1 - err_s)
  have hpi := pi_pos
  have hF_pos : 0 < F_lam := by simp only [F_lam]; positivity
  have hΞ_pos : 0 < Ξ := by simp only [Ξ]; positivity
  have hne_pos : 0 < n_e := lt_of_lt_of_le (by positivity) hne_lo
  have hNb_pos : 0 < N_b := by simp only [N_b]; positivity
  have herr_nn : 0 ≤ err_s := by
    have hlog : 0 ≤ Real.log (2 + (s : ℝ)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) s])
    simp only [err_s]; positivity
  -- 1. Leading coefficient lower bound: `min (1 - ν⁻²) κ_s ≥ 1 - ν⁻² - η - err_s`
  have hlead : 1 - (((ν : ℝ) ^ 2)⁻¹ + η + err_s) ≤ min (1 - ((ν : ℝ) ^ 2)⁻¹) κ_s := by
    apply le_min
    · linarith
    · have h1η_nn : 0 ≤ 1 - η := by linarith
      have h1η_le1 : 1 - η ≤ 1 := by linarith
      have hsqrt_ge : 1 - η ≤ √(1 - η) := by
        have hsq : (1 - η) ^ 2 ≤ 1 - η := by nlinarith
        have h1 := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq h1η_nn] at h1
      have herr_le1 : err_s ≤ 1 := by
        have : 0 ≤ ((ν : ℝ) ^ 2)⁻¹ := by positivity
        linarith
      have hmax_eq : max (0 : ℝ) (1 - err_s) = 1 - err_s := max_eq_right (by linarith)
      have hκ_ge : (1 - η) * (1 - err_s) ≤ κ_s := by
        simp only [κ_s, hmax_eq]
        exact mul_le_mul_of_nonneg_right hsqrt_ge (by linarith)
      have hprod : 1 - η - err_s ≤ (1 - η) * (1 - err_s) := by nlinarith
      have hν_nn : 0 ≤ ((ν : ℝ) ^ 2)⁻¹ := by positivity
      linarith
  -- 2. Three relative error terms (`sec8_proof.tex:89-90`)
  have hterm_ims : 3 * π ^ 2 * lam / n_e ^ 2 / F_lam ≤ (3 * π ^ 2 / c_F) * (1 / M ^ 2) := by
    have hsq : (M * ell) ^ 2 ≤ n_e ^ 2 := pow_le_pow_left₀ (by positivity) hne_lo 2
    have h1 : 3 * π ^ 2 * lam / n_e ^ 2 ≤ 3 * π ^ 2 * lam / (M * ell) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
    have h2 : 3 * π ^ 2 * lam / n_e ^ 2 / F_lam ≤ 3 * π ^ 2 * lam / (M * ell) ^ 2 / F_lam :=
      div_le_div_of_nonneg_right h1 hF_pos.le
    have hEq : 3 * π ^ 2 * lam / (M * ell) ^ 2 / F_lam = (3 * π ^ 2 / c_F) * (1 / M ^ 2) := by
      simp only [lam, F_lam]; field_simp
    exact hEq ▸ h2
  have hterm_vol : (3 * √3 * π / 2 + C_D) * n_e ^ 3 / F_lam
      ≤ (27 * (3 * √3 * π / 2 + C_D) / c_F) * (M ^ 3 / Ξ) := by
    have hcube : n_e ^ 3 ≤ (3 * M * ell) ^ 3 := pow_le_pow_left₀ hne_pos.le hne_hi 3
    have h1 : (3 * √3 * π / 2 + C_D) * n_e ^ 3 / F_lam
        ≤ (3 * √3 * π / 2 + C_D) * (3 * M * ell) ^ 3 / F_lam :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcube (by positivity)) hF_pos.le
    have hEq : (3 * √3 * π / 2 + C_D) * (3 * M * ell) ^ 3 / F_lam
        = (27 * (3 * √3 * π / 2 + C_D) / c_F) * (M ^ 3 / Ξ) := by
      simp only [F_lam, Ξ]; field_simp; ring
    exact hEq ▸ h1
  have hterm_sat : π ^ 2 / 2 * ((ν : ℝ) ^ 2 * e ^ 2 * n_e ^ 3 * (s : ℝ) ^ 3 / N_b) / F_lam
      ≤ (27 * π ^ 2 / (2 * c_F * c'))
        * ((ν : ℝ) ^ 2 * M ^ 3 * (s : ℝ) ^ 2 * K_V / (η * ell ^ 2)) := by
    have hcube : n_e ^ 3 ≤ (3 * M * ell) ^ 3 := pow_le_pow_left₀ hne_pos.le hne_hi 3
    have h1 : π ^ 2 / 2 * ((ν : ℝ) ^ 2 * e ^ 2 * n_e ^ 3 * (s : ℝ) ^ 3 / N_b) / F_lam
        ≤ π ^ 2 / 2 * ((ν : ℝ) ^ 2 * e ^ 2 * (3 * M * ell) ^ 3 * (s : ℝ) ^ 3 / N_b) / F_lam := by
      apply div_le_div_of_nonneg_right _ hF_pos.le
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_right _ hNb_pos.le
      have : (ν : ℝ) ^ 2 * e ^ 2 * n_e ^ 3 * (s : ℝ) ^ 3
          = ((ν : ℝ) ^ 2 * e ^ 2 * (s : ℝ) ^ 3) * n_e ^ 3 := by ring
      have h2 : (ν : ℝ) ^ 2 * e ^ 2 * (3 * M * ell) ^ 3 * (s : ℝ) ^ 3
          = ((ν : ℝ) ^ 2 * e ^ 2 * (s : ℝ) ^ 3) * (3 * M * ell) ^ 3 := by ring
      rw [this, h2]
      exact mul_le_mul_of_nonneg_left hcube (by positivity)
    have hEq : π ^ 2 / 2 * ((ν : ℝ) ^ 2 * e ^ 2 * (3 * M * ell) ^ 3 * (s : ℝ) ^ 3 / N_b) / F_lam
        = (27 * π ^ 2 / (2 * c_F * c'))
          * ((ν : ℝ) ^ 2 * M ^ 3 * (s : ℝ) ^ 2 * K_V / (η * ell ^ 2)) := by
      simp only [F_lam, N_b]; field_simp; ring
    exact hEq ▸ h1
  -- 3. Divide `hbound` by `F_lam` and assemble
  have hdiv : min (1 - ((ν : ℝ) ^ 2)⁻¹) κ_s
      - (3 * √3 * π / 2 + C_D) * n_e ^ 3 / F_lam
      - π ^ 2 / 2 * ((ν : ℝ) ^ 2 * e ^ 2 * n_e ^ 3 * (s : ℝ) ^ 3 / N_b) / F_lam
      - 3 * π ^ 2 * lam / n_e ^ 2 / F_lam ≤ E0 / F_lam := by
    have h1 := div_le_div_of_nonneg_right hbound hF_pos.le
    have hEq : (min (1 - ((ν : ℝ) ^ 2)⁻¹) κ_s * F_lam
          - (3 * √3 * π / 2 + C_D) * n_e ^ 3
          - π ^ 2 / 2 * ((ν : ℝ) ^ 2 * e ^ 2 * n_e ^ 3 * (s : ℝ) ^ 3 / N_b)
          - 3 * π ^ 2 * lam / n_e ^ 2) / F_lam
        = min (1 - ((ν : ℝ) ^ 2)⁻¹) κ_s
          - (3 * √3 * π / 2 + C_D) * n_e ^ 3 / F_lam
          - π ^ 2 / 2 * ((ν : ℝ) ^ 2 * e ^ 2 * n_e ^ 3 * (s : ℝ) ^ 3 / N_b) / F_lam
          - 3 * π ^ 2 * lam / n_e ^ 2 / F_lam := by
      field_simp
    rwa [hEq] at h1
  have hC1 : 3 * π ^ 2 / c_F ≤ C_err := le_max_left _ _
  have hC2 : 27 * (3 * √3 * π / 2 + C_D) / c_F ≤ C_err :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hC3 : 27 * π ^ 2 / (2 * c_F * c') ≤ C_err :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have he1 : (3 * π ^ 2 / c_F) * (1 / M ^ 2) ≤ C_err * (1 / M ^ 2) :=
    mul_le_mul_of_nonneg_right hC1 (by positivity)
  have he2 : (27 * (3 * √3 * π / 2 + C_D) / c_F) * (M ^ 3 / Ξ) ≤ C_err * (M ^ 3 / Ξ) :=
    mul_le_mul_of_nonneg_right hC2 (by positivity)
  have he3 : (27 * π ^ 2 / (2 * c_F * c'))
      * ((ν : ℝ) ^ 2 * M ^ 3 * (s : ℝ) ^ 2 * K_V / (η * ell ^ 2))
      ≤ C_err * ((ν : ℝ) ^ 2 * M ^ 3 * (s : ℝ) ^ 2 * K_V / (η * ell ^ 2)) :=
    mul_le_mul_of_nonneg_right hC3 (by positivity)
  linarith

end PauliFierzUV.PaperI
