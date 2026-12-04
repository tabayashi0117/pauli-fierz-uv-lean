import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import PauliFierzUV.PaperI.TorusWeights
import PauliFierzUV.PaperI.AgmonLattice

/-!
# Paper I, Section 7 (`thm:sup`, `thm:neumann`): Non-concentration algebra & periodic image sum

Paper I is arXiv:2610.34122. This file proves the self-contained algebraic, exponential, and
periodic image-sum ingredients of Theorem 7.3 (`thm:sup`) and Theorem 7.1 (`thm:neumann`):

1. **Step (o) of Theorem 7.3 (`eq:Dcond`)**:
   - Polynomial inverse constants `d_n = (n+1)³`, `τ_n = 2√3 n²(n+1)`, `γ_n = 2(τ_n + 8 d_n²)`,
     and `Γ_D = 2(2√3 D³ + 8 D⁶)` satisfy `γ_{D-1} ≤ Γ_D ≤ 17 D⁶` and
     `2 (1 + Γ_D / (√2 π)) ≤ 2 Γ_D + 2 ≤ 48 D⁶` for all `D ≥ 2`.
   - Existence of an absolute constant `C₁ ≥ 2` such that every integer
     `D ≥ C₁ (1 + s + log (1 + Υ))` satisfies the threshold inequality `(eq:Dcond)`.
2. **Step (i) of Theorem 7.3 (Periodic image sum)**:
   - For `W(y) := (1 + |y - c|)⁻⁸`, `1 ≤ s ≤ L`, and every `y` in the fundamental domain
     `c + [-L/2, L/2]³`, the periodic image sum `∑'_{m ∈ ℤ³} W(y + m L)` is summable and bounded
     by `C_im * w_Q(y)` with an explicit absolute constant `C_im` independent of `L, s, c, y`.
3. **Step (v) of Theorem 7.3 (Assembly)**:
   - From `(eq:Dcond)`, `u'_Q ≤ (s²/(2π²)) ‖ϖ‖²`, the Taylor error bound, triangle inequality,
     and the inverse inequality `(H)`, we deduce `‖ϖ‖ ≤ (34 D⁶ / s) √u'_Q`.
4. **Theorem 7.1 (`thm:neumann`) algebraic bridge**:
   - Combining `‖curl B‖ ≤ (34 D_Υ⁶ / s) √u'_Q` with Proposition 7.9 (`prop:floor`) yields
     `E₀^N(Q; ν e B) ≥ ν² (1 - η) e² min(u'_Q, u_b) / |Q|`.
-/

open Finset Real

namespace PauliFierzUV.PaperI

/-! ### Part 1: Step (o) constants and threshold condition (`eq:Dcond`) -/

/-- `d_n = (n + 1)³` from Theorem `thm:sup` Step (iv). -/
def nonConcDn (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) ^ 3

/-- `τ_n = 2 √3 n² (n + 1)` from Theorem `thm:sup` Step (iv). -/
noncomputable def nonConcTaun (n : ℕ) : ℝ :=
  2 * √3 * (n : ℝ) ^ 2 * ((n : ℝ) + 1)

/-- `γ_n = 2 (τ_n + 8 d_n²)` from Theorem `thm:sup` Step (iv). -/
noncomputable def nonConcGamman (n : ℕ) : ℝ :=
  2 * (nonConcTaun n + 8 * nonConcDn n ^ 2)

/-- `Γ_D = 2 (2 √3 D³ + 8 D⁶)` from Theorem `thm:sup` Step (o). -/
noncomputable def nonConcGammaD (D : ℕ) : ℝ :=
  2 * (2 * √3 * (D : ℝ) ^ 3 + 8 * (D : ℝ) ^ 6)

lemma nonConcGamman_pos (n : ℕ) : 0 < nonConcGamman n := by
  unfold nonConcGamman nonConcTaun nonConcDn
  positivity

lemma nonConcGammaD_pos {D : ℕ} (hD : 1 ≤ D) : 0 < nonConcGammaD D := by
  unfold nonConcGammaD
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  positivity

/-- For `D ≥ 2`, `Γ_D ≤ 17 D⁶` (Theorem `thm:sup` Step (o)). -/
theorem nonConcGammaD_le {D : ℕ} (hD : 2 ≤ D) :
    nonConcGammaD D ≤ 17 * (D : ℝ) ^ 6 := by
  unfold nonConcGammaD
  have hD2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hsqrt3 : √3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hD3 : (8 : ℝ) ≤ (D : ℝ) ^ 3 := by
    have hpow : (2 : ℝ) ^ 3 ≤ (D : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hD2 3
    linarith [show (2 : ℝ) ^ 3 = 8 by norm_num]
  have hterm : 4 * √3 * (D : ℝ) ^ 3 ≤ (D : ℝ) ^ 6 := by
    have h1 : 4 * √3 ≤ 8 := by linarith
    have h2 : 4 * √3 * (D : ℝ) ^ 3 ≤ 8 * (D : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    nlinarith
  linarith

/-- For `D ≥ 1`, `γ_{D-1} ≤ Γ_D` (Theorem `thm:sup` Step (v)). -/
theorem nonConcGamman_pred_le_GammaD {D : ℕ} (hD : 1 ≤ D) :
    nonConcGamman (D - 1) ≤ nonConcGammaD D := by
  unfold nonConcGamman nonConcTaun nonConcDn nonConcGammaD
  have hcast : ((D - 1 : ℕ) : ℝ) + 1 = (D : ℝ) := by
    rw [Nat.cast_sub hD, Nat.cast_one]; ring
  rw [hcast]
  have hpred_le : ((D - 1 : ℕ) : ℝ) ≤ (D : ℝ) := by
    rw [Nat.cast_sub hD, Nat.cast_one]; linarith
  have hsq : ((D - 1 : ℕ) : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hpred_le 2
  have hmul : 2 * √3 * ((D - 1 : ℕ) : ℝ) ^ 2 * (D : ℝ) ≤ 2 * √3 * (D : ℝ) ^ 3 := by
    have : 2 * √3 * (D : ℝ) ^ 3 = 2 * √3 * (D : ℝ) ^ 2 * (D : ℝ) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)
  have hpow6 : ((D : ℝ) ^ 3) ^ 2 = (D : ℝ) ^ 6 := by ring
  rw [hpow6]
  linarith

/-- For `D ≥ 2`, `2 (1 + Γ_D / (√2 π)) ≤ 2 Γ_D + 2 ≤ 48 D⁶` (Theorem `thm:sup` Step (v)). -/
theorem nonConc_48D6_ge {D : ℕ} (hD : 2 ≤ D) :
    2 * (1 + nonConcGammaD D / (√2 * π)) ≤ 48 * (D : ℝ) ^ 6 := by
  have hG := nonConcGammaD_le hD
  have hGpos := nonConcGammaD_pos (by omega : 1 ≤ D)
  have hD2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hD6 : (64 : ℝ) ≤ (D : ℝ) ^ 6 := by
    have : (2 : ℝ) ^ 6 ≤ (D : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) hD2 6
    linarith [show (2 : ℝ) ^ 6 = 64 by norm_num]
  have hsqrt2 : (1 : ℝ) ≤ √2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hpi : (3 : ℝ) < π := pi_gt_three
  have hden : (1 : ℝ) ≤ √2 * π := by nlinarith
  have hdiv : nonConcGammaD D / (√2 * π) ≤ nonConcGammaD D :=
    div_le_self hGpos.le hden
  linarith

/-- **Theorem 7.3 (`thm:sup`) Step (o), `(eq:Dcond)`**: For any `A₀ > 0`, there is a constant
`C₁ ≥ 2` such that every integer `D ≥ C₁ (1 + s + log (1 + Υ))` satisfies
`2^D ≥ A₀ D⁶ (D + 2)² s^(5/2) (1 + √3 s)^10 exp(2 π √3 s) √Υ` for all `s ≥ 1` and `Υ ≥ 0`. -/
theorem exists_nonConc_C1 {A0 : ℝ} (hA0 : 0 < A0) :
    ∃ C1 : ℝ, 2 ≤ C1 ∧
      ∀ (s Υ : ℝ), 1 ≤ s → 0 ≤ Υ → ∀ D : ℕ,
        C1 * (1 + s + Real.log (1 + Υ)) ≤ (D : ℝ) →
        A0 * (D : ℝ) ^ 6 * ((D : ℝ) + 2) ^ 2 * s ^ (5 / 2 : ℝ) * (1 + √3 * s) ^ 10
          * Real.exp (2 * π * √3 * s) * √Υ ≤ (2 : ℝ) ^ D := by
  set L2 : ℝ := Real.log 2
  have hL2 : 0 < L2 := Real.log_pos (by norm_num)
  set K_D : ℝ := 4 * (Nat.factorial 8 : ℝ) * (2 / L2) ^ 8
  set K_s : ℝ := (3 : ℝ) ^ 10 * (Nat.factorial 13 : ℝ)
  have hKD : 0 < K_D := by positivity
  have hKs : 0 < K_s := by positivity
  set M : ℝ := A0 * K_D * K_s
  have hM : 0 < M := by positivity
  set c0 : ℝ := max 0 (Real.log M)
  set B : ℝ := max c0 (max (2 * π * √3 + 1) (1 / 2))
  set C1 : ℝ := max 2 (2 * B / L2)
  refine ⟨C1, le_max_left _ _, ?_⟩
  intro s Υ hs hΥ D hD_ge
  have hlog_nn : 0 ≤ Real.log (1 + Υ) := Real.log_nonneg (by linarith)
  have hD_ge2 : (2 : ℝ) ≤ (D : ℝ) := by
    have hC1 : (2 : ℝ) ≤ C1 := le_max_left _ _
    have hsum : (2 : ℝ) ≤ 1 + s + Real.log (1 + Υ) := by linarith
    nlinarith
  have hD_nn : (0 : ℝ) ≤ (D : ℝ) := by linarith
  -- 1. Polynomial bound `D⁶ (D + 2)² ≤ K_D exp(D L2 / 2)`
  have hpolyD : (D : ℝ) ^ 6 * ((D : ℝ) + 2) ^ 2 ≤ K_D * Real.exp ((D : ℝ) * L2 / 2) := by
    have h1 : (D : ℝ) ^ 6 * ((D : ℝ) + 2) ^ 2 ≤ 4 * (D : ℝ) ^ 8 := by
      have hsq : ((D : ℝ) + 2) ^ 2 ≤ (2 * (D : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ (D : ℝ) ^ 6)
      linarith [show (D : ℝ) ^ 6 * (2 * (D : ℝ)) ^ 2 = 4 * (D : ℝ) ^ 8 by ring]
    have hexp8 : ((D : ℝ) * L2 / 2) ^ 8 / (Nat.factorial 8 : ℝ)
        ≤ Real.exp ((D : ℝ) * L2 / 2) :=
      Real.pow_div_factorial_le_exp ((D : ℝ) * L2 / 2) (by positivity) 8
    have hfac8 : (0 : ℝ) < (Nat.factorial 8 : ℝ) := by positivity
    have h2 : 4 * (D : ℝ) ^ 8 ≤ K_D * Real.exp ((D : ℝ) * L2 / 2) := by
      have hEq : 4 * (D : ℝ) ^ 8 = K_D * (((D : ℝ) * L2 / 2) ^ 8 / (Nat.factorial 8 : ℝ)) := by
        simp only [K_D]
        field_simp
      rw [hEq]
      exact mul_le_mul_of_nonneg_left hexp8 hKD.le
    exact le_trans h1 h2
  -- 2. Polynomial bound `s^(5/2) (1 + √3 s)^10 ≤ K_s exp(s)`
  have hpolyS : s ^ (5 / 2 : ℝ) * (1 + √3 * s) ^ 10 ≤ K_s * Real.exp s := by
    have hs3 : s ^ (5 / 2 : ℝ) ≤ s ^ (3 : ℕ) := by
      calc s ^ (5 / 2 : ℝ) ≤ s ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
        _ = s ^ (3 : ℕ) := Real.rpow_natCast s 3
    have hsqrt3 : √3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h10 : (1 + √3 * s) ^ 10 ≤ (3 * s) ^ 10 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 10
    have hprod : s ^ (5 / 2 : ℝ) * (1 + √3 * s) ^ 10 ≤ (3 : ℝ) ^ 10 * s ^ 13 := by
      calc s ^ (5 / 2 : ℝ) * (1 + √3 * s) ^ 10
          ≤ s ^ (3 : ℕ) * (3 * s) ^ 10 := mul_le_mul hs3 h10 (by positivity) (by positivity)
        _ = (3 : ℝ) ^ 10 * s ^ 13 := by ring
    have hexp13 : s ^ 13 / (Nat.factorial 13 : ℝ) ≤ Real.exp s :=
      Real.pow_div_factorial_le_exp s (by linarith) 13
    have hfac13 : (0 : ℝ) < (Nat.factorial 13 : ℝ) := by positivity
    have h2 : (3 : ℝ) ^ 10 * s ^ 13 ≤ K_s * Real.exp s := by
      have hEq : (3 : ℝ) ^ 10 * s ^ 13 = K_s * (s ^ 13 / (Nat.factorial 13 : ℝ)) := by
        simp only [K_s]; field_simp
      rw [hEq]
      exact mul_le_mul_of_nonneg_left hexp13 hKs.le
    exact le_trans hprod h2
  -- 3. `√Υ ≤ exp((1/2) log(1 + Υ))`
  have hsqrtΥ : √Υ ≤ Real.exp ((1 / 2 : ℝ) * Real.log (1 + Υ)) := by
    have hpos : 0 < 1 + Υ := by linarith
    have h1 : √Υ ≤ √(1 + Υ) := Real.sqrt_le_sqrt (by linarith)
    have h2 : √(1 + Υ) = Real.exp ((1 / 2 : ℝ) * Real.log (1 + Υ)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos]; ring_nf
    exact h2 ▸ h1
  -- 4. Combine all factors and compare exponents
  have hM_le : M ≤ Real.exp c0 := by
    calc M = Real.exp (Real.log M) := (Real.exp_log hM).symm
      _ ≤ Real.exp c0 := Real.exp_le_exp.mpr (le_max_right _ _)
  have hB_le : B ≤ C1 * L2 / 2 := by
    have h1 : 2 * B / L2 ≤ C1 := le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hL2.le
    rw [div_mul_cancel₀ _ hL2.ne'] at h2
    linarith
  have hexp_arg : c0 + (D : ℝ) * L2 / 2 + s + 2 * π * √3 * s + (1 / 2 : ℝ) * Real.log (1 + Υ)
      ≤ (D : ℝ) * L2 := by
    have hc0B : c0 ≤ B := le_max_left _ _
    have hsB : 2 * π * √3 + 1 ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
    have hhalfB : (1 / 2 : ℝ) ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
    have h1 : c0 + (2 * π * √3 + 1) * s + (1 / 2 : ℝ) * Real.log (1 + Υ)
        ≤ B * (1 + s + Real.log (1 + Υ)) := by
      have hterm1 : (2 * π * √3 + 1) * s ≤ B * s := mul_le_mul_of_nonneg_right hsB (by linarith)
      have hterm2 : (1 / 2 : ℝ) * Real.log (1 + Υ) ≤ B * Real.log (1 + Υ) :=
        mul_le_mul_of_nonneg_right hhalfB hlog_nn
      linarith
    have h2 : B * (1 + s + Real.log (1 + Υ)) ≤ (D : ℝ) * L2 / 2 := by
      calc B * (1 + s + Real.log (1 + Υ))
          ≤ (C1 * L2 / 2) * (1 + s + Real.log (1 + Υ)) :=
            mul_le_mul_of_nonneg_right hB_le (by linarith)
        _ = (C1 * (1 + s + Real.log (1 + Υ))) * L2 / 2 := by ring
        _ ≤ (D : ℝ) * L2 / 2 := by
            have := mul_le_mul_of_nonneg_right hD_ge (by positivity : 0 ≤ L2 / 2)
            linarith
    linarith
  have h2D : Real.exp ((D : ℝ) * L2) = (2 : ℝ) ^ D := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  calc A0 * (D : ℝ) ^ 6 * ((D : ℝ) + 2) ^ 2 * s ^ (5 / 2 : ℝ) * (1 + √3 * s) ^ 10
        * Real.exp (2 * π * √3 * s) * √Υ
      = A0 * ((D : ℝ) ^ 6 * ((D : ℝ) + 2) ^ 2) * (s ^ (5 / 2 : ℝ) * (1 + √3 * s) ^ 10)
        * Real.exp (2 * π * √3 * s) * √Υ := by ring
    _ ≤ A0 * (K_D * Real.exp ((D : ℝ) * L2 / 2)) * (K_s * Real.exp s)
        * Real.exp (2 * π * √3 * s) * Real.exp ((1 / 2 : ℝ) * Real.log (1 + Υ)) := by
          have h12 : A0 * ((D : ℝ) ^ 6 * ((D : ℝ) + 2) ^ 2)
              ≤ A0 * (K_D * Real.exp ((D : ℝ) * L2 / 2)) :=
            mul_le_mul_of_nonneg_left hpolyD hA0.le
          have h123 : A0 * ((D : ℝ) ^ 6 * ((D : ℝ) + 2) ^ 2)
                * (s ^ (5 / 2 : ℝ) * (1 + √3 * s) ^ 10)
              ≤ A0 * (K_D * Real.exp ((D : ℝ) * L2 / 2)) * (K_s * Real.exp s) :=
            mul_le_mul h12 hpolyS (by positivity) (by positivity)
          have h1234 : A0 * ((D : ℝ) ^ 6 * ((D : ℝ) + 2) ^ 2)
                * (s ^ (5 / 2 : ℝ) * (1 + √3 * s) ^ 10) * Real.exp (2 * π * √3 * s)
              ≤ A0 * (K_D * Real.exp ((D : ℝ) * L2 / 2)) * (K_s * Real.exp s)
                * Real.exp (2 * π * √3 * s) :=
            mul_le_mul_of_nonneg_right h123 (Real.exp_pos _).le
          exact mul_le_mul h1234 hsqrtΥ (Real.sqrt_nonneg _) (by positivity)
    _ = M * (Real.exp ((D : ℝ) * L2 / 2) * Real.exp s * Real.exp (2 * π * √3 * s)
        * Real.exp ((1 / 2 : ℝ) * Real.log (1 + Υ))) := by simp only [M]; ring
    _ ≤ Real.exp c0 * (Real.exp ((D : ℝ) * L2 / 2) * Real.exp s * Real.exp (2 * π * √3 * s)
        * Real.exp ((1 / 2 : ℝ) * Real.log (1 + Υ))) :=
          mul_le_mul_of_nonneg_right hM_le (by positivity)
    _ = Real.exp (c0 + (D : ℝ) * L2 / 2 + s + 2 * π * √3 * s
        + (1 / 2 : ℝ) * Real.log (1 + Υ)) := by
          simp only [← Real.exp_add]; ring_nf
    _ ≤ Real.exp ((D : ℝ) * L2) := Real.exp_le_exp.mpr hexp_arg
    _ = (2 : ℝ) ^ D := h2D

/-! ### Part 2: Step (i) periodic image sum `∑_{m ∈ ℤ³} W(y + m L) ≤ C_im w_Q(y)` -/

/-- The weight `W(y) := (1 + |y - c|)⁻⁸` centered at `c` (Theorem `thm:sup` Step (i)). -/
noncomputable def imageWeight (c y : Fin 3 → ℝ) : ℝ :=
  ((1 + √(∑ i : Fin 3, (y i - c i) ^ 2)) ^ 8)⁻¹

/-- Explicit absolute constant `C_im := 1 + 52 * 4^8` for Theorem `thm:sup` Step (i). -/
def C_im : ℝ := 1 + 52 * (4 : ℝ) ^ 8

lemma C_im_pos : 0 < C_im := by norm_num [C_im]

lemma imageWeight_nonneg (c y : Fin 3 → ℝ) : 0 ≤ imageWeight c y := by
  unfold imageWeight; positivity

private def imgBox (k : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(k : ℤ)) (k : ℤ))

private lemma fin3_cases' (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨_ | _ | _ | _, h⟩
  · left; rfl
  · right; left; rfl
  · right; right; rfl
  · omega

private lemma mem_imgBox_iff (k : ℕ) (m : Fin 3 → ℤ) :
    m ∈ imgBox k ↔ intInfNorm3 m ≤ k := by
  simp only [imgBox, Fintype.mem_piFinset, Finset.mem_Icc, intInfNorm3, max_le_iff]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · rintro ⟨h0, h1, h2⟩ i
    rcases fin3_cases' i with rfl | rfl | rfl <;> omega

private lemma card_imgBox (k : ℕ) : (imgBox k).card = (2 * k + 1) ^ 3 := by
  simp only [imgBox, Fintype.card_piFinset, Int.card_Icc, Fin.prod_univ_three]
  have h : (((k : ℤ) + 1 - -(k : ℤ)).toNat) = 2 * k + 1 := by omega
  rw [h]; ring

/-- Helper: `∑_{k ∈ Icc 1 K} 1 / k^6 ≤ 2`. -/
private lemma sum_inv_pow6_le (K : ℕ) :
    ∑ k ∈ Icc 1 K, ((1 : ℝ) / (k : ℝ) ^ 6) ≤ 2 := by
  induction K with
  | zero => simp
  | succ K _ =>
    have hsplit : ∑ k ∈ Icc 1 (K + 1), ((1 : ℝ) / (k : ℝ) ^ 6)
        = 1 + ∑ k ∈ Icc 2 (K + 1), ((1 : ℝ) / (k : ℝ) ^ 6) := by
      have hIcc : Icc 1 (K + 1) = insert 1 (Icc 2 (K + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      norm_num
    rw [hsplit]
    have hterm : ∀ k ∈ Icc 2 (K + 1),
        (1 : ℝ) / (k : ℝ) ^ 6 ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.1 hk).1
      have hkr : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have hk1ne : (k : ℝ) - 1 ≠ 0 := by linarith
      have hk0ne : (k : ℝ) ≠ 0 := by linarith
      have hdiff : (1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) := by
        field_simp; ring
      rw [hdiff]
      have hden : ((k : ℝ) - 1) * (k : ℝ) ≤ (k : ℝ) ^ 6 := by
        have hk2_le : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 6 :=
          pow_le_pow_right₀ (by linarith) (by omega)
        nlinarith
      exact one_div_le_one_div_of_le (by nlinarith) hden
    have htele : ∑ k ∈ Icc 2 (K + 1), ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ)) ≤ 1 := by
      cases K with
      | zero => simp
      | succ K =>
        have hsum : ∀ d : ℕ,
            ∑ k ∈ Icc 2 (2 + d), ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ))
              = 1 - 1 / (2 + (d : ℝ)) := by
          intro d
          induction d with
          | zero => simp; norm_num
          | succ d ih =>
            have hIcc : Icc 2 (2 + (d + 1)) = insert (2 + (d + 1)) (Icc 2 (2 + d)) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp), ih]
            push_cast; ring
        have hEq := hsum K
        rw [show 2 + K = K + 1 + 1 by omega] at hEq
        rw [hEq]
        have : (0 : ℝ) ≤ 1 / (2 + (K : ℝ)) := by positivity
        linarith
    have hsum_le := Finset.sum_le_sum hterm
    linarith

/-- Pointwise comparison `imageWeight c y ≤ torusWeight L y (c - s/2) s` and
`(1 + L)⁻⁸ ≤ torusWeight L y (c - s/2) s` for `y` in the fundamental domain `c + [-L/2, L/2]³`. -/
private lemma imageWeight_zero_and_tail_le_torusWeight {L s : ℝ} (hs : 1 ≤ s) (hsL : s ≤ L)
    (c y : Fin 3 → ℝ) (hy : ∀ i : Fin 3, |y i - c i| ≤ L / 2) :
    imageWeight c y ≤ torusWeight L y (fun i => c i - s / 2) s ∧
    ((1 + L) ^ 8)⁻¹ ≤ torusWeight L y (fun i => c i - s / 2) s := by
  have hL : 0 < L := by linarith
  have hs_pos : 0 < s := by linarith
  have harc : ∀ i : Fin 3,
      torusArcDist1D L (y i) (c i - s / 2) s ≤ |y i - c i| := by
    intro i
    have hmem : c i ∈ Set.Icc (c i - s / 2) (c i - s / 2 + s) := ⟨by linarith, by linarith⟩
    have hle1 : torusArcDist1D L (y i) (c i - s / 2) s ≤ torusDist1D L (y i) (c i) := by
      unfold torusArcDist1D
      apply csInf_le
      · refine ⟨0, ?_⟩; rintro _ ⟨z, _, rfl⟩; exact torusDist1D_nonneg L (y i) z
      · exact ⟨c i, hmem, rfl⟩
    exact le_trans hle1 (torusDist1D_le_abs_sub hL (y i) (c i))
  have hdist_le : cubeDistTorus L y (fun i => c i - s / 2) s
      ≤ √(∑ i : Fin 3, (y i - c i) ^ 2) := by
    unfold cubeDistTorus
    apply Real.sqrt_le_sqrt
    refine Finset.sum_le_sum fun i _ => ?_
    have hnn := torusArcDist1D_nonneg (L := L) (z := y i) (c := c i - s / 2) hs_pos.le
    calc torusArcDist1D L (y i) (c i - s / 2) s ^ 2
        ≤ |y i - c i| ^ 2 := pow_le_pow_left₀ hnn (harc i) 2
      _ = (y i - c i) ^ 2 := sq_abs _
  have hdiv_le : cubeDistTorus L y (fun i => c i - s / 2) s / s
      ≤ √(∑ i : Fin 3, (y i - c i) ^ 2) :=
    le_trans (div_le_self (Real.sqrt_nonneg _) hs) hdist_le
  have hnorm_le_L : √(∑ i : Fin 3, (y i - c i) ^ 2) ≤ L := by
    have hsq : ∑ i : Fin 3, (y i - c i) ^ 2 ≤ L ^ 2 := by
      have hterm : ∀ i : Fin 3, (y i - c i) ^ 2 ≤ (L / 2) ^ 2 := fun i => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hy i) 2
      calc ∑ i : Fin 3, (y i - c i) ^ 2
          ≤ ∑ _i : Fin 3, (L / 2) ^ 2 := Finset.sum_le_sum fun i _ => hterm i
        _ = 3 / 4 * L ^ 2 := by simp; ring
        _ ≤ L ^ 2 := by nlinarith
    exact (Real.sqrt_le_iff).2 ⟨hL.le, hsq⟩
  constructor
  · unfold imageWeight torusWeight
    have hbase : 1 + cubeDistTorus L y (fun i => c i - s / 2) s / s
        ≤ 1 + √(∑ i : Fin 3, (y i - c i) ^ 2) := by linarith
    have hge1 : 1 ≤ 1 + √(∑ i : Fin 3, (y i - c i) ^ 2) := by
      linarith [Real.sqrt_nonneg (∑ i : Fin 3, (y i - c i) ^ 2)]
    have hpow : (1 + cubeDistTorus L y (fun i => c i - s / 2) s / s) ^ 4
        ≤ (1 + √(∑ i : Fin 3, (y i - c i) ^ 2)) ^ 8 := by
      calc (1 + cubeDistTorus L y (fun i => c i - s / 2) s / s) ^ 4
          ≤ (1 + √(∑ i : Fin 3, (y i - c i) ^ 2)) ^ 4 :=
            pow_le_pow_left₀ (by unfold cubeDistTorus; positivity) hbase 4
        _ ≤ (1 + √(∑ i : Fin 3, (y i - c i) ^ 2)) ^ 8 :=
            pow_le_pow_right₀ hge1 (by omega)
    exact inv_anti₀ (by unfold cubeDistTorus; positivity) hpow
  · unfold torusWeight
    have hbase : 1 + cubeDistTorus L y (fun i => c i - s / 2) s / s ≤ 1 + L := by linarith
    have hpow : (1 + cubeDistTorus L y (fun i => c i - s / 2) s / s) ^ 4 ≤ (1 + L) ^ 8 := by
      calc (1 + cubeDistTorus L y (fun i => c i - s / 2) s / s) ^ 4
          ≤ (1 + L) ^ 4 := pow_le_pow_left₀ (by unfold cubeDistTorus; positivity) hbase 4
        _ ≤ (1 + L) ^ 8 := pow_le_pow_right₀ (by linarith) (by omega)
    exact inv_anti₀ (by unfold cubeDistTorus; positivity) hpow

/-- Finite-box bound for the periodic image sum (Theorem `thm:sup` Step (i)). -/
private lemma imageWeight_box_sum_le {L s : ℝ} (hs : 1 ≤ s) (hsL : s ≤ L)
    (c y : Fin 3 → ℝ) (hy : ∀ i : Fin 3, |y i - c i| ≤ L / 2) (K : ℕ) :
    ∑ m ∈ imgBox K, imageWeight c (fun i => y i + (m i : ℝ) * L)
      ≤ C_im * torusWeight L y (fun i => c i - s / 2) s := by
  have hL1 : 1 ≤ L := le_trans hs hsL
  obtain ⟨h0_le, hL_le⟩ := imageWeight_zero_and_tail_le_torusWeight hs hsL c y hy
  -- Bound `∑_{m ∈ imgBox M} W(y + m L) ≤ W(y) + 4^8 (1 + L)⁻⁸ ∑_{k ∈ Icc 1 M} 26 / k^6`.
  have hshell : ∀ M : ℕ,
      ∑ m ∈ imgBox M, imageWeight c (fun i => y i + (m i : ℝ) * L)
        ≤ imageWeight c y
          + (4 : ℝ) ^ 8 * ((1 + L) ^ 8)⁻¹ * ∑ k ∈ Icc 1 M, ((26 : ℝ) / (k : ℝ) ^ 6) := by
    intro M
    induction M with
    | zero =>
      have hbox0 : imgBox 0 = {0} := by
        ext m; simp only [mem_imgBox_iff, Finset.mem_singleton]
        constructor
        · intro h; funext i; unfold intInfNorm3 at h
          rcases fin3_cases' i with rfl | rfl | rfl <;> simp only [Pi.zero_apply] <;> omega
        · rintro rfl; simp [intInfNorm3]
      simp [hbox0]
    | succ M ih =>
      have hsub : imgBox M ⊆ imgBox (M + 1) := by
        intro m hm; rw [mem_imgBox_iff] at hm ⊢; omega
      rw [← Finset.sum_sdiff hsub]
      have hIcc : Icc 1 (M + 1) = insert (M + 1) (Icc 1 M) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hterm : ∀ m ∈ imgBox (M + 1) \ imgBox M,
          imageWeight c (fun i => y i + (m i : ℝ) * L)
            ≤ (4 : ℝ) ^ 8 * ((1 + L) ^ 8)⁻¹ / (((M : ℝ) + 1) ^ 8) := by
        intro m hm
        rw [Finset.mem_sdiff, mem_imgBox_iff, mem_imgBox_iff] at hm
        have hinf : intInfNorm3 m = M + 1 := by omega
        -- Pick coordinate `i₀` achieving `|m i₀| = M + 1`.
        have hex : ∃ i0 : Fin 3, Int.natAbs (m i0) = M + 1 := by
          unfold intInfNorm3 at hinf
          rcases le_total (Int.natAbs (m 1)) (Int.natAbs (m 2)) with h12 | h21
          · rw [max_eq_right h12] at hinf
            rcases le_total (Int.natAbs (m 0)) (Int.natAbs (m 2)) with h02 | h20
            · rw [max_eq_right h02] at hinf; exact ⟨2, hinf⟩
            · rw [max_eq_left h20] at hinf; exact ⟨0, hinf⟩
          · rw [max_eq_left h21] at hinf
            rcases le_total (Int.natAbs (m 0)) (Int.natAbs (m 1)) with h01 | h10
            · rw [max_eq_right h01] at hinf; exact ⟨1, hinf⟩
            · rw [max_eq_left h10] at hinf; exact ⟨0, hinf⟩
        rcases hex with ⟨i0, hi0⟩
        have hm_abs : |(m i0 : ℝ)| = (M : ℝ) + 1 := by
          have h1 : (|(m i0 : ℝ)|) = (Int.natAbs (m i0) : ℝ) := by simp [Int.cast_abs]
          rw [h1, hi0]; push_cast; rfl
        have hcoord_ge : ((M : ℝ) + 1) * (1 + L) / 4 ≤ |y i0 + (m i0 : ℝ) * L - c i0| := by
          have hrev : |(m i0 : ℝ) * L| - |y i0 - c i0| ≤ |(y i0 - c i0) + (m i0 : ℝ) * L| := by
            have h := abs_add_le ((y i0 - c i0) + (m i0 : ℝ) * L) (-(y i0 - c i0))
            have heq0 : (y i0 - c i0) + (m i0 : ℝ) * L + -(y i0 - c i0) = (m i0 : ℝ) * L := by ring
            rw [heq0, abs_neg] at h
            linarith
          have heq : (y i0 - c i0) + (m i0 : ℝ) * L = y i0 + (m i0 : ℝ) * L - c i0 := by ring
          rw [heq, abs_mul, hm_abs, abs_of_pos (by linarith : 0 < L)] at hrev
          have hyi0 := hy i0
          nlinarith
        have hnorm_ge : ((M : ℝ) + 1) * (1 + L) / 4
            ≤ √(∑ i : Fin 3, (y i + (m i : ℝ) * L - c i) ^ 2) := by
          apply Real.le_sqrt_of_sq_le
          have hsq : (((M : ℝ) + 1) * (1 + L) / 4) ^ 2 ≤ (y i0 + (m i0 : ℝ) * L - c i0) ^ 2 :=
            calc (((M : ℝ) + 1) * (1 + L) / 4) ^ 2
                ≤ |y i0 + (m i0 : ℝ) * L - c i0| ^ 2 :=
                  pow_le_pow_left₀ (by positivity) hcoord_ge 2
              _ = (y i0 + (m i0 : ℝ) * L - c i0) ^ 2 := sq_abs _
          exact le_trans hsq (Finset.single_le_sum
            (f := fun i : Fin 3 => (y i + (m i : ℝ) * L - c i) ^ 2)
            (fun i _ => sq_nonneg _) (Finset.mem_univ i0))
        unfold imageWeight
        have hbase : ((M : ℝ) + 1) * (1 + L) / 4
            ≤ 1 + √(∑ i : Fin 3, (y i + (m i : ℝ) * L - c i) ^ 2) := by linarith
        have hpow : (((M : ℝ) + 1) * (1 + L) / 4) ^ 8
            ≤ (1 + √(∑ i : Fin 3, (y i + (m i : ℝ) * L - c i) ^ 2)) ^ 8 :=
          pow_le_pow_left₀ (by positivity) hbase 8
        have hinv := inv_anti₀ (by positivity) hpow
        have hEq : ((((M : ℝ) + 1) * (1 + L) / 4) ^ 8)⁻¹
            = (4 : ℝ) ^ 8 * ((1 + L) ^ 8)⁻¹ / (((M : ℝ) + 1) ^ 8) := by
          field_simp
        rwa [hEq] at hinv
      have hdiff_sum : ∑ m ∈ imgBox (M + 1) \ imgBox M,
            imageWeight c (fun i => y i + (m i : ℝ) * L)
          ≤ (4 : ℝ) ^ 8 * ((1 + L) ^ 8)⁻¹ * ((26 : ℝ) / ((M : ℝ) + 1) ^ 6) := by
        calc ∑ m ∈ imgBox (M + 1) \ imgBox M, imageWeight c (fun i => y i + (m i : ℝ) * L)
            ≤ ∑ _m ∈ imgBox (M + 1) \ imgBox M,
                ((4 : ℝ) ^ 8 * ((1 + L) ^ 8)⁻¹ / (((M : ℝ) + 1) ^ 8)) :=
              Finset.sum_le_sum hterm
          _ = ((imgBox (M + 1) \ imgBox M).card : ℝ)
                * ((4 : ℝ) ^ 8 * ((1 + L) ^ 8)⁻¹ / (((M : ℝ) + 1) ^ 8)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (4 : ℝ) ^ 8 * ((1 + L) ^ 8)⁻¹ * ((26 : ℝ) / ((M : ℝ) + 1) ^ 6) := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsub, card_imgBox, card_imgBox]
              have hcard_le : ((2 * (M + 1) + 1) ^ 3 - (2 * M + 1) ^ 3 : ℕ)
                  ≤ 26 * (M + 1) ^ 2 := by
                have hle : (2 * M + 1) ^ 3 ≤ (2 * (M + 1) + 1) ^ 3 :=
                  Nat.pow_le_pow_left (by omega) 3
                zify [hle]
                have hcube : (2 * ((M : ℤ) + 1) + 1) ^ 3 - (2 * (M : ℤ) + 1) ^ 3
                    = 24 * ((M : ℤ) + 1) ^ 2 + 2 := by ring
                rw [hcube]
                have hM0 : (0 : ℤ) ≤ (M : ℤ) := Int.natCast_nonneg M
                nlinarith
              have hcard_r : (((2 * (M + 1) + 1) ^ 3 - (2 * M + 1) ^ 3 : ℕ) : ℝ)
                  ≤ 26 * ((M : ℝ) + 1) ^ 2 := by exact_mod_cast hcard_le
              have hEq : 26 * ((M : ℝ) + 1) ^ 2
                  * ((4 : ℝ) ^ 8 * ((1 + L) ^ 8)⁻¹ / (((M : ℝ) + 1) ^ 8))
                  = (4 : ℝ) ^ 8 * ((1 + L) ^ 8)⁻¹ * ((26 : ℝ) / ((M : ℝ) + 1) ^ 6) := by
                have hne : ((M : ℝ) + 1) ≠ 0 := by positivity
                field_simp
              rw [← hEq]
              exact mul_le_mul_of_nonneg_right hcard_r (by positivity)
      push_cast
      linarith
  have hsum26 : ∑ k ∈ Icc 1 K, ((26 : ℝ) / (k : ℝ) ^ 6) ≤ 52 := by
    have hEq : ∑ k ∈ Icc 1 K, ((26 : ℝ) / (k : ℝ) ^ 6)
        = 26 * ∑ k ∈ Icc 1 K, ((1 : ℝ) / (k : ℝ) ^ 6) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hEq]
    linarith [sum_inv_pow6_le K]
  have hbound : ∑ m ∈ imgBox K, imageWeight c (fun i => y i + (m i : ℝ) * L)
      ≤ imageWeight c y + 52 * (4 : ℝ) ^ 8 * ((1 + L) ^ 8)⁻¹ := by
    have h1 := hshell K
    have h2 : (4 : ℝ) ^ 8 * ((1 + L) ^ 8)⁻¹ * ∑ k ∈ Icc 1 K, ((26 : ℝ) / (k : ℝ) ^ 6)
        ≤ (4 : ℝ) ^ 8 * ((1 + L) ^ 8)⁻¹ * 52 :=
      mul_le_mul_of_nonneg_left hsum26 (by positivity)
    linarith
  calc ∑ m ∈ imgBox K, imageWeight c (fun i => y i + (m i : ℝ) * L)
      ≤ imageWeight c y + 52 * (4 : ℝ) ^ 8 * ((1 + L) ^ 8)⁻¹ := hbound
    _ ≤ torusWeight L y (fun i => c i - s / 2) s
        + 52 * (4 : ℝ) ^ 8 * torusWeight L y (fun i => c i - s / 2) s := by
          have := mul_le_mul_of_nonneg_left hL_le (by positivity : (0 : ℝ) ≤ 52 * (4 : ℝ) ^ 8)
          linarith
    _ = C_im * torusWeight L y (fun i => c i - s / 2) s := by simp only [C_im]; ring

/-- Summability of the periodic image weight series (Theorem `thm:sup` Step (i)). -/
theorem summable_imageWeight_shift {L s : ℝ} (hs : 1 ≤ s) (hsL : s ≤ L)
    (c y : Fin 3 → ℝ) (hy : ∀ i : Fin 3, |y i - c i| ≤ L / 2) :
    Summable fun m : Fin 3 → ℤ => imageWeight c (fun i => y i + (m i : ℝ) * L) := by
  refine summable_of_sum_le (c := C_im * torusWeight L y (fun i => c i - s / 2) s)
    (fun m => imageWeight_nonneg c _) ?_
  intro F
  let K : ℕ := F.sup intInfNorm3
  have hsub : F ⊆ imgBox K := fun m hm =>
    (mem_imgBox_iff K m).2 (Finset.le_sup (f := intInfNorm3) hm)
  exact le_trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => imageWeight_nonneg c _)
    (imageWeight_box_sum_le hs hsL c y hy K)

/-- **Theorem 7.3 (`thm:sup`) Step (i)**: Pointwise periodic image sum bound
`∑'_{m ∈ ℤ³} W(y + m L) ≤ C_im w_Q(y)` for every `y ∈ c + [-L/2, L/2]³` and `1 ≤ s ≤ L`. -/
theorem tsum_imageWeight_le_Cim_torusWeight {L s : ℝ} (hs : 1 ≤ s) (hsL : s ≤ L)
    (c y : Fin 3 → ℝ) (hy : ∀ i : Fin 3, |y i - c i| ≤ L / 2) :
    ∑' m : Fin 3 → ℤ, imageWeight c (fun i => y i + (m i : ℝ) * L)
      ≤ C_im * torusWeight L y (fun i => c i - s / 2) s := by
  refine (summable_imageWeight_shift hs hsL c y hy).tsum_le_of_sum_le ?_
  intro F
  let K : ℕ := F.sup intInfNorm3
  have hsub : F ⊆ imgBox K := fun m hm =>
    (mem_imgBox_iff K m).2 (Finset.le_sup (f := intInfNorm3) hm)
  exact le_trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => imageWeight_nonneg c _)
    (imageWeight_box_sum_le hs hsL c y hy K)

/-! ### Part 3: Step (v) algebraic assembly of Theorem 7.3 (`thm:sup`) -/

/-- **Theorem 7.3 (`thm:sup`) Step (v) assembly**: From `(eq:Dcond)`, `u'_Q ≤ (s²/(2π²)) ‖ϖ‖²`,
the Taylor approximation bound, triangle inequality `‖ϖ‖ - ε ≤ ‖P‖`, and the inverse bound `(H)`
`(s / γ_{D-1}) ‖P‖ - (s / (√2 π)) ε ≤ √u'_Q`, we obtain `‖ϖ‖ ≤ (34 D⁶ / s) √u'_Q`. -/
theorem nonConc_step_v_assembly
    {s A_c Υ u'Q ϖ_norm P_norm eps : ℝ} {D : ℕ}
    (hs : 0 < s) (hD : 2 ≤ D) (hAc : 0 < A_c) (hΥ : 0 ≤ Υ)
    (_hu_pos : 0 < u'Q) (hϖ : 0 ≤ ϖ_norm) (heps : 0 ≤ eps)
    (hDcond : (144 * √6 / π * A_c) * (D : ℝ) ^ 6 * ((D : ℝ) + 2) ^ 2
      * s ^ (5 / 2 : ℝ) * (1 + √3 * s) ^ 10 * Real.exp (2 * π * √3 * s) * √Υ ≤ (2 : ℝ) ^ D)
    (hu_le : u'Q ≤ s ^ 2 / (2 * π ^ 2) * ϖ_norm ^ 2)
    (heps_le : eps ≤ 6 * √3 * ((D : ℝ) + 2) ^ 2 * s ^ (3 / 2 : ℝ) * ((2 : ℝ) ^ D)⁻¹
      * (A_c * Real.exp (2 * π * √3 * s) * (1 + √3 * s) ^ 10 * √(Υ * u'Q)))
    (htri : ϖ_norm - eps ≤ P_norm)
    (hH : s / nonConcGamman (D - 1) * P_norm - s / (√2 * π) * eps ≤ √u'Q) :
    ϖ_norm ≤ 34 * (D : ℝ) ^ 6 / s * √u'Q := by
  have hpi := pi_pos
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  -- 1. `√u'Q ≤ s / (√2 π) * ϖ_norm`
  have hsqrtu : √u'Q ≤ s / (√2 * π) * ϖ_norm := by
    have hsq : (s / (√2 * π) * ϖ_norm) ^ 2 = s ^ 2 / (2 * π ^ 2) * ϖ_norm ^ 2 := by
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    rw [← hsq] at hu_le
    have h1 := Real.sqrt_le_sqrt hu_le
    rwa [Real.sqrt_sq (by positivity)] at h1
  -- 2. Deduce `48 D⁶ ε ≤ ϖ_norm` from `(eq:Dcond)`
  have heps48 : 48 * (D : ℝ) ^ 6 * eps ≤ ϖ_norm := by
    have hs52 : s ^ (3 / 2 : ℝ) * s = s ^ (5 / 2 : ℝ) := by
      calc s ^ (3 / 2 : ℝ) * s = s ^ (3 / 2 : ℝ) * s ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = s ^ ((3 / 2 : ℝ) + 1) := (Real.rpow_add hs _ _).symm
        _ = s ^ (5 / 2 : ℝ) := by norm_num
    have hsqrt_prod : √(Υ * u'Q) ≤ √Υ * (s / (√2 * π) * ϖ_norm) := by
      rw [Real.sqrt_mul hΥ]
      exact mul_le_mul_of_nonneg_left hsqrtu (Real.sqrt_nonneg Υ)
    have h6 : 48 * (6 * √3) / (√2 * π) = 144 * √6 / π := by
      have hrt : √2 * √3 = √6 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
      have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hne2 : √2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
      field_simp
      calc 48 * 6 * √3 = 144 * (√2 ^ 2) * √3 := by rw [h2]; ring
        _ = √2 * 144 * (√2 * √3) := by ring
        _ = √2 * 144 * √6 := by rw [hrt]
    have hstep1 : 48 * (D : ℝ) ^ 6 * eps
        ≤ ((144 * √6 / π * A_c) * (D : ℝ) ^ 6 * ((D : ℝ) + 2) ^ 2
            * s ^ (5 / 2 : ℝ) * (1 + √3 * s) ^ 10 * Real.exp (2 * π * √3 * s) * √Υ)
          * ((2 : ℝ) ^ D)⁻¹ * ϖ_norm := by
      have hmul := mul_le_mul_of_nonneg_left heps_le (by positivity : (0 : ℝ) ≤ 48 * (D : ℝ) ^ 6)
      have hmul2 : 48 * (D : ℝ) ^ 6 * (6 * √3 * ((D : ℝ) + 2) ^ 2 * s ^ (3 / 2 : ℝ) * ((2 : ℝ) ^ D)⁻¹
            * (A_c * Real.exp (2 * π * √3 * s) * (1 + √3 * s) ^ 10 * √(Υ * u'Q)))
          ≤ 48 * (D : ℝ) ^ 6 * (6 * √3 * ((D : ℝ) + 2) ^ 2 * s ^ (3 / 2 : ℝ) * ((2 : ℝ) ^ D)⁻¹
            * (A_c * Real.exp (2 * π * √3 * s) * (1 + √3 * s) ^ 10
              * (√Υ * (s / (√2 * π) * ϖ_norm)))) := by
        have hinner := mul_le_mul_of_nonneg_left hsqrt_prod
          (by positivity : 0 ≤ A_c * Real.exp (2 * π * √3 * s) * (1 + √3 * s) ^ 10)
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hinner (by positivity)) (by positivity)
      have hrew : 48 * (D : ℝ) ^ 6 * (6 * √3 * ((D : ℝ) + 2) ^ 2 * s ^ (3 / 2 : ℝ) * ((2 : ℝ) ^ D)⁻¹
            * (A_c * Real.exp (2 * π * √3 * s) * (1 + √3 * s) ^ 10
              * (√Υ * (s / (√2 * π) * ϖ_norm))))
          = ((144 * √6 / π * A_c) * (D : ℝ) ^ 6 * ((D : ℝ) + 2) ^ 2
              * s ^ (5 / 2 : ℝ) * (1 + √3 * s) ^ 10 * Real.exp (2 * π * √3 * s) * √Υ)
            * ((2 : ℝ) ^ D)⁻¹ * ϖ_norm := by
        rw [← hs52, ← h6]
        ring
      exact le_trans hmul (hrew ▸ hmul2)
    have hstep2 : ((144 * √6 / π * A_c) * (D : ℝ) ^ 6 * ((D : ℝ) + 2) ^ 2
          * s ^ (5 / 2 : ℝ) * (1 + √3 * s) ^ 10 * Real.exp (2 * π * √3 * s) * √Υ)
        * ((2 : ℝ) ^ D)⁻¹ * ϖ_norm ≤ ϖ_norm := by
      have h1 : ((144 * √6 / π * A_c) * (D : ℝ) ^ 6 * ((D : ℝ) + 2) ^ 2
            * s ^ (5 / 2 : ℝ) * (1 + √3 * s) ^ 10 * Real.exp (2 * π * √3 * s) * √Υ)
          * ((2 : ℝ) ^ D)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by positivity)]
        exact hDcond
      nlinarith
    exact le_trans hstep1 hstep2
  -- 3. Combine with `γ_{D-1} ≤ Γ_D ≤ 17 D⁶` and `2(1 + Γ_D/(√2 π)) ≤ 48 D⁶`
  have hγ_le := nonConcGamman_pred_le_GammaD (by omega : 1 ≤ D)
  have hΓ_le := nonConcGammaD_le hD
  have h48 := nonConc_48D6_ge hD
  have hγ_pos := nonConcGamman_pos (D - 1)
  have hΓ_pos := nonConcGammaD_pos (by omega : 1 ≤ D)
  have hvarpi_sub_nn : 0 ≤ ϖ_norm - eps := by
    have hD2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have hD6 : (64 : ℝ) ≤ (D : ℝ) ^ 6 := by
      have := pow_le_pow_left₀ (by norm_num) hD2 6
      linarith only [this, show (2 : ℝ) ^ 6 = 64 by norm_num]
    have h48_1 : (1 : ℝ) ≤ 48 * (D : ℝ) ^ 6 := by linarith only [hD6]
    have hle1 : eps ≤ 48 * (D : ℝ) ^ 6 * eps := le_mul_of_one_le_left heps h48_1
    exact sub_nonneg.mpr (le_trans hle1 heps48)
  have hlower1 : s / nonConcGammaD D * (ϖ_norm - eps) - s / (√2 * π) * eps ≤ √u'Q := by
    have h1 : s / nonConcGammaD D ≤ s / nonConcGamman (D - 1) :=
      div_le_div_of_nonneg_left hs.le hγ_pos hγ_le
    have h2 : s / nonConcGammaD D * (ϖ_norm - eps) ≤ s / nonConcGamman (D - 1) * P_norm :=
      mul_le_mul h1 htri hvarpi_sub_nn (by positivity)
    linarith only [h2, hH]
  have herr : eps * (s / nonConcGammaD D + s / (√2 * π)) ≤ s / (2 * nonConcGammaD D) * ϖ_norm := by
    have hEq : eps * (s / nonConcGammaD D + s / (√2 * π))
        = s / (2 * nonConcGammaD D) * (2 * (1 + nonConcGammaD D / (√2 * π)) * eps) := by
      field_simp
    rw [hEq]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_trans (mul_le_mul_of_nonneg_right h48 heps) heps48
  have hlower2 : s / (2 * nonConcGammaD D) * ϖ_norm ≤ √u'Q := by
    have hrew : s / nonConcGammaD D * (ϖ_norm - eps) - s / (√2 * π) * eps
        = s / nonConcGammaD D * ϖ_norm - eps * (s / nonConcGammaD D + s / (√2 * π)) := by ring
    have hhalf : s / nonConcGammaD D * ϖ_norm - s / (2 * nonConcGammaD D) * ϖ_norm
        = s / (2 * nonConcGammaD D) * ϖ_norm := by ring
    linarith only [hlower1, herr, hrew, hhalf]
  have hlower3 : s / (34 * (D : ℝ) ^ 6) * ϖ_norm ≤ √u'Q := by
    have h1 : s / (34 * (D : ℝ) ^ 6) ≤ s / (2 * nonConcGammaD D) :=
      div_le_div_of_nonneg_left hs.le (by positivity) (by linarith only [hΓ_le])
    exact le_trans (mul_le_mul_of_nonneg_right h1 hϖ) hlower2
  have hmul := mul_le_mul_of_nonneg_left hlower3 (by positivity : 0 ≤ 34 * (D : ℝ) ^ 6 / s)
  have hcancel : 34 * (D : ℝ) ^ 6 / s * (s / (34 * (D : ℝ) ^ 6) * ϖ_norm) = ϖ_norm := by
    field_simp
  rwa [hcancel] at hmul

/-! ### Part 4: Theorem 7.1 (`thm:neumann`) algebraic bridge -/

/-- **Theorem 7.1 (`thm:neumann`) algebraic reduction** from Theorem 7.3 (`thm:sup`) and
Proposition 7.9 (`prop:floor`), matching `sec7_neumann.tex:312-318`. -/
theorem thm_neumann_algebraic
    {s e η u'Q E0N ϖ_norm c_star : ℝ} {D ν : ℕ}
    (hs : 0 < s) (he : 0 < e) (_hη0 : 0 < η) (hη1 : η ≤ 1)
    (hD : 1 ≤ D) (hν : 1 ≤ ν) (_hc : 0 < c_star)
    (hu_nn : 0 ≤ u'Q) (hE_nn : 0 ≤ E0N)
    -- Conclusion of Theorem 7.3 (`thm:sup`) when `u'Q > 0`
    (hsup : 0 < u'Q → ϖ_norm ≤ 34 * (D : ℝ) ^ 6 / s * √u'Q)
    -- Conclusion of Proposition 7.9 (`prop:floor`) applied to `a = ν e B`
    (hfloor : ∀ (κ : ℝ), 1 ≤ κ →
      (ν : ℝ) * e * ϖ_norm ≤ κ * √((ν : ℝ) ^ 2 * e ^ 2 * u'Q) / s →
      (1 - η) * min ((ν : ℝ) ^ 2 * e ^ 2 * u'Q) (c_star * η * s / κ) ≤ s ^ 3 * E0N) :
    let K_V : ℝ := 17 * (D : ℝ) ^ 6
    let c' : ℝ := c_star / 2
    let N_b : ℝ := c' * η * s / K_V
    let u_b : ℝ := N_b / ((ν : ℝ) ^ 2 * e ^ 2)
    (ν : ℝ) ^ 2 * (1 - η) * e ^ 2 * min u'Q u_b / s ^ 3 ≤ E0N := by
  intro K_V c' N_b u_b
  have hν_pos : (0 : ℝ) < (ν : ℝ) := by positivity
  by_cases hu0 : u'Q = 0
  · subst hu0
    have hmin : min (0 : ℝ) u_b ≤ 0 := min_le_left _ _
    have hfac : 0 ≤ (ν : ℝ) ^ 2 * (1 - η) * e ^ 2 := by
      have : 0 ≤ 1 - η := by linarith
      positivity
    have hnum : (ν : ℝ) ^ 2 * (1 - η) * e ^ 2 * min 0 u_b ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hfac hmin
    exact le_trans (div_nonpos_of_nonpos_of_nonneg hnum (by positivity)) hE_nn
  · have hu_pos : 0 < u'Q := lt_of_le_of_ne hu_nn (Ne.symm hu0)
    have hκ1 : 1 ≤ 2 * K_V := by
      have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      have hD6 : (1 : ℝ) ≤ (D : ℝ) ^ 6 := one_le_pow₀ hD1
      simp only [K_V]; linarith
    have hvarpi_scaled : (ν : ℝ) * e * ϖ_norm
        ≤ (2 * K_V) * √((ν : ℝ) ^ 2 * e ^ 2 * u'Q) / s := by
      have h1 := hsup hu_pos
      have hrt : √((ν : ℝ) ^ 2 * e ^ 2 * u'Q) = (ν : ℝ) * e * √u'Q := by
        rw [show (ν : ℝ) ^ 2 * e ^ 2 * u'Q = ((ν : ℝ) * e) ^ 2 * u'Q by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      rw [hrt]
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (ν : ℝ) * e)
      have hEq : (ν : ℝ) * e * (34 * (D : ℝ) ^ 6 / s * √u'Q)
          = (2 * K_V) * ((ν : ℝ) * e * √u'Q) / s := by
        simp only [K_V]; ring
      rwa [hEq] at hmul
    have hfl := hfloor (2 * K_V) hκ1 hvarpi_scaled
    have hNb_eq : c_star * η * s / (2 * K_V) = N_b := by
      simp only [N_b, c']; ring
    rw [hNb_eq] at hfl
    have hmin_eq : min ((ν : ℝ) ^ 2 * e ^ 2 * u'Q) N_b
        = (ν : ℝ) ^ 2 * e ^ 2 * min u'Q u_b := by
      have hpos : (0 : ℝ) < (ν : ℝ) ^ 2 * e ^ 2 := by positivity
      have hNb : N_b = (ν : ℝ) ^ 2 * e ^ 2 * u_b := by
        simp only [u_b]; field_simp
      conv_lhs => rw [hNb]
      rw [← mul_min_of_nonneg _ _ hpos.le]
    rw [hmin_eq] at hfl
    rw [div_le_iff₀ (by positivity : 0 < s ^ 3)]
    linarith

end PauliFierzUV.PaperI
