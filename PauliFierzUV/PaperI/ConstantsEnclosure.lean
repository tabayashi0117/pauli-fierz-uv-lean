import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Paper I, Appendix B.2 and Appendix A: rigorous enclosures of leading constants

Paper I is arXiv:2610.34122. This file proves, using only exact rational arithmetic and elementary Taylor bounds (no floating point):

1. Uniqueness of the first positive root `x₁ ∈ (π, 3π/2)` of `tan x = x` (no root in `(0, π]`,
   strict monotonicity of `sin x - x cos x` on `(π, 3π/2)`), and nonnegativity of the radial
   profile `1 - sinc r / cos x₁` on `[0, x₁]`.
2. Rigorous 33-digit bounds on `π` via Machin's formula `4 arctan(1/5) - arctan(1/239) = π/4`.
3. The 29-digit enclosure of `x₁` and the 27–29 digit enclosures of `F[1]` (closed form of
   Proposition B.1 (`prop:F1`) (b)), `c_e`, `c_α`, `2π c_α`, and `8π² c_e` stated in
   Appendix B.2, Section 1.2, and Remark 3.6 (`rem:window`).
4. The numerical comparisons of Appendix A, Proposition A.1 (`prop:A1`), including the exact ratio
   `(2π)^(-6/7) ∈ (0.206940, 0.206941)`.
-/

open Real Finset

namespace PauliFierzUV.PaperI

/-! ### Alternating polynomial bounds for `arctan`, `sin`, and `cos` -/

/-- Partial sum `∑_{k=0}^{n-1} (-1)^k x^{2k+1} / (2k+1)` of `arctan`. -/
noncomputable def arctanPoly (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ range n, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (2 * (k : ℝ) + 1)

private lemma hasDerivAt_arctanPoly (n : ℕ) (x : ℝ) :
    HasDerivAt (arctanPoly n) (∑ k ∈ range n, (-1 : ℝ) ^ k * x ^ (2 * k)) x := by
  unfold arctanPoly
  have h : ∀ k ∈ range n,
      HasDerivAt (fun t : ℝ => (-1 : ℝ) ^ k * t ^ (2 * k + 1) / (2 * (k : ℝ) + 1))
        ((-1 : ℝ) ^ k * x ^ (2 * k)) x := by
    intro k _
    have h1 := ((hasDerivAt_pow (2 * k + 1) x).const_mul ((-1 : ℝ) ^ k)).div_const
      (2 * (k : ℝ) + 1)
    convert h1 using 1
    have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
  exact HasDerivAt.fun_sum h

private lemma geom_alt_sum (n : ℕ) (x : ℝ) :
    (1 + x ^ 2) * (∑ k ∈ range n, (-1 : ℝ) ^ k * x ^ (2 * k)) = 1 - (-x ^ 2) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih]
    have h1 : (-x ^ 2) ^ m = (-1 : ℝ) ^ m * x ^ (2 * m) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
    rw [pow_succ (-x ^ 2) m, h1]
    ring

lemma arctanPoly_even_le_arctan (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    arctanPoly (2 * m) x ≤ arctan x := by
  let f : ℝ → ℝ := fun t => arctan t - arctanPoly (2 * m) t
  have hf : ∀ t : ℝ, HasDerivAt f (t ^ (4 * m) / (1 + t ^ 2)) t := by
    intro t
    have h := (hasDerivAt_arctan t).sub (hasDerivAt_arctanPoly (2 * m) t)
    convert h using 1
    have hpos : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    have hg := geom_alt_sum (2 * m) t
    have heven : (-t ^ 2) ^ (2 * m) = t ^ (4 * m) := by
      rw [neg_eq_neg_one_mul, mul_pow, pow_mul ((-1 : ℝ)) 2 m]
      norm_num
      rw [← pow_mul]
      ring_nf
    rw [heven] at hg
    field_simp
    linarith
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hf t).continuousAt.continuousWithinAt)
      (fun t _ => (hf t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht0 : 0 ≤ t := interior_subset ht
        rw [(hf t).deriv]; positivity)
  have h0 : f 0 = 0 := by simp [f, arctanPoly]
  have hle := hmono (le_rfl : (0 : ℝ) ≤ 0) hx hx
  rw [h0] at hle
  linarith

lemma arctan_le_arctanPoly_odd (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    arctan x ≤ arctanPoly (2 * m + 1) x := by
  let f : ℝ → ℝ := fun t => arctanPoly (2 * m + 1) t - arctan t
  have hf : ∀ t : ℝ, HasDerivAt f (t ^ (4 * m + 2) / (1 + t ^ 2)) t := by
    intro t
    have h := (hasDerivAt_arctanPoly (2 * m + 1) t).sub (hasDerivAt_arctan t)
    convert h using 1
    have hpos : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    have hg := geom_alt_sum (2 * m + 1) t
    have hodd : (-t ^ 2) ^ (2 * m + 1) = -t ^ (4 * m + 2) := by
      rw [pow_succ, neg_eq_neg_one_mul (t ^ 2), mul_pow, pow_mul ((-1 : ℝ)) 2 m]
      norm_num
      rw [← pow_mul]
      ring_nf
    rw [hodd] at hg
    field_simp
    linarith
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hf t).continuousAt.continuousWithinAt)
      (fun t _ => (hf t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht0 : 0 ≤ t := interior_subset ht
        rw [(hf t).deriv]; positivity)
  have h0 : f 0 = 0 := by simp [f, arctanPoly]
  have hle := hmono (le_rfl : (0 : ℝ) ≤ 0) hx hx
  rw [h0] at hle
  linarith

/-- Partial sum `∑_{k=0}^{n-1} (-1)^k t^{2k} / (2k)!` of `cos`. -/
noncomputable def cosPoly (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ range n, (-1 : ℝ) ^ k * t ^ (2 * k) / ((2 * k).factorial : ℝ)

/-- Partial sum `∑_{k=0}^{n-1} (-1)^k t^{2k+1} / (2k+1)!` of `sin`. -/
noncomputable def sinPoly (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ range n, (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)

private lemma sinPoly_zero_at_zero (n : ℕ) : sinPoly n 0 = 0 := by
  simp [sinPoly]

private lemma cosPoly_zero_at_zero (n : ℕ) (hn : 1 ≤ n) : cosPoly n 0 = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [cosPoly, sum_range_succ']
  simp

private lemma hasDerivAt_sinPoly (n : ℕ) (t : ℝ) :
    HasDerivAt (sinPoly n) (cosPoly n t) t := by
  unfold sinPoly cosPoly
  have h : ∀ k ∈ range n,
      HasDerivAt (fun x : ℝ => (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))
        ((-1 : ℝ) ^ k * t ^ (2 * k) / ((2 * k).factorial : ℝ)) t := by
    intro k _
    have h1 := ((hasDerivAt_pow (2 * k + 1) t).const_mul ((-1 : ℝ) ^ k)).div_const
      ((2 * k + 1).factorial : ℝ)
    convert h1 using 1
    have hf : ((2 * k + 1).factorial : ℝ) = (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hne1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have hne2 : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    rw [hf]
    push_cast
    field_simp
  exact HasDerivAt.fun_sum h

private lemma hasDerivAt_cosPoly_succ (n : ℕ) (t : ℝ) :
    HasDerivAt (cosPoly (n + 1)) (-sinPoly n t) t := by
  have heq : cosPoly (n + 1) = fun x : ℝ =>
      1 + ∑ k ∈ range n, (-1 : ℝ) ^ (k + 1) * x ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ) := by
    funext x
    rw [cosPoly, sum_range_succ']
    simp [add_comm]
  rw [heq]
  have h : ∀ k ∈ range n,
      HasDerivAt
        (fun x : ℝ => (-1 : ℝ) ^ (k + 1) * x ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ))
        (-((-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))) t := by
    intro k _
    have h1 := ((hasDerivAt_pow (2 * (k + 1)) t).const_mul ((-1 : ℝ) ^ (k + 1))).div_const
      ((2 * (k + 1)).factorial : ℝ)
    convert h1 using 1
    have hf : ((2 * (k + 1)).factorial : ℝ) =
        (2 * ((k : ℝ) + 1)) * ((2 * k + 1).factorial : ℝ) := by
      have : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
      rw [this, Nat.factorial_succ]
      push_cast
      ring
    have hne1 : (2 * ((k : ℝ) + 1)) ≠ 0 := by positivity
    have hne2 : ((2 * k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    rw [hf, pow_succ (-1 : ℝ) k]
    have hexp : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [hexp]
    push_cast
    field_simp
  have hsum := (hasDerivAt_const t (1 : ℝ)).add (HasDerivAt.fun_sum h)
  convert hsum using 1
  simp [sinPoly, sum_neg_distrib]

private lemma sin_cos_poly_bounds : ∀ m : ℕ, ∀ t : ℝ, 0 ≤ t →
    cos t ≤ cosPoly (2 * m + 1) t ∧
    sin t ≤ sinPoly (2 * m + 1) t ∧
    cosPoly (2 * m + 2) t ≤ cos t ∧
    sinPoly (2 * m + 2) t ≤ sin t := by
  have step_sin_upper : ∀ k : ℕ, (∀ t ≥ 0, cos t ≤ cosPoly k t) →
      ∀ t ≥ 0, sin t ≤ sinPoly k t := by
    intro k hcos t ht
    let f : ℝ → ℝ := fun x => sinPoly k x - sin x
    have hf : ∀ x, HasDerivAt f (cosPoly k x - cos x) x :=
      fun x => (hasDerivAt_sinPoly k x).sub (hasDerivAt_sin x)
    have hm : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hf x).continuousAt.continuousWithinAt)
        (fun x _ => (hf x).differentiableAt.differentiableWithinAt)
        (fun x hx => by rw [(hf x).deriv]; linarith [hcos x (interior_subset hx)])
    have h0 : f 0 = 0 := by simp [f, sinPoly_zero_at_zero]
    linarith [hm (le_rfl : (0 : ℝ) ≤ 0) ht ht]
  have step_cos_lower : ∀ k : ℕ, (∀ t ≥ 0, sin t ≤ sinPoly k t) →
      ∀ t ≥ 0, cosPoly (k + 1) t ≤ cos t := by
    intro k hsin t ht
    let f : ℝ → ℝ := fun x => cos x - cosPoly (k + 1) x
    have hf : ∀ x, HasDerivAt f (-sin x - (-sinPoly k x)) x :=
      fun x => (hasDerivAt_cos x).sub (hasDerivAt_cosPoly_succ k x)
    have hm : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hf x).continuousAt.continuousWithinAt)
        (fun x _ => (hf x).differentiableAt.differentiableWithinAt)
        (fun x hx => by rw [(hf x).deriv]; linarith [hsin x (interior_subset hx)])
    have h0 : f 0 = 0 := by simp [f, cosPoly_zero_at_zero (k + 1) (Nat.succ_pos k)]
    linarith [hm (le_rfl : (0 : ℝ) ≤ 0) ht ht]
  have step_sin_lower : ∀ k : ℕ, (∀ t ≥ 0, cosPoly k t ≤ cos t) →
      ∀ t ≥ 0, sinPoly k t ≤ sin t := by
    intro k hcos t ht
    let f : ℝ → ℝ := fun x => sin x - sinPoly k x
    have hf : ∀ x, HasDerivAt f (cos x - cosPoly k x) x :=
      fun x => (hasDerivAt_sin x).sub (hasDerivAt_sinPoly k x)
    have hm : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hf x).continuousAt.continuousWithinAt)
        (fun x _ => (hf x).differentiableAt.differentiableWithinAt)
        (fun x hx => by rw [(hf x).deriv]; linarith [hcos x (interior_subset hx)])
    have h0 : f 0 = 0 := by simp [f, sinPoly_zero_at_zero]
    linarith [hm (le_rfl : (0 : ℝ) ≤ 0) ht ht]
  have step_cos_upper : ∀ k : ℕ, (∀ t ≥ 0, sinPoly k t ≤ sin t) →
      ∀ t ≥ 0, cos t ≤ cosPoly (k + 1) t := by
    intro k hsin t ht
    let f : ℝ → ℝ := fun x => cosPoly (k + 1) x - cos x
    have hf : ∀ x, HasDerivAt f (-sinPoly k x - (-sin x)) x :=
      fun x => (hasDerivAt_cosPoly_succ k x).sub (hasDerivAt_cos x)
    have hm : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hf x).continuousAt.continuousWithinAt)
        (fun x _ => (hf x).differentiableAt.differentiableWithinAt)
        (fun x hx => by rw [(hf x).deriv]; linarith [hsin x (interior_subset hx)])
    have h0 : f 0 = 0 := by simp [f, cosPoly_zero_at_zero (k + 1) (Nat.succ_pos k)]
    linarith [hm (le_rfl : (0 : ℝ) ≤ 0) ht ht]
  intro m
  induction m with
  | zero =>
    have h1 : ∀ t ≥ 0, cos t ≤ cosPoly 1 t := fun t _ => by
      simpa [cosPoly] using cos_le_one t
    have h2 := step_sin_upper 1 h1
    have h3 := step_cos_lower 1 h2
    have h4 := step_sin_lower 2 h3
    exact fun t ht => ⟨h1 t ht, h2 t ht, h3 t ht, h4 t ht⟩
  | succ m ih =>
    have h1 : ∀ t ≥ 0, cos t ≤ cosPoly (2 * (m + 1) + 1) t :=
      step_cos_upper (2 * m + 2) (fun t ht => (ih t ht).2.2.2)
    have h2 := step_sin_upper (2 * (m + 1) + 1) h1
    have h3 := step_cos_lower (2 * (m + 1) + 1) h2
    have h4 := step_sin_lower (2 * (m + 1) + 2) h3
    exact fun t ht => ⟨h1 t ht, h2 t ht, h3 t ht, h4 t ht⟩

lemma cos_le_cosPoly_odd (m : ℕ) {t : ℝ} (ht : 0 ≤ t) : cos t ≤ cosPoly (2 * m + 1) t :=
  (sin_cos_poly_bounds m t ht).1

lemma sin_le_sinPoly_odd (m : ℕ) {t : ℝ} (ht : 0 ≤ t) : sin t ≤ sinPoly (2 * m + 1) t :=
  (sin_cos_poly_bounds m t ht).2.1

lemma cosPoly_even_le_cos (m : ℕ) {t : ℝ} (ht : 0 ≤ t) : cosPoly (2 * m + 2) t ≤ cos t :=
  (sin_cos_poly_bounds m t ht).2.2.1

lemma sinPoly_even_le_sin (m : ℕ) {t : ℝ} (ht : 0 ≤ t) : sinPoly (2 * m + 2) t ≤ sin t :=
  (sin_cos_poly_bounds m t ht).2.2.2

/-! ### 33-digit rigorous enclosure of `π` via Machin's formula -/

private lemma pi_lower_d33 :
    (1570796326794896619231321691639751 : ℝ) / 500000000000000000000000000000000 ≤ π := by
  have hm := four_mul_arctan_inv_5_sub_arctan_inv_239
  have h5 := arctanPoly_even_le_arctan 13 (x := (5 : ℝ)⁻¹) (by norm_num)
  have h239 := arctan_le_arctanPoly_odd 4 (x := (239 : ℝ)⁻¹) (by norm_num)
  rw [show (2 * 13 : ℕ) = 26 by rfl] at h5
  rw [show (2 * 4 + 1 : ℕ) = 9 by rfl] at h239
  simp only [arctanPoly, sum_range_succ, sum_range_zero] at h5 h239
  norm_num at h5 h239
  linarith

private lemma pi_upper_d33 :
    π ≤ (3141592653589793238462643383279503 : ℝ) / 1000000000000000000000000000000000 := by
  have hm := four_mul_arctan_inv_5_sub_arctan_inv_239
  have h5 := arctan_le_arctanPoly_odd 13 (x := (5 : ℝ)⁻¹) (by norm_num)
  have h239 := arctanPoly_even_le_arctan 4 (x := (239 : ℝ)⁻¹) (by norm_num)
  rw [show (2 * 13 + 1 : ℕ) = 27 by rfl] at h5
  rw [show (2 * 4 : ℕ) = 8 by rfl] at h239
  simp only [arctanPoly, sum_range_succ, sum_range_zero] at h5 h239
  norm_num at h5 h239
  linarith

/-! ### Uniqueness of the first positive root `x₁` of `tan x = x` and positivity of `u` -/

/-- `g(x) = sin x - x cos x` is strictly antitone on `[π, 3π/2]`. -/
lemma strictAntiOn_sin_sub_mul_cos :
    StrictAntiOn (fun x : ℝ => sin x - x * cos x) (Set.Icc π (3 * π / 2)) := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => sin t - t * cos t) (x * sin x) x := by
    intro x
    have h := (hasDerivAt_sin x).sub ((hasDerivAt_id' x).mul (hasDerivAt_cos x))
    convert h using 1
    ring
  refine strictAntiOn_of_deriv_neg (convex_Icc π (3 * π / 2))
    (fun x _ => (hderiv x).continuousAt.continuousWithinAt) ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(hderiv x).deriv]
  have hx0 : 0 < x := lt_trans pi_pos hx.1
  have hsin : sin x < 0 := by
    have hsp : 0 < sin (x - π) := sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2, pi_pos])
    rw [sin_sub_pi] at hsp
    linarith
  nlinarith

/-- There is no positive root of `sin x = x cos x` in `(0, π]`. -/
lemma no_root_le_pi {x : ℝ} (hx0 : 0 < x) (hxpi : x ≤ π) : sin x ≠ x * cos x := by
  rcases lt_trichotomy x (π / 2) with h1 | rfl | h2
  · intro heq
    have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩
    have hlt := lt_tan hx0 h1
    rw [tan_eq_sin_div_cos, heq, mul_div_cancel_right₀ _ hc.ne'] at hlt
    exact lt_irrefl x hlt
  · rw [sin_pi_div_two, cos_pi_div_two]; norm_num
  · intro heq
    have hs : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx0.le hxpi
    have hc : cos x < 0 := cos_neg_of_pi_div_two_lt_of_lt h2 (by linarith [pi_pos])
    nlinarith

/-- Uniqueness of the root `x₁` of `sin x = x cos x` in `(π, 3π/2)` and minimality among all
positive roots of `tan x = x`. -/
theorem existsUnique_first_root :
    ∃! x : ℝ, x ∈ Set.Ioo π (3 * π / 2) ∧ sin x = x * cos x := by
  have hcont : ContinuousOn (fun t : ℝ => sin t - t * cos t) (Set.Icc π (3 * π / 2)) :=
    (by fun_prop : Continuous fun t : ℝ => sin t - t * cos t).continuousOn
  have h1 : 0 < sin π - π * cos π := by simp [pi_pos]
  have h2 : sin (3 * π / 2) - (3 * π / 2) * cos (3 * π / 2) < 0 := by
    have hc : cos (3 * π / 2) = 0 := by
      rw [show 3 * π / 2 = π / 2 + π by ring, cos_add_pi, cos_pi_div_two]; simp
    have hs : sin (3 * π / 2) = -1 := by
      rw [show 3 * π / 2 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]
    rw [hc, hs]; norm_num
  have hpi := pi_pos
  have h0mem : (0 : ℝ) ∈ Set.Ioo (sin (3 * π / 2) - (3 * π / 2) * cos (3 * π / 2))
      (sin π - π * cos π) := ⟨h2, h1⟩
  obtain ⟨x, hx, hgx⟩ := intermediate_value_Ioo' (by linarith) hcont h0mem
  refine ⟨x, ⟨hx, by linarith⟩, ?_⟩
  rintro y ⟨hy, hgy⟩
  exact strictAntiOn_sin_sub_mul_cos.injOn (Set.Ioo_subset_Icc_self hy)
    (Set.Ioo_subset_Icc_self hx) (by linarith)

/-- The canonical first positive root `x₁ ∈ (π, 3π/2)` of `tan x = x`. -/
noncomputable def x1Root : ℝ := Classical.choose existsUnique_first_root

lemma x1Root_mem_Ioo : x1Root ∈ Set.Ioo π (3 * π / 2) :=
  (Classical.choose_spec existsUnique_first_root).1.1

lemma x1Root_sin_eq : sin x1Root = x1Root * cos x1Root :=
  (Classical.choose_spec existsUnique_first_root).1.2

lemma x1Root_cos_neg : cos x1Root < 0 := by
  have h := x1Root_mem_Ioo
  exact cos_neg_of_pi_div_two_lt_of_lt (by linarith [h.1, pi_pos]) (by linarith [h.2])

lemma x1Root_tan_eq : tan x1Root = x1Root := by
  rw [tan_eq_sin_div_cos, x1Root_sin_eq, mul_div_cancel_right₀ _ x1Root_cos_neg.ne]

/-- Every positive solution of `sin x = x cos x` satisfies `x₁ ≤ x`. -/
theorem x1Root_le_of_pos_root {x : ℝ} (hx0 : 0 < x) (hroot : sin x = x * cos x) :
    x1Root ≤ x := by
  by_contra hlt
  push Not at hlt
  rcases le_or_gt x π with hpi | hpi
  · exact no_root_le_pi hx0 hpi hroot
  · have hxmem : x ∈ Set.Ioo π (3 * π / 2) := ⟨hpi, lt_trans hlt x1Root_mem_Ioo.2⟩
    have heq : x = x1Root := (Classical.choose_spec existsUnique_first_root).2 x ⟨hxmem, hroot⟩
    linarith

/-- Nonnegativity of the radial minimizer profile `1 - sinc r / cos x₁ ≥ 0` on `[0, x₁]`
(Proposition `prop:F1` (a)). -/
theorem uProfile_nonneg_on_Icc {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ x1Root) :
    0 ≤ 1 - Real.sinc r / cos x1Root := by
  have hcneg := x1Root_cos_neg
  have hiff : 0 ≤ 1 - Real.sinc r / cos x1Root ↔ cos x1Root ≤ Real.sinc r := by
    rw [sub_nonneg, div_le_iff_of_neg hcneg, one_mul]
  rw [hiff]
  rcases le_or_gt r π with hrpi | hrpi
  · have hsinc : 0 ≤ Real.sinc r := by
      rcases hr0.eq_or_lt with rfl | hrpos
      · simp
      · rw [Real.sinc_of_ne_zero hrpos.ne']
        exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi hr0 hrpi) hr0
    linarith
  · -- On `[π, x₁]`, `sinc` is antitone because `(sinc t)' = (t cos t - sin t)/t² ≤ 0`.
    have hanti : AntitoneOn Real.sinc (Set.Icc π x1Root) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc π x1Root)
        Real.continuous_sinc.continuousOn ?_ ?_
      · intro t ht
        rw [interior_Icc] at ht
        have ht0 : t ≠ 0 := (lt_trans pi_pos ht.1).ne'
        have hd : HasDerivAt Real.sinc ((t * cos t - sin t) / t ^ 2) t := by
          have hs : Real.sinc =ᶠ[nhds t] fun u => sin u / u := by
            filter_upwards [isOpen_ne.mem_nhds ht0] with u hu
            exact Real.sinc_of_ne_zero hu
          refine HasDerivAt.congr_of_eventuallyEq ?_ hs
          have := (hasDerivAt_sin t).div (hasDerivAt_id' t) ht0
          convert this using 1; ring
        exact hd.differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht0 : t ≠ 0 := (lt_trans pi_pos ht.1).ne'
        have hd : HasDerivAt Real.sinc ((t * cos t - sin t) / t ^ 2) t := by
          have hs : Real.sinc =ᶠ[nhds t] fun u => sin u / u := by
            filter_upwards [isOpen_ne.mem_nhds ht0] with u hu
            exact Real.sinc_of_ne_zero hu
          refine HasDerivAt.congr_of_eventuallyEq ?_ hs
          have := (hasDerivAt_sin t).div (hasDerivAt_id' t) ht0
          convert this using 1; ring
        rw [hd.deriv]
        have hg : 0 ≤ sin t - t * cos t := by
          have h1 := strictAntiOn_sin_sub_mul_cos
            ⟨ht.1.le, le_trans ht.2.le x1Root_mem_Ioo.2.le⟩
            (Set.Ioo_subset_Icc_self x1Root_mem_Ioo) ht.2
          linarith [x1Root_sin_eq]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg t)
    have hle := hanti ⟨hrpi.le, hr1⟩ ⟨x1Root_mem_Ioo.1.le, le_rfl⟩ hr1
    have hx0 : x1Root ≠ 0 := (lt_trans pi_pos x1Root_mem_Ioo.1).ne'
    rw [Real.sinc_of_ne_zero hx0, x1Root_sin_eq, mul_div_cancel_left₀ _ hx0] at hle
    exact hle

/-! ### 29-digit rigorous enclosure of `x₁` (Appendix B.2) -/

private lemma sin_t0_bounds :
    (108626808339692916842169655109277 : ℝ) / 500000000000000000000000000000000
      ≤ sin (219 / 1000 : ℝ) ∧
    sin (219 / 1000 : ℝ)
      ≤ (43450723335877166736867862043711 : ℝ) / 200000000000000000000000000000000 := by
  constructor
  · have h := sinPoly_even_le_sin 5 (t := (219 / 1000 : ℝ)) (by norm_num)
    rw [show (2 * 5 + 2 : ℕ) = 12 by rfl] at h
    simp only [sinPoly, sum_range_succ, sum_range_zero] at h
    norm_num [Nat.factorial] at h
    linarith
  · have h := sin_le_sinPoly_odd 6 (t := (219 / 1000 : ℝ)) (by norm_num)
    rw [show (2 * 6 + 1 : ℕ) = 13 by rfl] at h
    simp only [sinPoly, sum_range_succ, sum_range_zero] at h
    norm_num [Nat.factorial] at h
    linarith

private lemma cos_t0_bounds :
    (488057595484315376893682680108303 : ℝ) / 500000000000000000000000000000000
      ≤ cos (219 / 1000 : ℝ) ∧
    cos (219 / 1000 : ℝ)
      ≤ (976115190968630753787365360216607 : ℝ) / 1000000000000000000000000000000000 := by
  constructor
  · have h := cosPoly_even_le_cos 5 (t := (219 / 1000 : ℝ)) (by norm_num)
    rw [show (2 * 5 + 2 : ℕ) = 12 by rfl] at h
    simp only [cosPoly, sum_range_succ, sum_range_zero] at h
    norm_num [Nat.factorial] at h
    linarith
  · have h := cos_le_cosPoly_odd 6 (t := (219 / 1000 : ℝ)) (by norm_num)
    rw [show (2 * 6 + 1 : ℕ) = 13 by rfl] at h
    simp only [cosPoly, sum_range_succ, sum_range_zero] at h
    norm_num [Nat.factorial] at h
    linarith

private lemma sin_sub_mul_cos_eq (x : ℝ) :
    sin x - x * cos x = x * sin (3 * π / 2 - x) - cos (3 * π / 2 - x) := by
  have hs : sin x = -cos (3 * π / 2 - x) := by
    have h1 : x = (3 * π / 2 - (3 * π / 2 - x)) := by ring
    conv_lhs => rw [h1, show 3 * π / 2 - (3 * π / 2 - x) = (π / 2 - (3 * π / 2 - x)) + π by ring]
    rw [sin_add_pi, sin_pi_div_two_sub]
  have hc : cos x = -sin (3 * π / 2 - x) := by
    have h1 : x = (3 * π / 2 - (3 * π / 2 - x)) := by ring
    conv_lhs => rw [h1, show 3 * π / 2 - (3 * π / 2 - x) = (π / 2 - (3 * π / 2 - x)) + π by ring]
    rw [cos_add_pi, cos_pi_div_two_sub]
  rw [hs, hc]
  ring

private lemma strictMonoOn_shifted (x : ℝ) (hx : 0 < x) :
    StrictMonoOn (fun t : ℝ => x * sin t - cos t) (Set.Icc 0 (π / 2)) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun u : ℝ => x * sin u - cos u) (x * cos t + sin t) t := by
    intro t
    have h := ((hasDerivAt_sin t).const_mul x).sub (hasDerivAt_cos t)
    convert h using 1; ring
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (π / 2))
    (fun t _ => (hd t).continuousAt.continuousWithinAt) ?_
  intro t ht
  rw [interior_Icc] at ht
  rw [(hd t).deriv]
  have hc : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], ht.2⟩
  have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, pi_pos])
  nlinarith

/-- **Appendix B.2**: rigorous 29-digit enclosure of `x₁` (first positive root of `tan x = x`). -/
theorem x1Root_enclosure :
    (449340945790906417530788092727 : ℝ) / 100000000000000000000000000000 < x1Root ∧
    x1Root < (449340945790906417530788092729 : ℝ) / 100000000000000000000000000000 := by
  have hplo := pi_lower_d33
  have hphi := pi_upper_d33
  obtain ⟨hs0l, hs0h⟩ := sin_t0_bounds
  obtain ⟨hc0l, hc0h⟩ := cos_t0_bounds
  set xlo : ℝ := 449340945790906417530788092727 / 100000000000000000000000000000
  set xhi : ℝ := 449340945790906417530788092729 / 100000000000000000000000000000
  set t0 : ℝ := 219 / 1000
  constructor
  · -- Show `0 < sin xlo - xlo * cos xlo`
    set D1 : ℝ := 5119381093579403478963087687 / 250000000000000000000000000000000
    have hD1_nonneg : 0 ≤ D1 := by positivity
    have ht_le : t0 - D1 ≤ 3 * π / 2 - xlo := by
      have : t0 + xlo - 3 * ((1570796326794896619231321691639751 : ℝ)
          / 500000000000000000000000000000000) / 2 ≤ D1 := by
        norm_num [t0, xlo, D1]
      linarith
    have hmono := (strictMonoOn_shifted xlo (by norm_num [xlo])).monotoneOn
      (show t0 - D1 ∈ Set.Icc 0 (π / 2) by constructor <;> [norm_num [t0, D1]; linarith])
      (show 3 * π / 2 - xlo ∈ Set.Icc 0 (π / 2) by constructor <;> linarith) ht_le
    have hcos_l := cosPoly_even_le_cos 1 hD1_nonneg
    have hcos_h := cos_le_cosPoly_odd 1 hD1_nonneg
    have hsin_h := sin_le_sinPoly_odd 1 hD1_nonneg
    rw [show (2 * 1 + 2 : ℕ) = 4 by rfl] at hcos_l
    rw [show (2 * 1 + 1 : ℕ) = 3 by rfl] at hcos_h hsin_h
    simp only [cosPoly, sinPoly, sum_range_succ, sum_range_zero] at hcos_l hcos_h hsin_h
    norm_num [Nat.factorial] at hcos_l hcos_h hsin_h
    have hsin_sub : sin (t0 - D1) = sin t0 * cos D1 - cos t0 * sin D1 := sin_sub t0 D1
    have hcos_sub : cos (t0 - D1) = cos t0 * cos D1 + sin t0 * sin D1 := cos_sub t0 D1
    have hsinD1_nn : 0 ≤ sin D1 :=
      sin_nonneg_of_nonneg_of_le_pi hD1_nonneg (by linarith [show D1 ≤ 1 by norm_num [D1]])
    have hcosD1_nn : 0 ≤ cos D1 :=
      cos_nonneg_of_mem_Icc ⟨by linarith [show D1 ≤ 1 by norm_num [D1]],
        by linarith [show D1 ≤ 1 by norm_num [D1]]⟩
    have hsin1 : (108626808339692916842169655109277 : ℝ) / 500000000000000000000000000000000
          * (1 - D1 ^ 2 / 2 + D1 ^ 4 / 24 - D1 ^ 6 / 720)
        - (976115190968630753787365360216607 : ℝ) / 1000000000000000000000000000000000
          * (D1 - D1 ^ 3 / 6 + D1 ^ 5 / 120) ≤ sin (t0 - D1) := by
      rw [hsin_sub]
      have h1 : (108626808339692916842169655109277 : ℝ) / 500000000000000000000000000000000
          * (1 - D1 ^ 2 / 2 + D1 ^ 4 / 24 - D1 ^ 6 / 720) ≤ sin t0 * cos D1 := by
        have hcl : 1 - D1 ^ 2 / 2 + D1 ^ 4 / 24 - D1 ^ 6 / 720 ≤ cos D1 := by
          norm_num at hcos_l ⊢; linarith
        have hcl_nn : 0 ≤ 1 - D1 ^ 2 / 2 + D1 ^ 4 / 24 - D1 ^ 6 / 720 := by norm_num [D1]
        exact mul_le_mul hs0l hcl hcl_nn (by linarith)
      have h2 : cos t0 * sin D1 ≤
          (976115190968630753787365360216607 : ℝ) / 1000000000000000000000000000000000
          * (D1 - D1 ^ 3 / 6 + D1 ^ 5 / 120) := by
        have hsh : sin D1 ≤ D1 - D1 ^ 3 / 6 + D1 ^ 5 / 120 := by
          norm_num at hsin_h ⊢; linarith
        exact mul_le_mul hc0h hsh hsinD1_nn (by norm_num)
      linarith
    have hcos1 : cos (t0 - D1) ≤
        (976115190968630753787365360216607 : ℝ) / 1000000000000000000000000000000000
          * (1 - D1 ^ 2 / 2 + D1 ^ 4 / 24)
        + (43450723335877166736867862043711 : ℝ) / 200000000000000000000000000000000
          * (D1 - D1 ^ 3 / 6 + D1 ^ 5 / 120) := by
      rw [hcos_sub]
      have h1 : cos t0 * cos D1 ≤
          (976115190968630753787365360216607 : ℝ) / 1000000000000000000000000000000000
          * (1 - D1 ^ 2 / 2 + D1 ^ 4 / 24) := by
        have hch : cos D1 ≤ 1 - D1 ^ 2 / 2 + D1 ^ 4 / 24 := by
          norm_num at hcos_h ⊢; linarith
        exact mul_le_mul hc0h hch hcosD1_nn (by norm_num)
      have h2 : sin t0 * sin D1 ≤
          (43450723335877166736867862043711 : ℝ) / 200000000000000000000000000000000
          * (D1 - D1 ^ 3 / 6 + D1 ^ 5 / 120) := by
        have hsh : sin D1 ≤ D1 - D1 ^ 3 / 6 + D1 ^ 5 / 120 := by
          norm_num at hsin_h ⊢; linarith
        exact mul_le_mul hs0h hsh hsinD1_nn (by norm_num)
      linarith
    have hnum : (0 : ℝ) <
        xlo * ((108626808339692916842169655109277 : ℝ) / 500000000000000000000000000000000
          * (1 - D1 ^ 2 / 2 + D1 ^ 4 / 24 - D1 ^ 6 / 720)
        - (976115190968630753787365360216607 : ℝ) / 1000000000000000000000000000000000
          * (D1 - D1 ^ 3 / 6 + D1 ^ 5 / 120))
        - ((976115190968630753787365360216607 : ℝ) / 1000000000000000000000000000000000
          * (1 - D1 ^ 2 / 2 + D1 ^ 4 / 24)
        + (43450723335877166736867862043711 : ℝ) / 200000000000000000000000000000000
          * (D1 - D1 ^ 3 / 6 + D1 ^ 5 / 120)) := by
      norm_num [xlo, D1]
    have hgpos : 0 < sin xlo - xlo * cos xlo := by
      rw [sin_sub_mul_cos_eq]
      have hxlo_pos : 0 < xlo := by norm_num [xlo]
      have : xlo * sin (t0 - D1) - cos (t0 - D1) ≤ xlo * sin (3 * π / 2 - xlo) - cos (3 * π / 2 - xlo) := hmono
      nlinarith
    by_contra hge
    push Not at hge
    have hxlo_mem : xlo ∈ Set.Icc π (3 * π / 2) := by
      have hpi32 : π < 3.2 := by linarith only [hphi]
      have hxlo32 : (3.2 : ℝ) < xlo := by norm_num [xlo]
      have hxlo46 : xlo < 4.6 := by norm_num [xlo]
      have hpi31 : (3.1 : ℝ) < π := by linarith only [hplo]
      exact ⟨le_of_lt (lt_trans hpi32 hxlo32),
        le_of_lt (lt_trans hxlo46 (by linarith only [hpi31]))⟩
    have hle := strictAntiOn_sin_sub_mul_cos.antitoneOn
      (Set.Ioo_subset_Icc_self x1Root_mem_Ioo) hxlo_mem hge
    linarith [x1Root_sin_eq]
  · -- Show `sin xhi - xhi * cos xhi < 0`
    set D2 : ℝ := 4095504874863522783170474149 / 200000000000000000000000000000000
    have hD2_nonneg : 0 ≤ D2 := by positivity
    have ht_le : 3 * π / 2 - xhi ≤ t0 - D2 := by
      have : D2 ≤ t0 + xhi - 3 * ((3141592653589793238462643383279503 : ℝ)
          / 1000000000000000000000000000000000) / 2 := by
        norm_num [t0, xhi, D2]
      linarith
    have hmono := (strictMonoOn_shifted xhi (by norm_num [xhi])).monotoneOn
      (show 3 * π / 2 - xhi ∈ Set.Icc 0 (π / 2) by constructor <;> linarith)
      (show t0 - D2 ∈ Set.Icc 0 (π / 2) by constructor <;> [norm_num [t0, D2]; linarith]) ht_le
    have hcos_l := cosPoly_even_le_cos 1 hD2_nonneg
    have hcos_h := cos_le_cosPoly_odd 1 hD2_nonneg
    have hsin_l := sinPoly_even_le_sin 1 hD2_nonneg
    rw [show (2 * 1 + 2 : ℕ) = 4 by rfl] at hcos_l hsin_l
    rw [show (2 * 1 + 1 : ℕ) = 3 by rfl] at hcos_h
    simp only [cosPoly, sinPoly, sum_range_succ, sum_range_zero] at hcos_l hcos_h hsin_l
    norm_num [Nat.factorial] at hcos_l hcos_h hsin_l
    have hsin_sub : sin (t0 - D2) = sin t0 * cos D2 - cos t0 * sin D2 := sin_sub t0 D2
    have hcos_sub : cos (t0 - D2) = cos t0 * cos D2 + sin t0 * sin D2 := cos_sub t0 D2
    have hcosD2_nn : 0 ≤ cos D2 :=
      cos_nonneg_of_mem_Icc ⟨by linarith [show D2 ≤ 1 by norm_num [D2]],
        by linarith [show D2 ≤ 1 by norm_num [D2]]⟩
    have hsin2 : sin (t0 - D2) ≤
        (43450723335877166736867862043711 : ℝ) / 200000000000000000000000000000000
          * (1 - D2 ^ 2 / 2 + D2 ^ 4 / 24)
        - (488057595484315376893682680108303 : ℝ) / 500000000000000000000000000000000
          * (D2 - D2 ^ 3 / 6 + D2 ^ 5 / 120 - D2 ^ 7 / 5040) := by
      rw [hsin_sub]
      have h1 : sin t0 * cos D2 ≤
          (43450723335877166736867862043711 : ℝ) / 200000000000000000000000000000000
          * (1 - D2 ^ 2 / 2 + D2 ^ 4 / 24) := by
        have hch : cos D2 ≤ 1 - D2 ^ 2 / 2 + D2 ^ 4 / 24 := by
          norm_num at hcos_h ⊢; linarith
        exact mul_le_mul hs0h hch hcosD2_nn (by norm_num)
      have h2 : (488057595484315376893682680108303 : ℝ) / 500000000000000000000000000000000
          * (D2 - D2 ^ 3 / 6 + D2 ^ 5 / 120 - D2 ^ 7 / 5040) ≤ cos t0 * sin D2 := by
        have hsl : D2 - D2 ^ 3 / 6 + D2 ^ 5 / 120 - D2 ^ 7 / 5040 ≤ sin D2 := by
          norm_num at hsin_l ⊢; linarith
        have hsl_nn : 0 ≤ D2 - D2 ^ 3 / 6 + D2 ^ 5 / 120 - D2 ^ 7 / 5040 := by norm_num [D2]
        exact mul_le_mul hc0l hsl hsl_nn (by linarith)
      linarith
    have hcos2 :
        (488057595484315376893682680108303 : ℝ) / 500000000000000000000000000000000
          * (1 - D2 ^ 2 / 2 + D2 ^ 4 / 24 - D2 ^ 6 / 720)
        + (108626808339692916842169655109277 : ℝ) / 500000000000000000000000000000000
          * (D2 - D2 ^ 3 / 6 + D2 ^ 5 / 120 - D2 ^ 7 / 5040) ≤ cos (t0 - D2) := by
      rw [hcos_sub]
      have h1 : (488057595484315376893682680108303 : ℝ) / 500000000000000000000000000000000
          * (1 - D2 ^ 2 / 2 + D2 ^ 4 / 24 - D2 ^ 6 / 720) ≤ cos t0 * cos D2 := by
        have hcl : 1 - D2 ^ 2 / 2 + D2 ^ 4 / 24 - D2 ^ 6 / 720 ≤ cos D2 := by
          norm_num at hcos_l ⊢; linarith
        have hcl_nn : 0 ≤ 1 - D2 ^ 2 / 2 + D2 ^ 4 / 24 - D2 ^ 6 / 720 := by norm_num [D2]
        exact mul_le_mul hc0l hcl hcl_nn (by linarith)
      have h2 : (108626808339692916842169655109277 : ℝ) / 500000000000000000000000000000000
          * (D2 - D2 ^ 3 / 6 + D2 ^ 5 / 120 - D2 ^ 7 / 5040) ≤ sin t0 * sin D2 := by
        have hsl : D2 - D2 ^ 3 / 6 + D2 ^ 5 / 120 - D2 ^ 7 / 5040 ≤ sin D2 := by
          norm_num at hsin_l ⊢; linarith
        have hsl_nn : 0 ≤ D2 - D2 ^ 3 / 6 + D2 ^ 5 / 120 - D2 ^ 7 / 5040 := by norm_num [D2]
        exact mul_le_mul hs0l hsl hsl_nn (by linarith)
      linarith
    have hnum :
        xhi * ((43450723335877166736867862043711 : ℝ) / 200000000000000000000000000000000
          * (1 - D2 ^ 2 / 2 + D2 ^ 4 / 24)
        - (488057595484315376893682680108303 : ℝ) / 500000000000000000000000000000000
          * (D2 - D2 ^ 3 / 6 + D2 ^ 5 / 120 - D2 ^ 7 / 5040))
        - ((488057595484315376893682680108303 : ℝ) / 500000000000000000000000000000000
          * (1 - D2 ^ 2 / 2 + D2 ^ 4 / 24 - D2 ^ 6 / 720)
        + (108626808339692916842169655109277 : ℝ) / 500000000000000000000000000000000
          * (D2 - D2 ^ 3 / 6 + D2 ^ 5 / 120 - D2 ^ 7 / 5040)) < 0 := by
      norm_num [xhi, D2]
    have hgneg : sin xhi - xhi * cos xhi < 0 := by
      rw [sin_sub_mul_cos_eq]
      have hxhi_pos : 0 < xhi := by norm_num [xhi]
      have : xhi * sin (3 * π / 2 - xhi) - cos (3 * π / 2 - xhi) ≤ xhi * sin (t0 - D2) - cos (t0 - D2) := hmono
      nlinarith
    by_contra hle
    push Not at hle
    have hxhi_mem : xhi ∈ Set.Icc π (3 * π / 2) := by
      have hpi32 : π < 3.2 := by linarith only [hphi]
      have hxhi32 : (3.2 : ℝ) < xhi := by norm_num [xhi]
      have hxhi46 : xhi < 4.6 := by norm_num [xhi]
      have hpi31 : (3.1 : ℝ) < π := by linarith only [hplo]
      exact ⟨le_of_lt (lt_trans hpi32 hxhi32),
        le_of_lt (lt_trans hxhi46 (by linarith only [hpi31]))⟩
    have hge := strictAntiOn_sin_sub_mul_cos.antitoneOn hxhi_mem
      (Set.Ioo_subset_Icc_self x1Root_mem_Ioo) hle
    linarith [x1Root_sin_eq]

/-! ### Closed-form constants `F[1]`, `c_e`, `c_α` and their Appendix B.2 enclosures -/

/-- Closed form of `F[1]` from Proposition `prop:F1` (b):
`(7/3)(3/10)^(3/7)(3π/10)^(2/7) x₁^(6/7)`. -/
noncomputable def F1Closed (x : ℝ) : ℝ :=
  7 / 3 * (3 / 10 : ℝ) ^ (3 / 7 : ℝ) * (3 * π / 10) ^ (2 / 7 : ℝ) * x ^ (6 / 7 : ℝ)

/-- `c_e = (6π²)^(-4/7) F[1]` (Appendix B.2). -/
noncomputable def cEClosed (F1 : ℝ) : ℝ :=
  (6 * π ^ 2) ^ (-(4 / 7) : ℝ) * F1

/-- `c_α = (4π)^(2/7) c_e = (6π²)^(-4/7)(4π)^(2/7) F[1]` (`eq:calpha`). -/
noncomputable def cAlphaClosed (F1 : ℝ) : ℝ :=
  (4 * π) ^ (2 / 7 : ℝ) * cEClosed F1

private lemma F1Closed_pow_seven {x : ℝ} (hx : 0 < x) :
    F1Closed x ^ 7 = (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * π / 10) ^ 2 * x ^ 6 := by
  have hpi := pi_pos
  unfold F1Closed
  have h1 : ((3 / 10 : ℝ) ^ (3 / 7 : ℝ)) ^ 7 = (3 / 10 : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h2 : ((3 * π / 10) ^ (2 / 7 : ℝ)) ^ 7 = (3 * π / 10) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have h3 : (x ^ (6 / 7 : ℝ)) ^ 7 = x ^ 6 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  calc (7 / 3 * (3 / 10 : ℝ) ^ (3 / 7 : ℝ) * (3 * π / 10) ^ (2 / 7 : ℝ) * x ^ (6 / 7 : ℝ)) ^ 7
      = (7 / 3 : ℝ) ^ 7 * ((3 / 10 : ℝ) ^ (3 / 7 : ℝ)) ^ 7
          * ((3 * π / 10) ^ (2 / 7 : ℝ)) ^ 7 * (x ^ (6 / 7 : ℝ)) ^ 7 := by ring
    _ = _ := by rw [h1, h2, h3]

private lemma cEClosed_pow_seven {F1 : ℝ} :
    cEClosed F1 ^ 7 * (6 * π ^ 2) ^ 4 = F1 ^ 7 := by
  have hpi := pi_pos
  unfold cEClosed
  have h1 : ((6 * π ^ 2) ^ (-(4 / 7) : ℝ)) ^ 7 * (6 * π ^ 2) ^ 4 = 1 := by
    rw [← Real.rpow_natCast ((6 * π ^ 2) ^ _), ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (6 * π ^ 2), ← Real.rpow_add (by positivity)]
    norm_num
  calc ((6 * π ^ 2) ^ (-(4 / 7) : ℝ) * F1) ^ 7 * (6 * π ^ 2) ^ 4
      = (((6 * π ^ 2) ^ (-(4 / 7) : ℝ)) ^ 7 * (6 * π ^ 2) ^ 4) * F1 ^ 7 := by ring
    _ = F1 ^ 7 := by rw [h1, one_mul]

private lemma cAlphaClosed_pow_seven {F1 : ℝ} :
    cAlphaClosed F1 ^ 7 * (6 * π ^ 2) ^ 4 = (4 * π) ^ 2 * F1 ^ 7 := by
  have hpi := pi_pos
  unfold cAlphaClosed
  have h1 : ((4 * π) ^ (2 / 7 : ℝ)) ^ 7 = (4 * π) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  calc ((4 * π) ^ (2 / 7 : ℝ) * cEClosed F1) ^ 7 * (6 * π ^ 2) ^ 4
      = ((4 * π) ^ (2 / 7 : ℝ)) ^ 7 * (cEClosed F1 ^ 7 * (6 * π ^ 2) ^ 4) := by ring
    _ = (4 * π) ^ 2 * F1 ^ 7 := by rw [h1, cEClosed_pow_seven]

private lemma pow_seven_lt_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a < b ↔ a ^ 7 < b ^ 7 :=
  ⟨fun h => pow_lt_pow_left₀ h ha (by norm_num),
   fun h => lt_of_pow_lt_pow_left₀ 7 hb h⟩

/-- **Appendix B.2**: rigorous 27-digit enclosure of `F[1]`. -/
theorem F1Closed_enclosure :
    (4964615752497504363152959214 : ℝ) / 1000000000000000000000000000 < F1Closed x1Root ∧
    F1Closed x1Root < (4964615752497504363152959215 : ℝ) / 1000000000000000000000000000 := by
  have hpi := pi_pos
  have hplo := pi_lower_d33
  have hphi := pi_upper_d33
  obtain ⟨hxlo, hxhi⟩ := x1Root_enclosure
  have hx0 : 0 < x1Root := lt_trans (by norm_num) hxlo
  have hF0 : 0 ≤ F1Closed x1Root := by unfold F1Closed; positivity
  set Plo : ℝ := 1570796326794896619231321691639751 / 500000000000000000000000000000000
  set Phi : ℝ := 3141592653589793238462643383279503 / 1000000000000000000000000000000000
  set xlo : ℝ := 449340945790906417530788092727 / 100000000000000000000000000000
  set xhi : ℝ := 449340945790906417530788092729 / 100000000000000000000000000000
  constructor
  · rw [pow_seven_lt_iff (by norm_num) hF0, F1Closed_pow_seven hx0]
    have h1 : (3 * Plo / 10) ^ 2 ≤ (3 * π / 10) ^ 2 := by gcongr
    have h2 : xlo ^ 6 < x1Root ^ 6 := pow_lt_pow_left₀ hxlo (by norm_num [xlo]) (by norm_num)
    have h3 : (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * Plo / 10) ^ 2 * xlo ^ 6
        < (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * π / 10) ^ 2 * x1Root ^ 6 := by
      have ha : (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * Plo / 10) ^ 2
          ≤ (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * π / 10) ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      calc (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * Plo / 10) ^ 2 * xlo ^ 6
          ≤ (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * π / 10) ^ 2 * xlo ^ 6 :=
            mul_le_mul_of_nonneg_right ha (by norm_num [xlo])
        _ < (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * π / 10) ^ 2 * x1Root ^ 6 :=
            mul_lt_mul_of_pos_left h2 (by positivity)
    have hnum : ((4964615752497504363152959214 : ℝ) / 1000000000000000000000000000) ^ 7
        ≤ (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * Plo / 10) ^ 2 * xlo ^ 6 := by
      norm_num [Plo, xlo]
    linarith
  · rw [pow_seven_lt_iff hF0 (by norm_num), F1Closed_pow_seven hx0]
    have h1 : (3 * π / 10) ^ 2 ≤ (3 * Phi / 10) ^ 2 := by gcongr
    have h2 : x1Root ^ 6 < xhi ^ 6 := pow_lt_pow_left₀ hxhi hx0.le (by norm_num)
    have h3 : (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * π / 10) ^ 2 * x1Root ^ 6
        < (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * Phi / 10) ^ 2 * xhi ^ 6 := by
      have ha : (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * π / 10) ^ 2
          ≤ (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * Phi / 10) ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      calc (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * π / 10) ^ 2 * x1Root ^ 6
          ≤ (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * Phi / 10) ^ 2 * x1Root ^ 6 :=
            mul_le_mul_of_nonneg_right ha (by positivity)
        _ < (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * Phi / 10) ^ 2 * xhi ^ 6 :=
            mul_lt_mul_of_pos_left h2 (by norm_num [Phi])
    have hnum : (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * Phi / 10) ^ 2 * xhi ^ 6
        ≤ ((4964615752497504363152959215 : ℝ) / 1000000000000000000000000000) ^ 7 := by
      norm_num [Phi, xhi]
    linarith

/-- **Appendix B.2**: rigorous 29-digit enclosure of `c_e = (6π²)^(-4/7) F[1]`. -/
theorem cEClosed_enclosure :
    (48201050176893950665949395426 : ℝ) / 100000000000000000000000000000 < cEClosed (F1Closed x1Root) ∧
    cEClosed (F1Closed x1Root) < (48201050176893950665949395427 : ℝ) / 100000000000000000000000000000 := by
  have hpi := pi_pos
  have hplo := pi_lower_d33
  have hphi := pi_upper_d33
  obtain ⟨hxlo, hxhi⟩ := x1Root_enclosure
  have hx0 : 0 < x1Root := lt_trans (by norm_num) hxlo
  have hce0 : 0 ≤ cEClosed (F1Closed x1Root) := by unfold cEClosed F1Closed; positivity
  set Plo : ℝ := 1570796326794896619231321691639751 / 500000000000000000000000000000000
  set Phi : ℝ := 3141592653589793238462643383279503 / 1000000000000000000000000000000000
  set xlo : ℝ := 449340945790906417530788092727 / 100000000000000000000000000000
  set xhi : ℝ := 449340945790906417530788092729 / 100000000000000000000000000000
  have hden_pos : 0 < (6 * π ^ 2) ^ 4 := by positivity
  constructor
  · rw [pow_seven_lt_iff (by norm_num) hce0]
    rw [← mul_lt_mul_iff_left₀ hden_pos, cEClosed_pow_seven, F1Closed_pow_seven hx0]
    have h6hi : (6 * π ^ 2) ^ 4 ≤ (6 * Phi ^ 2) ^ 4 := by gcongr
    have h1 : (3 * Plo / 10) ^ 2 ≤ (3 * π / 10) ^ 2 := by gcongr
    have h2 : xlo ^ 6 < x1Root ^ 6 := pow_lt_pow_left₀ hxlo (by norm_num [xlo]) (by norm_num)
    have hR : (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * Plo / 10) ^ 2 * xlo ^ 6
        < (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * π / 10) ^ 2 * x1Root ^ 6 := by
      have ha : (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * Plo / 10) ^ 2
          ≤ (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * π / 10) ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      calc (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * Plo / 10) ^ 2 * xlo ^ 6
          ≤ (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * π / 10) ^ 2 * xlo ^ 6 :=
            mul_le_mul_of_nonneg_right ha (by norm_num [xlo])
        _ < (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * π / 10) ^ 2 * x1Root ^ 6 :=
            mul_lt_mul_of_pos_left h2 (by positivity)
    have hL : ((48201050176893950665949395426 : ℝ) / 100000000000000000000000000000) ^ 7
          * (6 * π ^ 2) ^ 4
        ≤ ((48201050176893950665949395426 : ℝ) / 100000000000000000000000000000) ^ 7
          * (6 * Phi ^ 2) ^ 4 := mul_le_mul_of_nonneg_left h6hi (by positivity)
    have hnum : ((48201050176893950665949395426 : ℝ) / 100000000000000000000000000000) ^ 7
          * (6 * Phi ^ 2) ^ 4
        ≤ (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * Plo / 10) ^ 2 * xlo ^ 6 := by
      norm_num [Plo, Phi, xlo]
    linarith
  · rw [pow_seven_lt_iff hce0 (by norm_num)]
    rw [← mul_lt_mul_iff_left₀ hden_pos, cEClosed_pow_seven, F1Closed_pow_seven hx0]
    have h6lo : (6 * Plo ^ 2) ^ 4 ≤ (6 * π ^ 2) ^ 4 := by gcongr
    have h1 : (3 * π / 10) ^ 2 ≤ (3 * Phi / 10) ^ 2 := by gcongr
    have h2 : x1Root ^ 6 < xhi ^ 6 := pow_lt_pow_left₀ hxhi hx0.le (by norm_num)
    have hL : (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * π / 10) ^ 2 * x1Root ^ 6
        < (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * Phi / 10) ^ 2 * xhi ^ 6 := by
      have ha : (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * π / 10) ^ 2
          ≤ (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * Phi / 10) ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      calc (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * π / 10) ^ 2 * x1Root ^ 6
          ≤ (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * Phi / 10) ^ 2 * x1Root ^ 6 :=
            mul_le_mul_of_nonneg_right ha (by positivity)
        _ < (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * Phi / 10) ^ 2 * xhi ^ 6 :=
            mul_lt_mul_of_pos_left h2 (by norm_num [Phi])
    have hR : ((48201050176893950665949395427 : ℝ) / 100000000000000000000000000000) ^ 7
          * (6 * Plo ^ 2) ^ 4
        ≤ ((48201050176893950665949395427 : ℝ) / 100000000000000000000000000000) ^ 7
          * (6 * π ^ 2) ^ 4 := mul_le_mul_of_nonneg_left h6lo (by positivity)
    have hnum : (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * Phi / 10) ^ 2 * xhi ^ 6
        ≤ ((48201050176893950665949395427 : ℝ) / 100000000000000000000000000000) ^ 7
          * (6 * Plo ^ 2) ^ 4 := by
      norm_num [Plo, Phi, xhi]
    linarith

/-- **Appendix B.2 & Section 1.2**: rigorous 28-digit enclosure of `c_α = (4π)^(2/7) c_e`. -/
theorem cAlphaClosed_enclosure :
    (9933824009729449788048457056 : ℝ) / 10000000000000000000000000000 < cAlphaClosed (F1Closed x1Root) ∧
    cAlphaClosed (F1Closed x1Root) < (9933824009729449788048457057 : ℝ) / 10000000000000000000000000000 := by
  have hpi := pi_pos
  have hplo := pi_lower_d33
  have hphi := pi_upper_d33
  obtain ⟨hxlo, hxhi⟩ := x1Root_enclosure
  have hx0 : 0 < x1Root := lt_trans (by norm_num) hxlo
  have hca0 : 0 ≤ cAlphaClosed (F1Closed x1Root) := by
    unfold cAlphaClosed cEClosed F1Closed; positivity
  set Plo : ℝ := 1570796326794896619231321691639751 / 500000000000000000000000000000000
  set Phi : ℝ := 3141592653589793238462643383279503 / 1000000000000000000000000000000000
  set xlo : ℝ := 449340945790906417530788092727 / 100000000000000000000000000000
  set xhi : ℝ := 449340945790906417530788092729 / 100000000000000000000000000000
  have hden_pos : 0 < (6 * π ^ 2) ^ 4 := by positivity
  constructor
  · rw [pow_seven_lt_iff (by norm_num) hca0]
    rw [← mul_lt_mul_iff_left₀ hden_pos, cAlphaClosed_pow_seven, F1Closed_pow_seven hx0]
    have h6hi : (6 * π ^ 2) ^ 4 ≤ (6 * Phi ^ 2) ^ 4 := by gcongr
    have h4lo : (4 * Plo) ^ 2 ≤ (4 * π) ^ 2 := by gcongr
    have h1 : (3 * Plo / 10) ^ 2 ≤ (3 * π / 10) ^ 2 := by gcongr
    have h2 : xlo ^ 6 < x1Root ^ 6 := pow_lt_pow_left₀ hxlo (by norm_num [xlo]) (by norm_num)
    have hF : (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * Plo / 10) ^ 2 * xlo ^ 6
        < (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * π / 10) ^ 2 * x1Root ^ 6 := by
      have ha : (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * Plo / 10) ^ 2
          ≤ (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * π / 10) ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      calc (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * Plo / 10) ^ 2 * xlo ^ 6
          ≤ (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * π / 10) ^ 2 * xlo ^ 6 :=
            mul_le_mul_of_nonneg_right ha (by norm_num [xlo])
        _ < (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * π / 10) ^ 2 * x1Root ^ 6 :=
            mul_lt_mul_of_pos_left h2 (by positivity)
    have hR : (4 * Plo) ^ 2 * ((7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * Plo / 10) ^ 2 * xlo ^ 6)
        < (4 * π) ^ 2 * ((7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * π / 10) ^ 2 * x1Root ^ 6) :=
      calc (4 * Plo) ^ 2 * ((7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * Plo / 10) ^ 2 * xlo ^ 6)
          ≤ (4 * π) ^ 2 * ((7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * Plo / 10) ^ 2 * xlo ^ 6) :=
            mul_le_mul_of_nonneg_right h4lo (by norm_num [Plo, xlo])
        _ < (4 * π) ^ 2 * ((7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * π / 10) ^ 2 * x1Root ^ 6) :=
            mul_lt_mul_of_pos_left hF (by positivity)
    have hL : ((9933824009729449788048457056 : ℝ) / 10000000000000000000000000000) ^ 7
          * (6 * π ^ 2) ^ 4
        ≤ ((9933824009729449788048457056 : ℝ) / 10000000000000000000000000000) ^ 7
          * (6 * Phi ^ 2) ^ 4 := mul_le_mul_of_nonneg_left h6hi (by positivity)
    have hnum : ((9933824009729449788048457056 : ℝ) / 10000000000000000000000000000) ^ 7
          * (6 * Phi ^ 2) ^ 4
        ≤ (4 * Plo) ^ 2 * ((7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * Plo / 10) ^ 2 * xlo ^ 6) := by
      norm_num [Plo, Phi, xlo]
    linarith
  · rw [pow_seven_lt_iff hca0 (by norm_num)]
    rw [← mul_lt_mul_iff_left₀ hden_pos, cAlphaClosed_pow_seven, F1Closed_pow_seven hx0]
    have h6lo : (6 * Plo ^ 2) ^ 4 ≤ (6 * π ^ 2) ^ 4 := by gcongr
    have h4hi : (4 * π) ^ 2 ≤ (4 * Phi) ^ 2 := by gcongr
    have h1 : (3 * π / 10) ^ 2 ≤ (3 * Phi / 10) ^ 2 := by gcongr
    have h2 : x1Root ^ 6 < xhi ^ 6 := pow_lt_pow_left₀ hxhi hx0.le (by norm_num)
    have hF : (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * π / 10) ^ 2 * x1Root ^ 6
        < (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * Phi / 10) ^ 2 * xhi ^ 6 := by
      have ha : (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * π / 10) ^ 2
          ≤ (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * Phi / 10) ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      calc (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * π / 10) ^ 2 * x1Root ^ 6
          ≤ (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * Phi / 10) ^ 2 * x1Root ^ 6 :=
            mul_le_mul_of_nonneg_right ha (by positivity)
        _ < (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * Phi / 10) ^ 2 * xhi ^ 6 :=
            mul_lt_mul_of_pos_left h2 (by norm_num [Phi])
    have hL : (4 * π) ^ 2 * ((7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * π / 10) ^ 2 * x1Root ^ 6)
        < (4 * Phi) ^ 2 * ((7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * Phi / 10) ^ 2 * xhi ^ 6) :=
      calc (4 * π) ^ 2 * ((7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * π / 10) ^ 2 * x1Root ^ 6)
          ≤ (4 * Phi) ^ 2 * ((7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * π / 10) ^ 2 * x1Root ^ 6) :=
            mul_le_mul_of_nonneg_right h4hi (by positivity)
        _ < (4 * Phi) ^ 2 * ((7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * Phi / 10) ^ 2 * xhi ^ 6) :=
            mul_lt_mul_of_pos_left hF (by norm_num [Phi])
    have hR : ((9933824009729449788048457057 : ℝ) / 10000000000000000000000000000) ^ 7
          * (6 * Plo ^ 2) ^ 4
        ≤ ((9933824009729449788048457057 : ℝ) / 10000000000000000000000000000) ^ 7
          * (6 * π ^ 2) ^ 4 := mul_le_mul_of_nonneg_left h6lo (by positivity)
    have hnum : (4 * Phi) ^ 2 * ((7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * Phi / 10) ^ 2 * xhi ^ 6)
        ≤ ((9933824009729449788048457057 : ℝ) / 10000000000000000000000000000) ^ 7
          * (6 * Plo ^ 2) ^ 4 := by
      norm_num [Plo, Phi, xhi]
    linarith

/-- **Remark 3.6 (`rem:window`) & Appendix B.2**: crossover constants `2π c_α = 6.2416...`
and `8π² c_e = 38.058...`. -/
theorem crossover_constants_enclosure :
    (6.2416 : ℝ) < 2 * π * cAlphaClosed (F1Closed x1Root) ∧
    2 * π * cAlphaClosed (F1Closed x1Root) < 6.2417 ∧
    (38.058 : ℝ) < 8 * π ^ 2 * cEClosed (F1Closed x1Root) ∧
    8 * π ^ 2 * cEClosed (F1Closed x1Root) < 38.059 := by
  have hplo := pi_lower_d33
  have hphi := pi_upper_d33
  obtain ⟨hcel, hceh⟩ := cEClosed_enclosure
  obtain ⟨hcal, hcah⟩ := cAlphaClosed_enclosure
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · have hp2l : (3.14159 : ℝ) ^ 2 ≤ π ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    nlinarith
  · have hp2h : π ^ 2 ≤ (3.1416 : ℝ) ^ 2 := pow_le_pow_left₀ pi_pos.le (by linarith) 2
    nlinarith

/-! ### Appendix A, Proposition A.1 (`prop:A1`) numerical comparisons -/

/-- **Appendix A, Proposition A.1 (`prop:A1`)**: rigorous enclosures for
`(√2 / (6π²))^(4/7) ∈ (0.118353, 0.118354)`, `(4 / (9π))^(2/7) ∈ (0.571917, 0.571918)`,
and their exact ratio `(2π)^(-6/7) ∈ (0.206940, 0.206941)` (hence `< 0.20695`). -/
theorem propA1_constants_enclosure :
    (0.118353 : ℝ) < (√2 / (6 * π ^ 2)) ^ (4 / 7 : ℝ) ∧
    (√2 / (6 * π ^ 2)) ^ (4 / 7 : ℝ) < 0.118354 ∧
    (0.571917 : ℝ) < (4 / (9 * π)) ^ (2 / 7 : ℝ) ∧
    (4 / (9 * π)) ^ (2 / 7 : ℝ) < 0.571918 ∧
    ((√2 / (6 * π ^ 2)) ^ (4 / 7 : ℝ)) / ((4 / (9 * π)) ^ (2 / 7 : ℝ))
      = (2 * π) ^ (-(6 / 7) : ℝ) ∧
    (0.206940 : ℝ) < (2 * π) ^ (-(6 / 7) : ℝ) ∧
    (2 * π) ^ (-(6 / 7) : ℝ) < 0.206941 := by
  have hpi := pi_pos
  have hplo : (3.141592 : ℝ) ≤ π := by linarith [pi_lower_d33]
  have hphi : π ≤ (3.141593 : ℝ) := by linarith [pi_upper_d33]
  have ha7 : ((√2 / (6 * π ^ 2)) ^ (4 / 7 : ℝ)) ^ 7 = 4 / (6 * π ^ 2) ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
    rw [div_pow, show (√2 : ℝ) ^ 4 = (√2 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]
    norm_num
  have hb7 : ((4 / (9 * π)) ^ (2 / 7 : ℝ)) ^ 7 = 16 / (81 * π ^ 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
    rw [div_pow]; ring
  have hr7 : ((2 * π) ^ (-(6 / 7) : ℝ)) ^ 7 = 1 / (2 * π) ^ 6 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hratio : ((√2 / (6 * π ^ 2)) ^ (4 / 7 : ℝ)) / ((4 / (9 * π)) ^ (2 / 7 : ℝ))
      = (2 * π) ^ (-(6 / 7) : ℝ) := by
    apply (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 7 ≠ 0)).1
    rw [div_pow, ha7, hb7, hr7]
    field_simp
    norm_num
  refine ⟨?_, ?_, ?_, ?_, hratio, ?_, ?_⟩
  · rw [pow_seven_lt_iff (by norm_num) (by positivity), ha7, lt_div_iff₀ (by positivity)]
    have h1 : (6 * π ^ 2) ^ 4 ≤ (6 * (3.141593 : ℝ) ^ 2) ^ 4 :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpi.le hphi 2) (by norm_num)) 4
    have h2 : (0.118353 : ℝ) ^ 7 * (6 * (3.141593 : ℝ) ^ 2) ^ 4 < 4 := by norm_num
    nlinarith
  · rw [pow_seven_lt_iff (by positivity) (by norm_num), ha7, div_lt_iff₀ (by positivity)]
    have h1 : (6 * (3.141592 : ℝ) ^ 2) ^ 4 ≤ (6 * π ^ 2) ^ 4 :=
      pow_le_pow_left₀ (by norm_num)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hplo 2) (by norm_num)) 4
    have h2 : (4 : ℝ) < 0.118354 ^ 7 * (6 * (3.141592 : ℝ) ^ 2) ^ 4 := by norm_num
    nlinarith
  · rw [pow_seven_lt_iff (by norm_num) (by positivity), hb7, lt_div_iff₀ (by positivity)]
    have h1 : π ^ 2 ≤ (3.141593 : ℝ) ^ 2 := pow_le_pow_left₀ hpi.le hphi 2
    have h2 : (0.571917 : ℝ) ^ 7 * (81 * (3.141593 : ℝ) ^ 2) < 16 := by norm_num
    nlinarith
  · rw [pow_seven_lt_iff (by positivity) (by norm_num), hb7, div_lt_iff₀ (by positivity)]
    have h1 : (3.141592 : ℝ) ^ 2 ≤ π ^ 2 := pow_le_pow_left₀ (by norm_num) hplo 2
    have h2 : (16 : ℝ) < 0.571918 ^ 7 * (81 * (3.141592 : ℝ) ^ 2) := by norm_num
    nlinarith
  · rw [pow_seven_lt_iff (by norm_num) (by positivity), hr7, lt_div_iff₀ (by positivity)]
    have h1 : (2 * π) ^ 6 ≤ (2 * (3.141593 : ℝ)) ^ 6 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 6
    have h2 : (0.206940 : ℝ) ^ 7 * (2 * (3.141593 : ℝ)) ^ 6 < 1 := by norm_num
    nlinarith
  · rw [pow_seven_lt_iff (by positivity) (by norm_num), hr7, div_lt_iff₀ (by positivity)]
    have h1 : (2 * (3.141592 : ℝ)) ^ 6 ≤ (2 * π) ^ 6 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 6
    have h2 : (1 : ℝ) < 0.206941 ^ 7 * (2 * (3.141592 : ℝ)) ^ 6 := by norm_num
    nlinarith

end PauliFierzUV.PaperI
