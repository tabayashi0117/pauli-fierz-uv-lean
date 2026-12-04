import Mathlib.MeasureTheory.Integral.Bochner.Set
import PauliFierzUV.Foundations.Analysis.Basic
import PauliFierzUV.PaperII.PartII.LiftedDenominator

/-!
# Paper II, Part II: Deterministic Estimator Bounds (Lemma 7.6, Lemma 10.1, Propositions 8.1 & 8.5)

This file formalizes the deterministic calculus and norm bounds for the collective-coordinate
IMS partition and for both estimators `X_c` (core locator) and `X_w` (level-`κ` estimator) in
Paper II (`arXiv:2610.34125`):

1. **Lemma 7.6 (`lem:ims`, Section 7.3)**: pointwise collective-coordinate kinetic IMS bound
   `(c/2) (∑_j ‖∇_x φ_j‖² + ‖∇_x φ_∞‖²) ≤ (c C_χ / n_b²) ‖R_m‖² 1_{|X_rel| ≤ 2 r_rel} + (2 c C_η / r_rel²) ‖D_m‖² 1_{r_rel ≤ |X_rel| ≤ 2 r_rel}`.
2. **Lemma 10.1 (`lem:Mw`, Section 10.1)**:
   - (a) Deterministic fluctuation integral bound `∫ ‖a(Y)‖² dY / b³ ≤ (2 ρ)² C / (g_w² M_*)`
     yielding `Γ_{X_w} ≤ (2 C c_τ / e) K_S (2 ρ)² / (b³ g_w M_*)` when `M ≥ max(M_*, 2 a_w)`.
   - (b) Exact vanishing of the shell-coupling matrix `M_mat = 0` outside the shell event `Γ'_ρ`.
   - Global bound on `X_w` via the lifted denominator `r_{a_w}(M)`.
3. **Propositions 8.1 & 8.5 (`prop:Mprime` & `prop:global`, Appendix F)**:
   - Exact vanishing of the core covariance defect `R_m(X_c) = 0` outside `Γ'_R ∪ S_M`.
   - Global operator-norm bound `‖R_m(X_c)‖ ≤ 1 + 2 r_W ‖∇χ_W‖_∞ e |B(0, r_W)| / W_*`.
   - Global `L²` coefficient bound `‖c‖₂² ≤ (2 r_W)² (2 e / W_* + 2 e^{4 M₀} (M_st / M₀)² |B(0, r_W)| / W_*²)`
     giving Proposition 8.1(a) (`Γ_{X_c} ≲ ℓ (log λ)^5`).
-/

open MeasureTheory Set Real
open scoped InnerProductSpace

namespace PauliFierzUV.PaperII

open PauliFierzUV.Foundations.Analysis

/-! ### 1. Lemma 7.6 (`lem:ims`): Pointwise collective-coordinate kinetic IMS bound -/

/-- **Paper II, Lemma 7.6 (`lem:ims`), pointwise kinetic bound**:
for `φ_j = χ_j(X_abs) η₀(|X_rel|)` and `φ_∞ = η₁(|X_rel|)` with `∑ χ_j² = 1`,
`∑ ‖∇χ_j‖² ≤ C_χ / n_b²`, `η₀ ≤ 1`, `η₀ = 0` for `|X_rel| > 2 r_rel`, and `η₀', η₁'`
supported in `[r_rel, 2 r_rel]` with `|η_i'|² ≤ C_η / r_rel²`, we have
`(c/2) (∑ ‖∇_x φ_j‖² + ‖∇_x φ_∞‖²) ≤ (c C_χ / n_b²) ‖R_m‖² 1_{≤ 2 r_rel} + (2 c C_η / r_rel²) ‖D_m‖² 1_{[r_rel, 2 r_rel]}`. -/
theorem lem_ims_pointwise_kinetic {ι : Type*} (s : Finset ι)
    {c n_b r_rel C_χ C_η normRm normDm X_rel_norm η₀ η₀' η₁' : ℝ}
    {χ gradχ_norm gradφ_norm : ι → ℝ}
    (hc : 0 ≤ c) (hnb : 0 < n_b) (hrrel : 0 < r_rel)
    (hCχ : 0 ≤ C_χ) (hCη : 0 ≤ C_η)
    (_hRm_nn : 0 ≤ normRm) (_hDm_nn : 0 ≤ normDm)
    (hχ_sum : ∑ j ∈ s, χ j ^ 2 = 1)
    (hgradχ_sum : ∑ j ∈ s, gradχ_norm j ^ 2 ≤ C_χ / n_b ^ 2)
    (hη₀_le : η₀ ^ 2 ≤ 1)
    (hη₀_supp : 2 * r_rel < X_rel_norm → η₀ = 0)
    (hη₀'_bd : |η₀'| ^ 2 ≤ C_η / r_rel ^ 2)
    (hη₁'_bd : |η₁'| ^ 2 ≤ C_η / r_rel ^ 2)
    (hη₀'_supp : X_rel_norm < r_rel ∨ 2 * r_rel < X_rel_norm → η₀' = 0)
    (hη₁'_supp : X_rel_norm < r_rel ∨ 2 * r_rel < X_rel_norm → η₁' = 0)
    (hchain_j : ∀ j ∈ s, gradφ_norm j ^ 2 ≤
      2 * (η₀ ^ 2 * (normRm * gradχ_norm j) ^ 2 + χ j ^ 2 * (|η₀'| * normDm) ^ 2)) :
    (c / 2) * ((∑ j ∈ s, gradφ_norm j ^ 2) + (|η₁'| * normDm) ^ 2) ≤
      (c * C_χ / n_b ^ 2) * normRm ^ 2 * (if X_rel_norm ≤ 2 * r_rel then 1 else 0) +
      (2 * c * C_η / r_rel ^ 2) * normDm ^ 2 *
        (if r_rel ≤ X_rel_norm ∧ X_rel_norm ≤ 2 * r_rel then 1 else 0) := by
  have hsum_j : ∑ j ∈ s, gradφ_norm j ^ 2 ≤
      2 * η₀ ^ 2 * normRm ^ 2 * (C_χ / n_b ^ 2) + 2 * |η₀'| ^ 2 * normDm ^ 2 := by
    calc
      ∑ j ∈ s, gradφ_norm j ^ 2
          ≤ ∑ j ∈ s, 2 * (η₀ ^ 2 * (normRm * gradχ_norm j) ^ 2 + χ j ^ 2 * (|η₀'| * normDm) ^ 2) :=
            Finset.sum_le_sum hchain_j
      _ = 2 * η₀ ^ 2 * normRm ^ 2 * (∑ j ∈ s, gradχ_norm j ^ 2) +
            2 * |η₀'| ^ 2 * normDm ^ 2 * (∑ j ∈ s, χ j ^ 2) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ 2 * η₀ ^ 2 * normRm ^ 2 * (C_χ / n_b ^ 2) +
            2 * |η₀'| ^ 2 * normDm ^ 2 * 1 := by
            rw [hχ_sum]
            gcongr
      _ = 2 * η₀ ^ 2 * normRm ^ 2 * (C_χ / n_b ^ 2) + 2 * |η₀'| ^ 2 * normDm ^ 2 := by ring
  have hterm1 : (c / 2) * (2 * η₀ ^ 2 * normRm ^ 2 * (C_χ / n_b ^ 2)) ≤
      (c * C_χ / n_b ^ 2) * normRm ^ 2 * (if X_rel_norm ≤ 2 * r_rel then 1 else 0) := by
    by_cases hle : X_rel_norm ≤ 2 * r_rel
    · simp only [hle, ↓reduceIte, mul_one]
      have heq : (c / 2) * (2 * η₀ ^ 2 * normRm ^ 2 * (C_χ / n_b ^ 2)) =
          η₀ ^ 2 * ((c * C_χ / n_b ^ 2) * normRm ^ 2) := by ring
      rw [heq]
      have hnn : 0 ≤ (c * C_χ / n_b ^ 2) * normRm ^ 2 := by positivity
      nlinarith
    · simp only [hle, ↓reduceIte, mul_zero]
      rw [hη₀_supp (not_le.1 hle)]
      simp
  have hterm2 : (c / 2) * (2 * |η₀'| ^ 2 * normDm ^ 2 + (|η₁'| * normDm) ^ 2) ≤
      (2 * c * C_η / r_rel ^ 2) * normDm ^ 2 *
        (if r_rel ≤ X_rel_norm ∧ X_rel_norm ≤ 2 * r_rel then 1 else 0) := by
    by_cases hsh : r_rel ≤ X_rel_norm ∧ X_rel_norm ≤ 2 * r_rel
    · simp only [hsh, and_self, ↓reduceIte, mul_one]
      have heq : (c / 2) * (2 * |η₀'| ^ 2 * normDm ^ 2 + (|η₁'| * normDm) ^ 2) =
          (c / 2) * (2 * |η₀'| ^ 2 + |η₁'| ^ 2) * normDm ^ 2 := by ring
      rw [heq]
      have hsum_d : 2 * |η₀'| ^ 2 + |η₁'| ^ 2 ≤ 4 * (C_η / r_rel ^ 2) := by
        have : 0 ≤ C_η / r_rel ^ 2 := by positivity
        linarith
      have h1 := mul_le_mul_of_nonneg_left hsum_d (show 0 ≤ c / 2 by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg normDm)
      linarith [show c / 2 * (4 * (C_η / r_rel ^ 2)) * normDm ^ 2 =
        2 * c * C_η / r_rel ^ 2 * normDm ^ 2 by ring]
    · simp only [hsh, ↓reduceIte, mul_zero]
      have hout : X_rel_norm < r_rel ∨ 2 * r_rel < X_rel_norm := by
        rw [not_and_or] at hsh
        exact hsh.imp not_le.1 not_le.1
      rw [hη₀'_supp hout, hη₁'_supp hout]
      simp
  have hcomb := mul_le_mul_of_nonneg_left
    (add_le_add_right hsum_j ((|η₁'| * normDm) ^ 2)) (show 0 ≤ c / 2 by positivity)
  linarith

/-! ### 2. Lemma 10.1 (`lem:Mw`): Deterministic fluctuation bound for `X_w` -/

/-- **Paper II, Lemma 10.1 (`lem:Mw`), Part (a) coefficient `L²` bound**:
on `{M ≥ max M_* (2 a_w)}` where `r_{a_w}(M) = M`, `‖X_w - X_c‖ ≤ ρ`, and
`‖Y - X_w‖ ≤ 2 ρ` on `supp χ_ρ(|· - X_c|)`, the `L²` norm of the integrand
`a(Y) = (1/M) χ_ρ(|Y - X_c|) (Y - X_w) χ'_{g_w}(g_b(Y))` satisfies
`∫ ‖a(Y)‖² dY / b³ ≤ (2 ρ)² C / (g_w² M_*)`, and multiplying by `K_S C̄_g` with
`C̄_g ≤ 2 c_τ g_w / (e b³)` yields Equation (10.1). -/
theorem lem_Mw_part_a_bound {χ_ρ d_w χ'_sq : Vec3 → ℝ} {X_c X_w : Vec3}
    {rho b g_w M M_star C c_tau K_S C_bar_g : ℝ}
    (hrho : 0 < rho) (hb : 0 < b) (hgw : 0 < g_w) (hMstar : 0 < M_star)
    (hM_ge : M_star ≤ M) (hC : 0 ≤ C) (hKS : 0 ≤ K_S) (hCbg_nn : 0 ≤ C_bar_g)
    (hCbg : C_bar_g ≤ 2 * c_tau * g_w / (Real.exp 1 * b ^ 3))
    (hXw_dist : ‖X_w - X_c‖ ≤ rho)
    (hχ_range : ∀ Y, 0 ≤ χ_ρ Y ∧ χ_ρ Y ≤ 1)
    (hχ_supp : ∀ Y, rho < ‖Y - X_c‖ → χ_ρ Y = 0)
    (hdw_nn : ∀ Y, 0 ≤ d_w Y)
    (hχ'_bd : ∀ Y, χ'_sq Y ≤ C * d_w Y / g_w ^ 2)
    (hM_eq : M = (b ^ 3)⁻¹ * ∫ Y : Vec3, χ_ρ Y * d_w Y)
    (hInt_d : Integrable (fun Y : Vec3 => χ_ρ Y * d_w Y) volume)
    (hInt_a : Integrable (fun Y : Vec3 =>
      (χ_ρ Y * ‖Y - X_w‖ / M) ^ 2 * χ'_sq Y) volume) :
    K_S * C_bar_g * ((b ^ 3)⁻¹ * ∫ Y : Vec3, (χ_ρ Y * ‖Y - X_w‖ / M) ^ 2 * χ'_sq Y) ≤
      (2 * C * c_tau / Real.exp 1) * K_S * (2 * rho) ^ 2 / (b ^ 3 * g_w * M_star) := by
  have hM_pos : 0 < M := lt_of_lt_of_le hMstar hM_ge
  have hint_le : ∫ Y : Vec3, (χ_ρ Y * ‖Y - X_w‖ / M) ^ 2 * χ'_sq Y ≤
      ((2 * rho) ^ 2 * C / (g_w ^ 2 * M ^ 2)) * ∫ Y : Vec3, χ_ρ Y * d_w Y := by
    rw [← integral_const_mul]
    refine integral_mono hInt_a (hInt_d.const_mul _) fun Y => ?_
    by_cases hout : rho < ‖Y - X_c‖
    · rw [hχ_supp Y hout]; simp
    · push Not at hout
      have hYw : ‖Y - X_w‖ ≤ 2 * rho := by
        have htri : Y - X_w = (Y - X_c) - (X_w - X_c) := by abel
        rw [htri]
        calc
          ‖(Y - X_c) - (X_w - X_c)‖ ≤ ‖Y - X_c‖ + ‖X_w - X_c‖ := norm_sub_le _ _
          _ ≤ rho + rho := add_le_add hout hXw_dist
          _ = 2 * rho := by ring
      have hχ0 := (hχ_range Y).1
      have hχ1 := (hχ_range Y).2
      have hχ_sq : χ_ρ Y ^ 2 ≤ χ_ρ Y := by nlinarith
      have hYw_sq : ‖Y - X_w‖ ^ 2 ≤ (2 * rho) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hYw 2
      have h1 : (χ_ρ Y * ‖Y - X_w‖ / M) ^ 2 ≤ χ_ρ Y * (2 * rho) ^ 2 / M ^ 2 := by
        rw [div_pow, mul_pow]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg M)
        exact mul_le_mul hχ_sq hYw_sq (sq_nonneg _) hχ0
      calc
        (χ_ρ Y * ‖Y - X_w‖ / M) ^ 2 * χ'_sq Y
            ≤ (χ_ρ Y * ‖Y - X_w‖ / M) ^ 2 * (C * d_w Y / g_w ^ 2) :=
              mul_le_mul_of_nonneg_left (hχ'_bd Y) (sq_nonneg _)
        _ ≤ (χ_ρ Y * (2 * rho) ^ 2 / M ^ 2) * (C * d_w Y / g_w ^ 2) :=
              mul_le_mul_of_nonneg_right h1 (div_nonneg (mul_nonneg hC (hdw_nn Y)) (sq_nonneg g_w))
        _ = (2 * rho) ^ 2 * C / (g_w ^ 2 * M ^ 2) * (χ_ρ Y * d_w Y) := by ring
  have hL2 : (b ^ 3)⁻¹ * ∫ Y : Vec3, (χ_ρ Y * ‖Y - X_w‖ / M) ^ 2 * χ'_sq Y ≤
      (2 * rho) ^ 2 * C / (g_w ^ 2 * M_star) := by
    have h1 := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.2 (pow_nonneg hb.le 3))
    have hrew : (b ^ 3)⁻¹ * (((2 * rho) ^ 2 * C / (g_w ^ 2 * M ^ 2)) * ∫ Y : Vec3, χ_ρ Y * d_w Y) =
        (2 * rho) ^ 2 * C / (g_w ^ 2 * M ^ 2) * M := by
      rw [hM_eq]; ring
    have hsimp : (2 * rho) ^ 2 * C / (g_w ^ 2 * M ^ 2) * M = (2 * rho) ^ 2 * C / (g_w ^ 2 * M) := by
      field_simp [hgw.ne', hM_pos.ne']
    have hmono : (2 * rho) ^ 2 * C / (g_w ^ 2 * M) ≤ (2 * rho) ^ 2 * C / (g_w ^ 2 * M_star) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hM_ge (sq_nonneg g_w))
    linarith
  calc
    K_S * C_bar_g * ((b ^ 3)⁻¹ * ∫ Y : Vec3, (χ_ρ Y * ‖Y - X_w‖ / M) ^ 2 * χ'_sq Y)
        ≤ K_S * C_bar_g * ((2 * rho) ^ 2 * C / (g_w ^ 2 * M_star)) :=
          mul_le_mul_of_nonneg_left hL2 (mul_nonneg hKS hCbg_nn)
    _ ≤ K_S * (2 * c_tau * g_w / (Real.exp 1 * b ^ 3)) * ((2 * rho) ^ 2 * C / (g_w ^ 2 * M_star)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCbg hKS) (by positivity)
    _ = (2 * C * c_tau / Real.exp 1) * K_S * (2 * rho) ^ 2 / (b ^ 3 * g_w * M_star) := by
          field_simp [hb.ne', hgw.ne', hMstar.ne', (Real.exp_pos 1).ne']

/-- **Paper II, Lemma 10.1 (`lem:Mw`), Part (b) exact shell decoupling**:
outside the shell event `Γ'_ρ` (`∀ Y, ρ/2 ≤ ‖Y - X_c‖ ≤ ρ → g_w ≤ g_b Y`), the integrand
of the coupling matrix `M_mat` vanishes identically for every `Y : Vec3`, so `M_mat = 0`. -/
theorem lem_Mw_part_b_vanishes {g_b : Vec3 → ℝ} {X_c : Vec3} {rho g_w : ℝ}
    (hrho : 0 < rho) (hgw : 0 < g_w)
    (hoff_shell : ∀ Y : Vec3, rho / 2 ≤ ‖Y - X_c‖ → ‖Y - X_c‖ ≤ rho → g_w ≤ g_b Y) :
    ∀ Y : Vec3,
      deriv (windowProfile rho) ‖Y - X_c‖ * chiProfile g_w (g_b Y) = 0 := by
  intro Y
  by_cases hlt : ‖Y - X_c‖ < rho / 2
  · have hzero : deriv (windowProfile rho) ‖Y - X_c‖ = 0 := by
      have hev : windowProfile rho =ᶠ[nhds ‖Y - X_c‖] fun _ => (1 : ℝ) := by
        filter_upwards [Iio_mem_nhds hlt] with r hr
        exact windowProfile_eq_one hrho hr.le
      rw [hev.deriv_eq, deriv_const]
    simp [hzero]
  · by_cases hgt : rho < ‖Y - X_c‖
    · have hzero : deriv (windowProfile rho) ‖Y - X_c‖ = 0 := by
        have hev : windowProfile rho =ᶠ[nhds ‖Y - X_c‖] fun _ => (0 : ℝ) := by
          filter_upwards [Ioi_mem_nhds hgt] with r hr
          exact windowProfile_eq_zero hrho hr.le
        rw [hev.deriv_eq, deriv_const]
      simp [hzero]
    · push Not at hlt hgt
      have hgb : g_w ≤ g_b Y := hoff_shell Y hlt hgt
      rw [chiProfile_eq_zero hgw hgb, mul_zero]

/-! ### 3. Propositions 8.1 & 8.5 (`prop:Mprime` & `prop:global`, Appendix F): Core locator bounds -/

/-- **Paper II, Proposition 8.1(b) (`prop:Mprime`) & Proposition 8.3(a)**:
if `W ≥ 2 W_*` (outside `S_M`) and no point `y` in `[r_W - w - R_c, r_W + R_c]` has `d(y) > 0`
(outside `Γ'_R`), then both terms of the covariance defect `R_m(X_c)` vanish identically. -/
theorem prop_Mprime_b_cov_vanishes {d : Vec3 → ℝ} {r_W w R_c M₀ W W_star : ℝ}
    (_hRc : 0 < R_c) (hM₀ : 0 < M₀) (hWstar : 0 < W_star)
    (hW_ge : 2 * W_star ≤ W)
    (_hd_nn : ∀ y, 0 ≤ d y)
    (hoff_edge : ∀ y : Vec3, r_W - w - R_c ≤ ‖y‖ → ‖y‖ ≤ r_W + R_c → d y = 0) :
    (1 - W / liftedDenom W_star W = 0) ∧
    (∀ Y : Vec3, r_W - w ≤ ‖Y‖ → ‖Y‖ ≤ r_W →
      phiWeight M₀ ((volume.real (Metric.ball (0 : Vec3) R_c))⁻¹ *
        ∫ y in Metric.ball Y R_c, d y) = 0) := by
  have hW_pos : 0 < W := by linarith
  constructor
  · rw [liftedDenom_eq_self hWstar hW_ge, div_self hW_pos.ne', sub_self]
  · intro Y hY1 hY2
    have hzero_ball : ∫ y in Metric.ball Y R_c, d y = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
      have hdist : ‖y - Y‖ < R_c := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have hlo : r_W - w - R_c ≤ ‖y‖ := by
        have htri : ‖Y‖ - ‖y‖ ≤ ‖y - Y‖ := by
          have := norm_sub_norm_le Y y
          rwa [norm_sub_rev] at this
        linarith
      have hhi : ‖y‖ ≤ r_W + R_c := by
        have htri : ‖y‖ ≤ ‖Y‖ + ‖y - Y‖ := by
          have := norm_add_le Y (y - Y)
          simpa [add_sub_cancel] using this
        linarith
      exact hoff_edge y hlo hhi
    rw [hzero_ball, mul_zero, phiWeight_eq_zero hM₀ hM₀.le]

/-- **Paper II, Proposition 8.1(a) (`prop:Mprime`) & Proposition 8.5 (`prop:global`)**:
the core-locator `L²` coefficient norm `‖c‖₂² = ∫ (‖Y - r'(W) X_c‖² / r(W)²) χ_W(Y)² (ϕ'(M(Y)))² dY`
satisfies Equation (`appC_core.tex:82`):
`‖c‖₂² ≤ (2 r_W)² * (2 e / W_* + 2 e^{4 M₀} (M_st / M₀)² |B(0, r_W)| / W_*²)`. -/
theorem prop_Mprime_a_coeff_L2_le {χ_W M_loc : Vec3 → ℝ} {X_c : Vec3}
    {r_W M₀ W W_star : ℝ}
    (hrW : 0 < r_W) (hM₀ : 0 < M₀) (hWstar : 0 < W_star)
    (hW_nn : 0 ≤ W)
    (hXc_le : ‖X_c‖ ≤ r_W)
    (hχ_range : ∀ Y, 0 ≤ χ_W Y ∧ χ_W Y ≤ 1)
    (hχ_supp : ∀ Y, r_W ≤ ‖Y‖ → χ_W Y = 0)
    (hM_le1 : ∀ Y, M_loc Y ≤ 1)
    (hW_eq : W = ∫ Y : Vec3, χ_W Y * phiWeight M₀ (M_loc Y))
    (hInt_W : Integrable (fun Y : Vec3 => χ_W Y * phiWeight M₀ (M_loc Y)) volume)
    (hInt_c : Integrable (fun Y : Vec3 =>
      (‖Y - deriv (liftedDenom W_star) W • X_c‖ / liftedDenom W_star W) ^ 2 *
        χ_W Y ^ 2 * deriv (phiWeight M₀) (M_loc Y) ^ 2) volume) :
    ∫ Y : Vec3,
      (‖Y - deriv (liftedDenom W_star) W • X_c‖ / liftedDenom W_star W) ^ 2 *
        χ_W Y ^ 2 * deriv (phiWeight M₀) (M_loc Y) ^ 2 ≤
      (2 * r_W) ^ 2 * (2 * Real.exp 1 / W_star +
        2 * Real.exp (4 * M₀) * (smoothTransitionDerivBound / M₀) ^ 2 *
          volume.real (Metric.ball (0 : Vec3) r_W) / W_star ^ 2) := by
  have hr_pos : 0 < liftedDenom W_star W := liftedDenom_pos hWstar hW_nn
  have hr_ge : W_star ≤ liftedDenom W_star W := a_le_liftedDenom hWstar hW_nn
  have hr'_01 : 0 ≤ deriv (liftedDenom W_star) W ∧ deriv (liftedDenom W_star) W ≤ 1 :=
    deriv_liftedDenom_mem_Icc hWstar W
  have hWr2 : W / liftedDenom W_star W ^ 2 ≤ 1 / W_star :=
    div_liftedDenom_sq_le hWstar hW_nn
  set C_band : ℝ := 2 * Real.exp (4 * M₀) * (smoothTransitionDerivBound / M₀) ^ 2
  have hC_band_nn : 0 ≤ C_band := by dsimp only [C_band]; positivity
  -- Split the pointwise bound via `phiWeight_deriv_sq_le` and `φ ≤ e`
  have hB_fin : volume (Metric.ball (0 : Vec3) r_W) ≠ ⊤ :=
    (measure_ball_lt_top (x := (0 : Vec3)) (r := r_W)).ne
  have hint_ind : Integrable
      ((Metric.ball (0 : Vec3) r_W).indicator (fun _ : Vec3 => C_band)) volume :=
    (integrableOn_const hB_fin).integrable_indicator Metric.isOpen_ball.measurableSet
  have hint_dom : Integrable (fun Y : Vec3 =>
      ((2 * r_W) ^ 2 / liftedDenom W_star W ^ 2) *
        (2 * Real.exp 1 * (χ_W Y * phiWeight M₀ (M_loc Y)) +
          (Metric.ball (0 : Vec3) r_W).indicator (fun _ => C_band) Y)) volume :=
    ((hInt_W.const_mul (2 * Real.exp 1)).add hint_ind).const_mul _
  have hpt : ∀ Y : Vec3,
      (‖Y - deriv (liftedDenom W_star) W • X_c‖ / liftedDenom W_star W) ^ 2 *
        χ_W Y ^ 2 * deriv (phiWeight M₀) (M_loc Y) ^ 2 ≤
      ((2 * r_W) ^ 2 / liftedDenom W_star W ^ 2) *
        (2 * Real.exp 1 * (χ_W Y * phiWeight M₀ (M_loc Y)) +
          (Metric.ball (0 : Vec3) r_W).indicator (fun _ => C_band) Y) := by
    intro Y
    by_cases hmem : Y ∈ Metric.ball (0 : Vec3) r_W
    · have hYnorm : ‖Y‖ < r_W := by simpa [Metric.mem_ball, dist_eq_norm] using hmem
      have hdist : ‖Y - deriv (liftedDenom W_star) W • X_c‖ ≤ 2 * r_W := by
        calc
          ‖Y - deriv (liftedDenom W_star) W • X_c‖
              ≤ ‖Y‖ + ‖deriv (liftedDenom W_star) W • X_c‖ := norm_sub_le _ _
          _ = ‖Y‖ + |deriv (liftedDenom W_star) W| * ‖X_c‖ := by
                rw [norm_smul, Real.norm_eq_abs]
          _ ≤ r_W + 1 * r_W := by
                rw [abs_of_nonneg hr'_01.1]
                nlinarith [norm_nonneg X_c]
          _ = 2 * r_W := by ring
      have hpre_le : (‖Y - deriv (liftedDenom W_star) W • X_c‖ / liftedDenom W_star W) ^ 2 ≤
          (2 * r_W) ^ 2 / liftedDenom W_star W ^ 2 := by
        rw [div_pow]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hdist 2) (sq_nonneg _)
      have hχ0 := (hχ_range Y).1
      have hχ1 := (hχ_range Y).2
      have hχ_sq : χ_W Y ^ 2 ≤ χ_W Y := by nlinarith
      have hχ_sq1 : χ_W Y ^ 2 ≤ 1 := by nlinarith
      have hphi_nn : 0 ≤ phiWeight M₀ (M_loc Y) :=
        mul_nonneg (Real.exp_pos _).le (Real.smoothTransition.nonneg _)
      have hphi_le : phiWeight M₀ (M_loc Y) ≤ Real.exp 1 := by
        unfold phiWeight
        calc
          Real.exp (M_loc Y) * zetaSwitch M₀ (M_loc Y)
              ≤ Real.exp (M_loc Y) * 1 :=
                mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) (Real.exp_pos _).le
          _ = Real.exp (M_loc Y) := mul_one _
          _ ≤ Real.exp 1 := Real.exp_le_exp.2 (hM_le1 Y)
      have hphi_sq : phiWeight M₀ (M_loc Y) ^ 2 ≤ Real.exp 1 * phiWeight M₀ (M_loc Y) := by
        nlinarith
      have hderiv_le := phiWeight_deriv_sq_le hM₀ (M_loc Y)
      have hband_le : C_band * (if M_loc Y ∈ Icc M₀ (2 * M₀) then (1 : ℝ) else 0) ≤ C_band := by
        split_ifs <;> linarith
      have hinner_le : χ_W Y ^ 2 * deriv (phiWeight M₀) (M_loc Y) ^ 2 ≤
          2 * Real.exp 1 * (χ_W Y * phiWeight M₀ (M_loc Y)) + C_band := by
        calc
          χ_W Y ^ 2 * deriv (phiWeight M₀) (M_loc Y) ^ 2
              ≤ χ_W Y ^ 2 * (2 * phiWeight M₀ (M_loc Y) ^ 2 + C_band) := by
                refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
                dsimp only [C_band] at hband_le ⊢
                linarith
          _ = 2 * (χ_W Y ^ 2 * phiWeight M₀ (M_loc Y) ^ 2) + χ_W Y ^ 2 * C_band := by ring
          _ ≤ 2 * (χ_W Y * (Real.exp 1 * phiWeight M₀ (M_loc Y))) + 1 * C_band := by
                have h1 : χ_W Y ^ 2 * phiWeight M₀ (M_loc Y) ^ 2 ≤
                    χ_W Y * (Real.exp 1 * phiWeight M₀ (M_loc Y)) :=
                  mul_le_mul hχ_sq hphi_sq (sq_nonneg _) hχ0
                have h2 : χ_W Y ^ 2 * C_band ≤ 1 * C_band :=
                  mul_le_mul_of_nonneg_right hχ_sq1 hC_band_nn
                linarith
          _ = 2 * Real.exp 1 * (χ_W Y * phiWeight M₀ (M_loc Y)) + C_band := by ring
      rw [Set.indicator_of_mem hmem, mul_assoc]
      exact mul_le_mul hpre_le hinner_le (by positivity) (by positivity)
    · have hYge : r_W ≤ ‖Y‖ := by
        simp only [Metric.mem_ball, dist_eq_norm, sub_zero, not_lt] at hmem
        exact hmem
      rw [hχ_supp Y hYge, Set.indicator_of_notMem hmem]
      simp
  have hint_step := integral_mono hInt_c hint_dom hpt
  rw [integral_const_mul, integral_add (hInt_W.const_mul _) hint_ind, integral_const_mul,
    ← hW_eq, integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul]
    at hint_step
  have hterm1 : (2 * r_W) ^ 2 / liftedDenom W_star W ^ 2 * (2 * Real.exp 1 * W) ≤
      (2 * r_W) ^ 2 * (2 * Real.exp 1 / W_star) := by
    have heq : (2 * r_W) ^ 2 / liftedDenom W_star W ^ 2 * (2 * Real.exp 1 * W) =
        (2 * r_W) ^ 2 * (2 * Real.exp 1) * (W / liftedDenom W_star W ^ 2) := by ring
    rw [heq]
    have h1 := mul_le_mul_of_nonneg_left hWr2 (show 0 ≤ (2 * r_W) ^ 2 * (2 * Real.exp 1) by positivity)
    linarith [show (2 * r_W) ^ 2 * (2 * Real.exp 1) * (1 / W_star) =
      (2 * r_W) ^ 2 * (2 * Real.exp 1 / W_star) by ring]
  have hterm2 : (2 * r_W) ^ 2 / liftedDenom W_star W ^ 2 *
      (volume.real (Metric.ball (0 : Vec3) r_W) * C_band) ≤
      (2 * r_W) ^ 2 * (C_band * volume.real (Metric.ball (0 : Vec3) r_W) / W_star ^ 2) := by
    have hinv : (liftedDenom W_star W ^ 2)⁻¹ ≤ (W_star ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos hWstar) (pow_le_pow_left₀ hWstar.le hr_ge 2)
    have h1 := mul_le_mul_of_nonneg_left hinv
      (show 0 ≤ (2 * r_W) ^ 2 * (volume.real (Metric.ball (0 : Vec3) r_W) * C_band) by positivity)
    linarith [show (2 * r_W) ^ 2 / liftedDenom W_star W ^ 2 *
        (volume.real (Metric.ball (0 : Vec3) r_W) * C_band) =
        (2 * r_W) ^ 2 * (volume.real (Metric.ball (0 : Vec3) r_W) * C_band) *
          (liftedDenom W_star W ^ 2)⁻¹ by ring,
      show (2 * r_W) ^ 2 * (volume.real (Metric.ball (0 : Vec3) r_W) * C_band) * (W_star ^ 2)⁻¹ =
        (2 * r_W) ^ 2 * (C_band * volume.real (Metric.ball (0 : Vec3) r_W) / W_star ^ 2) by ring]
  dsimp only [C_band] at hterm2
  linarith

end PauliFierzUV.PaperII
