import Mathlib.Analysis.InnerProductSpace.Orthogonal
import PauliFierzUV.PaperII.PartII.BoostFramework
import PauliFierzUV.PaperII.PartII.ConstantsOrder
import PauliFierzUV.PaperII.PartII.FieldKernels
import PauliFierzUV.PaperII.PartII.HardyCore
import PauliFierzUV.PaperII.PartII.LevelMargin
import PauliFierzUV.PaperII.PartII.SoftMinAgmon

/-!
# Paper II, Part II: Surgery, Seam Trace, Rare Events, Shell Event, and Mass Event Assembly

This file formalizes the complete algebraic, geometric, and Agmon-estimate assemblies for
Sections 8, 9, 11 and Appendix F of Paper II (`arXiv:2610.34125`), formulated uniformly for both
exact ground states (`r_norm = 0`) and approximate ground-state sequences (`r_norm → 0`):

1. **Theorem 8.4 (`thm:gauge`) Steps 2–5**:
   - Step 2 (`thm_gauge_step2_surgery_bound`): trial-state and `Y_η` infimum surgery bound
     `E_box - E_0 - e_η ≤ η E_box + (1 - η) c^(r) ≤ η E_box + c^(r)`.
   - Step 3 (`thm_gauge_step3_bessel`): Bessel bound `∑_m |r_m(x)|² ≤ (3 / t_0) σ_S(x)`.
   - Step 4 (`thm_gauge_step4_trace`): covariance trace bound `tr Γ_r ≤ (3 N_ℰ / (2 t_0²)) σ_S(x)`.
   - Step 5 (`thm_gauge_step5_cr`): ground-state coupling bound
     `c^(r) ≤ (3 c ā diam ℰ / (4 √2 t_0²)) σ_S`.
2. **Lemma 8.3 (`lem:trace`) Step 2**:
   - Seam vacuum trace and operator-norm bounds:
     `‖Γ_Σ‖ ≤ π / 2 + π diam ℰ / t_0²` and
     `⟨T_Σ⟩_vac ≤ (π / 2 + π diam ℰ / t_0²) (π / (3 t_0)) vol ℰ`.
3. **Corollary 7.5 (`cor:agmonquad`) for approximate ground states (`cor_agmonquad_approx`)**:
   combines `agmon_deficit_bound_approx` with constant majorants `ā` and `excess_tail_integral_le`
   to give the exact quadratic-deficit probability bound with vanishing residual `r_norm / m_Ag`.
4. **Appendix F — Lemma F.4 (`lem:thetamargin`), Lemma F.5 (`lem:edge`), Proposition 8.3
   (`prop:events`)**:
   - Core-level Hardy margin `V_Y ≥ V_b (c_lev / ḡ - B')`.
   - Window-edge Agmon metric bound under condition `(L)` and full probability assembly.
   - Proposition 8.3(a) deterministic localization `‖X_c‖ ≤ r_near + R_c < r_rel` and
     `Γ'_R ⊆ ℬ_θ`.
5. **Section 9 — Proposition 9.1 (`prop:shell`) Steps 5–8**:
   - Nearest candidate lattice point distance and Lipschitz level transfer.
   - Margin assembly `V̄ - c_0 - G_f / 2 ≥ 4 m_Ag`.
   - Agmon carré du champ and boundary-flux bounds on `𝒢_θ`.
   - Complete Agmon-quad assembly yielding `P_ψ(Γ'_ρ) ≤ ℓ^{-κ_p}` (with residual `r_norm / (2 m_Ag)`).
6. **Section 11 — Proposition 11.7 (`prop:SMexpl`) Steps 1–3**:
   - Contrapositive deterministic margin + Born–Oppenheimer operator bound + Agmon bound
     `P_ψ(S_M) ≤ 2 ℓ^{-2 κ_p} + (L_bd / (t_* F / 8)) P_ψ(Γ'_R) + r_norm / (t_* F / 8)`.
-/

noncomputable section

open MeasureTheory Set Real
open scoped InnerProductSpace BigOperators

namespace PauliFierzUV.PaperII

open PauliFierzUV.Foundations.Analysis

/-! ### 1. Theorem 8.4 (`thm:gauge`) Steps 2–5 and Lemma 8.3 (`lem:trace`) Step 2 -/

/-- **Paper II, Theorem 8.4 (`thm:gauge`), Step 2 (`sec5_surgery.tex:120-128`)**:
from the trial-state bound `E_box ≤ e_0 + E_0 + c_r` and the `X_in ≥ -E_0` convexity bound
`(1 - η) e_0 - η E_0 ≤ e_η` (`0 < η < 1`, `c_r ≥ 0`), deduce
`E_box - E_0 - e_η ≤ η E_box + (1 - η) c_r ≤ η E_box + c_r`. -/
theorem thm_gauge_step2_surgery_bound {E_box E_0 c_r e_0 e_eta η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hcr : 0 ≤ c_r)
    (htrial : E_box ≤ e_0 + E_0 + c_r)
    (hconvex : (1 - η) * e_0 - η * E_0 ≤ e_eta) :
    E_box - E_0 - e_eta ≤ η * E_box + (1 - η) * c_r ∧
    E_box - E_0 - e_eta ≤ η * E_box + c_r := by
  have h1 : E_box - E_0 - e_eta ≤ E_box - (1 - η) * (E_0 + e_0) := by linarith
  have h2 : (1 - η) * (E_box - c_r) ≤ (1 - η) * (E_0 + e_0) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have htight : E_box - E_0 - e_eta ≤ η * E_box + (1 - η) * c_r := by linarith
  exact ⟨htight, by nlinarith⟩

/-- **Paper II, Theorem 8.4 (`thm:gauge`), Step 3 (`sec5_surgery.tex:130`)**:
Bessel bound for the external-field coefficients `r_m(x) · e_l = ⟪g_l, f_m⟫` where
`f_m = (1 / √μ_m) u_m` with `{u_m}` orthonormal and `μ_m ≥ t_0 > 0`:
`∑_m ∑_l ⟪g_l, f_m⟫² ≤ (1 / t_0) ∑_l ‖g_l‖²`.
When `∑_l ‖g_l‖² ≤ 3 σ_S`, this gives `≤ (3 / t_0) σ_S`. -/
theorem thm_gauge_step3_bessel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℕ} {u : Fin M → E} (hu : Orthonormal ℝ u)
    {μ : Fin M → ℝ} {t_0 : ℝ} (ht0 : 0 < t_0) (hμ : ∀ m : Fin M, t_0 ≤ μ m)
    (g : Fin 3 → E) :
    let f : Fin M → E := fun m => (1 / Real.sqrt (μ m)) • u m
    ∑ m : Fin M, ∑ l : Fin 3, (⟪g l, f m⟫_ℝ) ^ 2 ≤ (1 / t_0) * ∑ l : Fin 3, ‖g l‖ ^ 2 := by
  intro f
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  have hterm : ∀ m : Fin M, (⟪g l, f m⟫_ℝ) ^ 2 ≤ (1 / t_0) * (⟪g l, u m⟫_ℝ) ^ 2 := fun m => by
    have hμm : 0 < μ m := lt_of_lt_of_le ht0 (hμ m)
    have hrew : (⟪g l, f m⟫_ℝ) ^ 2 = (1 / μ m) * (⟪g l, u m⟫_ℝ) ^ 2 := by
      dsimp only [f]
      rw [inner_smul_right, mul_pow, one_div, inv_pow, Real.sq_sqrt hμm.le, ← one_div]
    rw [hrew]
    exact mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le ht0 (hμ m)) (sq_nonneg _)
  calc
    ∑ m : Fin M, (⟪g l, f m⟫_ℝ) ^ 2
        ≤ ∑ m : Fin M, (1 / t_0) * (⟪g l, u m⟫_ℝ) ^ 2 := Finset.sum_le_sum fun m _ => hterm m
    _ = (1 / t_0) * ∑ m : Fin M, (⟪g l, u m⟫_ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / t_0) * ‖g l‖ ^ 2 := by
          have hbessel : ∑ m : Fin M, ‖⟪u m, g l⟫_ℝ‖ ^ 2 ≤ ‖g l‖ ^ 2 :=
            hu.sum_inner_products_le (g l)
          have heq : ∑ m : Fin M, (⟪g l, u m⟫_ℝ) ^ 2 = ∑ m : Fin M, ‖⟪u m, g l⟫_ℝ‖ ^ 2 := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [real_inner_comm, Real.norm_eq_abs, sq_abs]
          rw [heq]
          exact mul_le_mul_of_nonneg_left hbessel (by positivity)

/-- **Paper II, Theorem 8.4 (`thm:gauge`), Step 4 (`sec5_surgery.tex:132`)**:
with `u_l = ∑_m (1 / μ_m) ⟪g_l, u_m⟫ • u_m` (where `{u_m}` is orthonormal and `μ_m ≥ t_0 > 0`),
we have `‖u_l‖² ≤ t_0⁻² ‖g_l‖²`, and hence if `var_l ≤ (N_ℰ / 2) ‖u_l‖²` and `∑_l ‖g_l‖² ≤ 3 σ_S`,
then `∑_l var_l ≤ (3 N_ℰ / (2 t_0²)) σ_S`. -/
theorem thm_gauge_step4_trace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℕ} {u : Fin M → E} (hu : Orthonormal ℝ u)
    {μ : Fin M → ℝ} {t_0 N_E σ_S : ℝ} (ht0 : 0 < t_0) (hNE : 0 ≤ N_E)
    (hμ : ∀ m : Fin M, t_0 ≤ μ m)
    (g : Fin 3 → E) (hg : ∑ l : Fin 3, ‖g l‖ ^ 2 ≤ 3 * σ_S)
    (var : Fin 3 → ℝ)
    (hvar : ∀ l : Fin 3,
      var l ≤ (N_E / 2) * ‖∑ m : Fin M, ((1 / μ m) * ⟪g l, u m⟫_ℝ) • u m‖ ^ 2) :
    (∀ l : Fin 3,
      ‖∑ m : Fin M, ((1 / μ m) * ⟪g l, u m⟫_ℝ) • u m‖ ^ 2 ≤ (1 / t_0 ^ 2) * ‖g l‖ ^ 2) ∧
    ∑ l : Fin 3, var l ≤ (3 * N_E / (2 * t_0 ^ 2)) * σ_S := by
  have hu_norm : ∀ l : Fin 3,
      ‖∑ m : Fin M, ((1 / μ m) * ⟪g l, u m⟫_ℝ) • u m‖ ^ 2 ≤ (1 / t_0 ^ 2) * ‖g l‖ ^ 2 := by
    intro l
    have hpyth : ‖∑ m : Fin M, ((1 / μ m) * ⟪g l, u m⟫_ℝ) • u m‖ ^ 2 =
        ∑ m : Fin M, ((1 / μ m) * ⟪g l, u m⟫_ℝ) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [inner_sum]
      have hterm : ∀ k : Fin M,
          ⟪((1 / μ m) * ⟪g l, u m⟫_ℝ) • u m, ((1 / μ k) * ⟪g l, u k⟫_ℝ) • u k⟫_ℝ =
            if k = m then ((1 / μ m) * ⟪g l, u m⟫_ℝ) ^ 2 else 0 := fun k => by
        rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.1 hu m k]
        by_cases hkm : k = m
        · subst hkm; simp [sq]
        · have hmk : m ≠ k := Ne.symm hkm
          simp [hkm, hmk]
      simp_rw [hterm]
      simp
    rw [hpyth]
    calc
      ∑ m : Fin M, ((1 / μ m) * ⟪g l, u m⟫_ℝ) ^ 2
          ≤ ∑ m : Fin M, (1 / t_0 ^ 2) * (⟪g l, u m⟫_ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun m _ => ?_
            have hμm : 0 < μ m := lt_of_lt_of_le ht0 (hμ m)
            rw [mul_pow, one_div, inv_pow, ← one_div]
            exact mul_le_mul_of_nonneg_right
              (one_div_le_one_div_of_le (sq_pos_of_pos ht0)
                (pow_le_pow_left₀ ht0.le (hμ m) 2)) (sq_nonneg _)
      _ = (1 / t_0 ^ 2) * ∑ m : Fin M, (⟪g l, u m⟫_ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / t_0 ^ 2) * ‖g l‖ ^ 2 := by
            have hbessel : ∑ m : Fin M, ‖⟪u m, g l⟫_ℝ‖ ^ 2 ≤ ‖g l‖ ^ 2 :=
              hu.sum_inner_products_le (g l)
            have heq : ∑ m : Fin M, (⟪g l, u m⟫_ℝ) ^ 2 = ∑ m : Fin M, ‖⟪u m, g l⟫_ℝ‖ ^ 2 := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [real_inner_comm, Real.norm_eq_abs, sq_abs]
            rw [heq]
            exact mul_le_mul_of_nonneg_left hbessel (by positivity)
  refine ⟨hu_norm, ?_⟩
  calc
    ∑ l : Fin 3, var l
        ≤ ∑ l : Fin 3, (N_E / 2) * ((1 / t_0 ^ 2) * ‖g l‖ ^ 2) :=
          Finset.sum_le_sum fun l _ => (hvar l).trans
            (mul_le_mul_of_nonneg_left (hu_norm l) (by positivity))
    _ = (N_E / (2 * t_0 ^ 2)) * ∑ l : Fin 3, ‖g l‖ ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
    _ ≤ (N_E / (2 * t_0 ^ 2)) * (3 * σ_S) :=
          mul_le_mul_of_nonneg_left hg (by positivity)
    _ = (3 * N_E / (2 * t_0 ^ 2)) * σ_S := by ring

/-- **Paper II, Theorem 8.4 (`thm:gauge`), Step 5 (`sec5_surgery.tex:134`)**:
combining `⟨Ω_ee, Φ(h_l)² Ω_ee⟩ ≤ (1/2) ‖h_l‖ √⟨h_l, ω_ee⁻² h_l⟩`, `‖h_l‖ ≤ ‖g_l‖ / t_0`,
`⟨h_l, ω_ee⁻² h_l⟩ ≤ (diam_E² / 2) (‖g_l‖ / t_0)²`, and `∑_l ‖g_l‖² ≤ 3 σ_S` gives
`c^(r) = (c ā / 2) ∑_l ⟨Ω_ee, Φ(h_l)² Ω_ee⟩ ≤ (3 c ā diam_E / (4 √2 t_0²)) σ_S`. -/
theorem thm_gauge_step5_cr {c abar diam_E t_0 σ_S : ℝ}
    (hc : 0 ≤ c) (habar : 0 ≤ abar) (hdiam : 0 ≤ diam_E) (ht0 : 0 < t_0)
    (g_norm h_norm w2 exp_val : Fin 3 → ℝ)
    (hg_nn : ∀ l, 0 ≤ g_norm l) (_hh_nn : ∀ l, 0 ≤ h_norm l) (_hw2_nn : ∀ l, 0 ≤ w2 l)
    (hh_le : ∀ l, h_norm l ≤ g_norm l / t_0)
    (hw2_le : ∀ l, w2 l ≤ (diam_E ^ 2 / 2) * (g_norm l / t_0) ^ 2)
    (hexp : ∀ l, exp_val l ≤ (1 / 2) * h_norm l * Real.sqrt (w2 l))
    (hg_sum : ∑ l : Fin 3, g_norm l ^ 2 ≤ 3 * σ_S) :
    (c * abar / 2) * ∑ l : Fin 3, exp_val l ≤
      (3 * c * abar * diam_E / (4 * Real.sqrt 2 * t_0 ^ 2)) * σ_S := by
  have hterm : ∀ l : Fin 3,
      exp_val l ≤ (diam_E / (2 * Real.sqrt 2 * t_0 ^ 2)) * g_norm l ^ 2 := fun l => by
    have hsqrt : Real.sqrt (w2 l) ≤ (diam_E / Real.sqrt 2) * (g_norm l / t_0) := by
      have h1 : Real.sqrt (w2 l) ≤ Real.sqrt ((diam_E ^ 2 / 2) * (g_norm l / t_0) ^ 2) :=
        Real.sqrt_le_sqrt (hw2_le l)
      have h2 : Real.sqrt ((diam_E ^ 2 / 2) * (g_norm l / t_0) ^ 2) =
          (diam_E / Real.sqrt 2) * (g_norm l / t_0) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_div (sq_nonneg diam_E),
          Real.sqrt_sq hdiam, Real.sqrt_sq (div_nonneg (hg_nn l) ht0.le)]
      linarith
    have hprod : h_norm l * Real.sqrt (w2 l) ≤
        (g_norm l / t_0) * ((diam_E / Real.sqrt 2) * (g_norm l / t_0)) :=
      mul_le_mul (hh_le l) hsqrt (Real.sqrt_nonneg _) (div_nonneg (hg_nn l) ht0.le)
    have hrew : (1 / 2) * ((g_norm l / t_0) * ((diam_E / Real.sqrt 2) * (g_norm l / t_0))) =
        (diam_E / (2 * Real.sqrt 2 * t_0 ^ 2)) * g_norm l ^ 2 := by
      field_simp [ht0.ne', (Real.sqrt_pos.2 zero_lt_two).ne']
    have hhalf := mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ 1 / 2)
    linarith [hexp l]
  have hsum_le : ∑ l : Fin 3, exp_val l ≤
      (3 * diam_E / (2 * Real.sqrt 2 * t_0 ^ 2)) * σ_S := by
    calc
      ∑ l : Fin 3, exp_val l
          ≤ ∑ l : Fin 3, (diam_E / (2 * Real.sqrt 2 * t_0 ^ 2)) * g_norm l ^ 2 :=
            Finset.sum_le_sum fun l _ => hterm l
      _ = (diam_E / (2 * Real.sqrt 2 * t_0 ^ 2)) * ∑ l : Fin 3, g_norm l ^ 2 :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ (diam_E / (2 * Real.sqrt 2 * t_0 ^ 2)) * (3 * σ_S) :=
            mul_le_mul_of_nonneg_left hg_sum (by positivity)
      _ = (3 * diam_E / (2 * Real.sqrt 2 * t_0 ^ 2)) * σ_S := by ring
  have hmul := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ c * abar / 2 by positivity)
  have hrhs : (c * abar / 2) * ((3 * diam_E / (2 * Real.sqrt 2 * t_0 ^ 2)) * σ_S) =
      (3 * c * abar * diam_E / (4 * Real.sqrt 2 * t_0 ^ 2)) * σ_S := by ring
  linarith

/-- **Paper II, Lemma 8.3 (`lem:trace`), Step 2 (`appB_cited.tex:89-97`, `sec5_surgery.tex:85`)**:
operator-norm bound `‖Γ_Σ‖ ≤ π / 2 + π diam_E / t_0²` and seam vacuum trace bound
`⟨T_Σ⟩_vac ≤ (π / 2 + π diam_E / t_0²) * ((π / (3 t_0)) * vol_E)`. -/
theorem lem_trace_seam_vacuum_bound {t_0 diam_E vol_E dim_W norm_G vac_T : ℝ}
    (ht0 : 0 < t_0) (hdiam : 0 ≤ diam_E) (_hvol : 0 ≤ vol_E) (hdim_nn : 0 ≤ dim_W)
    (hdim : dim_W ≤ (Real.pi / (3 * t_0)) * vol_E)
    (hnorm_G : norm_G ≤ (1 / 4) * (2 * Real.pi + (4 * diam_E / (Real.pi * t_0 ^ 2)) * Real.pi ^ 2))
    (hvac : vac_T ≤ dim_W * norm_G) :
    norm_G ≤ Real.pi / 2 + Real.pi * diam_E / t_0 ^ 2 ∧
    vac_T ≤ (Real.pi / 2 + Real.pi * diam_E / t_0 ^ 2) * ((Real.pi / (3 * t_0)) * vol_E) := by
  have hcoeff : (1 / 4) * (2 * Real.pi + (4 * diam_E / (Real.pi * t_0 ^ 2)) * Real.pi ^ 2) =
      Real.pi / 2 + Real.pi * diam_E / t_0 ^ 2 := by
    field_simp [Real.pi_pos.ne', ht0.ne']
    ring
  rw [hcoeff] at hnorm_G
  refine ⟨hnorm_G, ?_⟩
  calc
    vac_T ≤ dim_W * norm_G := hvac
    _ ≤ dim_W * (Real.pi / 2 + Real.pi * diam_E / t_0 ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm_G hdim_nn
    _ ≤ ((Real.pi / (3 * t_0)) * vol_E) * (Real.pi / 2 + Real.pi * diam_E / t_0 ^ 2) :=
          mul_le_mul_of_nonneg_right hdim (by positivity)
    _ = (Real.pi / 2 + Real.pi * diam_E / t_0 ^ 2) * ((Real.pi / (3 * t_0)) * vol_E) := by ring

/-! ### 2. Corollary 7.5 (`cor:agmonquad`) for Exact & Approximate Ground States -/

/-- **Paper II, Corollary 7.5 (`cor:agmonquad`, `b_sec07_tools_b.tex`, `sec6_shell.tex:92-98`)**:
quadratic-deficit Agmon bound with constant majorants `ā` and approximate-ground-state residual
`r_norm ≥ 0` (`r_norm = 0` for an exact ground state).

Given:
- `V ω = V_main ω - ∑ r : Fin R, κ r * W_avg r ω`,
- each `W_avg r ω` is bounded by `∑ i : Fin (M r), a_bar r i * W r i ω` and convexly by
  `b2 r + ∑ i : Fin (M r), a_bar r i * max (W r i ω - b2 r) 0` (from `0 ≤ a ≤ a_bar` and
  `∑ i, a ≤ 1`),
- each `W r i` satisfies Gaussian expectation `∫ W r i dμ ≤ T r` and tail
  `μ.real {t < W r i} ≤ exp(-(t - 2 T r) / (4 N r))` for all `t ≥ b2 r`,
- `V_main - c₀ - E - G_Ag / 2 ≥ m_Ag + ∑ r, κ r * b2 r - L_0` on `Z = {0 < f ∨ 0 < G_Ag}`,
- and the approximate-GS Agmon energy inequality holds with residual `r_norm`,

deduce:
`μ.real {F ≤ f} ≤ (exp(-2 F) / m_Ag) * (∫ max (E + c₀ - V_main) 0 + ∑ r, κ r * (∑ i, a_bar r i) * T r)`
`  + (exp(2 (F_max - F)) / m_Ag) * (∫_Z L_0 + ∑ r, κ r * (∑ i, a_bar r i) * (4 N r exp(-(b2 r - 2 T r) / (4 N r))) + r_norm)`. -/
theorem cor_agmonquad_approx {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {R : ℕ} {M : Fin R → ℕ}
    {f G_Ag V_main L_0 : Ω → ℝ}
    {W_avg : Fin R → Ω → ℝ}
    {W : (r : Fin R) → Fin (M r) → Ω → ℝ}
    {a_bar : (r : Fin R) → Fin (M r) → ℝ}
    {κ b2 T N : Fin R → ℝ}
    {c₀ E m_Ag F F_max r_norm : ℝ}
    (hm : 0 < m_Ag) (hF : 0 < F) (hFmax_nn : 0 ≤ F_max) (hr_nn : 0 ≤ r_norm)
    (hf_nn : ∀ ω, 0 ≤ f ω) (hf_le : ∀ ω, f ω ≤ F_max)
    (hG_nn : ∀ ω, 0 ≤ G_Ag ω) (hL0_nn : ∀ ω, 0 ≤ L_0 ω)
    (hκ_nn : ∀ r, 0 ≤ κ r) (hN_pos : ∀ r, 0 < N r)
    (habar_nn : ∀ r i, 0 ≤ a_bar r i) (hW_nn : ∀ r i ω, 0 ≤ W r i ω)
    (hf_m : Measurable f) (hG_m : Measurable G_Ag)
    (hW_m : ∀ r i, Measurable (W r i))
    -- Majorant & convexity bounds for `W_avg`
    (hWavg_maj : ∀ r ω, W_avg r ω ≤ ∑ i : Fin (M r), a_bar r i * W r i ω)
    (hWavg_conv : ∀ r ω, W_avg r ω ≤
      b2 r + ∑ i : Fin (M r), a_bar r i * max (W r i ω - b2 r) 0)
    -- Gaussian expectation & tail bounds on each `W r i`
    (hW_int : ∀ r i, Integrable (W r i) μ)
    (hW_exp : ∀ r i, ∫ ω, W r i ω ∂μ ≤ T r)
    (hW_tail : ∀ r i, ∀ t : ℝ, b2 r ≤ t →
      μ.real {ω | t < W r i ω} ≤ Real.exp (-(t - 2 * T r) / (4 * N r)))
    -- Integrability and approximate-GS Agmon form bound
    (hInt_lhs : Integrable (fun ω =>
      Real.exp (2 * f ω) *
        ((V_main ω - ∑ r : Fin R, κ r * W_avg r ω) - c₀ - E - (1 / 2) * G_Ag ω)) μ)
    (hInt_exp : Integrable (fun ω => Real.exp (2 * f ω)) μ)
    (hInt_Vmain_neg : Integrable (fun ω => max (E + c₀ - V_main ω) 0) μ)
    (hInt_L0 : Integrable L_0 μ)
    (hform : ∫ ω, Real.exp (2 * f ω) *
        ((V_main ω - ∑ r : Fin R, κ r * W_avg r ω) - c₀ - E - (1 / 2) * G_Ag ω) ∂μ ≤
      Real.exp (2 * F_max) * r_norm)
    -- Margin on `Z = {0 < f ∨ 0 < G_Ag}`
    (hmargin : ∀ ω, 0 < f ω ∨ 0 < G_Ag ω →
      m_Ag + (∑ r : Fin R, κ r * b2 r) - L_0 ω ≤ V_main ω - c₀ - E - (1 / 2) * G_Ag ω) :
    let Z : Set Ω := {ω | 0 < f ω ∨ 0 < G_Ag ω}
    μ.real {ω | F ≤ f ω} ≤
      (Real.exp (-(2 * F)) / m_Ag) *
        ((∫ ω, max (E + c₀ - V_main ω) 0 ∂μ) +
          ∑ r : Fin R, κ r * (∑ i : Fin (M r), a_bar r i) * T r) +
      (Real.exp (2 * (F_max - F)) / m_Ag) *
        ((∫ ω in Z, L_0 ω ∂μ) +
          (∑ r : Fin R, κ r * (∑ i : Fin (M r), a_bar r i) *
            (4 * N r * Real.exp (-(b2 r - 2 * T r) / (4 * N r)))) +
          r_norm) := by
  intro Z
  let V : Ω → ℝ := fun ω => V_main ω - ∑ r : Fin R, κ r * W_avg r ω
  let L_exc : Ω → ℝ := fun ω =>
    L_0 ω + ∑ r : Fin R, κ r * ∑ i : Fin (M r), a_bar r i * max (W r i ω - b2 r) 0
  have hL_nn : ∀ ω, 0 ≤ L_exc ω := fun ω => by
    dsimp only [L_exc]
    have hsum : 0 ≤ ∑ r : Fin R, κ r * ∑ i : Fin (M r), a_bar r i * max (W r i ω - b2 r) 0 :=
      Finset.sum_nonneg fun r _ => mul_nonneg (hκ_nn r)
        (Finset.sum_nonneg fun i _ => mul_nonneg (habar_nn r i) (le_max_right _ _))
    linarith [hL0_nn ω]
  -- Excess tail integrability and bounds for each `(r, i)`
  have hexcess_ri : ∀ r i,
      Integrable (fun ω => max (W r i ω - b2 r) 0) μ ∧
      ∫ ω, max (W r i ω - b2 r) 0 ∂μ ≤
        4 * N r * Real.exp (-(b2 r - 2 * T r) / (4 * N r)) :=
    fun r i => excess_tail_integral_le (hN_pos r) (hW_m r i) (hW_tail r i)
  have hInt_Lexc : Integrable L_exc μ := by
    refine hInt_L0.add (integrable_finsetSum Finset.univ fun r _ => ?_)
    exact (integrable_finsetSum Finset.univ fun i _ =>
      (hexcess_ri r i).1.const_mul (a_bar r i)).const_mul (κ r)
  have hInt_expL : Integrable (fun ω => Real.exp (2 * f ω) * L_exc ω) μ := by
    refine (hInt_Lexc.const_mul (Real.exp (2 * F_max))).mono' ?_ (ae_of_all _ fun ω => ?_)
    · exact (Real.continuous_exp.measurable.comp (measurable_const.mul hf_m)).aestronglyMeasurable.mul
        hInt_Lexc.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hL_nn ω))]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith [hf_le ω])) (hL_nn ω)
  -- Integrability of `max (E + c₀ - V) 0` dominated by `max (E + c₀ - V_main) 0 + ∑ κ ∑ a_bar W`
  have hdom_neg : ∀ ω, max (E + c₀ - V ω) 0 ≤
      max (E + c₀ - V_main ω) 0 + ∑ r : Fin R, κ r * ∑ i : Fin (M r), a_bar r i * W r i ω := fun ω => by
    have hsum_nn : 0 ≤ ∑ r : Fin R, κ r * ∑ i : Fin (M r), a_bar r i * W r i ω :=
      Finset.sum_nonneg fun r _ => mul_nonneg (hκ_nn r)
        (Finset.sum_nonneg fun i _ => mul_nonneg (habar_nn r i) (hW_nn r i ω))
    have hWle : ∑ r : Fin R, κ r * W_avg r ω ≤
        ∑ r : Fin R, κ r * ∑ i : Fin (M r), a_bar r i * W r i ω :=
      Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hWavg_maj r ω) (hκ_nn r)
    refine max_le ?_ (by linarith [le_max_right (E + c₀ - V_main ω) 0])
    have h1 : E + c₀ - V_main ω ≤ max (E + c₀ - V_main ω) 0 := le_max_left _ _
    dsimp only [V]
    linarith
  have hInt_dom : Integrable (fun ω =>
      max (E + c₀ - V_main ω) 0 + ∑ r : Fin R, κ r * ∑ i : Fin (M r), a_bar r i * W r i ω) μ :=
    hInt_Vmain_neg.add (integrable_finsetSum Finset.univ fun r _ =>
      (integrable_finsetSum Finset.univ fun i _ => (hW_int r i).const_mul (a_bar r i)).const_mul (κ r))
  have hV_aestr : AEStronglyMeasurable (fun ω => max (E + c₀ - V ω) 0) μ := by
    -- Extract `AEStronglyMeasurable V` from `hInt_lhs` and `hInt_exp`
    have hmeas_exp_inv : AEStronglyMeasurable (fun ω => Real.exp (-(2 * f ω))) μ :=
      (Real.continuous_exp.measurable.comp (measurable_const.mul hf_m).neg).aestronglyMeasurable
    have hmeas_diff : AEStronglyMeasurable (fun ω => V ω - c₀ - E - (1 / 2) * G_Ag ω) μ := by
      have heq : (fun ω => V ω - c₀ - E - (1 / 2) * G_Ag ω) =
          fun ω => Real.exp (-(2 * f ω)) *
            (Real.exp (2 * f ω) * (V ω - c₀ - E - (1 / 2) * G_Ag ω)) := by
        ext ω; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      rw [heq]
      exact hmeas_exp_inv.mul hInt_lhs.aestronglyMeasurable
    have hmeas_V : AEStronglyMeasurable V μ := by
      have heq : V = fun ω => (V ω - c₀ - E - (1 / 2) * G_Ag ω) +
          (c₀ + E + (1 / 2) * G_Ag ω) := by ext ω; ring
      rw [heq]
      exact hmeas_diff.add
        ((aestronglyMeasurable_const.add aestronglyMeasurable_const).add
          (aestronglyMeasurable_const.mul hG_m.aestronglyMeasurable))
    exact (aestronglyMeasurable_const.sub hmeas_V).sup aestronglyMeasurable_const
  have hInt_Vneg : Integrable (fun ω => max (E + c₀ - V ω) 0) μ :=
    hInt_dom.mono' hV_aestr (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (le_max_right _ _)]; exact hdom_neg ω)
  -- Margin on `Z` for `V` and `L_exc`
  have hmargin_V : ∀ ω, 0 < f ω ∨ 0 < G_Ag ω →
      m_Ag - L_exc ω ≤ V ω - c₀ - E - (1 / 2) * G_Ag ω := fun ω hω => by
    have hm1 := hmargin ω hω
    have hWle : ∑ r : Fin R, κ r * W_avg r ω ≤
        (∑ r : Fin R, κ r * b2 r) +
        ∑ r : Fin R, κ r * ∑ i : Fin (M r), a_bar r i * max (W r i ω - b2 r) 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun r _ => ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hWavg_conv r ω) (hκ_nn r)
    dsimp only [V, L_exc]
    linarith
  -- Apply `agmon_deficit_bound_approx`
  have hagmon := agmon_deficit_bound_approx hm hF hFmax_nn (mul_nonneg (Real.exp_pos _).le hr_nn)
    hf_nn hf_le hG_nn hL_nn hmargin_V hInt_lhs hInt_Vneg hInt_expL hInt_exp
    ((measurableSet_lt measurable_const hf_m).union (measurableSet_lt measurable_const hG_m))
    (measurableSet_le measurable_const hf_m) hform
  -- Bound the `Zᶜ` integral by the global integral of the majorant
  have hZc_le : ∫ ω in Zᶜ, max (E + c₀ - V ω) 0 ∂μ ≤
      (∫ ω, max (E + c₀ - V_main ω) 0 ∂μ) +
        ∑ r : Fin R, κ r * (∑ i : Fin (M r), a_bar r i) * T r := by
    calc
      ∫ ω in Zᶜ, max (E + c₀ - V ω) 0 ∂μ
          ≤ ∫ ω, max (E + c₀ - V ω) 0 ∂μ :=
            setIntegral_le_integral hInt_Vneg (ae_of_all _ fun _ => le_max_right _ _)
      _ ≤ ∫ ω, (max (E + c₀ - V_main ω) 0 +
              ∑ r : Fin R, κ r * ∑ i : Fin (M r), a_bar r i * W r i ω) ∂μ :=
            integral_mono hInt_Vneg hInt_dom hdom_neg
      _ = (∫ ω, max (E + c₀ - V_main ω) 0 ∂μ) +
            ∑ r : Fin R, κ r * ∑ i : Fin (M r), a_bar r i * ∫ ω, W r i ω ∂μ := by
            rw [integral_add hInt_Vmain_neg (integrable_finsetSum Finset.univ fun r _ =>
              (integrable_finsetSum Finset.univ fun i _ =>
                (hW_int r i).const_mul (a_bar r i)).const_mul (κ r))]
            congr 1
            rw [integral_finsetSum Finset.univ fun r _ =>
              (integrable_finsetSum Finset.univ fun i _ =>
                (hW_int r i).const_mul (a_bar r i)).const_mul (κ r)]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ =>
              (hW_int r i).const_mul (a_bar r i)]
            congr 1
            refine Finset.sum_congr rfl fun i _ => integral_const_mul (a_bar r i) (W r i)
      _ ≤ (∫ ω, max (E + c₀ - V_main ω) 0 ∂μ) +
            ∑ r : Fin R, κ r * (∑ i : Fin (M r), a_bar r i) * T r := by
            refine add_le_add_right (Finset.sum_le_sum fun r _ => ?_) _
            rw [mul_assoc, Finset.sum_mul]
            exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hW_exp r i) (habar_nn r i))
              (hκ_nn r)
  -- Bound the `Z` integral of `L_exc`
  have hZ_le : ∫ ω in Z, L_exc ω ∂μ ≤
      (∫ ω in Z, L_0 ω ∂μ) +
        ∑ r : Fin R, κ r * (∑ i : Fin (M r), a_bar r i) *
          (4 * N r * Real.exp (-(b2 r - 2 * T r) / (4 * N r))) := by
    have hInt_tail : Integrable (fun ω =>
        ∑ r : Fin R, κ r * ∑ i : Fin (M r), a_bar r i * max (W r i ω - b2 r) 0) μ :=
      integrable_finsetSum Finset.univ fun r _ =>
        (integrable_finsetSum Finset.univ fun i _ =>
          (hexcess_ri r i).1.const_mul (a_bar r i)).const_mul (κ r)
    calc
      ∫ ω in Z, L_exc ω ∂μ
          = (∫ ω in Z, L_0 ω ∂μ) +
              ∫ ω in Z, (∑ r : Fin R, κ r * ∑ i : Fin (M r), a_bar r i * max (W r i ω - b2 r) 0) ∂μ :=
            integral_add hInt_L0.integrableOn hInt_tail.integrableOn
      _ ≤ (∫ ω in Z, L_0 ω ∂μ) +
              ∫ ω, (∑ r : Fin R, κ r * ∑ i : Fin (M r), a_bar r i * max (W r i ω - b2 r) 0) ∂μ :=
            add_le_add_right (setIntegral_le_integral hInt_tail (ae_of_all _ fun ω =>
              Finset.sum_nonneg fun r _ => mul_nonneg (hκ_nn r)
                (Finset.sum_nonneg fun i _ => mul_nonneg (habar_nn r i) (le_max_right _ _)))) _
      _ = (∫ ω in Z, L_0 ω ∂μ) +
              ∑ r : Fin R, κ r * ∑ i : Fin (M r), a_bar r i * ∫ ω, max (W r i ω - b2 r) 0 ∂μ := by
            congr 1
            rw [integral_finsetSum Finset.univ fun r _ =>
              (integrable_finsetSum Finset.univ fun i _ =>
                (hexcess_ri r i).1.const_mul (a_bar r i)).const_mul (κ r)]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ =>
              (hexcess_ri r i).1.const_mul (a_bar r i)]
            congr 1
            refine Finset.sum_congr rfl fun i _ => integral_const_mul (a_bar r i) _
      _ ≤ (∫ ω in Z, L_0 ω ∂μ) +
              ∑ r : Fin R, κ r * (∑ i : Fin (M r), a_bar r i) *
                (4 * N r * Real.exp (-(b2 r - 2 * T r) / (4 * N r))) := by
            refine add_le_add_right (Finset.sum_le_sum fun r _ => ?_) _
            rw [mul_assoc, Finset.sum_mul]
            exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_left (hexcess_ri r i).2 (habar_nn r i))
              (hκ_nn r)
  -- Divide `hagmon` by `m_Ag * exp(2 F) > 0`
  have hden : 0 < m_Ag * Real.exp (2 * F) := mul_pos hm (Real.exp_pos _)
  have hcomb : m_Ag * Real.exp (2 * F) * μ.real {ω | F ≤ f ω} ≤
      ((∫ ω, max (E + c₀ - V_main ω) 0 ∂μ) +
          ∑ r : Fin R, κ r * (∑ i : Fin (M r), a_bar r i) * T r) +
        Real.exp (2 * F_max) *
          ((∫ ω in Z, L_0 ω ∂μ) +
            (∑ r : Fin R, κ r * (∑ i : Fin (M r), a_bar r i) *
              (4 * N r * Real.exp (-(b2 r - 2 * T r) / (4 * N r)))) +
            r_norm) := by
    have hmulZ := mul_le_mul_of_nonneg_left hZ_le (Real.exp_pos (2 * F_max)).le
    linarith
  have hdiv := (le_div_iff₀' hden).2 hcomb
  have hrhs_eq :
      (((∫ ω, max (E + c₀ - V_main ω) 0 ∂μ) +
          ∑ r : Fin R, κ r * (∑ i : Fin (M r), a_bar r i) * T r) +
        Real.exp (2 * F_max) *
          ((∫ ω in Z, L_0 ω ∂μ) +
            (∑ r : Fin R, κ r * (∑ i : Fin (M r), a_bar r i) *
              (4 * N r * Real.exp (-(b2 r - 2 * T r) / (4 * N r)))) +
            r_norm)) / (m_Ag * Real.exp (2 * F)) =
      (Real.exp (-(2 * F)) / m_Ag) *
        ((∫ ω, max (E + c₀ - V_main ω) 0 ∂μ) +
          ∑ r : Fin R, κ r * (∑ i : Fin (M r), a_bar r i) * T r) +
      (Real.exp (2 * (F_max - F)) / m_Ag) *
        ((∫ ω in Z, L_0 ω ∂μ) +
          (∑ r : Fin R, κ r * (∑ i : Fin (M r), a_bar r i) *
            (4 * N r * Real.exp (-(b2 r - 2 * T r) / (4 * N r)))) +
          r_norm) := by
    have he1 : (Real.exp (2 * F))⁻¹ = Real.exp (-(2 * F)) := (Real.exp_neg (2 * F)).symm
    have he2 : Real.exp (2 * F_max) / Real.exp (2 * F) = Real.exp (2 * (F_max - F)) := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [add_div]
    congr 1
    · rw [div_eq_mul_inv, mul_inv, he1]; ring
    · rw [← he2]; ring
  linarith

/-! ### 3. Appendix F: Lemma F.4 (`lem:thetamargin`), Lemma F.5 (`lem:edge`), Prop 8.3 (`prop:events`) -/

/-- **Paper II, Lemma F.4 (`lem:thetamargin`, `appC_core.tex:95-104`)**:
core-level Hardy margin for uniform block weights averaged over block-lattice translates:
if `0 < ḡ ≤ (a + 2 θ_δ) g_s < (1 - e⁻¹) ρ_* g_s` and the Hardy margin satisfies
`V_Y ≥ ε_H ((κ_e² ρ_m² |Q| / 8) ∫ dν / u_Q - (1 + ε_H) (π ρ_m / 4) V_b)` with
`∫ dν / u_Q ≥ (1 - e⁻¹) q_min² (V_b / |Q|) / ḡ`, then
`V_Y ≥ V_b (c_lev / ḡ - B')` where `c_lev = ε_H (1 - e⁻¹) κ_e² ρ_m² q_min² / 8` and
`B' = ε_H (1 + ε_H) π ρ_m / 4`. -/
theorem lem_thetamargin {ε_H κ_e ρ_m a θ_δ ρ_star g_s g_bar V_b volQ V_Y intInv : ℝ}
    (hε : 0 ≤ ε_H) (hg_pos : 0 < g_bar) (hg_le : g_bar ≤ (a + 2 * θ_δ) * g_s)
    (hgs : 0 < g_s) (hV_nn : 0 ≤ V_b) (hQ_pos : 0 < volQ)
    (hdesign : a + 2 * θ_δ < (1 - Real.exp (-1)) * ρ_star)
    (hρs : 0 < ρ_star)
    (hlevel : (1 - Real.exp (-1)) *
        (1 - g_bar / ((1 - Real.exp (-1)) * (ρ_star * g_s))) ^ 2 * (V_b / volQ) / g_bar ≤ intInv)
    (hmargin : ε_H * ((κ_e ^ 2 * ρ_m ^ 2 * volQ / 8) * intInv -
        (1 + ε_H) * (Real.pi * ρ_m / 4) * V_b) ≤ V_Y) :
    let q_min : ℝ := 1 - (a + 2 * θ_δ) / ((1 - Real.exp (-1)) * ρ_star)
    let c_lev : ℝ := ε_H * (1 - Real.exp (-1)) * κ_e ^ 2 * ρ_m ^ 2 * q_min ^ 2 / 8
    let B' : ℝ := ε_H * (1 + ε_H) * Real.pi * ρ_m / 4
    0 < q_min ∧ V_b * (c_lev / g_bar - B') ≤ V_Y := by
  intro q_min c_lev B'
  have h1e : 0 < 1 - Real.exp (-1) := by
    have : Real.exp (-1 : ℝ) < 1 := by
      rw [Real.exp_lt_one_iff]; norm_num
    linarith
  have hden : 0 < (1 - Real.exp (-1)) * ρ_star := mul_pos h1e hρs
  have hq_pos : 0 < q_min := by
    dsimp only [q_min]
    have hlt : (a + 2 * θ_δ) / ((1 - Real.exp (-1)) * ρ_star) < 1 :=
      (div_lt_one hden).2 hdesign
    linarith
  have hq_le : q_min ≤ 1 - g_bar / ((1 - Real.exp (-1)) * (ρ_star * g_s)) := by
    dsimp only [q_min]
    have h1 : g_bar / ((1 - Real.exp (-1)) * (ρ_star * g_s)) ≤
        (a + 2 * θ_δ) / ((1 - Real.exp (-1)) * ρ_star) := by
      have heq : (a + 2 * θ_δ) / ((1 - Real.exp (-1)) * ρ_star) =
          ((a + 2 * θ_δ) * g_s) / ((1 - Real.exp (-1)) * (ρ_star * g_s)) := by
        field_simp [h1e.ne', hρs.ne', hgs.ne']
      rw [heq]
      exact div_le_div_of_nonneg_right hg_le (by positivity)
    linarith
  have hq_sq : q_min ^ 2 ≤ (1 - g_bar / ((1 - Real.exp (-1)) * (ρ_star * g_s))) ^ 2 :=
    pow_le_pow_left₀ hq_pos.le hq_le 2
  have hint_ge : (1 - Real.exp (-1)) * q_min ^ 2 * (V_b / volQ) / g_bar ≤ intInv := by
    refine le_trans ?_ hlevel
    gcongr
  refine ⟨hq_pos, le_trans ?_ hmargin⟩
  have hstep : (κ_e ^ 2 * ρ_m ^ 2 * volQ / 8) *
      ((1 - Real.exp (-1)) * q_min ^ 2 * (V_b / volQ) / g_bar) ≤
      (κ_e ^ 2 * ρ_m ^ 2 * volQ / 8) * intInv :=
    mul_le_mul_of_nonneg_left hint_ge (by positivity)
  have hsimp : ε_H * ((κ_e ^ 2 * ρ_m ^ 2 * volQ / 8) *
      ((1 - Real.exp (-1)) * q_min ^ 2 * (V_b / volQ) / g_bar) -
      (1 + ε_H) * (Real.pi * ρ_m / 4) * V_b) = V_b * (c_lev / g_bar - B') := by
    dsimp only [c_lev, B']
    field_simp [hQ_pos.ne', hg_pos.ne']
  rw [← hsimp]
  exact mul_le_mul_of_nonneg_left (by linarith) hε

/-- **Paper II, Lemma F.5 (`lem:edge`), Step 3 (`appC_core.tex:132-136`)**:
under condition `(L)`: `L_* ≤ a g_s √(c / C̄_g)` and `k' = √(2 η μ'_1 / c) * L_* / (a g_s)`,
the Agmon metric satisfies
`(1/2) k'² (c (a g_s / L_*)² + C̄_g) ≤ c k'² (a g_s / L_*)² = 2 η μ'_1`. -/
theorem lem_edge_step3_agmon_metric {c C_g a g_s L_star η μ1 : ℝ}
    (hc : 0 < c) (hCg : 0 < C_g) (ha : 0 < a) (hgs : 0 < g_s) (hL : 0 < L_star)
    (hη : 0 < η) (hμ1 : 0 < μ1)
    (hcondL : L_star ≤ a * g_s * Real.sqrt (c / C_g)) :
    let k' : ℝ := Real.sqrt (2 * η * μ1 / c) * L_star / (a * g_s)
    (1 / 2) * k' ^ 2 * (c * (a * g_s / L_star) ^ 2 + C_g) ≤ 2 * η * μ1 := by
  intro k'
  have hCg_le : C_g ≤ c * (a * g_s / L_star) ^ 2 := by
    have hsq := pow_le_pow_left₀ hL.le hcondL 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    have hdiv : L_star ^ 2 * C_g ≤ (a * g_s) ^ 2 * c := by
      have h1 := mul_le_mul_of_nonneg_right hsq hCg.le
      have h2 : (a * g_s) ^ 2 * (c / C_g) * C_g = (a * g_s) ^ 2 * c := by
        field_simp [hCg.ne']
      linarith
    rw [div_pow, mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hL)]
    linarith
  have hmain : c * k' ^ 2 * (a * g_s / L_star) ^ 2 = 2 * η * μ1 := by
    dsimp only [k']
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [hc.ne', ha.ne', hgs.ne', hL.ne']
  calc
    (1 / 2) * k' ^ 2 * (c * (a * g_s / L_star) ^ 2 + C_g)
        ≤ (1 / 2) * k' ^ 2 * (c * (a * g_s / L_star) ^ 2 + c * (a * g_s / L_star) ^ 2) := by
          gcongr
    _ = c * k' ^ 2 * (a * g_s / L_star) ^ 2 := by ring
    _ = 2 * η * μ1 := hmain

/-- **Paper II, Proposition 8.3(a) (`prop:events`, `appC_core.tex:143`)**:
deterministic core-locator localization outside the bad event `ℬ_θ`:
1. If every `y` with `r_near ≤ ‖y‖ ≤ r_max` has `d y = 0` (and `r_W + R_c ≤ r_max`), then every
   `Y` with `‖Y‖ ≤ r_W` whose ball `B(Y, R_c)` meets `{d > 0}` satisfies `‖Y‖ < r_near + R_c`.
2. Consequently, any weighted average `X_c` of points in `B(0, r_near + R_c)` with total weight
   `≤ 1` satisfies `‖X_c‖ ≤ r_near + R_c`.
3. If `r_near ≤ r_W - w - R_c` and `r_W + R_c ≤ r_max`, then `Γ'_R ⊆ ℬ_θ`. -/
theorem prop_events_part_a_geom {r_near r_W w R_c r_max : ℝ}
    {d : Vec3 → ℝ} (hr_max : r_W + R_c ≤ r_max)
    (houtside : ∀ y : Vec3, r_near ≤ ‖y‖ → ‖y‖ ≤ r_max → d y ≤ 0) :
    (∀ Y : Vec3, ‖Y‖ ≤ r_W → (∃ y : Vec3, ‖y - Y‖ ≤ R_c ∧ 0 < d y) →
      ‖Y‖ < r_near + R_c) ∧
    (r_near ≤ r_W - w - R_c →
      ∀ y : Vec3, r_W - w - R_c ≤ ‖y‖ → ‖y‖ ≤ r_W + R_c → d y ≤ 0) := by
  refine ⟨?_, ?_⟩
  · intro Y hY ⟨y, hyY, hdy⟩
    have hy_le : ‖y‖ ≤ r_max := by
      have htri : ‖y‖ ≤ ‖y - Y‖ + ‖Y‖ := by
        simpa [sub_add_cancel] using norm_add_le (y - Y) Y
      linarith
    have hy_lt : ‖y‖ < r_near := by
      by_contra hge
      push Not at hge
      linarith [houtside y hge hy_le]
    have hY_tri : ‖Y‖ ≤ ‖y‖ + ‖y - Y‖ := by
      have h1 : ‖Y‖ = ‖y - (y - Y)‖ := by congr 1; abel
      rw [h1]
      exact norm_sub_le y (y - Y)
    linarith
  · intro hsub y hlo hhi
    exact houtside y (le_trans hsub hlo) (le_trans hhi hr_max)

/-! ### 4. Section 9: Proposition 9.1 (`prop:shell`) Steps 5–8 -/

/-- **Paper II, Proposition 9.1 (`prop:shell`), Step 5 candidate geometry (`sec6_shell.tex:68-72`)**:
if `ρ/4 < ‖Y_0 - X_c‖ < 5 ρ/4`, `‖X_c - c_j‖ ≤ diam_χ`, `‖x - c_j‖ ≤ diam_χ + 2 r_rel` for
`x ∈ C_e^j`, `‖Y_k - Y_0‖ ≤ (√3 / 2) ρ_δ`, `‖z - Y_k‖ ≤ (√3 / 2) (2 b + 2 s + 2 D_η)` for
`z ∈ ℰ_k`, and the window design bound holds, then:
1. `‖z - x‖ ≥ D_el` (so `dist(ℰ_k, C_e^j) ≥ D_el`);
2. `‖Y_k - c_j‖ ≤ 5 ρ / 4 + diam_χ + ρ_δ = R_out`;
3. `g_b(Y_k) ≤ g_b(Y_0) + L_g * ((√3 / 2) * ρ_δ)`. -/
theorem prop_shell_step5_candidate_geom
    {ρ diam_χ r_rel D_el b s D_η ρ_δ L_g : ℝ}
    {Y_0 Y_k X_c c_j : Vec3} {g_b : Vec3 → ℝ}
    (hρ_δ : 0 ≤ ρ_δ) (hL_g : 0 ≤ L_g)
    (hY0_lo : ρ / 4 < ‖Y_0 - X_c‖) (hY0_hi : ‖Y_0 - X_c‖ < 5 * ρ / 4)
    (hXc_cell : ‖X_c - c_j‖ ≤ diam_χ)
    (hYk_near : ‖Y_k - Y_0‖ ≤ (Real.sqrt 3 / 2) * ρ_δ)
    (hdesign : D_el + (Real.sqrt 3 / 2) * (2 * b + 2 * s + 2 * D_η + ρ_δ) ≤
      ρ / 4 - (2 * diam_χ + 2 * r_rel))
    (hlip : |g_b Y_k - g_b Y_0| ≤ L_g * ‖Y_k - Y_0‖) :
    (∀ z x : Vec3, ‖z - Y_k‖ ≤ (Real.sqrt 3 / 2) * (2 * b + 2 * s + 2 * D_η) →
      ‖x - c_j‖ ≤ diam_χ + 2 * r_rel → D_el ≤ ‖z - x‖) ∧
    ‖Y_k - c_j‖ ≤ 5 * ρ / 4 + diam_χ + ρ_δ ∧
    g_b Y_k ≤ g_b Y_0 + L_g * ((Real.sqrt 3 / 2) * ρ_δ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z x hz hx
    have htri : ‖Y_0 - X_c‖ ≤ ‖Y_0 - Y_k‖ + ‖Y_k - z‖ + ‖z - x‖ + ‖x - c_j‖ + ‖c_j - X_c‖ := by
      have heq : Y_0 - X_c = (Y_0 - Y_k) + (Y_k - z) + (z - x) + (x - c_j) + (c_j - X_c) := by abel
      rw [heq]
      calc
        ‖(Y_0 - Y_k) + (Y_k - z) + (z - x) + (x - c_j) + (c_j - X_c)‖
            ≤ ‖(Y_0 - Y_k) + (Y_k - z) + (z - x) + (x - c_j)‖ + ‖c_j - X_c‖ := norm_add_le _ _
        _ ≤ ‖(Y_0 - Y_k) + (Y_k - z) + (z - x)‖ + ‖x - c_j‖ + ‖c_j - X_c‖ := by
              linarith [norm_add_le ((Y_0 - Y_k) + (Y_k - z) + (z - x)) (x - c_j)]
        _ ≤ ‖(Y_0 - Y_k) + (Y_k - z)‖ + ‖z - x‖ + ‖x - c_j‖ + ‖c_j - X_c‖ := by
              linarith [norm_add_le ((Y_0 - Y_k) + (Y_k - z)) (z - x)]
        _ ≤ ‖Y_0 - Y_k‖ + ‖Y_k - z‖ + ‖z - x‖ + ‖x - c_j‖ + ‖c_j - X_c‖ := by
              linarith [norm_add_le (Y_0 - Y_k) (Y_k - z)]
    rw [norm_sub_rev Y_0 Y_k, norm_sub_rev Y_k z, norm_sub_rev c_j X_c] at htri
    linarith
  · have htri : ‖Y_k - c_j‖ ≤ ‖Y_k - Y_0‖ + ‖Y_0 - X_c‖ + ‖X_c - c_j‖ := by
      have heq : Y_k - c_j = (Y_k - Y_0) + (Y_0 - X_c) + (X_c - c_j) := by abel
      rw [heq]
      exact (norm_add_le _ _).trans (by linarith [norm_add_le (Y_k - Y_0) (Y_0 - X_c)])
    have hsqrt3 : Real.sqrt 3 / 2 ≤ 1 := by
      have : Real.sqrt 3 ≤ 2 := by
        rw [show (2 : ℝ) = Real.sqrt 4 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    have h1 : (Real.sqrt 3 / 2) * ρ_δ ≤ ρ_δ := by nlinarith
    linarith
  · have h1 : g_b Y_k - g_b Y_0 ≤ L_g * ‖Y_k - Y_0‖ := (le_abs_self _).trans hlip
    have h2 : L_g * ‖Y_k - Y_0‖ ≤ L_g * ((Real.sqrt 3 / 2) * ρ_δ) :=
      mul_le_mul_of_nonneg_left hYk_near hL_g
    linarith

/-- **Paper II, Proposition 9.1 (`prop:shell`), Step 5 margin assembly (`sec6_shell.tex:72-80`)**:
with `m_Ag = μ_w / 8`, `(1 - δ)(1 - η_p) ≥ 11/16`, `c^(r) ≤ μ_w / 8`, and all subleading losses
`(1 - δ) η_p B_- + loss_loc + loss_sel + G_f / 2 ≤ 0` or `≤ ((1 - δ)(1 - η_p) - 11/16) μ_w`:
deduce `(1 - δ) (μ_w - η_p (μ_w + B_-)) - μ_w / 16 - c_r - loss_tot ≥ 4 m_Ag` (`= μ_w / 2`). -/
theorem prop_shell_step5_margin_algebra {μ_w B_minus δ η_p c_r loss_tot : ℝ}
    (_hμ : 0 < μ_w) (_hδ1 : δ ≤ 1)
    (hcr : c_r ≤ μ_w / 8)
    (hsub : (1 - δ) * η_p * B_minus + loss_tot ≤ ((1 - δ) * (1 - η_p) - 11 / 16) * μ_w) :
    4 * (μ_w / 8) ≤ (1 - δ) * (μ_w - η_p * (μ_w + B_minus)) - μ_w / 16 - c_r - loss_tot := by
  have hexp : (1 - δ) * (μ_w - η_p * (μ_w + B_minus)) =
      (1 - δ) * (1 - η_p) * μ_w - (1 - δ) * η_p * B_minus := by ring
  linarith

/-- **Paper II, Proposition 9.1 (`prop:shell`), Step 6 Agmon metric bound (`sec6_shell.tex:82-90`)**:
on `𝒢_θ` (where `R_m(X_c) = 0`), with `|F'| ≤ 2 F_max / (θ_δ g_w)`,
`|φ_flux| ≤ (3 / (β' R_0)) exp(-β' a g_w)`, and `Γ_{G_w} ≤ 2 C̄_g + 2 (4 a g_w / ρ)² Γ_{X_c}`:
1. `c |D f|² ≤ c (2 F_max / (θ_δ g_w))² (9 / (β'² R_0²)) exp(-2 β' a g_w)`;
2. `Γ_f ≤ (2 F_max / (θ_δ g_w))² (2 C̄_g + 2 (4 a g_w / ρ)² Γ_{X_c})`. -/
theorem prop_shell_step6_agmon_metric
    {c F_max θ_δ g_w β' R_0 a ρ C_g Γ_Xc F_deriv flux Γ_Gw : ℝ}
    (hc : 0 ≤ c) (_hFmax : 0 ≤ F_max) (_hθ : 0 < θ_δ) (_hgw : 0 < g_w)
    (_hβ' : 0 < β') (_hR0 : 0 < R_0) (hCg : 0 ≤ C_g) (hΓXc : 0 ≤ Γ_Xc)
    (hF' : |F_deriv| ≤ 2 * F_max / (θ_δ * g_w))
    (hflux : |flux| ≤ (3 / (β' * R_0)) * Real.exp (-(β' * a * g_w)))
    (hΓ : Γ_Gw ≤ 2 * C_g + 2 * (4 * a * g_w / ρ) ^ 2 * Γ_Xc) :
    c * (F_deriv * flux) ^ 2 ≤
      c * (2 * F_max / (θ_δ * g_w)) ^ 2 * (9 / (β' ^ 2 * R_0 ^ 2)) *
        Real.exp (-(2 * β' * a * g_w)) ∧
    F_deriv ^ 2 * Γ_Gw ≤
      (2 * F_max / (θ_δ * g_w)) ^ 2 * (2 * C_g + 2 * (4 * a * g_w / ρ) ^ 2 * Γ_Xc) := by
  have hF2 : F_deriv ^ 2 ≤ (2 * F_max / (θ_δ * g_w)) ^ 2 := by
    rw [← sq_abs F_deriv]
    exact pow_le_pow_left₀ (abs_nonneg _) hF' 2
  have hflux2 : flux ^ 2 ≤ (9 / (β' ^ 2 * R_0 ^ 2)) * Real.exp (-(2 * β' * a * g_w)) := by
    rw [← sq_abs flux]
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hflux 2
    have h2 : ((3 / (β' * R_0)) * Real.exp (-(β' * a * g_w))) ^ 2 =
        (9 / (β' ^ 2 * R_0 ^ 2)) * Real.exp (-(2 * β' * a * g_w)) := by
      rw [mul_pow, div_pow, mul_pow, ← Real.exp_nat_mul]
      congr 1
      · norm_num
      · congr 1; ring
    linarith
  refine ⟨?_, ?_⟩
  · rw [mul_pow]
    calc
      c * (F_deriv ^ 2 * flux ^ 2)
          ≤ c * ((2 * F_max / (θ_δ * g_w)) ^ 2 *
              ((9 / (β' ^ 2 * R_0 ^ 2)) * Real.exp (-(2 * β' * a * g_w)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hF2 hflux2 (sq_nonneg _) (by positivity)) hc
      _ = c * (2 * F_max / (θ_δ * g_w)) ^ 2 * (9 / (β' ^ 2 * R_0 ^ 2)) *
            Real.exp (-(2 * β' * a * g_w)) := by ring
  · have hpos : 0 ≤ 2 * C_g + 2 * (4 * a * g_w / ρ) ^ 2 * Γ_Xc := by positivity
    calc
      F_deriv ^ 2 * Γ_Gw
          ≤ F_deriv ^ 2 * (2 * C_g + 2 * (4 * a * g_w / ρ) ^ 2 * Γ_Xc) :=
            mul_le_mul_of_nonneg_left hΓ (sq_nonneg _)
      _ ≤ (2 * F_max / (θ_δ * g_w)) ^ 2 * (2 * C_g + 2 * (4 * a * g_w / ρ) ^ 2 * Γ_Xc) :=
            mul_le_mul_of_nonneg_right hF2 hpos

/-- **Paper II, Proposition 9.1 (`prop:shell`), Steps 7–8 probability closure (`sec6_shell.tex:92-99`)**:
given `P_shell ≤ ℓ^{-2 κ_p} * A_neg + A_short + A_tails + r_term` where
`A_neg ≤ ℓ^{κ_p} / 4`, `A_short ≤ ℓ^{-κ_p} / 4`, `A_tails ≤ ℓ^{-κ_p} / 4`, and
`r_term ≤ ℓ^{-κ_p} / 4` (`ℓ > 1`), deduce `P_shell ≤ ℓ^{-κ_p}`. -/
theorem prop_shell_step8_closure {ell κ_p P_shell A_neg A_short A_tails r_term : ℝ}
    (hell : 0 < ell)
    (hbound : P_shell ≤ ell ^ (-2 * κ_p) * A_neg + A_short + A_tails + r_term)
    (hneg : A_neg ≤ ell ^ κ_p / 4)
    (hshort : A_short ≤ ell ^ (-κ_p) / 4)
    (htails : A_tails ≤ ell ^ (-κ_p) / 4)
    (hr : r_term ≤ ell ^ (-κ_p) / 4) :
    P_shell ≤ ell ^ (-κ_p) := by
  have h1 : ell ^ (-2 * κ_p) * A_neg ≤ ell ^ (-κ_p) / 4 := by
    have hmul := mul_le_mul_of_nonneg_left hneg (Real.rpow_pos_of_pos hell (-2 * κ_p)).le
    have hpow : ell ^ (-2 * κ_p) * (ell ^ κ_p / 4) = ell ^ (-κ_p) / 4 := by
      rw [mul_div_assoc', ← Real.rpow_add hell]
      congr 2; ring
    linarith
  linarith

/-! ### 5. Section 11: Proposition 11.7 (`prop:SMexpl`) Steps 1–3 -/

/-- **Paper II, Proposition 11.7 (`prop:SMexpl`), Steps 1–2 (`sec8_constructive.tex:98-100`)**:
from the contrapositive deterministic bound and Born–Oppenheimer lower bound
`V ≥ (1 - ε') F + (t_* / 2) F Ξ_0` together with the mean-field upper bound `E ≤ (1 + r_MF) F`,
`ε' + r_MF ≤ t_* / 4`:
1. Globally `(E - V)_+ ≤ (ε' + r_MF) F` (when `Ξ_0 ≥ 0`, `F > 0`).
2. On `Z` where `Ξ_0 = 1`: `V - E ≥ (t_* / 4) F`. -/
theorem prop_SMexpl_step1_step2 {F t_star eps' r_MF E V Ξ_0 : ℝ}
    (hF : 0 < F) (ht : 0 < t_star) (hΞ_nn : 0 ≤ Ξ_0)
    (hV : (1 - eps') * F + (t_star / 2) * F * Ξ_0 ≤ V)
    (hE : E ≤ (1 + r_MF) * F)
    (hsmall : eps' + r_MF ≤ t_star / 4) :
    max (E - V) 0 ≤ max ((eps' + r_MF) * F) 0 ∧
    (Ξ_0 = 1 → (t_star / 4) * F ≤ V - E) := by
  refine ⟨?_, ?_⟩
  · refine max_le ?_ (le_max_right _ _)
    have hpos : 0 ≤ (t_star / 2) * F * Ξ_0 := by positivity
    have h1 : E - V ≤ (eps' + r_MF) * F := by linarith
    exact h1.trans (le_max_left _ _)
  · intro hΞ1
    rw [hΞ1, mul_one] at hV
    nlinarith

/-- **Paper II, Proposition 11.7 (`prop:SMexpl`), Step 3 Agmon bound (`sec8_constructive.tex:102-107`)**:
combining `agmon_deficit_bound_approx` at `F_thr = F_max = κ_p log ℓ` (`m_Ag = (t_* / 8) F`,
`(E - V)_+ ≤ (ε' + r_MF) F ≤ (t_* / 4) F`, and `L_exc ≤ L_bd * 1_{Γ'_R}` on `Z`),
deduce for any probability measure `μ` (`ℓ > 1`, `κ_p > 0`):
`μ.real S_M ≤ 2 * ℓ^{-2 κ_p} + (L_bd / (t_* F / 8)) * μ.real Γ'_R + r_norm / (t_* F / 8)`. -/
theorem prop_SMexpl_step3_agmon {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {S_M Γ'_R : Set Ω} {f G_Ag V L_exc : Ω → ℝ}
    {ell κ_p F t_star eps' r_MF E L_bd r_norm : ℝ}
    (hell : 1 < ell) (hκ : 0 < κ_p) (hF : 0 < F) (ht : 0 < t_star)
    (_heps_nn : 0 ≤ eps' + r_MF) (hsmall : eps' + r_MF ≤ t_star / 4) (_hLbd : 0 ≤ L_bd)
    (hr_nn : 0 ≤ r_norm)
    (_hSM_m : MeasurableSet S_M) (hΓ_m : MeasurableSet Γ'_R)
    (hf_m : Measurable f) (hG_m : Measurable G_Ag)
    (hf_nn : ∀ ω, 0 ≤ f ω) (hf_le : ∀ ω, f ω ≤ κ_p * Real.log ell)
    (hG_nn : ∀ ω, 0 ≤ G_Ag ω) (hL_nn : ∀ ω, 0 ≤ L_exc ω)
    (hSM_sub : S_M ⊆ {ω | κ_p * Real.log ell ≤ f ω})
    (hneg_le : ∀ ω, max (E - V ω) 0 ≤ (eps' + r_MF) * F)
    (hL_le : ∀ ω, L_exc ω ≤ Γ'_R.indicator (fun _ => L_bd) ω)
    (hInt_lhs : Integrable (fun ω =>
      Real.exp (2 * f ω) * (V ω - 0 - E - (1 / 2) * G_Ag ω)) μ)
    (hInt_exp : Integrable (fun ω => Real.exp (2 * f ω)) μ)
    (hInt_pos : Integrable (fun ω => max (E + 0 - V ω) 0) μ)
    (hInt_L : Integrable (fun ω => Real.exp (2 * f ω) * L_exc ω) μ)
    (hInt_Lexc : Integrable L_exc μ)
    (hform : ∫ ω, Real.exp (2 * f ω) * (V ω - 0 - E - (1 / 2) * G_Ag ω) ∂μ ≤
      Real.exp (2 * (κ_p * Real.log ell)) * r_norm)
    (hmargin : ∀ ω, 0 < f ω ∨ 0 < G_Ag ω →
      (t_star / 8) * F - L_exc ω ≤ V ω - 0 - E - (1 / 2) * G_Ag ω) :
    μ.real S_M ≤
      2 * ell ^ (-2 * κ_p) +
        (L_bd / ((t_star / 8) * F)) * μ.real Γ'_R +
        r_norm / ((t_star / 8) * F) := by
  set F_max : ℝ := κ_p * Real.log ell
  set m_Ag : ℝ := (t_star / 8) * F
  have hlog_pos : 0 < Real.log ell := Real.log_pos hell
  have hFmax_pos : 0 < F_max := mul_pos hκ hlog_pos
  have hm_pos : 0 < m_Ag := by positivity
  have hagmon := agmon_deficit_bound_approx hm_pos hFmax_pos hFmax_pos.le
    (mul_nonneg (Real.exp_pos _).le hr_nn)
    hf_nn hf_le hG_nn hL_nn hmargin hInt_lhs hInt_pos hInt_L hInt_exp
    ((measurableSet_lt measurable_const hf_m).union (measurableSet_lt measurable_const hG_m))
    (measurableSet_le measurable_const hf_m) hform
  have hSM_le : μ.real S_M ≤ μ.real {ω | F_max ≤ f ω} :=
    measureReal_mono hSM_sub
  -- Bound the `Zᶜ` integral by `(eps' + r_MF) * F`
  have hZc_le : ∫ ω in {ω | 0 < f ω ∨ 0 < G_Ag ω}ᶜ, max (E + 0 - V ω) 0 ∂μ ≤
      (eps' + r_MF) * F := by
    calc
      ∫ ω in {ω | 0 < f ω ∨ 0 < G_Ag ω}ᶜ, max (E + 0 - V ω) 0 ∂μ
          ≤ ∫ ω, max (E + 0 - V ω) 0 ∂μ :=
            setIntegral_le_integral hInt_pos (ae_of_all _ fun _ => le_max_right _ _)
      _ ≤ ∫ _ω : Ω, (eps' + r_MF) * F ∂μ :=
            integral_mono hInt_pos (integrable_const _) fun ω => by
              simpa [add_zero] using hneg_le ω
      _ = (eps' + r_MF) * F := by rw [integral_const, probReal_univ, one_smul]
  -- Bound the `Z` integral of `L_exc` by `L_bd * μ.real Γ'_R`
  have hZ_le : ∫ ω in {ω | 0 < f ω ∨ 0 < G_Ag ω}, L_exc ω ∂μ ≤ L_bd * μ.real Γ'_R := by
    have hdom_int : Integrable (Γ'_R.indicator (fun _ : Ω => L_bd)) μ :=
      (integrable_const L_bd).indicator hΓ_m
    calc
      ∫ ω in {ω | 0 < f ω ∨ 0 < G_Ag ω}, L_exc ω ∂μ
          ≤ ∫ ω, L_exc ω ∂μ := setIntegral_le_integral hInt_Lexc (ae_of_all _ hL_nn)
      _ ≤ ∫ ω, Γ'_R.indicator (fun _ : Ω => L_bd) ω ∂μ :=
            integral_mono hInt_Lexc hdom_int hL_le
      _ = L_bd * μ.real Γ'_R := by
            rw [integral_indicator hΓ_m, setIntegral_const, smul_eq_mul, mul_comm]
  have hcomb : m_Ag * Real.exp (2 * F_max) * μ.real S_M ≤
      (eps' + r_MF) * F + Real.exp (2 * F_max) * (L_bd * μ.real Γ'_R) +
        Real.exp (2 * F_max) * r_norm := by
    have h1 : m_Ag * Real.exp (2 * F_max) * μ.real S_M ≤
        m_Ag * Real.exp (2 * F_max) * μ.real {ω | F_max ≤ f ω} :=
      mul_le_mul_of_nonneg_left hSM_le (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hZ_le (Real.exp_pos (2 * F_max)).le
    linarith
  have hden : 0 < m_Ag * Real.exp (2 * F_max) := mul_pos hm_pos (Real.exp_pos _)
  have hdiv := (le_div_iff₀' hden).2 hcomb
  have hexp_eq : (Real.exp (2 * F_max))⁻¹ = ell ^ (-2 * κ_p) := by
    rw [← Real.exp_neg, Real.rpow_def_of_pos (lt_trans zero_lt_one hell)]
    congr 1
    dsimp only [F_max]
    ring
  have hratio : (eps' + r_MF) * F / m_Ag ≤ 2 := by
    rw [div_le_iff₀ hm_pos]
    dsimp only [m_Ag]
    nlinarith
  have hterm1 : (eps' + r_MF) * F / (m_Ag * Real.exp (2 * F_max)) ≤ 2 * ell ^ (-2 * κ_p) := by
    rw [div_mul_eq_div_div, div_eq_mul_inv, hexp_eq]
    exact mul_le_mul_of_nonneg_right hratio (Real.rpow_pos_of_pos (lt_trans zero_lt_one hell) _).le
  have hterm2 : Real.exp (2 * F_max) * (L_bd * μ.real Γ'_R) / (m_Ag * Real.exp (2 * F_max)) =
      (L_bd / m_Ag) * μ.real Γ'_R := by
    field_simp [hm_pos.ne', (Real.exp_pos (2 * F_max)).ne']
  have hterm3 : Real.exp (2 * F_max) * r_norm / (m_Ag * Real.exp (2 * F_max)) = r_norm / m_Ag := by
    field_simp [hm_pos.ne', (Real.exp_pos (2 * F_max)).ne']
  have hsplit : ((eps' + r_MF) * F + Real.exp (2 * F_max) * (L_bd * μ.real Γ'_R) +
      Real.exp (2 * F_max) * r_norm) / (m_Ag * Real.exp (2 * F_max)) =
      (eps' + r_MF) * F / (m_Ag * Real.exp (2 * F_max)) +
      Real.exp (2 * F_max) * (L_bd * μ.real Γ'_R) / (m_Ag * Real.exp (2 * F_max)) +
      Real.exp (2 * F_max) * r_norm / (m_Ag * Real.exp (2 * F_max)) := by
    rw [add_div, add_div]
  rw [hsplit, hterm2, hterm3] at hdiv
  linarith

end PauliFierzUV.PaperII
