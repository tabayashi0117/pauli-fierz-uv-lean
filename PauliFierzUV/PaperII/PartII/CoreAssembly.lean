import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import PauliFierzUV.PaperII.PartII.BlockDeficit
import PauliFierzUV.PaperII.PartII.DeterministicEstimator
import PauliFierzUV.PaperII.PartII.FieldEstimators

/-!
# Paper II Part II: Appendix F Core Assembly (`lem:Wpm`, `prop:MF(c)`, Soft-Min Agmon, `prop:Mprime`/`prop:global`)

This module formalizes the remaining self-contained analytical and algebraic core of
Paper II (`arXiv:2610.34125`) Section 4 & Appendix F (`appC_core`):

1. **Lemma F.1 (`lem:Wpm`)**:
   - Exact `(W±)` form inequalities for `h̃[a] = T_el[a] + t' F (1 - Ξ(a)) + σ` with
     `C'_W = C_W + (t' F L_Ξ)² / (4 σ)` (`lem_Wpm_form_bounds`).
   - Exact torus-removal spectral transfer (`lem_Wpm_spectral_transfer`) and `δ ↓ 0` limit
     (`lem_Wpm_limit_lower`).
2. **Proposition 4.5(c) (`prop:MF`)**:
   - Electron box side `n_e = 2 s ⌈K_e ℓ / (2 s)⌉`, IMS localization error `C_IMS c / n_e² ≤ t_* F / 16`,
     and concentric margin `r_+ = s ⌈(r_W + R_c + 2 (b_θ + s)) / s⌉`.
   - Exact ceiling-loss bound `≤ (π² / 2) ν² e² (n_e + 2 s)³ s³ / N_b` (`prop_MF_ceiling_loss_le`).
   - Exact scale-rescaling identity `T(|ψ|) + β_MF ‖ψ‖₁ = F · E₁[φ] / F[1]` (`prop_MF_rescaling_identity`)
     and complete configuration-wise block-sum assembly (`prop_MF_c_assembly`).
3. **Integral Soft-Minimum (`lem:edge` Step 2 & `prop:shell` Step 6)**:
   - `integralSoftMin R β' h` on `closedBall 0 R`: exact lower bound `m ≤ G̃`, uniform Lipschitz
     upper sandwich `G̃ ≤ m + L_h r + (3 / β') log(2 R / r)` with configuration-independent
     `Δ_{β'} → 0` as `β' → ∞`, Jensen carré du champ bound `‖∫ p • v‖² ≤ C̄_g`, and exponential
     boundary-flux decay `≤ 3 e^{-β' δ₀} / (β' R)` on `{G̃ < a g_s}`.
4. **Core & Level-`κ` Global Bounds (`prop:Mprime` & `prop:global`)**:
   - Explicit core-locator `Γ_{X_c}` bound combining `FieldEstimators.localFieldGrad_projected_schur`
     and `DeterministicEstimator.prop_Mprime_a_coeff_L2_le`.
   - Global covariance-defect norm bound `‖R_m(X_c)‖ ≤ 1 + 2 r_W M_grad e |B(0, r_W)| / W_*` and
     global `X_w` bounds `‖R_m(X_w)‖ ≤ ‖M_mat‖ ‖R_m(X_c)‖`, `Γ_{X_w} ≤ 2 Γ_a + 2 ‖M_mat‖² Γ_{X_c}`.
-/

noncomputable section

open MeasureTheory Filter Topology Set Real
open scoped InnerProductSpace BigOperators ENNReal
open PauliFierzUV.Foundations.Analysis

namespace PauliFierzUV.PaperII.PartII

/-! ### 1. Lemma F.1 (`lem:Wpm`): A Lipschitz Local Term Satisfies `(W±)` -/

section LemmaWpm

/-- Effective `(W±)` constant `C'_W = C_W + (t' F L_Ξ)² / (4 σ)` of Paper II Lemma F.1 (`lem:Wpm`). -/
def lemWpmConst (C_W t' F L_Xi σ : ℝ) : ℝ :=
  C_W + (t' * F * L_Xi) ^ 2 / (4 * σ)

lemma lemWpmConst_nonneg {C_W t' F L_Xi σ : ℝ} (hCW : 0 ≤ C_W) (hσ : 0 < σ) :
    0 ≤ lemWpmConst C_W t' F L_Xi σ := by
  unfold lemWpmConst; positivity

/-- **Paper II, Lemma F.1 (`lem:Wpm`, form inequalities `(W±)`)**:
if `T_el[a], T_el[a+b]` satisfy `(W±)` with constant `C_W` and perturbation norm `b_norm`,
and `Ξ(a), Ξ(a+b) ∈ [0, 1]` satisfy `|Ξ(a+b) - Ξ(a)| ≤ L_Ξ b_norm`, then for `t', F ≥ 0`,
`σ > 0`, `0 < δ ≤ 1`, `h̃[x] = T_el[x] + t' F (1 - Ξ(x)) + σ` satisfies `(W±)` with
`C'_W = C_W + (t' F L_Ξ)² / (4 σ)`. -/
theorem lem_Wpm_form_bounds {T_a T_ab Xi_a Xi_ab b_norm C_W t' F L_Xi σ δ : ℝ}
    (ht' : 0 ≤ t') (hF : 0 ≤ F) (hσ : 0 < σ)
    (hδ0 : 0 < δ)
    (hXi_a : 0 ≤ Xi_a ∧ Xi_a ≤ 1)
    (hLip : |Xi_ab - Xi_a| ≤ L_Xi * b_norm)
    (hW_minus : (1 - δ) * T_a - C_W / δ * b_norm ^ 2 ≤ T_ab)
    (hW_plus : T_ab ≤ (1 + δ) * T_a + C_W * (1 + δ⁻¹) * b_norm ^ 2) :
    let h_a := T_a + t' * F * (1 - Xi_a) + σ
    let h_ab := T_ab + t' * F * (1 - Xi_ab) + σ
    let C'_W := lemWpmConst C_W t' F L_Xi σ
    (1 - δ) * h_a - C'_W / δ * b_norm ^ 2 ≤ h_ab ∧
    h_ab ≤ (1 + δ) * h_a + C'_W * (1 + δ⁻¹) * b_norm ^ 2 := by
  intro h_a h_ab C'_W
  set V_a : ℝ := t' * F * (1 - Xi_a)
  set V_ab : ℝ := t' * F * (1 - Xi_ab)
  have hVa_nn : 0 ≤ V_a := mul_nonneg (mul_nonneg ht' hF) (by linarith [hXi_a.2])
  -- AM-GM: `|V_ab - V_a| ≤ t' F L_Ξ b_norm ≤ δ σ + (t' F L_Ξ)² / (4 δ σ) * b_norm²`
  have hV_diff : |V_ab - V_a| ≤ δ * σ + (t' * F * L_Xi) ^ 2 / (4 * δ * σ) * b_norm ^ 2 := by
    have h1 : |V_ab - V_a| ≤ t' * F * L_Xi * b_norm := by
      have heq : V_ab - V_a = -(t' * F * (Xi_ab - Xi_a)) := by dsimp only [V_ab, V_a]; ring
      rw [heq, abs_neg, abs_mul, abs_of_nonneg (mul_nonneg ht' hF)]
      calc t' * F * |Xi_ab - Xi_a| ≤ t' * F * (L_Xi * b_norm) :=
            mul_le_mul_of_nonneg_left hLip (mul_nonneg ht' hF)
        _ = t' * F * L_Xi * b_norm := by ring
    have hsq : 0 ≤ (t' * F * L_Xi * b_norm - 2 * δ * σ) ^ 2 := sq_nonneg _
    have h2 : t' * F * L_Xi * b_norm ≤ δ * σ + (t' * F * L_Xi) ^ 2 / (4 * δ * σ) * b_norm ^ 2 := by
      have hden : 0 < 4 * δ * σ := by positivity
      have hmul : (t' * F * L_Xi * b_norm) * (4 * δ * σ) ≤
          4 * δ * σ * (δ * σ) + (t' * F * L_Xi) ^ 2 * b_norm ^ 2 := by nlinarith
      have hdiv := (le_div_iff₀ hden).2 hmul
      have hrw : (4 * δ * σ * (δ * σ) + (t' * F * L_Xi) ^ 2 * b_norm ^ 2) / (4 * δ * σ) =
          δ * σ + (t' * F * L_Xi) ^ 2 / (4 * δ * σ) * b_norm ^ 2 := by
        field_simp [hden.ne']
      linarith
    exact h1.trans h2
  have hV_lo : V_a - δ * σ - (t' * F * L_Xi) ^ 2 / (4 * δ * σ) * b_norm ^ 2 ≤ V_ab := by
    linarith [(abs_le.1 hV_diff).1]
  have hV_hi : V_ab ≤ V_a + δ * σ + (t' * F * L_Xi) ^ 2 / (4 * δ * σ) * b_norm ^ 2 := by
    linarith [(abs_le.1 hV_diff).2]
  have hC'_div : C'_W / δ = C_W / δ + (t' * F * L_Xi) ^ 2 / (4 * δ * σ) := by
    dsimp only [C'_W, lemWpmConst]
    field_simp [hδ0.ne', hσ.ne']
  have hC'_plus : C_W * (1 + δ⁻¹) + (t' * F * L_Xi) ^ 2 / (4 * δ * σ) ≤ C'_W * (1 + δ⁻¹) := by
    dsimp only [C'_W, lemWpmConst]
    have hterm_nn : 0 ≤ (t' * F * L_Xi) ^ 2 / (4 * σ) := by positivity
    have heq : (C_W + (t' * F * L_Xi) ^ 2 / (4 * σ)) * (1 + δ⁻¹) -
        (C_W * (1 + δ⁻¹) + (t' * F * L_Xi) ^ 2 / (4 * δ * σ)) =
        (t' * F * L_Xi) ^ 2 / (4 * σ) := by
      field_simp [hδ0.ne', hσ.ne']; ring
    linarith
  constructor
  · have hV_shift : (1 - δ) * (V_a + σ) ≤ V_a + σ - δ * σ := by nlinarith
    have hb_eq : C'_W / δ * b_norm ^ 2 = C_W / δ * b_norm ^ 2 +
        (t' * F * L_Xi) ^ 2 / (4 * δ * σ) * b_norm ^ 2 := by
      rw [hC'_div]; ring
    dsimp only [h_a, h_ab]
    change (1 - δ) * (T_a + V_a + σ) - C'_W / δ * b_norm ^ 2 ≤ T_ab + V_ab + σ
    linarith
  · have hV_shift : V_a + σ + δ * σ ≤ (1 + δ) * (V_a + σ) := by nlinarith
    have hb_le : (C_W * (1 + δ⁻¹) + (t' * F * L_Xi) ^ 2 / (4 * δ * σ)) * b_norm ^ 2 ≤
        C'_W * (1 + δ⁻¹) * b_norm ^ 2 :=
      mul_le_mul_of_nonneg_right hC'_plus (sq_nonneg b_norm)
    dsimp only [h_a, h_ab]
    change T_ab + V_ab + σ ≤ (1 + δ) * (T_a + V_a + σ) + C'_W * (1 + δ⁻¹) * b_norm ^ 2
    linarith

/-- **Paper II, Lemma F.1 (`lem:Wpm`, spectral transfer for `h' = h̃ - σ`)**:
from `inf σ(h̃^∞) ≥ ((1 - δ)/(1 + δ)) inf σ(h̃^L) - δ` (`thm:periodization(a)` applied to `h̃`),
deduces `inf σ(h'^∞) ≥ ((1 - δ)/(1 + δ)) inf σ(h'^L) - δ - (2 δ / (1 + δ)) σ`. -/
theorem lem_Wpm_spectral_transfer {E_inf E_L σ δ : ℝ} (hδ : 0 < δ)
    (hper : E_inf + σ ≥ (1 - δ) / (1 + δ) * (E_L + σ) - δ) :
    E_inf ≥ (1 - δ) / (1 + δ) * E_L - δ - 2 * δ / (1 + δ) * σ := by
  have h1p : (1 + δ : ℝ) ≠ 0 := by linarith
  have hident : (1 - δ) / (1 + δ) * σ - σ = -(2 * δ / (1 + δ) * σ) := by
    field_simp [h1p]; ring
  linarith

/-- **Paper II, Lemma F.1 (`lem:Wpm`, `δ → 0+` torus-removal corollary)**:
if for every `δ ∈ (0, 1/2]` there exists a finite torus energy `E_L ≥ M` satisfying the
transfer inequality of `lem_Wpm_spectral_transfer`, then `E_inf ≥ M`. -/
theorem lem_Wpm_limit_lower {E_inf M σ : ℝ} (hσ : 0 < σ)
    (htrans : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      ∃ E_L : ℝ, M ≤ E_L ∧ E_inf ≥ (1 - δ) / (1 + δ) * E_L - δ - 2 * δ / (1 + δ) * σ) :
    M ≤ E_inf := by
  by_contra hlt
  push Not at hlt
  set gap : ℝ := M - E_inf
  have hgap : 0 < gap := sub_pos.2 hlt
  let K : ℝ := 2 * |M| + 1 + 2 * σ
  have hK : 0 < K := by dsimp only [K]; positivity
  let δ : ℝ := min (1 / 2) (gap / (2 * K))
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hgap (by positivity))
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδ2 : δ ≤ gap / (2 * K) := min_le_right _ _
  obtain ⟨E_L, hEL_ge, hbd⟩ := htrans δ hδ0 hδ1
  have h1m_nn : 0 ≤ (1 - δ) / (1 + δ) := div_nonneg (by linarith) (by linarith)
  have hM_le : (1 - δ) / (1 + δ) * M - δ - 2 * δ / (1 + δ) * σ ≤ E_inf := by
    have hmul := mul_le_mul_of_nonneg_left hEL_ge h1m_nn
    linarith
  have h1p_ge : (1 : ℝ) ≤ 1 + δ := by linarith
  have hdiff : M - ((1 - δ) / (1 + δ) * M - δ - 2 * δ / (1 + δ) * σ) =
      2 * δ / (1 + δ) * M + δ + 2 * δ / (1 + δ) * σ := by
    field_simp [(by linarith : (1 + δ : ℝ) ≠ 0)]; ring
  have hdiv_le : 2 * δ / (1 + δ) ≤ 2 * δ := div_le_self (by positivity) h1p_ge
  have htermM : 2 * δ / (1 + δ) * M ≤ 2 * δ * |M| := by
    calc 2 * δ / (1 + δ) * M ≤ 2 * δ / (1 + δ) * |M| :=
          mul_le_mul_of_nonneg_left (le_abs_self M) (by positivity)
      _ ≤ 2 * δ * |M| := mul_le_mul_of_nonneg_right hdiv_le (abs_nonneg M)
  have htermσ : 2 * δ / (1 + δ) * σ ≤ 2 * δ * σ :=
    mul_le_mul_of_nonneg_right hdiv_le hσ.le
  have hloss : M - ((1 - δ) / (1 + δ) * M - δ - 2 * δ / (1 + δ) * σ) ≤ δ * K := by
    rw [hdiff]; dsimp only [K]; linarith
  have hδK : δ * K ≤ gap / 2 := by
    calc δ * K ≤ (gap / (2 * K)) * K := mul_le_mul_of_nonneg_right hδ2 hK.le
      _ = gap / 2 := by field_simp [hK.ne']
  linarith

end LemmaWpm

/-! ### 2. Proposition 4.5(c) (`prop:MF`, Appendix F): Box Sides, Ceiling Loss, Rescaling -/

section PropMF

/-- Electron box side `n_e = 2 s ⌈K_e ℓ / (2 s)⌉ ∈ 2 s ℕ` (`appC_core.tex:25`). -/
def electronBoxSide (K_e ℓ s : ℝ) : ℝ :=
  2 * s * (Nat.ceil (K_e * ℓ / (2 * s)) : ℝ)

lemma electronBoxSide_ge {K_e ℓ s : ℝ} (hs : 0 < s) :
    K_e * ℓ ≤ electronBoxSide K_e ℓ s := by
  unfold electronBoxSide
  have h2s : 0 < 2 * s := by positivity
  have h := Nat.le_ceil (K_e * ℓ / (2 * s))
  have hmul := mul_le_mul_of_nonneg_left h h2s.le
  rwa [mul_div_cancel₀ _ h2s.ne'] at hmul

lemma electronBoxSide_lt {K_e ℓ s : ℝ} (hKe : 0 ≤ K_e) (hℓ : 0 ≤ ℓ) (hs : 0 < s) :
    electronBoxSide K_e ℓ s < K_e * ℓ + 2 * s := by
  unfold electronBoxSide
  have h2s : 0 < 2 * s := by positivity
  have h := Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hKe hℓ) h2s.le)
  have hmul := mul_lt_mul_of_pos_left h h2s
  rw [mul_add, mul_div_cancel₀ _ h2s.ne', mul_one] at hmul
  exact hmul

/-- IMS localization error bound `C_IMS c / n_e² ≤ t_* F / 16` (`appC_core.tex:25`). -/
theorem electronBoxSide_ims_le {C_IMS c K_e ℓ s R_star κ_plus F F₁ t_star : ℝ}
    (hC : 0 ≤ C_IMS) (hc : 0 < c) (hKe : 0 < K_e) (hℓ : 0 < ℓ) (hs : 0 < s)
    (hR : 0 < R_star) (hR_le : R_star ≤ κ_plus * ℓ)
    (hF_eq : F = c * F₁ / R_star ^ 2)
    (hKe_large : 16 * C_IMS * κ_plus ^ 2 ≤ t_star * F₁ * K_e ^ 2) :
    C_IMS * c / electronBoxSide K_e ℓ s ^ 2 ≤ t_star * F / 16 := by
  have hne_ge : K_e * ℓ ≤ electronBoxSide K_e ℓ s := electronBoxSide_ge hs
  have hne_pos : 0 < electronBoxSide K_e ℓ s := lt_of_lt_of_le (mul_pos hKe hℓ) hne_ge
  have h1 : C_IMS * c / electronBoxSide K_e ℓ s ^ 2 ≤ C_IMS * c / (K_e * ℓ) ^ 2 :=
    div_le_div_of_nonneg_left (mul_nonneg hC hc.le) (sq_pos_of_pos (mul_pos hKe hℓ))
      (pow_le_pow_left₀ (mul_pos hKe hℓ).le hne_ge 2)
  have h2 : R_star ^ 2 ≤ (κ_plus * ℓ) ^ 2 := pow_le_pow_left₀ hR.le hR_le 2
  have h3 : C_IMS * c / (K_e * ℓ) ^ 2 ≤ t_star * (c * F₁ / R_star ^ 2) / 16 := by
    rw [← mul_div_assoc t_star, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul1 : 16 * C_IMS * R_star ^ 2 ≤ 16 * C_IMS * (κ_plus * ℓ) ^ 2 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have hmul2 : 16 * C_IMS * (κ_plus * ℓ) ^ 2 ≤ t_star * F₁ * (K_e * ℓ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hKe_large (sq_nonneg ℓ)
      linarith
    have hmul3 : C_IMS * c * (R_star ^ 2 * 16) ≤ t_star * (c * F₁) * (K_e * ℓ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left (hmul1.trans hmul2) hc.le
      linarith
    exact hmul3
  rw [hF_eq]
  exact h1.trans h3

/-- Concentric box margin `r_+ = s ⌈(r_W + R_c + 2 (b_θ + s)) / s⌉` (`appC_core.tex:37`). -/
def coreMarginRadius (r_W R_c b_θ s : ℝ) : ℝ :=
  s * (Nat.ceil ((r_W + R_c + 2 * (b_θ + s)) / s) : ℝ)

lemma coreMarginRadius_ge {r_W R_c b_θ s : ℝ} (hs : 0 < s) :
    r_W + R_c + 2 * (b_θ + s) ≤ coreMarginRadius r_W R_c b_θ s := by
  unfold coreMarginRadius
  have h := Nat.le_ceil ((r_W + R_c + 2 * (b_θ + s)) / s)
  have hmul := mul_le_mul_of_nonneg_left h hs.le
  rwa [mul_div_cancel₀ _ hs.ne'] at hmul

/-- **Paper II, Proposition 4.5(c) Step c3 (`appC_core.tex:49`) — Ceiling-loss bound**:
if at most `((n_e + 2 s) / s)³` blocks meet the electron box, each has `0 ≤ h_Q ≤ π s³`,
and `u_b = N_b / (ν² e²)`, then the total ceiling loss is at most
`(π² / 2) ν² e² (n_e + 2 s)³ s³ / N_b`, independent of `r_+`. -/
theorem prop_MF_ceiling_loss_le {ι : Type*} (ℬ : Finset ι) (h_Q : ι → ℝ)
    {n_e s ν e N_b u_b : ℝ}
    (hs : 0 < s) (hNb : 0 < N_b) (hν : ν ≠ 0) (he : e ≠ 0)
    (hub_eq : u_b = N_b / (ν ^ 2 * e ^ 2))
    (hcard : (ℬ.card : ℝ) ≤ ((n_e + 2 * s) / s) ^ 3)
    (hh_nn : ∀ Q ∈ ℬ, 0 ≤ h_Q Q)
    (hh_le : ∀ Q ∈ ℬ, h_Q Q ≤ Real.pi * s ^ 3) :
    ∑ Q ∈ ℬ, h_Q Q ^ 2 / (2 * u_b) ≤
      Real.pi ^ 2 / 2 * ν ^ 2 * e ^ 2 * (n_e + 2 * s) ^ 3 * s ^ 3 / N_b := by
  have hub_pos : 0 < u_b := by rw [hub_eq]; positivity
  have hterm : ∀ Q ∈ ℬ, h_Q Q ^ 2 / (2 * u_b) ≤ (Real.pi * s ^ 3) ^ 2 / (2 * u_b) := fun Q hQ =>
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (hh_nn Q hQ) (hh_le Q hQ) 2) (by positivity)
  calc ∑ Q ∈ ℬ, h_Q Q ^ 2 / (2 * u_b)
      ≤ ∑ _Q ∈ ℬ, (Real.pi * s ^ 3) ^ 2 / (2 * u_b) := Finset.sum_le_sum hterm
    _ = (ℬ.card : ℝ) * ((Real.pi * s ^ 3) ^ 2 / (2 * u_b)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n_e + 2 * s) / s) ^ 3 * ((Real.pi * s ^ 3) ^ 2 / (2 * u_b)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = Real.pi ^ 2 / 2 * ν ^ 2 * e ^ 2 * (n_e + 2 * s) ^ 3 * s ^ 3 / N_b := by
          rw [hub_eq]
          field_simp [hs.ne', hNb.ne', hν, he]

/-- **Paper II, Proposition 4.5(c) Step c4 (`appC_core.tex:51`) — Rescaling identity**:
for `R_* > 0`, `c > 0`, `β_MF > 0`, `F₁ > 0` satisfying the minimizing-scale relation
`c / R_*² = β_MF * R_*^{3/2}` and `F = c F₁ / R_*²`, the rescaled functional
`φ(y) = R_*^{3/2} |ψ|(R_* y)` satisfies
`T(|ψ|) + β_MF ‖ψ‖₁ = F · E₁[φ] / F₁`. -/
theorem prop_MF_rescaling_identity {c β_MF R_star F F₁ gradPhiSq l1Phi : ℝ}
    (hR : 0 < R_star) (hF₁ : 0 < F₁)
    (hscale : c / R_star ^ 2 = β_MF * R_star ^ (3 / 2 : ℝ))
    (hF_eq : F = c * F₁ / R_star ^ 2) :
    (c / 2) * (gradPhiSq / R_star ^ 2) + β_MF * (R_star ^ (3 / 2 : ℝ) * l1Phi) =
      F * ((1 / 2) * gradPhiSq + l1Phi) / F₁ := by
  have h1 : (c / 2) * (gradPhiSq / R_star ^ 2) = (c / R_star ^ 2) * ((1 / 2) * gradPhiSq) := by ring
  have h2 : β_MF * (R_star ^ (3 / 2 : ℝ) * l1Phi) = (c / R_star ^ 2) * l1Phi := by
    rw [← mul_assoc, ← hscale]
  rw [h1, h2, ← mul_add, hF_eq]
  field_simp [hF₁.ne', hR.ne']

/-- **Paper II, Proposition 4.5(c) (`prop:MF`, full configuration-wise block-sum assembly)**:
combines the low-branch (`u'_Q ≤ u_b` or `ρ̄_Q = 0`) and high-branch (`u'_Q > u_b`, `ρ̄_Q > 0`)
deficit decompositions, the ceiling-loss bound, the mean-field Cauchy–Schwarz lower bound, and
rescaling into `(1 - ε₁) F E₁ / F₁ + ∑_Q Δ_Q - E_loss ≤ J_q(ψ)`. -/
theorem prop_MF_c_assembly {ι : Type*} (P_blocks : Finset ι) [DecidableEq ι]
    (h_Q u'_Q x_Q : ι → ℝ)
    {T_psi V₀ D_θ u_b ν ceil_bound β_MF psi_l1 F F₁ E₁ ε₁ : ℝ}
    (hT_nn : 0 ≤ T_psi)
    (hub : 0 < u_b)
    (hu_pos : ∀ Q ∈ P_blocks, 0 < u'_Q Q)
    (hx_nn : ∀ Q ∈ P_blocks, 0 ≤ x_Q Q)
    (hMF_sum : (1 - ε₁) * (β_MF * psi_l1) ≤ ∑ Q ∈ P_blocks, h_Q Q * Real.sqrt (x_Q Q / 2))
    (hε_kin : 1 - ε₁ ≤ 1 - 1 / ν ^ 2)
    (hceil : ∑ Q ∈ P_blocks, (if u_b < u'_Q Q ∧ 0 < x_Q Q then h_Q Q ^ 2 / (2 * u_b) else 0) ≤ ceil_bound)
    (hscale : T_psi + β_MF * psi_l1 = F * E₁ / F₁) :
    let Δ_Q : ι → ℝ := fun Q =>
      if x_Q Q = 0 then h_Q Q ^ 2 / (8 * u'_Q Q)
      else blockDeficit (h_Q Q) (u'_Q Q) u_b (x_Q Q)
    let E_loss : ℝ := V₀ + D_θ + ceil_bound
    let J_q : ℝ := (1 - 1 / ν ^ 2) * T_psi +
      (∑ Q ∈ P_blocks, (h_Q Q ^ 2 / (8 * u'_Q Q) + x_Q Q * min (u'_Q Q) u_b)) - V₀ - D_θ
    (1 - ε₁) * F * (E₁ / F₁) + (∑ Q ∈ P_blocks, Δ_Q Q) - E_loss ≤ J_q := by
  intro Δ_Q E_loss J_q
  have hpt : ∀ Q ∈ P_blocks,
      h_Q Q * Real.sqrt (x_Q Q / 2) + Δ_Q Q -
        (if u_b < u'_Q Q ∧ 0 < x_Q Q then h_Q Q ^ 2 / (2 * u_b) else 0) =
      h_Q Q ^ 2 / (8 * u'_Q Q) + x_Q Q * min (u'_Q Q) u_b := fun Q hQ => by
    dsimp only [Δ_Q]
    by_cases hx0 : x_Q Q = 0
    · simp only [hx0, ↓reduceIte, zero_div, Real.sqrt_zero, mul_zero, zero_mul, zero_add,
        lt_self_iff_false, and_false, sub_zero, add_zero]
    · have hxpos : 0 < x_Q Q := lt_of_le_of_ne (hx_nn Q hQ) (Ne.symm hx0)
      simp only [hx0, ↓reduceIte]
      have hid := blockDeficit_identity (h := h_Q Q) (hu_pos Q hQ) hub (hx_nn Q hQ)
      by_cases hub_lt : u_b < u'_Q Q
      · rw [ite_eq_left ⟨hx0, hub_lt⟩] at hid
        rw [ite_eq_left ⟨hub_lt, hxpos⟩]
        linarith
      · simp only [hub_lt, and_false, false_and, ↓reduceIte, sub_zero, add_zero] at hid ⊢
        linarith
  have hsum_eq :
      (∑ Q ∈ P_blocks, h_Q Q * Real.sqrt (x_Q Q / 2)) + (∑ Q ∈ P_blocks, Δ_Q Q) -
        (∑ Q ∈ P_blocks, if u_b < u'_Q Q ∧ 0 < x_Q Q then h_Q Q ^ 2 / (2 * u_b) else 0) =
      ∑ Q ∈ P_blocks, (h_Q Q ^ 2 / (8 * u'_Q Q) + x_Q Q * min (u'_Q Q) u_b) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl hpt
  have hkin : (1 - ε₁) * T_psi ≤ (1 - 1 / ν ^ 2) * T_psi :=
    mul_le_mul_of_nonneg_right hε_kin hT_nn
  have htot : (1 - ε₁) * F * (E₁ / F₁) = (1 - ε₁) * T_psi + (1 - ε₁) * (β_MF * psi_l1) := by
    calc (1 - ε₁) * F * (E₁ / F₁) = (1 - ε₁) * (F * E₁ / F₁) := by ring
      _ = (1 - ε₁) * (T_psi + β_MF * psi_l1) := by rw [hscale]
      _ = (1 - ε₁) * T_psi + (1 - ε₁) * (β_MF * psi_l1) := by ring
  dsimp only [E_loss, J_q]
  linarith

end PropMF

/-! ### 3. Concrete Integral Soft-Minimum (`lem:edge` Step 2 & `prop:shell` Step 6) -/

section IntegralSoftMin

/-- Integral soft-minimum `G̃ = -(1 / β') log(|B|⁻¹ ∫_B e^{-β' h(Z)} dZ)` on `B = closedBall 0 R`
(`appC_core.tex:130`). -/
def integralSoftMin (R β' : ℝ) (h : Vec3 → ℝ) : ℝ :=
  -(1 / β') * Real.log
    ((volume.real (Metric.closedBall (0 : Vec3) R))⁻¹ *
      ∫ Z in Metric.closedBall (0 : Vec3) R, Real.exp (-β' * h Z))

/-- Elementary interior ball containment: for any `Z₀ ∈ closedBall 0 R` and `0 < r ≤ R`,
the shifted ball `closedBall ((1 - r / (2 R)) • Z₀) (r / 2)` lies inside
`closedBall 0 R ∩ closedBall Z₀ r`. -/
lemma closedBall_sub_inter_closedBall {R r : ℝ} (hR : 0 < R) (hr0 : 0 < r) (hrR : r ≤ R)
    {Z₀ : Vec3} (hZ₀ : Z₀ ∈ Metric.closedBall (0 : Vec3) R) :
    Metric.closedBall ((1 - r / (2 * R)) • Z₀) (r / 2) ⊆
      Metric.closedBall (0 : Vec3) R ∩ Metric.closedBall Z₀ r := by
  intro Z hZ
  have hZ₀_norm : ‖Z₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hZ₀
  have hdist : ‖Z - (1 - r / (2 * R)) • Z₀‖ ≤ r / 2 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hZ
  have hcoef_nn : 0 ≤ 1 - r / (2 * R) := by
    have : r / (2 * R) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hcoef_le : r / (2 * R) * ‖Z₀‖ ≤ r / 2 := by
    calc r / (2 * R) * ‖Z₀‖ ≤ r / (2 * R) * R := mul_le_mul_of_nonneg_left hZ₀_norm (by positivity)
      _ = r / 2 := by field_simp [hR.ne']
  constructor
  · rw [Metric.mem_closedBall, dist_zero_right]
    have htri : ‖Z‖ ≤ ‖Z - (1 - r / (2 * R)) • Z₀‖ + ‖(1 - r / (2 * R)) • Z₀‖ := by
      have := norm_add_le (Z - (1 - r / (2 * R)) • Z₀) ((1 - r / (2 * R)) • Z₀)
      simpa [sub_add_cancel] using this
    rw [norm_smul, Real.norm_of_nonneg hcoef_nn] at htri
    have h1 : (1 - r / (2 * R)) * ‖Z₀‖ ≤ (1 - r / (2 * R)) * R :=
      mul_le_mul_of_nonneg_left hZ₀_norm hcoef_nn
    have h2 : (1 - r / (2 * R)) * R = R - r / 2 := by field_simp [hR.ne']
    linarith
  · rw [Metric.mem_closedBall, dist_eq_norm]
    have heq : Z - Z₀ = (Z - (1 - r / (2 * R)) • Z₀) + (-(r / (2 * R)) • Z₀) := by
      rw [sub_smul, one_smul, neg_smul]; abel
    rw [heq]
    calc ‖(Z - (1 - r / (2 * R)) • Z₀) + (-(r / (2 * R)) • Z₀)‖
        ≤ ‖Z - (1 - r / (2 * R)) • Z₀‖ + ‖-(r / (2 * R)) • Z₀‖ := norm_add_le _ _
      _ = ‖Z - (1 - r / (2 * R)) • Z₀‖ + r / (2 * R) * ‖Z₀‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
      _ ≤ r / 2 + r / 2 := add_le_add hdist hcoef_le
      _ = r := by ring

lemma volume_real_closedBall_vec3_pos {R : ℝ} (hR : 0 < R) (c : Vec3) :
    0 < volume.real (Metric.closedBall c R) := by
  have h1 : 0 < volume (Metric.closedBall c R) :=
    (Metric.measure_ball_pos volume c hR).trans_le (measure_mono Metric.ball_subset_closedBall)
  have h2 : volume (Metric.closedBall c R) ≠ ⊤ := (measure_closedBall_lt_top (x := c) (r := R)).ne
  exact ENNReal.toReal_pos h1.ne' h2

lemma volume_real_closedBall_ratio_vec3 {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (c : Vec3) :
    volume.real (Metric.closedBall c r) / volume.real (Metric.closedBall (0 : Vec3) R) =
      (r / R) ^ 3 := by
  have hdim : Module.finrank ℝ Vec3 = 3 := by simp [Vec3]
  have h1 : volume (Metric.closedBall c r) = ENNReal.ofReal r ^ 3 * volume (Metric.closedBall (0 : Vec3) 1) := by
    have h := EuclideanSpace.volume_closedBall (x := c) (r := r)
    have h0 := EuclideanSpace.volume_closedBall (x := (0 : Vec3)) (r := 1)
    simp only [Fintype.card_fin] at h h0
    rw [h, h0]
    simp
  have h2 : volume (Metric.closedBall (0 : Vec3) R) =
      ENNReal.ofReal R ^ 3 * volume (Metric.closedBall (0 : Vec3) 1) := by
    have h := EuclideanSpace.volume_closedBall (x := (0 : Vec3)) (r := R)
    have h0 := EuclideanSpace.volume_closedBall (x := (0 : Vec3)) (r := 1)
    simp only [Fintype.card_fin] at h h0
    rw [h, h0]
    simp
  have hunit_pos : 0 < volume.real (Metric.closedBall (0 : Vec3) 1) :=
    volume_real_closedBall_vec3_pos one_pos (0 : Vec3)
  rw [Measure.real, Measure.real, h1, h2, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal hR.le]
  field_simp [hR.ne', hunit_pos.ne']

/-- **Integral soft-minimum lower bound (`appC_core.tex:130`)**:
if `m ≤ h Z` on `B = closedBall 0 R`, then `m ≤ integralSoftMin R β' h`. -/
theorem integralSoftMin_ge_min {R β' m : ℝ} {h : Vec3 → ℝ}
    (hR : 0 < R) (hβ : 0 < β')
    (hcont : ContinuousOn h (Metric.closedBall (0 : Vec3) R))
    (hmin : ∀ Z ∈ Metric.closedBall (0 : Vec3) R, m ≤ h Z) :
    m ≤ integralSoftMin R β' h := by
  set B : Set Vec3 := Metric.closedBall (0 : Vec3) R
  have hB_fin : volume B < ⊤ := measure_closedBall_lt_top
  have hB_pos : 0 < volume.real B := volume_real_closedBall_vec3_pos hR (0 : Vec3)
  have hexp_cont : ContinuousOn (fun Z => Real.exp (-β' * h Z)) B :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hcont)
  have hexp_int : IntegrableOn (fun Z => Real.exp (-β' * h Z)) B volume :=
    hexp_cont.integrableOn_compact (isCompact_closedBall (0 : Vec3) R)
  have hconst_int : IntegrableOn (fun _ : Vec3 => Real.exp (-β' * m)) B volume :=
    integrableOn_const hB_fin.ne
  have hint_pos : 0 < ∫ Z in B, Real.exp (-β' * h Z) := by
    have hcomp : IsCompact B := isCompact_closedBall (0 : Vec3) R
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont
    have hlo : ∀ Z ∈ B, Real.exp (-β' * M) ≤ Real.exp (-β' * h Z) := fun Z hZ => by
      apply Real.exp_le_exp.2
      have h1 : h Z ≤ M := (le_abs_self (h Z)).trans (by simpa [Real.norm_eq_abs] using hM Z hZ)
      nlinarith
    have hci : IntegrableOn (fun _ : Vec3 => Real.exp (-β' * M)) B volume := integrableOn_const hB_fin.ne
    have hle := setIntegral_mono_on hci hexp_int measurableSet_closedBall hlo
    rw [setIntegral_const, smul_eq_mul] at hle
    exact lt_of_lt_of_le (mul_pos hB_pos (Real.exp_pos _)) hle
  have hint_le : ∫ Z in B, Real.exp (-β' * h Z) ≤ volume.real B * Real.exp (-β' * m) := by
    have hle := setIntegral_mono_on hexp_int hconst_int measurableSet_closedBall fun Z hZ =>
      Real.exp_le_exp.2 (by nlinarith [hmin Z hZ])
    rwa [setIntegral_const, smul_eq_mul] at hle
  have havg_le : (volume.real B)⁻¹ * (∫ Z in B, Real.exp (-β' * h Z)) ≤ Real.exp (-β' * m) := by
    calc (volume.real B)⁻¹ * (∫ Z in B, Real.exp (-β' * h Z))
        ≤ (volume.real B)⁻¹ * (volume.real B * Real.exp (-β' * m)) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.2 hB_pos.le)
      _ = Real.exp (-β' * m) := inv_mul_cancel_left₀ hB_pos.ne' _
  have hlog : Real.log ((volume.real B)⁻¹ * ∫ Z in B, Real.exp (-β' * h Z)) ≤ -β' * m := by
    calc Real.log ((volume.real B)⁻¹ * ∫ Z in B, Real.exp (-β' * h Z))
        ≤ Real.log (Real.exp (-β' * m)) := Real.log_le_log (mul_pos (inv_pos.2 hB_pos) hint_pos) havg_le
      _ = -β' * m := Real.log_exp _
  unfold integralSoftMin
  have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.2 hβ.le)
  have hcancel : (1 / β') * (-β' * m) = -m := by field_simp [hβ.ne']
  rw [one_div] at hcancel ⊢
  linarith

/-- **Integral soft-minimum uniform Lipschitz upper bound (`appC_core.tex:130`)**:
if `h` is `L_h`-Lipschitz on `B = closedBall 0 R`, `Z₀ ∈ B`, and `0 < r ≤ R`, then
`integralSoftMin R β' h ≤ h Z₀ + L_h * r + (3 / β') * log(2 R / r)`,
with error term independent of the field configuration! -/
theorem integralSoftMin_le_point_add {R β' L_h r : ℝ} {h : Vec3 → ℝ}
    (hR : 0 < R) (hβ : 0 < β') (hL : 0 ≤ L_h) (hr0 : 0 < r) (hrR : r ≤ R)
    (hcont : ContinuousOn h (Metric.closedBall (0 : Vec3) R))
    (hLip : ∀ Z Z' : Vec3, Z ∈ Metric.closedBall (0 : Vec3) R →
      Z' ∈ Metric.closedBall (0 : Vec3) R → |h Z - h Z'| ≤ L_h * ‖Z - Z'‖)
    {Z₀ : Vec3} (hZ₀ : Z₀ ∈ Metric.closedBall (0 : Vec3) R) :
    integralSoftMin R β' h ≤ h Z₀ + L_h * r + (3 / β') * Real.log (2 * R / r) := by
  set B : Set Vec3 := Metric.closedBall (0 : Vec3) R
  let Z₁ : Vec3 := (1 - r / (2 * R)) • Z₀
  set B₁ : Set Vec3 := Metric.closedBall Z₁ (r / 2)
  have hsub : B₁ ⊆ B ∩ Metric.closedBall Z₀ r := closedBall_sub_inter_closedBall hR hr0 hrR hZ₀
  have hB₁_sub_B : B₁ ⊆ B := hsub.trans Set.inter_subset_left
  have hB_pos : 0 < volume.real B := volume_real_closedBall_vec3_pos hR (0 : Vec3)
  have hB₁_pos : 0 < volume.real B₁ := volume_real_closedBall_vec3_pos (by positivity) Z₁
  have hexp_int : IntegrableOn (fun Z => Real.exp (-β' * h Z)) B volume :=
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hcont)).integrableOn_compact
      (isCompact_closedBall (0 : Vec3) R)
  have hconst_int : IntegrableOn (fun _ : Vec3 => Real.exp (-β' * (h Z₀ + L_h * r))) B₁ volume :=
    integrableOn_const (measure_closedBall_lt_top (x := Z₁) (r := r / 2)).ne
  have hlo : ∀ Z ∈ B₁, Real.exp (-β' * (h Z₀ + L_h * r)) ≤ Real.exp (-β' * h Z) := fun Z hZ => by
    apply Real.exp_le_exp.2
    have hZ_B : Z ∈ B := hB₁_sub_B hZ
    have hZ_r : ‖Z - Z₀‖ ≤ r := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using (hsub hZ).2
    have hdiff := (abs_le.1 (hLip Z Z₀ hZ_B hZ₀)).2
    have hLr : L_h * ‖Z - Z₀‖ ≤ L_h * r := mul_le_mul_of_nonneg_left hZ_r hL
    nlinarith
  have hint_ge : volume.real B₁ * Real.exp (-β' * (h Z₀ + L_h * r)) ≤
      ∫ Z in B, Real.exp (-β' * h Z) := by
    calc volume.real B₁ * Real.exp (-β' * (h Z₀ + L_h * r))
        = ∫ _Z in B₁, Real.exp (-β' * (h Z₀ + L_h * r)) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ Z in B₁, Real.exp (-β' * h Z) :=
          setIntegral_mono_on hconst_int (hexp_int.mono_set hB₁_sub_B) measurableSet_closedBall hlo
      _ ≤ ∫ Z in B, Real.exp (-β' * h Z) :=
          setIntegral_mono_set hexp_int (Eventually.of_forall fun Z => (Real.exp_pos _).le)
            (Eventually.of_forall fun Z hZ => hB₁_sub_B hZ)
  have hratio : volume.real B₁ / volume.real B = (r / (2 * R)) ^ 3 := by
    have h := volume_real_closedBall_ratio_vec3 hR (by positivity : 0 < r / 2) Z₁
    rw [h]; ring
  have havg_ge : (r / (2 * R)) ^ 3 * Real.exp (-β' * (h Z₀ + L_h * r)) ≤
      (volume.real B)⁻¹ * ∫ Z in B, Real.exp (-β' * h Z) := by
    have hmul := mul_le_mul_of_nonneg_left hint_ge (inv_nonneg.2 hB_pos.le)
    calc (r / (2 * R)) ^ 3 * Real.exp (-β' * (h Z₀ + L_h * r))
        = (volume.real B₁ / volume.real B) * Real.exp (-β' * (h Z₀ + L_h * r)) := by rw [hratio]
      _ = (volume.real B)⁻¹ * (volume.real B₁ * Real.exp (-β' * (h Z₀ + L_h * r))) := by ring
      _ ≤ (volume.real B)⁻¹ * ∫ Z in B, Real.exp (-β' * h Z) := hmul
  have hlog : Real.log ((r / (2 * R)) ^ 3 * Real.exp (-β' * (h Z₀ + L_h * r))) ≤
      Real.log ((volume.real B)⁻¹ * ∫ Z in B, Real.exp (-β' * h Z)) :=
    Real.log_le_log (by positivity) havg_ge
  have hlog_lhs : Real.log ((r / (2 * R)) ^ 3 * Real.exp (-β' * (h Z₀ + L_h * r))) =
      -3 * Real.log (2 * R / r) - β' * (h Z₀ + L_h * r) := by
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
    have hinv : r / (2 * R) = (2 * R / r)⁻¹ := by field_simp [hR.ne', hr0.ne']
    rw [hinv, Real.log_inv]
    push_cast; ring
  rw [hlog_lhs] at hlog
  unfold integralSoftMin
  have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.2 hβ.le)
  have hrew : (1 / β') * (-3 * Real.log (2 * R / r) - β' * (h Z₀ + L_h * r)) =
      -((h Z₀ + L_h * r) + (3 / β') * Real.log (2 * R / r)) := by
    field_simp [hβ.ne']; ring
  rw [one_div] at hrew ⊢
  linarith

/-- **Configuration-independent soft-min error decay (`appC_core.tex:130`)**:
choosing `r = R / √β'` for `β' ≥ 1` gives `Δ(β') = L_h (R / √β') + (3 / β') log(2 √β') → 0`
as `β' → ∞`. -/
theorem integralSoftMin_uniform_error_tendsto (L_h R : ℝ) :
    Tendsto (fun β' : ℝ => L_h * (R / Real.sqrt β') + (3 / β') * Real.log (2 * Real.sqrt β'))
      atTop (𝓝 0) := by
  have hsqrt : Tendsto Real.sqrt atTop atTop := by
    have hpow : Tendsto (fun x : ℝ => x ^ (1 / 2 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num)
    exact hpow.congr fun x => (Real.sqrt_eq_rpow x).symm
  have h1 : Tendsto (fun β' : ℝ => L_h * (R / Real.sqrt β')) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_const_nhds.div_atTop hsqrt).const_mul L_h
  have hlog_div : Tendsto (fun β' : ℝ => Real.log β' / β') atTop (𝓝 0) := by
    simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h2 : Tendsto (fun β' : ℝ => (3 / β') * Real.log (2 * Real.sqrt β')) atTop (𝓝 0) := by
    have hsplit : Tendsto (fun β' : ℝ =>
        (3 * Real.log 2) / β' + (3 / 2 : ℝ) * (Real.log β' / β')) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop tendsto_id).add (hlog_div.const_mul (3 / 2 : ℝ))
    refine hsplit.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β' hβ'
    rw [Real.log_mul (by norm_num) (Real.sqrt_pos.2 hβ').ne', Real.log_sqrt hβ'.le]
    ring
  simpa using h1.add h2

/-- **Jensen carré du champ bound for Gibbs averages (`appC_core.tex:130`)**:
if `p ≥ 0`, `∫_B p = 1`, and `‖v Z‖² ≤ C̄_g` on `B`, then `‖∫_B p(Z) • v(Z) dZ‖² ≤ C̄_g`. -/
theorem norm_sq_integral_gibbs_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Set Vec3} (hB_meas : MeasurableSet B) {p : Vec3 → ℝ} {v : Vec3 → E} {C_bar_g : ℝ}
    (hC_nn : 0 ≤ C_bar_g)
    (hp_nn : ∀ Z ∈ B, 0 ≤ p Z)
    (hp_int : IntegrableOn p B volume)
    (hp_one : ∫ Z in B, p Z = 1)
    (hpv_int : IntegrableOn (fun Z => p Z • v Z) B volume)
    (hv_bd : ∀ Z ∈ B, ‖v Z‖ ^ 2 ≤ C_bar_g) :
    ‖∫ Z in B, p Z • v Z‖ ^ 2 ≤ C_bar_g := by
  have hv_norm : ∀ Z ∈ B, ‖v Z‖ ≤ Real.sqrt C_bar_g := fun Z hZ => by
    calc ‖v Z‖ = Real.sqrt (‖v Z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt C_bar_g := Real.sqrt_le_sqrt (hv_bd Z hZ)
  have hnorm_le : ‖∫ Z in B, p Z • v Z‖ ≤ Real.sqrt C_bar_g := by
    calc ‖∫ Z in B, p Z • v Z‖
        ≤ ∫ Z in B, ‖p Z • v Z‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ Z in B, p Z * Real.sqrt C_bar_g := by
          refine setIntegral_mono_on hpv_int.norm (hp_int.mul_const _) hB_meas fun Z hZ => ?_
          rw [norm_smul, Real.norm_of_nonneg (hp_nn Z hZ)]
          exact mul_le_mul_of_nonneg_left (hv_norm Z hZ) (hp_nn Z hZ)
      _ = (∫ Z in B, p Z) * Real.sqrt C_bar_g := integral_mul_const _ _
      _ = Real.sqrt C_bar_g := by rw [hp_one, one_mul]
  calc ‖∫ Z in B, p Z • v Z‖ ^ 2
      ≤ (Real.sqrt C_bar_g) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ = C_bar_g := Real.sq_sqrt hC_nn

/-- **Boundary flux decay on `{G̃ < a g_s}` (`appC_core.tex:130`)**:
if `h ≥ a g_s + δ₀` on the sphere `‖Z‖ = R_out` (area `4 π R_out²`, ball volume `(4/3) π R_out³`)
and `G̃ < a g_s`, then the boundary flux term satisfies
`(1 / β') * (4 π R_out² * e^{-β' (a g_s + δ₀)}) / ((4/3) π R_out³ * e^{-β' G̃}) ≤ 3 e^{-β' δ₀} / (β' R_out)`. -/
theorem integralSoftMin_boundary_flux_le {R_out β' a g_s δ₀ G_tilde : ℝ}
    (hR : 0 < R_out) (hβ : 0 < β') (hG_lt : G_tilde < a * g_s) :
    (1 / β') * (4 * Real.pi * R_out ^ 2 * Real.exp (-β' * (a * g_s + δ₀))) /
        ((4 / 3) * Real.pi * R_out ^ 3 * Real.exp (-β' * G_tilde)) ≤
      3 * Real.exp (-β' * δ₀) / (β' * R_out) := by
  have hexp_le : Real.exp (-β' * (a * g_s + δ₀)) / Real.exp (-β' * G_tilde) ≤
      Real.exp (-β' * δ₀) := by
    rw [← Real.exp_sub]
    apply Real.exp_le_exp.2
    nlinarith
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_pos.ne'
  have hrew : (1 / β') * (4 * Real.pi * R_out ^ 2 * Real.exp (-β' * (a * g_s + δ₀))) /
        ((4 / 3) * Real.pi * R_out ^ 3 * Real.exp (-β' * G_tilde)) =
      (3 / (β' * R_out)) * (Real.exp (-β' * (a * g_s + δ₀)) / Real.exp (-β' * G_tilde)) := by
    have he0 : Real.exp (-β' * G_tilde) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hβ.ne', hR.ne', hpi, he0]
  rw [hrew]
  calc (3 / (β' * R_out)) * (Real.exp (-β' * (a * g_s + δ₀)) / Real.exp (-β' * G_tilde))
      ≤ (3 / (β' * R_out)) * Real.exp (-β' * δ₀) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = 3 * Real.exp (-β' * δ₀) / (β' * R_out) := by ring

end IntegralSoftMin

/-! ### 4. Concrete Core & Level-`κ` Global Bounds (`prop:Mprime` & `prop:global`, Appendix F) -/

section GlobalBounds

/-- **Paper II, Proposition 4.2(a) (`prop:Mprime`) — Complete projected carré du champ bound**:
combines `FieldEstimators.localFieldGrad_projected_schur` with
`DeterministicEstimator.prop_Mprime_a_coeff_L2_le` to prove Equation (`appC_core.tex:82`):
`∑_μ ‖P_T (∫ c_tilde(y)_μ χ̃'(g_b(y)) v_y(A) dy)‖² ≤ 64 (b_θ + s)³ M_χ'² C̄_g (2 r_W)² [2 e / W_* + 2 e^{4 M₀} (M_st / M₀)² |B(0, r_W)| / W_*²]`. -/
theorem prop_Mprime_a_carre_bound {s : ℝ} (P : BlockProj s)
    {τ b_θ C_bar_g M_chi' r_W M₀ W W_star : ℝ}
    (hτ : 0 < τ) (hb : 0 ≤ b_θ) (hCbg_nn : 0 ≤ C_bar_g) (_hMchi'_nn : 0 ≤ M_chi')
    (hrW : 0 < r_W) (hM₀ : 0 < M₀) (hWstar : 0 < W_star) (hW_nn : 0 ≤ W)
    (P_T : RealFieldL2 →L[ℝ] RealFieldL2) (hPT : ‖P_T‖ ≤ 1)
    (A : RealFieldL2) (hCbg : ∀ Y : Vec3, ‖P.localFieldGrad τ b_θ Y A‖ ^ 2 ≤ C_bar_g)
    {χ_W M_loc chi'_g : Vec3 → ℝ} {c_tilde : Vec3 → Vec3} {X_c : Vec3}
    (hXc_le : ‖X_c‖ ≤ r_W)
    (hχ_range : ∀ Y, 0 ≤ χ_W Y ∧ χ_W Y ≤ 1)
    (hχ_supp : ∀ Y, r_W ≤ ‖Y‖ → χ_W Y = 0)
    (hM_le1 : ∀ Y, M_loc Y ≤ 1)
    (hW_eq : W = ∫ Y : Vec3, χ_W Y * phiWeight M₀ (M_loc Y))
    (hInt_W : Integrable (fun Y : Vec3 => χ_W Y * phiWeight M₀ (M_loc Y)) volume)
    (hInt_c : Integrable (fun Y : Vec3 =>
      (‖Y - deriv (liftedDenom W_star) W • X_c‖ / liftedDenom W_star W) ^ 2 *
        χ_W Y ^ 2 * deriv (phiWeight M₀) (M_loc Y) ^ 2) volume)
    (hchi'_le : ∀ y : Vec3, |chi'_g y| ≤ M_chi')
    (hc_tilde_L2 : ∫ y : Vec3, ‖c_tilde y‖ ^ 2 ≤
      ∫ Y : Vec3,
        (‖Y - deriv (liftedDenom W_star) W • X_c‖ / liftedDenom W_star W) ^ 2 *
          χ_W Y ^ 2 * deriv (phiWeight M₀) (M_loc Y) ^ 2)
    (hc_tilde_int : Integrable (fun y : Vec3 => ‖c_tilde y‖ ^ 2) volume)
    (hav_int : ∀ μ : Fin 3,
      Integrable (fun y : Vec3 => (c_tilde y μ * chi'_g y) • P.localFieldGrad τ b_θ y A) volume)
    (ha2_int : ∀ μ : Fin 3, Integrable (fun y : Vec3 => (c_tilde y μ * chi'_g y) ^ 2) volume) :
    ∑ μ : Fin 3, ‖P_T (∫ y : Vec3, (c_tilde y μ * chi'_g y) • P.localFieldGrad τ b_θ y A)‖ ^ 2 ≤
      64 * (b_θ + s) ^ 3 * M_chi' ^ 2 * C_bar_g * (2 * r_W) ^ 2 *
        (2 * Real.exp 1 / W_star +
          2 * Real.exp (4 * M₀) * (smoothTransitionDerivBound / M₀) ^ 2 *
            volume.real (Metric.ball (0 : Vec3) r_W) / W_star ^ 2) := by
  let a : Vec3 → Vec3 := fun y => chi'_g y • c_tilde y
  have ha_eq : ∀ (y : Vec3) (μ : Fin 3), a y μ = c_tilde y μ * chi'_g y := fun y μ => by
    simp [a, PiLp.smul_apply, mul_comm]
  have hschur := P.localFieldGrad_projected_schur hτ hb hCbg_nn P_T hPT A hCbg (a := a)
    (fun μ => by simpa only [ha_eq] using hav_int μ)
    (fun μ => by simpa only [ha_eq] using ha2_int μ)
  simp only [ha_eq] at hschur
  have ha_norm_int : Integrable (fun y : Vec3 => ‖a y‖ ^ 2) volume := by
    have hsum : (fun y : Vec3 => ‖a y‖ ^ 2) = fun y => ∑ μ : Fin 3, (c_tilde y μ * chi'_g y) ^ 2 := by
      funext y; rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun μ _ => by rw [ha_eq, Real.norm_eq_abs, sq_abs]
    rw [hsum]
    exact integrable_finsetSum Finset.univ fun μ _ => ha2_int μ
  have ha_L2_le : ∫ y : Vec3, ‖a y‖ ^ 2 ≤ M_chi' ^ 2 * ∫ y : Vec3, ‖c_tilde y‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono ha_norm_int (hc_tilde_int.const_mul (M_chi' ^ 2)) fun y => ?_
    dsimp only [a]
    rw [norm_smul, Real.norm_eq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (hchi'_le y) 2) (sq_nonneg _)
  have hc_L2_le := prop_Mprime_a_coeff_L2_le hrW hM₀ hWstar hW_nn hXc_le hχ_range hχ_supp hM_le1
    hW_eq hInt_W hInt_c
  have hbs_nn : 0 ≤ 64 * (b_θ + s) ^ 3 * C_bar_g := by
    have : 0 < b_θ + s := by linarith [P.hs]
    positivity
  calc ∑ μ : Fin 3, ‖P_T (∫ y : Vec3, (c_tilde y μ * chi'_g y) • P.localFieldGrad τ b_θ y A)‖ ^ 2
      ≤ 64 * (b_θ + s) ^ 3 * C_bar_g * ∫ y : Vec3, ‖a y‖ ^ 2 := hschur
    _ ≤ 64 * (b_θ + s) ^ 3 * C_bar_g * (M_chi' ^ 2 * ∫ y : Vec3, ‖c_tilde y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ha_L2_le hbs_nn
    _ ≤ 64 * (b_θ + s) ^ 3 * C_bar_g * (M_chi' ^ 2 *
          ((2 * r_W) ^ 2 * (2 * Real.exp 1 / W_star +
            2 * Real.exp (4 * M₀) * (smoothTransitionDerivBound / M₀) ^ 2 *
              volume.real (Metric.ball (0 : Vec3) r_W) / W_star ^ 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hc_tilde_L2.trans hc_L2_le) (sq_nonneg M_chi')) hbs_nn
    _ = 64 * (b_θ + s) ^ 3 * M_chi' ^ 2 * C_bar_g * (2 * r_W) ^ 2 *
          (2 * Real.exp 1 / W_star +
            2 * Real.exp (4 * M₀) * (smoothTransitionDerivBound / M₀) ^ 2 *
              volume.real (Metric.ball (0 : Vec3) r_W) / W_star ^ 2) := by ring

/-- **Paper II, Proposition 4.6 (`prop:global`) — Core-locator global covariance-defect bound (`appC_core.tex:76`)**:
for every configuration, `‖R_m(X_c)‖ ≤ 1 + 2 r_W M_grad e |B(0, r_W)| / W_*`. -/
theorem prop_Mprime_Rm_global_le {r_W W W_star M_grad : ℝ}
    {X_c : Vec3} {φM : Vec3 → ℝ} {gradChi : Vec3 → Vec3}
    (hrW : 0 < r_W) (hW_nn : 0 ≤ W) (hWstar : 0 < W_star) (hMgrad : 0 ≤ M_grad)
    (hXc_le : ‖X_c‖ ≤ r_W)
    (hφ_range : ∀ Y, 0 ≤ φM Y ∧ φM Y ≤ Real.exp 1)
    (hgrad_le : ∀ Y, ‖gradChi Y‖ ≤ M_grad)
    (hgrad_supp : ∀ Y, r_W ≤ ‖Y‖ → gradChi Y = 0)
    (hInt : Integrable (fun Y : Vec3 =>
      ‖Y - deriv (liftedDenom W_star) W • X_c‖ * ‖gradChi Y‖ * φM Y) volume) :
    |1 - W / liftedDenom W_star W| +
      (liftedDenom W_star W)⁻¹ *
        ∫ Y : Vec3, ‖Y - deriv (liftedDenom W_star) W • X_c‖ * ‖gradChi Y‖ * φM Y ≤
      1 + 2 * r_W * M_grad * Real.exp 1 * volume.real (Metric.ball (0 : Vec3) r_W) / W_star := by
  have hr_pos : 0 < liftedDenom W_star W := liftedDenom_pos hWstar hW_nn
  have hr_ge : W_star ≤ liftedDenom W_star W := a_le_liftedDenom hWstar hW_nn
  have hr_ge_W : W ≤ liftedDenom W_star W := self_le_liftedDenom hWstar
  have hr'_01 := deriv_liftedDenom_mem_Icc hWstar W
  have hterm1 : |1 - W / liftedDenom W_star W| ≤ 1 := by
    have h0 : 0 ≤ W / liftedDenom W_star W := div_nonneg hW_nn hr_pos.le
    have h1 : W / liftedDenom W_star W ≤ 1 := (div_le_one hr_pos).2 hr_ge_W
    rw [abs_of_nonneg (by linarith)]; linarith
  have hB_fin : volume (Metric.ball (0 : Vec3) r_W) ≠ ⊤ :=
    (measure_ball_lt_top (x := (0 : Vec3)) (r := r_W)).ne
  have hint_ind : Integrable
      ((Metric.ball (0 : Vec3) r_W).indicator (fun _ : Vec3 => 2 * r_W * M_grad * Real.exp 1)) volume :=
    (integrableOn_const hB_fin).integrable_indicator Metric.isOpen_ball.measurableSet
  have hint_le : ∫ Y : Vec3, ‖Y - deriv (liftedDenom W_star) W • X_c‖ * ‖gradChi Y‖ * φM Y ≤
      2 * r_W * M_grad * Real.exp 1 * volume.real (Metric.ball (0 : Vec3) r_W) := by
    have hmono := integral_mono hInt hint_ind fun Y => by
      by_cases hmem : Y ∈ Metric.ball (0 : Vec3) r_W
      · rw [Set.indicator_of_mem hmem]
        have hY : ‖Y‖ < r_W := by simpa [Metric.mem_ball, dist_eq_norm] using hmem
        have hdist : ‖Y - deriv (liftedDenom W_star) W • X_c‖ ≤ 2 * r_W := by
          calc ‖Y - deriv (liftedDenom W_star) W • X_c‖
              ≤ ‖Y‖ + ‖deriv (liftedDenom W_star) W • X_c‖ := norm_sub_le _ _
            _ = ‖Y‖ + deriv (liftedDenom W_star) W * ‖X_c‖ := by
                  rw [norm_smul, Real.norm_of_nonneg hr'_01.1]
            _ ≤ r_W + 1 * r_W := by nlinarith [norm_nonneg X_c]
            _ = 2 * r_W := by ring
        have h1 := mul_le_mul hdist (hgrad_le Y) (norm_nonneg _) (by positivity)
        exact mul_le_mul h1 (hφ_range Y).2 (hφ_range Y).1 (by positivity)
      · rw [Set.indicator_of_notMem hmem]
        have hY : r_W ≤ ‖Y‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hmem
        rw [hgrad_supp Y hY, norm_zero, mul_zero, zero_mul]
    rw [integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul] at hmono
    linarith
  have hinv_le : (liftedDenom W_star W)⁻¹ ≤ W_star⁻¹ := inv_anti₀ hWstar hr_ge
  have hterm2 : (liftedDenom W_star W)⁻¹ *
        ∫ Y : Vec3, ‖Y - deriv (liftedDenom W_star) W • X_c‖ * ‖gradChi Y‖ * φM Y ≤
      2 * r_W * M_grad * Real.exp 1 * volume.real (Metric.ball (0 : Vec3) r_W) / W_star := by
    calc (liftedDenom W_star W)⁻¹ *
          ∫ Y : Vec3, ‖Y - deriv (liftedDenom W_star) W • X_c‖ * ‖gradChi Y‖ * φM Y
        ≤ W_star⁻¹ * (2 * r_W * M_grad * Real.exp 1 * volume.real (Metric.ball (0 : Vec3) r_W)) :=
          mul_le_mul hinv_le hint_le
            (integral_nonneg fun Y => mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hφ_range Y).1)
            (inv_nonneg.2 hWstar.le)
      _ = 2 * r_W * M_grad * Real.exp 1 * volume.real (Metric.ball (0 : Vec3) r_W) / W_star := by ring
  linarith

/-- **Paper II, Proposition 4.6 (`prop:global`) — Global bounds for `X_w` (`appC_core.tex:84`)**:
for any Hilbert-space vectors `g_a, g_b` (`∇X_w = g_a + M_mat ∇X_c`) and matrices `M_mat, R_c`,
1. `‖M_mat ∘ R_c‖ ≤ ‖M_mat‖ ‖R_c‖`,
2. `‖g_a + g_b‖² ≤ 2 ‖g_a‖² + 2 ‖g_b‖²` (giving `Γ_{X_w} ≤ 2 Γ_a + 2 ‖M_mat‖² Γ_{X_c}`), and
3. `M_norm ≤ 1 + 2 c_ρ M_shell / M^w_*` when `‖M_mat - I‖ ≤ (2 ρ / r_{a_w}(M)) (c_ρ / ρ) M_shell`. -/
theorem prop_global_Xw_bounds {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g_a g_b : H) (M_mat R_c : Vec3 →L[ℝ] Vec3)
    {ρ c_ρ M M_shell M_w_star : ℝ}
    (hρ : 0 < ρ) (hcρ : 0 ≤ c_ρ) (hM_nn : 0 ≤ M) (hMshell_nn : 0 ≤ M_shell) (hMstar : 0 < M_w_star)
    (hM_diff : ‖M_mat - ContinuousLinearMap.id ℝ Vec3‖ ≤
      (2 * ρ / liftedDenom M_w_star M) * (c_ρ / ρ) * M_shell) :
    ‖M_mat.comp R_c‖ ≤ ‖M_mat‖ * ‖R_c‖ ∧
    ‖g_a + g_b‖ ^ 2 ≤ 2 * ‖g_a‖ ^ 2 + 2 * ‖g_b‖ ^ 2 ∧
    ‖M_mat‖ ≤ 1 + 2 * c_ρ * M_shell / M_w_star := by
  refine ⟨ContinuousLinearMap.opNorm_comp_le M_mat R_c, ?_, ?_⟩
  · have htri : ‖g_a + g_b‖ ≤ ‖g_a‖ + ‖g_b‖ := norm_add_le g_a g_b
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖g_a‖ - ‖g_b‖)]
  · have hid_norm : ‖ContinuousLinearMap.id ℝ Vec3‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have htri : ‖M_mat‖ ≤ 1 + ‖M_mat - ContinuousLinearMap.id ℝ Vec3‖ := by
      have h := norm_add_le (ContinuousLinearMap.id ℝ Vec3) (M_mat - ContinuousLinearMap.id ℝ Vec3)
      rw [add_sub_cancel] at h
      linarith
    have hr_ge : M_w_star ≤ liftedDenom M_w_star M := a_le_liftedDenom hMstar hM_nn
    have hrew : (2 * ρ / liftedDenom M_w_star M) * (c_ρ / ρ) * M_shell =
        2 * c_ρ * M_shell / liftedDenom M_w_star M := by
      field_simp [hρ.ne', (liftedDenom_pos hMstar hM_nn).ne']
    have hdiv : 2 * c_ρ * M_shell / liftedDenom M_w_star M ≤ 2 * c_ρ * M_shell / M_w_star :=
      div_le_div_of_nonneg_left (by positivity) hMstar hr_ge
    linarith

end GlobalBounds

end PauliFierzUV.PaperII.PartII
