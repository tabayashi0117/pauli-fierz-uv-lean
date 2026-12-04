import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import PauliFierzUV.Foundations.Analysis.Basic
import PauliFierzUV.PaperII.PartII.BlockDeficit
import PauliFierzUV.PaperII.PartII.LiftedDenominator

/-!
# Paper II, Part II: Cube Transfer (Lemma 11.1) and Mass Localization (Proposition 11.6)

This file formalizes Section 11 (`sec8_constructive.tex`) of Paper II (`arXiv:2610.34125`):

1. **Lemma 11.1 (`lem:cubes`, Transfer to cubes)**:
   - (i) Exact variance identity on a cube `B`:
     `∫_B φ² = ∫_B (φ - φ̄_B)² + φ̄_B ∫_B φ`, yielding
     `∑_{B: φ̄_B < a_bar} ∫_B φ² ≤ (L/π)² T_grad + a_bar ‖φ‖₁` under Neumann Poincaré.
   - (ii) Cauchy–Schwarz + Fubini block-transfer bound: the set of block centers `c` with
     `Q_c ⊆ B` (`φ̄_B ≥ a_bar`) and `ρ̄_{Q_c} < s₁` (`0 < √s₁ < a_bar`) has volume at most
     `(L/π)² T_grad / (a_bar - √s₁)²`.
   - (iii) Hölder + Sobolev volume lower bound: from `∫_A φ² ≤ S_3⁻¹ T_grad |A|^{2/3}` and
     `μ_hi ≤ ∫_A φ²`, we obtain `|A| ≥ (μ_hi S_3 / T_grad)^{3/2}`.
2. **Fubini–Markov kernel volume transfer (Steps 4–5 of Proposition 11.6)**:
   - Core and level-`κ` depression lower bounds `∫_{C''} d ≥ V_d ≥ V_♭`, `∫_{C''} d_w ≥ V^w_d ≥ V^w_♭`.
   - Far-region depression upper bound `∫_{far} d ≤ V_far ≤ V_♭ / 8`.
3. **Proposition 11.6 (`prop:massloc`, Step 6)**:
   - (a) `W_ms ≥ 8 W_*`,
   - (b) `‖X_c‖ ≤ R_c + D_C / 2` (in `R_*` units),
   - (c) if `ρ / 2 ≥ R_c + D_C`, then `M ≥ 8 M^w_*`.
-/

open MeasureTheory Set Real
open scoped ENNReal

namespace PauliFierzUV.PaperII

open PauliFierzUV.Foundations.Analysis

/-! ### 1. Lemma 11.1 (`lem:cubes`): Transfer to cubes -/

/-- Exact `L²` variance identity on a finite-measure set `B`:
`∫_B φ² = ∫_B (φ - φ̄_B)² + φ̄_B * ∫_B φ`, where `φ̄_B = (volume.real B)⁻¹ ∫_B φ`. -/
lemma integral_sq_eq_var_add_mean_mul {B : Set Vec3} {φ : Vec3 → ℝ}
    (hB_pos : 0 < volume.real B) (hB_fin : volume B ≠ ⊤)
    (hφ1 : IntegrableOn φ B volume) (hφ2 : IntegrableOn (fun y => φ y ^ 2) B volume) :
    let mB := (volume.real B)⁻¹ * ∫ y in B, φ y
    ∫ y in B, φ y ^ 2 = (∫ y in B, (φ y - mB) ^ 2) + mB * ∫ y in B, φ y := by
  intro mB
  have hexp : ∀ y : Vec3, (φ y - mB) ^ 2 = φ y ^ 2 - 2 * mB * φ y + mB ^ 2 := fun y => by ring
  simp_rw [hexp]
  have hsub_int : IntegrableOn (fun y => φ y ^ 2 - 2 * mB * φ y) B volume :=
    hφ2.sub (hφ1.const_mul (2 * mB))
  have hc_int : IntegrableOn (fun _ : Vec3 => mB ^ 2) B volume := integrableOn_const hB_fin
  rw [integral_add hsub_int hc_int, integral_sub hφ2 (hφ1.const_mul (2 * mB)),
    integral_const_mul, setIntegral_const, smul_eq_mul]
  have hmB_mul : volume.real B * mB ^ 2 = mB * ∫ y in B, φ y := by
    dsimp only [mB]
    field_simp [hB_pos.ne']
  linarith

/-- **Paper II, Lemma 11.1(i) (`lem:cubes` part (i), single cube)**:
under the Neumann Poincaré inequality `∫_B (φ - φ̄_B)² ≤ (L/π)² T_B`, if `φ ≥ 0` and
`φ̄_B < a_bar`, then `∫_B φ² ≤ (L/π)² T_B + a_bar * ∫_B φ`. -/
theorem lem_cubes_i_single {B : Set Vec3} {φ : Vec3 → ℝ} {L T_B a_bar : ℝ}
    (hB_m : MeasurableSet B) (hB_pos : 0 < volume.real B) (hB_fin : volume B ≠ ⊤)
    (hφ_nn : ∀ y ∈ B, 0 ≤ φ y)
    (hφ1 : IntegrableOn φ B volume) (hφ2 : IntegrableOn (fun y => φ y ^ 2) B volume)
    (hpoinc : ∫ y in B, (φ y - (volume.real B)⁻¹ * ∫ z in B, φ z) ^ 2 ≤ (L / π) ^ 2 * T_B)
    (hmean : (volume.real B)⁻¹ * ∫ y in B, φ y ≤ a_bar) :
    ∫ y in B, φ y ^ 2 ≤ (L / π) ^ 2 * T_B + a_bar * ∫ y in B, φ y := by
  rw [integral_sq_eq_var_add_mean_mul hB_pos hB_fin hφ1 hφ2]
  have hint_nn : 0 ≤ ∫ y in B, φ y := setIntegral_nonneg hB_m hφ_nn
  have hmul : ((volume.real B)⁻¹ * ∫ y in B, φ y) * ∫ y in B, φ y ≤ a_bar * ∫ y in B, φ y :=
    mul_le_mul_of_nonneg_right hmean hint_nn
  linarith

/-- **Paper II, Lemma 11.1(ii) (`lem:cubes` part (ii), single block lower bound)**:
if `φ ≥ 0`, `φ̄_Q ≤ √ρ̄_Q` (Cauchy–Schwarz on block `Q`), `ρ̄_Q < s₁`, `√s₁ < a_bar`,
and `a_bar ≤ mB`, then `|Q| (a_bar - √s₁)² ≤ ∫_Q (φ - mB)²`. -/
theorem lem_cubes_ii_block_lower {Q : Set Vec3} {φ : Vec3 → ℝ} {s₁ a_bar mB : ℝ}
    (hQ_m : MeasurableSet Q) (hQ_pos : 0 < volume.real Q) (hQ_fin : volume Q ≠ ⊤)
    (_hs₁ : 0 ≤ s₁) (hsep : Real.sqrt s₁ ≤ a_bar) (hmB : a_bar ≤ mB)
    (hφ1 : IntegrableOn φ Q volume) (hφ2 : IntegrableOn (fun y => φ y ^ 2) Q volume)
    (hρ : (volume.real Q)⁻¹ * ∫ y in Q, φ y ^ 2 ≤ s₁) :
    volume.real Q * (a_bar - Real.sqrt s₁) ^ 2 ≤ ∫ y in Q, (φ y - mB) ^ 2 := by
  set mQ : ℝ := (volume.real Q)⁻¹ * ∫ y in Q, φ y
  -- Cauchy–Schwarz on `Q`: `mQ² ≤ (|Q|⁻¹ ∫_Q φ²) ≤ s₁`, hence `mQ ≤ √s₁`
  have hmQ_sq : mQ ^ 2 ≤ (volume.real Q)⁻¹ * ∫ y in Q, φ y ^ 2 := by
    have hvar_nn : 0 ≤ ∫ y in Q, (φ y - mQ) ^ 2 :=
      setIntegral_nonneg hQ_m fun _ _ => sq_nonneg _
    have hid := integral_sq_eq_var_add_mean_mul hQ_pos hQ_fin hφ1 hφ2
    have h1 : mQ * ∫ y in Q, φ y ≤ ∫ y in Q, φ y ^ 2 := by linarith
    have h2 : volume.real Q * mQ ^ 2 = mQ * ∫ y in Q, φ y := by
      dsimp only [mQ]; field_simp [hQ_pos.ne']
    have h3 : volume.real Q * mQ ^ 2 ≤ ∫ y in Q, φ y ^ 2 := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hQ_pos.le)
    have h5 : (volume.real Q)⁻¹ * (volume.real Q * mQ ^ 2) = mQ ^ 2 := by
      field_simp [hQ_pos.ne']
    linarith
  have hmQ_le : mQ ≤ Real.sqrt s₁ := by
    have hsq : mQ ^ 2 ≤ s₁ := hmQ_sq.trans hρ
    calc
      mQ ≤ |mQ| := le_abs_self mQ
      _ = Real.sqrt (mQ ^ 2) := (Real.sqrt_sq_eq_abs mQ).symm
      _ ≤ Real.sqrt s₁ := Real.sqrt_le_sqrt hsq
  -- Variance identity around `mB`: `∫_Q (φ - mB)² = ∫_Q (φ - mQ)² + |Q| (mB - mQ)² ≥ |Q| (mB - mQ)²`
  have hshift : ∫ y in Q, (φ y - mB) ^ 2 =
      (∫ y in Q, (φ y - mQ) ^ 2) + volume.real Q * (mB - mQ) ^ 2 := by
    have hexp : ∀ y : Vec3, (φ y - mB) ^ 2 =
        (φ y - mQ) ^ 2 + 2 * (mQ - mB) * (φ y - mQ) + (mB - mQ) ^ 2 := fun y => by ring
    simp_rw [hexp]
    have h1 : IntegrableOn (fun y => (φ y - mQ) ^ 2) Q volume := by
      have heq : (fun y => (φ y - mQ) ^ 2) = fun y => φ y ^ 2 - 2 * mQ * φ y + mQ ^ 2 := by
        ext y; ring
      rw [heq]
      exact (hφ2.sub (hφ1.const_mul _)).add (integrableOn_const hQ_fin)
    have h2 : IntegrableOn (fun y => 2 * (mQ - mB) * (φ y - mQ)) Q volume :=
      (hφ1.sub (integrableOn_const hQ_fin)).const_mul _
    have h3 : IntegrableOn (fun _ : Vec3 => (mB - mQ) ^ 2) Q volume := integrableOn_const hQ_fin
    have hcross : ∫ y in Q, (φ y - mQ) = 0 := by
      rw [integral_sub hφ1 (integrableOn_const hQ_fin), setIntegral_const, smul_eq_mul]
      dsimp only [mQ]
      field_simp [hQ_pos.ne']
      ring
    have h12 : IntegrableOn (fun y => (φ y - mQ) ^ 2 + 2 * (mQ - mB) * (φ y - mQ)) Q volume :=
      h1.add h2
    rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul, hcross, mul_zero,
      add_zero, setIntegral_const, smul_eq_mul]
  have hvar_nn : 0 ≤ ∫ y in Q, (φ y - mQ) ^ 2 :=
    setIntegral_nonneg hQ_m fun _ _ => sq_nonneg _
  have hdiff_sq : (a_bar - Real.sqrt s₁) ^ 2 ≤ (mB - mQ) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hmul := mul_le_mul_of_nonneg_left hdiff_sq hQ_pos.le
  linarith

/-- **Paper II, Lemma 11.1(ii) (`lem:cubes` part (ii), Fubini volume transfer on cube `B`)**:
integrating `lem_cubes_ii_block_lower` over the set `Bad_B` of block centers `c` with
`Q_c ⊆ B` and `ρ̄_{Q_c} < s₁` yields `|Bad_B| ≤ (L/π)² T_B / (a_bar - √s₁)²`. -/
theorem lem_cubes_ii_volume_bound {B Bad_B : Set Vec3} {volQ L T_B s₁ a_bar mB : ℝ}
    {φ : Vec3 → ℝ} {Q : Vec3 → Set Vec3}
    (hvolQ : 0 < volQ) (hsep : Real.sqrt s₁ < a_bar)
    (hBad_m : MeasurableSet Bad_B) (hBad_fin : volume Bad_B ≠ ⊤)
    (_hB_m : MeasurableSet B)
    (hfubini : ∫ c in Bad_B, (∫ y in Q c, (φ y - mB) ^ 2) ≤
      volQ * ∫ y in B, (φ y - mB) ^ 2)
    (hblock_lo : ∀ c ∈ Bad_B, volQ * (a_bar - Real.sqrt s₁) ^ 2 ≤ ∫ y in Q c, (φ y - mB) ^ 2)
    (hint_c : IntegrableOn (fun c => ∫ y in Q c, (φ y - mB) ^ 2) Bad_B volume)
    (hpoinc : ∫ y in B, (φ y - mB) ^ 2 ≤ (L / π) ^ 2 * T_B) :
    volume.real Bad_B ≤ (L / π) ^ 2 * T_B / (a_bar - Real.sqrt s₁) ^ 2 := by
  have hgap_pos : 0 < (a_bar - Real.sqrt s₁) ^ 2 := sq_pos_of_pos (by linarith)
  have hlow : volume.real Bad_B * (volQ * (a_bar - Real.sqrt s₁) ^ 2) ≤
      ∫ c in Bad_B, (∫ y in Q c, (φ y - mB) ^ 2) := by
    calc
      volume.real Bad_B * (volQ * (a_bar - Real.sqrt s₁) ^ 2)
          = ∫ _c in Bad_B, volQ * (a_bar - Real.sqrt s₁) ^ 2 := by
            rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ c in Bad_B, (∫ y in Q c, (φ y - mB) ^ 2) :=
            setIntegral_mono_on (integrableOn_const hBad_fin) hint_c hBad_m hblock_lo
  have hcomb : volume.real Bad_B * (volQ * (a_bar - Real.sqrt s₁) ^ 2) ≤
      volQ * ((L / π) ^ 2 * T_B) :=
    hlow.trans (hfubini.trans (mul_le_mul_of_nonneg_left hpoinc hvolQ.le))
  rw [le_div_iff₀ hgap_pos]
  nlinarith

/-- **Paper II, Lemma 11.1(iii) (`lem:cubes` part (iii), Sobolev volume lower bound)**:
from `μ_hi ≤ ∫_A φ² ≤ S_3⁻¹ T_grad |A|^{2/3}` (Hölder + Sobolev), we deduce
`(μ_hi * S_3 / T_grad)^{3/2} ≤ |A|`. -/
theorem lem_cubes_iii_vol_lower {μ_hi S_3 T_grad volA : ℝ}
    (hμ : 0 < μ_hi) (hS : 0 < S_3) (hT : 0 < T_grad) (hvol : 0 ≤ volA)
    (hsob : μ_hi ≤ S_3⁻¹ * T_grad * volA ^ ((2 : ℝ) / 3)) :
    (μ_hi * S_3 / T_grad) ^ ((3 : ℝ) / 2) ≤ volA := by
  have h1 : μ_hi * S_3 / T_grad ≤ volA ^ ((2 : ℝ) / 3) := by
    rw [div_le_iff₀ hT]
    have hmul := mul_le_mul_of_nonneg_left hsob hS.le
    have hlhs : S_3 * (S_3⁻¹ * T_grad * volA ^ ((2 : ℝ) / 3)) =
        T_grad * volA ^ ((2 : ℝ) / 3) := by
      field_simp [hS.ne']
    linarith
  have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 3 / 2)
  rw [← Real.rpow_mul hvol] at h2
  norm_num at h2
  exact h2

/-! ### 2. Proposition 11.6 (`prop:massloc`), Steps 4–6: Deterministic mass localization -/

/-- **Paper II, Proposition 11.6 (`prop:massloc`) Step 4 (Fubini–Markov depression volume)**:
if `E_int ⊆ C''` has volume `≥ (1 - 2 r / L)³ V_hi`, `0 ≤ d ≤ 1`, `d(y) = 1` whenever
`frac(y) < p_d`, and `∫_{E_int} frac ≤ N_H` (from Fubini + normalized kernel), then
`∫_{C''} d ≥ (1 - 2 r / L)³ V_hi - N_H / p_d`. -/
theorem prop_massloc_step4_lower {C_box E_int : Set Vec3} {d frac : Vec3 → ℝ}
    {r L V_hi N_H p_d : ℝ}
    (hC_m : MeasurableSet C_box) (hE_m : MeasurableSet E_int) (hE_sub : E_int ⊆ C_box)
    (hE_fin : volume E_int ≠ ⊤)
    (hp_pos : 0 < p_d)
    (hd_nn : ∀ y ∈ C_box, 0 ≤ d y)
    (hd_int : IntegrableOn d C_box volume)
    (hfrac_m : Measurable frac) (hfrac_nn : ∀ y ∈ E_int, 0 ≤ frac y)
    (hfrac_int : IntegrableOn frac E_int volume)
    (hT1 : ∀ y ∈ E_int, frac y < p_d → d y = 1)
    (hvolE : (1 - 2 * r / L) ^ 3 * V_hi ≤ volume.real E_int)
    (hfub : ∫ y in E_int, frac y ≤ N_H) :
    (1 - 2 * r / L) ^ 3 * V_hi - N_H / p_d ≤ ∫ y in C_box, d y := by
  let E_bad : Set Vec3 := E_int ∩ {y | p_d ≤ frac y}
  let E_good : Set Vec3 := E_int ∩ {y | frac y < p_d}
  have hbad_m : MeasurableSet E_bad := hE_m.inter (measurableSet_le measurable_const hfrac_m)
  have hgood_m : MeasurableSet E_good := hE_m.inter (measurableSet_lt hfrac_m measurable_const)
  have hbad_sub : E_bad ⊆ E_int := Set.inter_subset_left
  have hgood_sub : E_good ⊆ E_int := Set.inter_subset_left
  have hbad_fin : volume E_bad ≠ ⊤ := ne_top_of_le_ne_top hE_fin (measure_mono hbad_sub)
  have hgood_fin : volume E_good ≠ ⊤ := ne_top_of_le_ne_top hE_fin (measure_mono hgood_sub)
  -- Markov bound: `p_d * |E_bad| ≤ ∫_{E_bad} frac ≤ ∫_{E_int} frac ≤ N_H`
  have hmarkov : volume.real E_bad ≤ N_H / p_d := by
    rw [le_div_iff₀ hp_pos]
    calc
      volume.real E_bad * p_d = ∫ _y in E_bad, p_d := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ y in E_bad, frac y :=
            setIntegral_mono_on (integrableOn_const hbad_fin) (hfrac_int.mono_set hbad_sub)
              hbad_m fun y hy => hy.2
      _ ≤ ∫ y in E_int, frac y :=
            setIntegral_mono_set hfrac_int
              (ae_restrict_of_forall_mem hE_m hfrac_nn) (Filter.Eventually.of_forall hbad_sub)
      _ ≤ N_H := hfub
  -- Partition `E_int = E_good ∪ E_bad` (disjoint)
  have hpart : volume.real E_int = volume.real E_good + volume.real E_bad := by
    have hunion : E_int = E_good ∪ E_bad := by
      ext y; simp only [E_good, E_bad, mem_union, mem_inter_iff, mem_ofPred_eq]
      constructor
      · intro hy; rcases lt_or_ge (frac y) p_d with h | h <;> [exact Or.inl ⟨hy, h⟩; exact Or.inr ⟨hy, h⟩]
      · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
    have hdisj : Disjoint E_good E_bad :=
      Set.disjoint_left.2 fun y h1 h2 =>
        not_lt_of_ge (show p_d ≤ frac y from h2.2) (show frac y < p_d from h1.2)
    rw [hunion, measureReal_union hdisj hbad_m]
  -- Lower bound `∫_{C_box} d ≥ ∫_{E_good} d = |E_good| = |E_int| - |E_bad|`
  have hint_ge : volume.real E_good ≤ ∫ y in C_box, d y := by
    calc
      volume.real E_good = ∫ _y in E_good, (1 : ℝ) := by rw [setIntegral_const, smul_eq_mul, mul_one]
      _ = ∫ y in E_good, d y :=
            setIntegral_congr_fun hgood_m fun y hy => (hT1 y hy.1 hy.2).symm
      _ ≤ ∫ y in C_box, d y :=
            setIntegral_mono_set hd_int
              (ae_restrict_of_forall_mem hC_m hd_nn)
              (Filter.Eventually.of_forall (hgood_sub.trans hE_sub))
  linarith

/-- **Paper II, Proposition 11.6 (`prop:massloc`) Step 5 (Far-region depression upper bound)**:
if `0 ≤ d ≤ 1`, `d(y) > 0 → q_d ≤ frac_plus(y)` (`(T2)`), and `∫_{far} frac_plus ≤ C_a * t_*`,
then `∫_{far} d ≤ C_a * t_* / q_d`. -/
theorem prop_massloc_step5_upper {Far : Set Vec3} {d frac_plus : Vec3 → ℝ} {q_d C_a t_star : ℝ}
    (hFar_m : MeasurableSet Far) (hq_pos : 0 < q_d)
    (hd_le : ∀ y ∈ Far, d y ≤ 1)
    (hd_int : IntegrableOn d Far volume)
    (hfp_nn : ∀ y ∈ Far, 0 ≤ frac_plus y)
    (hfp_int : IntegrableOn frac_plus Far volume)
    (hT2 : ∀ y ∈ Far, 0 < d y → q_d ≤ frac_plus y)
    (hfub : ∫ y in Far, frac_plus y ≤ C_a * t_star) :
    ∫ y in Far, d y ≤ C_a * t_star / q_d := by
  have hpt : ∀ y ∈ Far, d y ≤ frac_plus y / q_d := by
    intro y hy
    by_cases hpos : 0 < d y
    · have h1 := hT2 y hy hpos
      have h2 : 1 ≤ frac_plus y / q_d := (one_le_div hq_pos).2 h1
      exact (hd_le y hy).trans h2
    · push Not at hpos
      exact hpos.trans (div_nonneg (hfp_nn y hy) hq_pos.le)
  calc
    ∫ y in Far, d y ≤ ∫ y in Far, frac_plus y / q_d :=
          setIntegral_mono_on hd_int (hfp_int.div_const q_d) hFar_m hpt
    _ = (∫ y in Far, frac_plus y) / q_d := integral_div q_d _
    _ ≤ C_a * t_star / q_d := div_le_div_of_nonneg_right hfub hq_pos.le

/-- **Paper II, Proposition 11.6 (`prop:massloc`) Step 6(a)**:
if `C'' ⊆ B(0, D_C / 2)`, `R_c = D_C`, `∫_{C''} d ≥ V_♭`, `M_0 = V_♭ / (4 |B_{R_c}|)`,
`W_* = (1/8) exp(4 M_0) |B_{R_c/2}|`, and `χ_W = 1` on `B(0, R_c/2)`, then `W_ms ≥ 8 W_*`. -/
theorem prop_massloc_step6a {C_box : Set Vec3} {d χ_W : Vec3 → ℝ}
    {R_c D_C V_flat : ℝ}
    (hRc : 0 < R_c) (hRc_eq : R_c = D_C) (hVf : 0 < V_flat)
    (_hC_m : MeasurableSet C_box)
    (hC_sub : C_box ⊆ Metric.ball (0 : Vec3) (D_C / 2))
    (hd_nn : ∀ y, 0 ≤ d y) (hd_int : Integrable d volume)
    (hC_mass : V_flat ≤ ∫ y in C_box, d y)
    (hχ_nn : ∀ Y, 0 ≤ χ_W Y)
    (hχ_one : ∀ Y ∈ Metric.ball (0 : Vec3) (R_c / 2), χ_W Y = 1)
    (hW_int : Integrable (fun Y : Vec3 =>
      χ_W Y * phiWeight (V_flat / (4 * volume.real (Metric.ball (0 : Vec3) R_c)))
        ((volume.real (Metric.ball (0 : Vec3) R_c))⁻¹ * ∫ y in Metric.ball Y R_c, d y)) volume) :
    let volRc := volume.real (Metric.ball (0 : Vec3) R_c)
    let M₀ := V_flat / (4 * volRc)
    let W_star := (1 / 8) * Real.exp (4 * M₀) * volume.real (Metric.ball (0 : Vec3) (R_c / 2))
    8 * W_star ≤ ∫ Y : Vec3,
      χ_W Y * phiWeight M₀ (volRc⁻¹ * ∫ y in Metric.ball Y R_c, d y) := by
  intro volRc M₀ W_star
  have hvolRc_pos : 0 < volRc :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Vec3) hRc).ne'
      (measure_ball_lt_top (x := (0 : Vec3)) (r := R_c)).ne
  have hM₀_pos : 0 < M₀ := div_pos hVf (by positivity)
  have hBhalf_fin : volume (Metric.ball (0 : Vec3) (R_c / 2)) ≠ ⊤ :=
    (measure_ball_lt_top (x := (0 : Vec3)) (r := R_c / 2)).ne
  have hpt : ∀ Y ∈ Metric.ball (0 : Vec3) (R_c / 2),
      Real.exp (4 * M₀) ≤ χ_W Y * phiWeight M₀ (volRc⁻¹ * ∫ y in Metric.ball Y R_c, d y) := by
    intro Y hY
    rw [hχ_one Y hY, one_mul]
    have hYnorm : ‖Y‖ < R_c / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hY
    have hsub : C_box ⊆ Metric.ball Y R_c := by
      intro y hy
      have hynorm : ‖y‖ < D_C / 2 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hC_sub hy
      simp only [Metric.mem_ball, dist_eq_norm]
      calc
        ‖y - Y‖ ≤ ‖y‖ + ‖Y‖ := norm_sub_le y Y
        _ < D_C / 2 + R_c / 2 := add_lt_add hynorm hYnorm
        _ = R_c := by linarith
    have hint_ge : V_flat ≤ ∫ y in Metric.ball Y R_c, d y :=
      hC_mass.trans (setIntegral_mono_set hd_int.integrableOn
        (ae_of_all _ hd_nn) (Filter.Eventually.of_forall hsub))
    have hM_ge : 4 * M₀ ≤ volRc⁻¹ * ∫ y in Metric.ball Y R_c, d y := by
      have h1 : 4 * M₀ = volRc⁻¹ * V_flat := by
        dsimp only [M₀]; field_simp [hvolRc_pos.ne']
      rw [h1]
      exact mul_le_mul_of_nonneg_left hint_ge (inv_nonneg.2 hvolRc_pos.le)
    have hM_ge2 : 2 * M₀ ≤ volRc⁻¹ * ∫ y in Metric.ball Y R_c, d y := by linarith
    rw [phiWeight_eq_exp hM₀_pos hM_ge2]
    exact Real.exp_le_exp.2 hM_ge
  have hstep1 : Real.exp (4 * M₀) * volume.real (Metric.ball (0 : Vec3) (R_c / 2)) ≤
      ∫ Y in Metric.ball (0 : Vec3) (R_c / 2),
        χ_W Y * phiWeight M₀ (volRc⁻¹ * ∫ y in Metric.ball Y R_c, d y) := by
    calc
      Real.exp (4 * M₀) * volume.real (Metric.ball (0 : Vec3) (R_c / 2))
          = ∫ _Y in Metric.ball (0 : Vec3) (R_c / 2), Real.exp (4 * M₀) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ Y in Metric.ball (0 : Vec3) (R_c / 2),
            χ_W Y * phiWeight M₀ (volRc⁻¹ * ∫ y in Metric.ball Y R_c, d y) :=
            setIntegral_mono_on (integrableOn_const hBhalf_fin) hW_int.integrableOn
              Metric.isOpen_ball.measurableSet hpt
  have hstep2 : ∫ Y in Metric.ball (0 : Vec3) (R_c / 2),
      χ_W Y * phiWeight M₀ (volRc⁻¹ * ∫ y in Metric.ball Y R_c, d y) ≤
      ∫ Y : Vec3, χ_W Y * phiWeight M₀ (volRc⁻¹ * ∫ y in Metric.ball Y R_c, d y) :=
    setIntegral_le_integral hW_int (ae_of_all _ fun Y =>
      mul_nonneg (hχ_nn Y) (mul_nonneg (Real.exp_pos _).le (Real.smoothTransition.nonneg _)))
  have h8 : 8 * W_star = Real.exp (4 * M₀) * volume.real (Metric.ball (0 : Vec3) (R_c / 2)) := by
    dsimp only [W_star]; ring
  linarith

/-- **Paper II, Proposition 11.6 (`prop:massloc`) Step 6(b)**:
if `φ(M(Y)) = 0` for `‖Y‖ > R_c + D_C / 2` (since `B(Y, R_c)` misses `C''` so `M(Y) ≤ M_0 / 2 < M_0`)
and `W_ms ≥ 8 W_* ≥ 2 a_c` (so `r_{a_c}(W_ms) = W_ms`), then `‖X_c‖ ≤ R_c + D_C / 2`. -/
theorem prop_massloc_step6b {w : Vec3 → ℝ} {R_loc W_star : ℝ}
    (_hR : 0 ≤ R_loc) (hW_pos : 0 < W_star)
    (hw_nn : ∀ Y, 0 ≤ w Y)
    (hw_int : Integrable w volume)
    (hYw_int : Integrable (fun Y : Vec3 => w Y • Y) volume)
    (hw_supp : ∀ Y : Vec3, R_loc < ‖Y‖ → w Y = 0)
    (hW_ge : 8 * W_star ≤ ∫ Y : Vec3, w Y) :
    let W := ∫ Y : Vec3, w Y
    ‖(liftedDenom W_star W)⁻¹ • ∫ Y : Vec3, w Y • Y‖ ≤ R_loc := by
  intro W
  have hW_ge2 : 2 * W_star ≤ W := by linarith
  have hW_pos' : 0 < W := by linarith
  rw [liftedDenom_eq_self hW_pos hW_ge2, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hW_pos')]
  have h1 : ‖∫ Y : Vec3, w Y • Y‖ ≤ ∫ Y : Vec3, ‖w Y • Y‖ := norm_integral_le_integral_norm _
  have h2 : ∫ Y : Vec3, ‖w Y • Y‖ ≤ ∫ Y : Vec3, R_loc * w Y := by
    refine integral_mono hYw_int.norm (hw_int.const_mul R_loc) fun Y => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nn Y)]
    by_cases hY : R_loc < ‖Y‖
    · rw [hw_supp Y hY]; simp
    · push Not at hY
      rw [mul_comm R_loc]
      exact mul_le_mul_of_nonneg_left hY (hw_nn Y)
  rw [integral_const_mul] at h2
  have h3 : ‖∫ Y : Vec3, w Y • Y‖ ≤ R_loc * W := h1.trans h2
  calc
    W⁻¹ * ‖∫ Y : Vec3, w Y • Y‖ ≤ W⁻¹ * (R_loc * W) :=
      mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hW_pos'.le)
    _ = R_loc := by field_simp [hW_pos'.ne']

/-- **Paper II, Proposition 11.6 (`prop:massloc`) Step 6(c)**:
if `C'' ⊆ B(0, D_C / 2)`, `‖X_c‖ ≤ R_c + D_C / 2`, `R_c + D_C ≤ ρ / 2`, `χ_ρ = 1` on `[0, ρ / 2]`,
and `∫_{C''} d_w ≥ V^w_♭`, then `(R_* / b)³ ∫ χ_ρ(‖Y - X_c‖) d_w(Y) dY ≥ 8 M^w_*`. -/
theorem prop_massloc_step6c {C_box : Set Vec3} {d_w : Vec3 → ℝ} {X_c : Vec3}
    {R_c D_C rho R_star b V_w_flat : ℝ}
    (hRstar : 0 < R_star) (hb : 0 < b) (hrho_pos : 0 < rho)
    (hC_m : MeasurableSet C_box)
    (hC_sub : C_box ⊆ Metric.ball (0 : Vec3) (D_C / 2))
    (hXc : ‖X_c‖ ≤ R_c + D_C / 2)
    (hrho : R_c + D_C ≤ rho / 2)
    (hdw_nn : ∀ Y, 0 ≤ d_w Y)
    (hM_int : Integrable (fun Y : Vec3 => windowProfile rho ‖Y - X_c‖ * d_w Y) volume)
    (hCw_mass : V_w_flat ≤ ∫ Y in C_box, d_w Y) :
    let Mw_star := (R_star / b) ^ 3 * V_w_flat / 8
    8 * Mw_star ≤ (R_star / b) ^ 3 * ∫ Y : Vec3, windowProfile rho ‖Y - X_c‖ * d_w Y := by
  intro Mw_star
  have hstep : ∫ Y in C_box, d_w Y ≤ ∫ Y : Vec3, windowProfile rho ‖Y - X_c‖ * d_w Y := by
    calc
      ∫ Y in C_box, d_w Y = ∫ Y in C_box, windowProfile rho ‖Y - X_c‖ * d_w Y := by
            refine setIntegral_congr_fun hC_m fun Y hY => ?_
            have hYnorm : ‖Y‖ < D_C / 2 := by
              simpa [Metric.mem_ball, dist_eq_norm] using hC_sub hY
            have hdist : ‖Y - X_c‖ ≤ rho / 2 := by
              calc
                ‖Y - X_c‖ ≤ ‖Y‖ + ‖X_c‖ := norm_sub_le Y X_c
                _ ≤ D_C / 2 + (R_c + D_C / 2) := by linarith
                _ = R_c + D_C := by ring
                _ ≤ rho / 2 := hrho
            rw [windowProfile_eq_one hrho_pos hdist, one_mul]
      _ ≤ ∫ Y : Vec3, windowProfile rho ‖Y - X_c‖ * d_w Y :=
            setIntegral_le_integral hM_int
              (ae_of_all _ fun Y => mul_nonneg (windowProfile_mem_Icc rho _).1 (hdw_nn Y))
  have hmul := mul_le_mul_of_nonneg_left (hCw_mass.trans hstep) (show 0 ≤ (R_star / b) ^ 3 by positivity)
  have h8 : 8 * Mw_star = (R_star / b) ^ 3 * V_w_flat := by dsimp only [Mw_star]; ring
  linarith

end PauliFierzUV.PaperII
